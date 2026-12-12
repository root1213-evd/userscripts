// ==UserScript==
// @name         크랙 모바일 채팅 입력창 하단 밀착
// @namespace    crack-input-dock
// @version      1.2.2
// @description  키보드를 열면 입력창 밑면을 키보드 상단에, 닫으면 화면 하단에 맞춥니다.
// @match        https://crack.wrtn.ai/*
// @run-at       document-end
// @grant        none
// @noframes
// ==/UserScript==

(() => {
  'use strict';

  const fields = 'textarea, input[type="text"], [contenteditable="true"], [contenteditable="plaintext-only"], [contenteditable=""]';
  const controls = 'button, [role="button"], input[type="submit"]';
  const mobile = matchMedia('(max-width: 900px), (pointer: coarse)');
  const viewport = window.visualViewport;
  const keyboard = navigator.virtualKeyboard;
  const observer = new ResizeObserver(schedule);
  let card, layer, correction;
  let shift = 0, frame = 0, settleTimer;
  let restingHeight = viewport?.height || innerHeight;
  let layoutWidth = document.documentElement.clientWidth;
  let viewportSetting;
  let probe, auditTimer;
  let structureDirty = true;
  let resumeUntil = 0;
  let suspended = false;

  // With the default visual-only resize, moving the input out of a clipped
  // footer can make its bounds look right even though the editor is invisible.
  function enableKeyboardLayout() {
    let meta = document.head.querySelector('meta[name="viewport" i]');
    const created = !meta;
    if (!meta) {
      meta = document.createElement('meta');
      meta.name = 'viewport';
    }
    const original = meta.getAttribute('content');
    const options = (original || '').split(/[,;]/).map(item => item.trim())
      .filter(item => item && !/^interactive-widget\s*=/i.test(item));
    options.push('interactive-widget=resizes-content');
    const applied = options.join(', ');
    if (original === applied) return;
    viewportSetting = {meta, original, applied, created};
    meta.setAttribute('content', applied);
    if (created) document.head.append(meta);
  }

  function restoreViewport() {
    if (!viewportSetting) return;
    const {meta, original, applied, created} = viewportSetting;
    viewportSetting = null;
    if (meta.getAttribute('content') !== applied) return;
    if (created) meta.remove();
    else if (original === null) meta.removeAttribute('content');
    else meta.setAttribute('content', original);
  }

  function release() {
    correction?.cancel();
    correction = null;
    shift = 0;
  }

  function detach() {
    observer.disconnect();
    release();
    card = layer = null;
    clearTimeout(auditTimer);
    auditTimer = null;
  }

  function reset() {
    detach();
    probe?.remove();
    probe = null;
    restoreViewport();
  }

  function locate() {
    const chatRoute = /\/(?:episodes|chats?)\/[^/]+/.test(location.pathname);
    const hintPattern = /메[시세]지.{0,10}(보내|입력)|채팅.{0,8}입력|(?:type|send) a message/i;
    for (const field of document.querySelectorAll(fields)) {
      if (!field.getClientRects().length ||
          field.closest('dialog,[role="dialog"],[aria-modal="true"],.wrtn-markdown,[data-message-group-id]')) continue;
      const innerHint = field.querySelector('[data-placeholder]')?.getAttribute('data-placeholder');
      const hint = ['placeholder', 'aria-label', 'data-placeholder'].map(a => field.getAttribute(a)).concat(innerHint).join(' ');
      if (!hintPattern.test(hint) && !field.closest('.__chat_input_textarea') &&
          !(chatRoute && field.matches('.tiptap.ProseMirror'))) continue;

      // Include the complete send row even when toolbar extensions wrap it
      // or insert their own rounded buttons beside the editor.
      const fieldRect = field.getBoundingClientRect();
      let fallback, rounded, bordered;
      for (let box = field.parentElement; box && box !== document.body; box = box.parentElement) {
        if (box.matches('main,[role="main"]') || box.querySelector('[data-message-group-id]')) break;
        const rect = box.getBoundingClientRect();
        if (rect.height > Math.max(300, fieldRect.height + 210) || rect.top < fieldRect.top - 80) break;
        if (rect.width < document.documentElement.clientWidth * 0.55 || !box.querySelector(controls)) continue;
        fallback ??= box;
        const css = getComputedStyle(box);
        const round = parseFloat(css.borderBottomLeftRadius) || parseFloat(css.borderBottomRightRadius);
        if (!round) continue;
        rounded ??= box;
        if (parseFloat(css.borderBottomWidth)) bordered ??= box;
        if (box.querySelector('[data-ctbd-row]')) return box;
      }
      if (fallback) return bordered || rounded || fallback;
    }
  }

  function viewportBottom() {
    if (!probe) {
      probe = document.createElement('i');
      probe.setAttribute('aria-hidden', 'true');
      probe.style.cssText = 'all:initial!important;position:fixed!important;bottom:0!important;left:0!important;width:0!important;height:0!important;visibility:hidden!important;pointer-events:none!important';
      document.documentElement.append(probe);
    }
    const layoutBottom = probe.getBoundingClientRect().bottom;
    const visualBottom = viewport ? viewport.height + viewport.offsetTop : layoutBottom;
    const width = document.documentElement.clientWidth;
    if (Math.abs(width - layoutWidth) > 4) {
      layoutWidth = width;
      restingHeight = layoutBottom;
    }
    restingHeight = Math.max(restingHeight, layoutBottom);
    const keys = keyboard?.boundingRect;
    if (keyboard?.overlaysContent && keys?.height > 0 && keys.width >= width * .9 &&
        keys.bottom >= Math.min(layoutBottom, visualBottom) - 2)
      return Math.min(layoutBottom, visualBottom, keys.top);
    // Under resizes-content the browser's fixed bottom already follows the
    // IME, including its accessory row. Ignore stale visual-only insets on
    // return. If only the visual viewport shrinks, use its visible bottom.
    if (restingHeight - layoutBottom > 80 && layoutBottom - visualBottom <= 80) return layoutBottom;
    return Math.min(layoutBottom, visualBottom);
  }

  function attach(nextCard) {
    card = layer = nextCard;
    const rect = card.getBoundingClientRect();
    // Carry the compact footer, including its bottom padding. Moving only
    // the card inside an overflow-hidden footer can clip it behind the IME.
    for (let p = card.parentElement; p && p !== document.body; p = p.parentElement) {
      const bounds = p.getBoundingClientRect();
      if (bounds.height > rect.height + 96 || bounds.top < rect.top - 64 || bounds.bottom > rect.bottom + 64) break;
      layer = p;
    }
    enableKeyboardLayout();
    observer.observe(card);
    if (layer !== card) observer.observe(layer);
    if (layer.parentElement) observer.observe(layer.parentElement);
  }

  function update() {
    frame = 0;
    if (document.hidden || suspended) return;
    if (!mobile.matches || (viewport && Math.abs(viewport.scale - 1) > 0.01)) return reset();
    const resuming = performance.now() < resumeUntil;
    if (resuming) schedule();
    if (structureDirty || !card?.isConnected || !card.getClientRects().length || !layer?.contains(card)) {
      structureDirty = false;
      const candidate = locate();
      if (!candidate) {
        if (!resuming) reset();
        return;
      }
      if (candidate !== card || !layer?.contains(candidate)) {
        detach();
        attach(candidate);
      }
    }
    // CSS transforms, browser chrome and extension toolbars can move the
    // footer without a resize or DOM mutation. Keep checking its measured
    // edge for as long as this chat is visible, including after focus loss.
    if (!auditTimer) auditTimer = setTimeout(() => {
      auditTimer = null;
      schedule();
    }, 200);
    const error = viewportBottom() - card.getBoundingClientRect().bottom;
    if (Math.abs(error) < 0.5) return;
    const bounds = layer.getBoundingClientRect();
    const scale = layer.offsetHeight && bounds.height / layer.offsetHeight || 1;
    const limit = Math.max(innerHeight, restingHeight);
    const next = Math.max(-limit, Math.min(limit, Math.round((shift + error / scale) * 2) / 2));
    if (next === shift) return;
    if (!next) return release();
    shift = next;
    const pose = {translate: '0px ' + shift + 'px'};
    if (correction) correction.effect.setKeyframes([pose, pose]);
    else {
      correction = layer.animate([pose, pose], {duration: 1, fill: 'both', composite: 'add'});
      correction.pause();
      correction.currentTime = 0;
    }
  }

  function schedule() {
    if (!frame && !document.hidden && !suspended) frame = requestAnimationFrame(update);
  }

  function suspendDock() {
    // A pending animation frame may never run once the tab is backgrounded.
    suspended = true;
    clearTimeout(settleTimer);
    cancelAnimationFrame(frame);
    frame = 0;
    resumeUntil = 0;
    detach();
  }

  function resumeDock() {
    if (document.hidden) return;
    suspended = false;
    // Re-read the native footer without our old translation, even if the
    // page was restored from the back-forward cache with the editor focused.
    detach();
    cancelAnimationFrame(frame);
    frame = 0;
    resumeUntil = performance.now() + 1200;
    schedule();
  }

  function followKeyboard() {
    // Edge may finish laying out its bottom bar after the last viewport event.
    schedule();
    clearTimeout(settleTimer);
    settleTimer = setTimeout(schedule, 350);
  }

  new MutationObserver(records => {
    // Re-select the actual bordered card if React replaces the editor or
    // an extension adds the second toolbar row after resuming.
    if (!card || records.some(r => card.contains(r.target) || r.target === card.parentElement)) structureDirty = true;
    schedule();
  }).observe(document.body, {childList: true, subtree: true, attributes: true, attributeFilter: ['class', 'hidden', 'placeholder']});
  window.addEventListener('resize', followKeyboard);
  window.addEventListener('scroll', schedule, {passive: true});
  viewport?.addEventListener('resize', followKeyboard);
  viewport?.addEventListener('scroll', followKeyboard);
  keyboard?.addEventListener('geometrychange', followKeyboard);
  function onInputTouch(event) {
    if (!event.target.closest?.(fields)) return;
    structureDirty = true;
    followKeyboard();
  }
  document.addEventListener('pointerdown', onInputTouch, true);
  document.addEventListener('focusin', onInputTouch, true);
  document.addEventListener('focusout', followKeyboard, true);
  document.addEventListener('transitionend', schedule, true);
  document.addEventListener('visibilitychange', () => document.hidden ? suspendDock() : resumeDock());
  window.addEventListener('pagehide', suspendDock);
  window.addEventListener('pageshow', resumeDock);
  window.addEventListener('focus', resumeDock);
  mobile.addEventListener('change', followKeyboard);
  followKeyboard();
})();
