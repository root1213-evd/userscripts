// ==UserScript==
// @name         크랙 모바일 채팅 입력창 하단 밀착
// @namespace    crack-input-dock
// @version      1.2.0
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
  let keyboardWasOpen = false;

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

  function reset() {
    observer.disconnect();
    release();
    card = layer = null;
    restoreViewport();
  }

  function locate(bottom) {
    for (const field of document.querySelectorAll(fields)) {
      const hint = ['placeholder', 'aria-label', 'data-placeholder'].map(a => field.getAttribute(a)).join(' ');
      if (!field.closest('.__chat_input_textarea') && !/메[시세]지.{0,10}(보내|입력)|채팅.{0,8}입력|(?:type|send) a message/i.test(hint)) continue;
      if (!field.getClientRects().length || field.closest('dialog,[role="dialog"],[aria-modal="true"]')) continue;

      let fallback = null;
      for (let box = field.parentElement; box && box !== document.body; box = box.parentElement) {
        const rect = box.getBoundingClientRect();
        if (rect.height > Math.max(250, innerHeight * 0.55)) break;
        if (rect.width < document.documentElement.clientWidth * 0.55 || !box.querySelector(controls)) continue;
        // A keyboard can resize only the visual viewport. The original card
        // can still be pinned to the layout viewport when we first see it.
        if (Math.min(Math.abs(bottom - rect.bottom), Math.abs(innerHeight - rect.bottom)) > 96 &&
            !field.matches(':focus, :focus-within')) continue;
        fallback ??= box;
        const style = getComputedStyle(box);
        if (parseFloat(style.borderBottomLeftRadius) > 0 || parseFloat(style.borderBottomRightRadius) > 0) return box;
      }
      if (fallback) return fallback;
    }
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
    if (document.hidden || !mobile.matches || (viewport && Math.abs(viewport.scale - 1) > 0.01)) return reset();
    const height = viewport?.height || innerHeight;
    const width = document.documentElement.clientWidth;
    if (Math.abs(width - layoutWidth) > 4) {
      layoutWidth = width;
      restingHeight = Math.max(height, innerHeight);
    }
    const focused = !!document.activeElement?.closest(fields);
    const keys = keyboard?.boundingRect;
    const visibleBottom = height + (viewport?.offsetTop || 0);
    const dockedKeys = keys?.height > 0 && keys.width >= width * 0.9 &&
      keys.bottom >= visibleBottom - 2;
    const keyboardVisible = dockedKeys || innerHeight - height > 80 ||
      ((focused || keyboardWasOpen) && restingHeight - height > 80);
    if (!focused && !keyboardVisible) restingHeight = height;
    keyboardWasOpen = keyboardVisible;
    const bottom = dockedKeys ? Math.min(visibleBottom, keys.top) : visibleBottom;

    if (!card?.isConnected || !card.getClientRects().length || !card.querySelector(fields) || !layer?.contains(card)) {
      reset();
      const candidate = locate(bottom);
      if (candidate) attach(candidate);
    }

    if (!card) return;
    // Read the real card edge, including Crack's own keyboard inset. Apply
    // only the remaining distance to avoid counting the keyboard twice.
    const gap = bottom - card.getBoundingClientRect().bottom + shift;
    const next = keyboardVisible || (gap > 0 && gap <= 56) ? Math.round(gap * 2) / 2 : 0;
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
    if (!frame) frame = requestAnimationFrame(update);
  }

  function followKeyboard() {
    // Edge may finish laying out its bottom bar after the last viewport event.
    schedule();
    clearTimeout(settleTimer);
    settleTimer = setTimeout(schedule, 350);
  }

  new MutationObserver(schedule).observe(document.body, {childList: true, subtree: true, attributes: true, attributeFilter: ['class', 'hidden', 'placeholder']});
  window.addEventListener('resize', followKeyboard);
  window.addEventListener('scroll', schedule, {passive: true});
  viewport?.addEventListener('resize', followKeyboard);
  viewport?.addEventListener('scroll', followKeyboard);
  keyboard?.addEventListener('geometrychange', followKeyboard);
  function onInputTouch(event) {
    if (!event.target.closest?.(fields)) return;
    if (!keyboardWasOpen) restingHeight = Math.max(restingHeight, viewport?.height || innerHeight);
    followKeyboard();
  }
  document.addEventListener('pointerdown', onInputTouch, true);
  document.addEventListener('focusin', onInputTouch, true);
  document.addEventListener('focusout', followKeyboard, true);
  document.addEventListener('transitionend', schedule, true);
  document.addEventListener('visibilitychange', followKeyboard);
  window.addEventListener('pageshow', followKeyboard);
  mobile.addEventListener('change', followKeyboard);
  followKeyboard();
})();
