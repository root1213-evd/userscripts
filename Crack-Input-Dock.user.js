// ==UserScript==
// @name         크랙 모바일 채팅 입력창 하단 밀착
// @namespace    crack-input-dock
// @version      1.4.4
// @description  입력창을 하단에 붙이고, 메시지 입력칸이나 버튼 사이 여백을 탭하면 채팅방 제목 줄을 펼치거나 접습니다.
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
  let card, editor, layer, correction;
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
    card = editor = layer = null;
    clearTimeout(auditTimer);
    auditTimer = null;
  }

  function reset() {
    clearHeaders();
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
        if (box.querySelector('[data-ctbd-row]')) return {box, field};
      }
      if (fallback) return {box: bordered || rounded || fallback, field};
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

  const barMark = 'data-crack-dock-bar';
  const actions = 'button, a, select, label, [role="button"], [role="link"], [aria-haspopup], ' +
    'input:not([type="text"]), [role="switch"], [role="checkbox"], [role="menuitem"], [onclick], svg, img';
  const icons = 'button, [role="button"], a, svg, img';
  const excluded = '[data-message-group-id], .wrtn-markdown, aside, dialog, [role="dialog"], [role="menu"], [aria-modal="true"], [popover], #igx-live-popup, #igx-live-settings';
  let headerRoom, headerWidth, logo, title, shell, sheet, press;
  let titleOpen = false;
  let titleOffset = 0;

  function detachBars() {
    title?.style.removeProperty('--crack-dock-title-offset');
    titleOffset = 0;
    for (const node of [logo, title, shell]) node?.removeAttribute(barMark);
    sheet?.remove();
    logo = title = shell = sheet = null;
  }

  function clearHeaders() {
    detachBars();
    headerRoom = null;
    titleOpen = false;
    press = null;
  }

  // Pick single rows first. A compact wrapper containing both rows must
  // never become the tap target or slide along with the title.
  function topRows(width) {
    const candidates = new Map();
    const inspected = new Set();
    function inspect(start) {
      for (let el = start; el && el !== document.body; el = el.parentElement) {
        if (inspected.has(el) || el.closest(excluded)) break;
        inspected.add(el);
        const r = el.getBoundingClientRect();
        if (r.height > 84) break;
        if (r.width < width * .8 || r.height < 30 || r.top < -160 || r.top > 100 ||
            el.contains(card) || el.querySelector('[data-message-group-id], .wrtn-markdown')) continue;
        const graphics = [...el.querySelectorAll(icons)].map(icon => icon.getBoundingClientRect())
          .filter(box => box.width > 4 && box.width < width * .45 && box.height > 4);
        if (graphics.some(box => box.right > width * .74) && graphics.length >= 2) candidates.set(el, r);
      }
    }
    const bottom = Math.min(152, card.getBoundingClientRect().top);
    for (let y = 12; y < bottom; y += 16) inspect(document.elementFromPoint(width / 2, y));
    // A restored room can start with the native header translated off screen.
    // Its controls still have layout boxes even though hit testing misses them.
    if (candidates.size < 2) {
      for (const root of document.querySelectorAll('header, [role="banner"], nav, .sticky, .fixed')) {
        const r = root.getBoundingClientRect();
        if (r.height < 30 || r.height > 170 || r.top < -160 || r.top > 80 || root.closest(excluded)) continue;
        for (const icon of root.querySelectorAll(icons)) inspect(icon);
      }
    }
    const single = [...candidates.keys()].filter(el => ![...candidates.keys()].some(child =>
      el.contains(child) && candidates.get(child).height < candidates.get(el).height * .65));
    const rows = single.filter(el => !single.some(parent => parent !== el && parent.contains(el))).sort((a, b) => candidates.get(a).top - candidates.get(b).top);
    const first = rows[0];
    if (!first || candidates.get(first).top > 20) return;
    const next = rows.find(el => el !== first && Math.abs(candidates.get(el).top - candidates.get(first).bottom) < 12 &&
      (el.innerText || el.getAttribute('aria-label') || '').trim());
    if (next) return [first, next];
  }

  function anchorRule(node, name, nested, revealOffset) {
    const r = node.getBoundingClientRect(), css = getComputedStyle(node);
    const pos = ['fixed', 'absolute'].includes(css.position) ? css.position : nested ? css.position : 'sticky';
    const top = pos === 'relative' ? 0 : pos === 'absolute' && nested ? node.offsetTop : Math.round(r.top + revealOffset);
    return '[' + barMark + '^="' + name + '"]{position:' + pos + '!important;top:' + top +
      'px!important;bottom:auto!important;display:' + css.display + '!important;transform:none!important;' +
      'translate:none!important;margin-top:0!important;opacity:1!important;visibility:visible!important}';
  }

  function alignTitle() {
    if (!title || !logo) return;
    const rect = title.getBoundingClientRect();
    const logoRect = logo.getBoundingClientRect();
    if (!rect.height || !logoRect.height) return;
    const style = getComputedStyle(title);
    const scale = rect.height / (parseFloat(style.height) || rect.height);
    // Compare the two borders in the same viewport coordinates. Sticky top
    // is local to the scroll container, which can already start below the logo.
    // Subtract the slide in progress so alignment never cancels the animation.
    const slide = style.transform === 'none' ? 0 : new DOMMatrixReadOnly(style.transform).m42;
    const delta = (logoRect.bottom - rect.top) / scale + slide;
    if (Math.abs(delta * scale) < 0.25) return;
    titleOffset += delta;
    title.style.setProperty('--crack-dock-title-offset', titleOffset + 'px');
  }

  function syncHeaders(width) {
    if (headerRoom !== location.pathname) clearHeaders();
    headerRoom = location.pathname;
    if (headerWidth === width && logo?.isConnected && title?.isConnected &&
        (!shell || shell.contains(logo) && shell.contains(title))) return alignTitle();
    detachBars();
    headerWidth = width;
    const pair = topRows(width);
    if (!pair) return;
    [logo, title] = pair;
    const logoRect = logo.getBoundingClientRect(), titleRect = title.getBoundingClientRect();
    const height = titleRect.height;
    for (let p = logo.parentElement; p && p !== document.body; p = p.parentElement) {
      if (p.getBoundingClientRect().height > titleRect.bottom - logoRect.top + 12 || p.contains(card)) break;
      if (p.contains(title)) shell = p;
    }
    const motion = '220ms cubic-bezier(.2,.7,.2,1)';
    const revealOffset = Math.max(0, -logoRect.top);
    let css = anchorRule(logo, 'logo', !!shell, revealOffset) + anchorRule(title, 'title', !!shell, revealOffset);
    css += '[' + barMark + '="logo"]{box-sizing:border-box!important;min-height:' +
      logoRect.height + 'px!important;flex-shrink:0!important}';
    const inFlow = !['absolute', 'fixed'].includes(getComputedStyle(title).position);
    const titleRule = '[' + barMark + '^="title"]';
    const closed = '[' + barMark + '="title-closed"]';
    if (shell) {
      const h = shell.getBoundingClientRect().height;
      css += anchorRule(shell, 'shell', false, revealOffset) +
        '[' + barMark + '^="shell"]{box-sizing:border-box!important;min-height:0!important;max-height:none!important;' +
        'height:' + h + 'px!important;transition:height ' + motion + '!important}' +
        '[' + barMark + '="shell-closed"]{height:' + (h - height) + 'px!important}';
    }
    css += titleRule + '{box-sizing:border-box!important;height:' + height + 'px!important;min-height:' + height +
      'px!important;flex-shrink:0!important;clip-path:inset(0 -100vmax -100vmax)!important;' +
      'translate:0 var(--crack-dock-title-offset,0px)!important;transform:translateY(0)!important;' +
      'transition:transform ' + motion + ',clip-path ' + motion + ',margin-bottom ' + motion + ',visibility 0s!important}' +
      closed + '{transform:translateY(-100%)!important;clip-path:inset(100% -100vmax 0)!important;' +
      'pointer-events:none!important;visibility:hidden!important;' +
      'transition-delay:0s,0s,0s,220ms!important;' +
      (inFlow ? 'margin-bottom:-' + height + 'px!important;' : '') + '}' +
      '@media(prefers-reduced-motion:reduce){' + titleRule + ',[' + barMark + '^="shell"]{transition:none!important}}';
    sheet = document.createElement('style');
    sheet.textContent = css;
    document.head.append(sheet);
    logo.setAttribute(barMark, 'logo');
    applyTitleState();
  }

  function applyTitleState() {
    const state = titleOpen ? '-open' : '-closed';
    title?.setAttribute(barMark, 'title' + state);
    shell?.setAttribute(barMark, 'shell' + state);
    alignTitle();
  }

  function composerTap(event) {
    const el = event.target;
    if (el?.nodeType !== 1 || suspended || document.hidden || !mobile.matches ||
        (viewport && Math.abs(viewport.scale - 1) > 0.01) || el.closest(excluded)) return false;

    // A tap can arrive between pageshow / a React replacement and the next frame.
    const {box, field} = card?.isConnected && editor?.isConnected && card.contains(editor) &&
      !structureDirty ? {box: card, field: editor} : locate() || {};
    if (!box?.contains(el)) return false;
    const rect = box.getBoundingClientRect();
    const x = event.clientX, y = event.clientY;
    if (x < rect.left || x > rect.right || y < rect.top || y > rect.bottom) return false;

    // A clickable wrapper around the editor is still part of the input.
    const action = el.closest(actions);
    if (action && box.contains(action) && !action.contains(field)) return false;
    if (field.contains(el)) return 'input';

    const input = field.getBoundingClientRect();
    // Use the whole lower row, including padding. The small dots and the
    // larger model picker need not intersect the same horizontal scan line.
    let left = false, right = false, rowTop = rect.bottom;
    for (const node of box.querySelectorAll(actions + ', .cursor-pointer')) {
      if (node.contains(field) || field.contains(node)) continue;
      const b = node.getBoundingClientRect();
      if (!b.width || !b.height || b.top >= rect.bottom || b.bottom <= rect.top) continue;
      // Cursor styling is also used on wide layout wrappers and empty spacers.
      if (!node.matches(actions) && (b.width >= rect.width * .55 ||
          !(node.textContent.trim() || node.querySelector('svg,img') || node.hasAttribute('aria-label')))) continue;
      // Even a disabled control with pointer-events:none must not toggle the title.
      if (x >= b.left && x <= b.right && y >= b.top && y <= b.bottom) return false;
      if (b.bottom <= input.top) {
        if (y <= b.bottom) return false; // status/extension strip above the editor
        continue;
      }
      if (b.bottom <= input.bottom || b.width >= rect.width * .55) continue;
      // Include the toolbar's own padding, but not the editor wrapper.
      let row = node;
      while (row.parentElement !== box && !row.parentElement.contains(field)) row = row.parentElement;
      rowTop = Math.min(rowTop, b.top, row.getBoundingClientRect().top);
      if (b.right <= x) left = true;
      if (b.left >= x) right = true;
    }
    if (y <= input.bottom || y < rowTop) return 'input';
    return left && right ? 'gap' : false;
  }

  // Keep the current focus (including no focus) instead of reopening the IME.
  // Cancel the browser's focus transfer and the site's delegated click only
  // for the same blank-space gesture. Never cancel input or button taps.
  let gapTarget, gapTimer;
  function consumeGap(event) {
    if (event.cancelable) event.preventDefault();
    event.stopImmediatePropagation();
  }
  function guardGap(event) {
    if (!gapTarget || event.target !== gapTarget) return;
    if (event.type === 'click' && !event.detail) return;
    consumeGap(event);
    if (event.type === 'click') gapTarget = null;
  }
  window.addEventListener('mousedown', guardGap, true);
  window.addEventListener('click', guardGap, true);
  window.addEventListener('touchend', guardGap, {capture: true, passive: false});
  window.addEventListener('touchstart', event => {
    if (gapTarget && event.target === gapTarget) event.stopImmediatePropagation();
  }, {capture: true, passive: true});

  window.addEventListener('pointerdown', event => {
    clearTimeout(gapTimer);
    press = gapTarget = null;
    if (!event.isPrimary || event.button !== 0) return;
    const zone = composerTap(event);
    if (!zone) return;
    if (headerRoom !== location.pathname) {
      clearHeaders();
      headerRoom = location.pathname;
    }
    if (zone === 'gap') {
      gapTarget = event.target;
      consumeGap(event);
    }
    press = {id: event.pointerId, x: event.clientX, y: event.clientY, time: event.timeStamp,
      tolerance: event.pointerType === 'touch' ? 12 : 8};
  }, {capture: true, passive: false});
  function moved(event) {
    return Math.hypot(event.clientX - press.x, event.clientY - press.y) > press.tolerance;
  }
  window.addEventListener('pointermove', event => {
    if (press && press.id === event.pointerId && moved(event)) press = gapTarget = null;
  }, {capture: true, passive: true});
  window.addEventListener('pointercancel', () => { press = gapTarget = null; }, true);
  window.addEventListener('pointerup', event => {
    // Validate only the initial hit. Opening the keyboard can move the
    // composer before release. Keep focus, selection and clicks native.
    if (!press || press.id !== event.pointerId) return;
    const tap = !moved(event) && event.timeStamp - press.time < 450 && headerRoom === location.pathname;
    press = null;
    if (!tap) {
      gapTarget = null;
      return;
    }
    if (gapTarget) {
      event.stopImmediatePropagation();
      // Some browsers skip click entirely after a canceled touchend.
      gapTimer = setTimeout(() => { gapTarget = null; }, 600);
    }
    titleOpen = !titleOpen;
    applyTitleState();
    if (!title?.isConnected) schedule();
  }, {capture: true, passive: true});

  function update() {
    frame = 0;
    if (document.hidden || suspended) return;
    if (!mobile.matches || (viewport && Math.abs(viewport.scale - 1) > 0.01)) return reset();
    const resuming = performance.now() < resumeUntil;
    if (resuming) schedule();
    if (structureDirty || !card?.isConnected || !card.getClientRects().length || !layer?.contains(card)) {
      structureDirty = false;
      const {box: candidate, field} = locate() || {};
      if (!candidate) {
        if (!resuming) reset();
        return;
      }
      if (candidate !== card || !layer?.contains(candidate)) {
        detach();
        attach(candidate);
      }
      editor = field;
    }
    syncHeaders(document.documentElement.clientWidth);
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
    press = gapTarget = null;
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
