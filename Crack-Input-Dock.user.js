// ==UserScript==
// @name         크랙 모바일 채팅 입력창 하단 밀착
// @namespace    crack-input-dock
// @version      1.3.0
// @description  입력창을 키보드 또는 화면 하단에 맞추고 채팅 여백 탭으로 상단 메뉴를 열고 닫습니다.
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

  const barMark = 'data-crack-dock-topbar';
  const message = '[data-message-group-id], .wrtn-markdown';
  const interactive = 'a, button, input, textarea, select, label, summary, svg, img, video, canvas, [tabindex="0"], .cursor-pointer, [contenteditable]:not([contenteditable="false"]), [role="button"], [role="link"], [role="menu"], [role="dialog"], [role="navigation"], [aria-modal="true"], [aria-haspopup], dialog, nav, aside, [popover], #igx-live-popup, #igx-live-settings';
  let bars = [], barStyle, headerRoom, headersOpen = false, press;
  let headerWidth = 0, checkedLayout = false;

  function clearHeaders() {
    for (const {node} of bars) node.removeAttribute(barMark);
    bars = [];
    barStyle?.remove();
    barStyle = null;
    headersOpen = false;
    headerRoom = null;
    checkedLayout = false;
    press = null;
  }

  function drawHeaders() {
    if (!barStyle) {
      barStyle = document.createElement('style');
      document.head.append(barStyle);
    }
    barStyle.textContent = bars.map(({node, top, size, display, position}, index) => {
      node.setAttribute(barMark, String(index));
      const selector = '[' + barMark + '="' + index + '"]';
      if (!headersOpen) return selector + '{display:none!important}';
      return selector + '{display:' + display + '!important;position:' + position +
        '!important;top:' + top + 'px!important;bottom:auto!important;height:' + size +
        'px!important;max-height:none!important;min-height:' + size + 'px!important;box-sizing:border-box!important;' +
        'translate:none!important;transform:none!important;margin-top:0!important;' +
        'opacity:1!important;visibility:visible!important;transition:none!important}';
    }).join('\n');
  }

  // Identify the compact full-width shell(s) containing the logo/menu and room
  // actions. Depending on the mobile layout both rows can share a moving parent.
  function syncHeaders(width) {
    if (headerRoom !== location.pathname || Math.abs(width - headerWidth) > 3) {
      clearHeaders();
      headerRoom = location.pathname;
      headerWidth = width;
    }
    if (checkedLayout && bars.every(({node}) => node.isConnected)) return;
    checkedLayout = true;
    const oldCount = bars.length;
    bars = bars.filter(({node}) => node.isConnected);
    const editorTop = card.getBoundingClientRect().top;
    const found = new Set();
    for (let y = 10; y < Math.min(126, editorTop); y += 16) {
      for (let node = document.elementFromPoint(width / 2, y); node && node !== document.body; node = node.parentElement) {
        if (node.closest(message + ',dialog,aside,[role="dialog"],[aria-modal="true"],[popover]')) break;
        const rect = node.getBoundingClientRect();
        if (rect.height > 138) break;
        if (rect.width < width * .82 || rect.height < 32 || rect.top < -1 || rect.top > 80 ||
            node.contains(card) || node.querySelector(message)) continue;
        // Icon-only React controls may be divs. Check that independent control
        // graphics actually occupy both ends, or a title and right-side actions.
        const icons = Array.from(node.querySelectorAll('svg,img,button,[role="button"],a')).map(el => el.getBoundingClientRect())
          .filter(r => r.width > 5 && r.width < width * .45 && r.height > 5);
        if (!icons.some(r => r.right > width * .73) ||
            !(icons.some(r => r.left < width * .28) ||
              (node.textContent.trim() && icons.some(r => r.right < width * .86)))) continue;
        found.add(node);
      }
    }
    const roots = [...found].filter(node => ![...found].some(other => other !== node && other.contains(node)));
    const additions = roots.filter(node => !bars.some(b => b.node.contains(node) || node.contains(b.node)));
    if (!additions.length) {
      if (bars.length !== oldCount && barStyle) drawHeaders();
      return;
    }
    for (const node of additions) {
      const rect = node.getBoundingClientRect(), css = getComputedStyle(node);
      const position = ['absolute', 'fixed'].includes(css.position) ? css.position : 'sticky';
      const top = position === 'absolute' ? node.offsetTop : Math.max(0, Math.round(rect.top));
      bars.push({node, top, size: rect.height, display: css.display, position});
    }
    drawHeaders();
  }

  function chatMargin(event) {
    const el = event.target;
    if (!card || !bars.length || el.nodeType !== 1 || el.closest(interactive) ||
        layer.contains(el) || bars.some(b => b.node.contains(el)) ||
        event.clientY >= card.getBoundingClientRect().top) return false;
    const group = document.querySelector(message);
    let surface = group?.parentElement;
    while (surface && surface !== document.body &&
           !/(auto|scroll)/.test(getComputedStyle(surface).overflowY) &&
           !surface.matches('.stick-to-bottom,main')) surface = surface.parentElement;
    if (!el.closest(message + ',.stick-to-bottom') &&
        !(surface && surface !== document.body && surface.contains(el))) return false;

    // A paragraph's box includes its empty right gutter. Only reject a tap
    // on an actual glyph, so gutters and the space between messages work.
    const range = document.caretRangeFromPoint?.(event.clientX, event.clientY);
    const textNode = range?.startContainer;
    if (textNode?.nodeType === 3 && textNode.length) {
      const i = range.startOffset;
      range.setStart(textNode, Math.max(0, i - 1));
      range.setEnd(textNode, Math.min(textNode.length, i + 1));
      if ([...range.getClientRects()].some(r => event.clientX >= r.left && event.clientX <= r.right &&
          event.clientY >= r.top && event.clientY <= r.bottom)) return false;
    }
    return true;
  }

  document.addEventListener('pointerdown', event => {
    press = event.isPrimary && event.button === 0 && chatMargin(event)
      ? {id: event.pointerId, x: event.clientX, y: event.clientY, time: event.timeStamp} : null;
  }, true);
  function moved(event) {
    return Math.hypot(event.clientX - press.x, event.clientY - press.y) > 8;
  }
  document.addEventListener('pointermove', event => {
    if (press && press.id === event.pointerId && moved(event)) press = null;
  }, {capture: true, passive: true});
  document.addEventListener('pointercancel', () => { press = null; }, true);
  document.addEventListener('pointerup', event => {
    if (press && press.id === event.pointerId && !moved(event) && event.timeStamp - press.time < 450 &&
        !window.getSelection()?.toString() && chatMargin(event)) {
      headersOpen = !headersOpen;
      drawHeaders();
    }
    press = null;
  }, true);

  function update() {
    frame = 0;
    if (document.hidden || !mobile.matches || (viewport && Math.abs(viewport.scale - 1) > 0.01)) {
      clearHeaders();
      return reset();
    }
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

    if (!card) return clearHeaders();
    syncHeaders(width);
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

  new MutationObserver(records => {
    if (!bars.length || (bars.length === 1 && bars[0].size < 76 &&
        records.some(record => record.addedNodes.length &&
          [...record.addedNodes].some(n => n.nodeType === 1 && !n.closest(message) &&
            (n.matches('header,nav') || n.querySelector('svg,img')))))) checkedLayout = false;
    schedule();
  }).observe(document.body, {childList: true, subtree: true, attributes: true, attributeFilter: ['class', 'hidden', 'placeholder']});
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
