// ==UserScript==
// @name         크랙 모바일 채팅 입력창 하단 밀착
// @namespace    crack-input-dock
// @version      1.0.0
// @description  채팅 입력창 아래에 보이는 작은 여백을 없앱니다.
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
  const css = document.createElement('style');
  css.textContent = `
    [data-crack-input-dock] { translate: 0 var(--crack-input-dock-y) !important; }
    [data-crack-input-dock-edge] {
      border-bottom-left-radius: 0 !important;
      border-bottom-right-radius: 0 !important;
    }
  `;
  document.head.append(css);

  let card, layer, frame, shift = 0;
  const observer = new ResizeObserver(schedule);
  function reset() {
    observer.disconnect();
    card?.removeAttribute('data-crack-input-dock-edge');
    layer?.removeAttribute('data-crack-input-dock');
    layer?.style.removeProperty('--crack-input-dock-y');
    card = layer = null;
    shift = 0;
  }

  function locate(bottom) {
    for (const field of document.querySelectorAll(fields)) {
      const hint = ['placeholder', 'aria-label', 'data-placeholder'].map(a => field.getAttribute(a)).join(' ');
      if (!field.closest('.__chat_input_textarea') && !/메[시세]지.{0,10}(보내|입력)|채팅.{0,8}입력|(?:type|send) a message/i.test(hint)) continue;
      if (!field.getClientRects().length || field.closest('dialog,[role="dialog"],[aria-modal="true"]')) continue;
      let fallback = null;
      for (let box = field.parentElement; box && box !== document.body; box = box.parentElement) {
        const rect = box.getBoundingClientRect();
        if (rect.height > Math.max(250, bottom * 0.55)) break;
        if (rect.width < document.documentElement.clientWidth * 0.55 || !box.querySelector(controls)) continue;
        if (Math.abs(bottom - rect.bottom) > 56) continue;
        fallback ??= box;
        const style = getComputedStyle(box);
        if (parseFloat(style.borderBottomLeftRadius) > 0 || parseFloat(style.borderBottomRightRadius) > 0) return box;
      }
      if (fallback) return fallback;
    }
  }

  function update() {
    frame = 0;
    const viewport = window.visualViewport;
    if (!mobile.matches || (viewport && Math.abs(viewport.scale - 1) > 0.01)) return reset();
    const bottom = viewport ? viewport.offsetTop + viewport.height : innerHeight;

    if (!card?.isConnected || !card.getClientRects().length || !card.querySelector(fields)) {
      reset();
      card = locate(bottom);
      if (!card) return;
      layer = card;
      const rect = card.getBoundingClientRect();
      // Move compact outer wrappers too, so overflow clipping follows the input.
      for (let p = card.parentElement; p && p !== document.body; p = p.parentElement) {
        const bounds = p.getBoundingClientRect();
        if (bounds.height > rect.height + 64 || bounds.top < rect.top - 48 || bounds.bottom > rect.bottom + 1) break;
        layer = p;
      }
      // Preserve any site-controlled translation, e.g. a keyboard animation.
      if (getComputedStyle(layer).translate !== 'none') return reset();
      observer.observe(card);
      if (layer !== card) observer.observe(layer);
      if (layer.parentElement) observer.observe(layer.parentElement);
    }

    const gap = bottom - card.getBoundingClientRect().bottom + shift;
    const next = gap > 0 && gap <= 56 ? gap : 0;
    if (next === shift) return;
    shift = next;
    layer.style.setProperty('--crack-input-dock-y', next + 'px');
    layer.toggleAttribute('data-crack-input-dock', next > 0);
    card.toggleAttribute('data-crack-input-dock-edge', next > 0);
  }

  function schedule() {
    if (!frame) frame = requestAnimationFrame(update);
  }

  new MutationObserver(schedule).observe(document.body, {childList: true, subtree: true, attributes: true, attributeFilter: ['class', 'hidden', 'placeholder']});
  window.addEventListener('resize', schedule);
  window.addEventListener('scroll', schedule, {passive: true});
  window.visualViewport?.addEventListener('resize', schedule);
  window.visualViewport?.addEventListener('scroll', schedule);
  mobile.addEventListener('change', schedule);
  schedule();
})();
