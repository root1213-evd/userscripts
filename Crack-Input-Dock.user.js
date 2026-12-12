// ==UserScript==
// @name         크랙 모바일 채팅 입력창 하단 밀착
// @namespace    crack-input-dock
// @version      1.1.0
// @description  키보드를 열고 닫을 때 둥근 채팅 입력창을 보이는 화면 하단에 맞춥니다.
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
  let shift = 0, frame = 0, settleUntil = 0;

  function reset() {
    observer.disconnect();
    correction?.cancel();
    correction = card = layer = null;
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
    // Carry compact clipping wrappers along with the input.
    for (let p = card.parentElement; p && p !== document.body; p = p.parentElement) {
      const bounds = p.getBoundingClientRect();
      if (bounds.height > rect.height + 64 || bounds.top < rect.top - 48 || bounds.bottom > rect.bottom + 1) break;
      layer = p;
    }
    observer.observe(card);
    if (layer !== card) observer.observe(layer);
    if (layer.parentElement) observer.observe(layer.parentElement);
  }

  function update() {
    frame = 0;
    if (document.hidden || !mobile.matches || (viewport && Math.abs(viewport.scale - 1) > 0.01)) return reset();
    let bottom = viewport ? viewport.offsetTop + viewport.height : innerHeight;
    const keys = keyboard?.boundingRect;
    if (keyboard?.overlaysContent && keys?.height > 0 && keys.bottom >= bottom - 1 &&
        keys.width >= document.documentElement.clientWidth * 0.9) bottom = Math.min(bottom, keys.top);

    if (!card?.isConnected || !card.getClientRects().length || !card.querySelector(fields) || !layer?.contains(card)) {
      reset();
      const candidate = locate(bottom);
      if (candidate) attach(candidate);
    }

    if (card) {
      const gap = bottom - card.getBoundingClientRect().bottom;
      if (Math.abs(gap) >= 0.5) {
        shift = Math.round((shift + gap) * 2) / 2;
        // Add to the site's movement rather than replacing its keyboard transform.
        // Leave the width, corner radius and original DOM untouched.
        if (shift === 0) {
          correction?.cancel();
          correction = null;
        } else {
          const pose = {translate: '0px ' + shift + 'px'};
          if (correction) correction.effect.setKeyframes([pose, pose]);
          else {
            correction = layer.animate([pose, pose], {duration: 1, fill: 'both', composite: 'add'});
            correction.pause();
            correction.currentTime = 0;
          }
        }
      }
    }
    if (performance.now() < settleUntil) schedule();
  }

  function schedule() {
    if (!frame) frame = requestAnimationFrame(update);
  }

  function followKeyboard() {
    // Edge may finish laying out its bottom bar after the last viewport event.
    settleUntil = performance.now() + 800;
    schedule();
  }

  new MutationObserver(schedule).observe(document.body, {childList: true, subtree: true, attributes: true, attributeFilter: ['class', 'hidden', 'placeholder']});
  window.addEventListener('resize', followKeyboard);
  window.addEventListener('scroll', schedule, {passive: true});
  viewport?.addEventListener('resize', followKeyboard);
  viewport?.addEventListener('scroll', followKeyboard);
  keyboard?.addEventListener('geometrychange', followKeyboard);
  document.addEventListener('focusin', followKeyboard);
  document.addEventListener('focusout', followKeyboard);
  document.addEventListener('visibilitychange', followKeyboard);
  window.addEventListener('pageshow', followKeyboard);
  mobile.addEventListener('change', followKeyboard);
  followKeyboard();
})();
