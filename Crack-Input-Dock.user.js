// ==UserScript==
// @name         크랙 모바일 채팅 입력창 하단 밀착
// @namespace    crack-input-dock
// @version      1.1.1
// @description  키보드 사용 중에는 크랙의 입력창 배치를 따르고, 키보드를 닫으면 아래 여백을 없앱니다.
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
  let waitingForKeyboard = !!document.activeElement?.closest(fields);
  let keyboardWasOpen = false;

  function release() {
    correction?.cancel();
    correction = null;
    shift = 0;
  }

  function reset() {
    observer.disconnect();
    release();
    card = layer = null;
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
    const height = viewport?.height || innerHeight;
    const width = document.documentElement.clientWidth;
    if (Math.abs(width - layoutWidth) > 4) {
      layoutWidth = width;
      restingHeight = Math.max(height, innerHeight);
    }
    const focused = !!document.activeElement?.closest(fields);
    const keyboardVisible = keyboard?.boundingRect?.height > 0 ||
      innerHeight - height > 100 ||
      ((focused || waitingForKeyboard || keyboardWasOpen) && restingHeight - height > 100);
    if (keyboardVisible) {
      keyboardWasOpen = true;
      release();
      return;
    }
    if (keyboardWasOpen) {
      // Android Back usually hides the keyboard without blurring the editor.
      keyboardWasOpen = false;
      waitingForKeyboard = false;
    }
    if (waitingForKeyboard) return;
    restingHeight = height;
    const bottom = height + (viewport?.offsetTop || 0);

    if (!card?.isConnected || !card.getClientRects().length || !card.querySelector(fields) || !layer?.contains(card)) {
      reset();
      const candidate = locate(bottom);
      if (candidate) attach(candidate);
    }

    if (!card) return;
    // Correct only the original footer margin. Large distances belong to the
    // site's own keyboard or panel animation and must never move the editor.
    const gap = bottom - card.getBoundingClientRect().bottom + shift;
    const next = gap > 0 && gap <= 56 ? Math.round(gap * 2) / 2 : 0;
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
  function beginEditing(event) {
    if (!event.target.closest?.(fields)) return;
    waitingForKeyboard = true;
    release();
    followKeyboard();
  }
  document.addEventListener('pointerdown', beginEditing, true);
  document.addEventListener('focusin', beginEditing, true);
  document.addEventListener('focusout', () => {
    waitingForKeyboard = false;
    followKeyboard();
  }, true);
  document.addEventListener('pointercancel', () => {
    if (!document.activeElement?.closest(fields)) waitingForKeyboard = false;
    followKeyboard();
  }, true);
  document.addEventListener('visibilitychange', followKeyboard);
  window.addEventListener('pageshow', followKeyboard);
  mobile.addEventListener('change', followKeyboard);
  followKeyboard();
})();
