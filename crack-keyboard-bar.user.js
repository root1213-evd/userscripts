// ==UserScript==
// @name         크랙 키보드 위 검은 띠 우회
// @namespace    https://github.com/root1213-evd/userscripts
// @version      1.1.0
// @description  키보드에 맞춰 전체화면 채팅 영역을 조절하고, 입력창이 가려질 때 작성 중인 줄을 화면 위에 표시합니다.
// @match        https://crack.wrtn.ai/*
// @run-at       document-idle
// @noframes
// @grant        none
// ==/UserScript==

(() => {
  'use strict';

  const fieldSelector = 'textarea, input[type="text"], [contenteditable="true"], [contenteditable="plaintext-only"], [role="textbox"]';
  const hintAttributes = ['placeholder', 'data-placeholder', 'aria-label'];
  const host = document.createElement('div');
  host.style.cssText = 'position:fixed;right:8px;top:max(52px,env(safe-area-inset-top));z-index:2147483647;';
  const shadow = host.attachShadow({mode: 'open'});
  const button = document.createElement('button');
  button.type = 'button';
  button.style.cssText = 'font:500 13px/1.2 system-ui;color:white;background:#242424;border:1px solid #747474;border-radius:18px;padding:8px 12px;cursor:pointer;';
  shadow.append(button);
  const preview = document.createElement('div');
  preview.style.cssText = 'position:fixed;left:12px;right:12px;top:max(96px,env(safe-area-inset-top));max-height:20vh;overflow:hidden;white-space:pre-wrap;overflow-wrap:anywhere;background:#202020;color:white;border:1px solid #777;border-radius:10px;padding:8px 12px;font:16px/1.45 system-ui;pointer-events:none;';
  preview.setAttribute('aria-hidden', 'true');
  preview.hidden = true;
  shadow.append(preview);
  const chatFields = new WeakSet();
  let scheduled = false;
  let unfocusedHeight = 0;
  let lastWidth = 0;
  let restoreViewport;

  function fitViewport(enable) {
    if (!enable) {
      restoreViewport?.();
      restoreViewport = undefined;
      return;
    }
    if (restoreViewport) return;
    const existing = document.querySelector('meta[name="viewport" i]');
    const meta = existing || document.createElement('meta');
    const before = meta.getAttribute('content');
    const settings = (before || 'width=device-width, initial-scale=1').split(/[,;]/)
      .map(item => item.trim()).filter(item => item && !/^interactive-widget\s*=/i.test(item));
    settings.push('interactive-widget=resizes-content');
    const content = settings.join(', ');
    meta.name = 'viewport';
    meta.content = content;
    if (!existing) document.head.append(meta);
    restoreViewport = () => {
      if (meta.content !== content) return;
      if (!existing) meta.remove();
      else if (before === null) meta.removeAttribute('content');
      else meta.content = before;
    };
  }

  function clearPreview() {
    preview.hidden = true;
    if (preview.textContent) preview.textContent = '';
  }

  function updatePreview() {
    if (document.fullscreenElement !== document.documentElement) {
      clearPreview();
      return;
    }
    const viewport = window.visualViewport;
    const height = viewport?.height || window.innerHeight;
    const top = viewport?.offsetTop || 0;
    const field = document.activeElement;
    if (lastWidth !== window.innerWidth || !chatFields.has(field)) {
      unfocusedHeight = height;
      lastWidth = window.innerWidth;
    }
    if (!chatFields.has(field)) {
      clearPreview();
      return;
    }
    const keyboard = navigator.virtualKeyboard?.boundingRect;
    const bottom = keyboard?.height ? Math.min(top + height, keyboard.top) : top + height;
    const bounds = field.getBoundingClientRect();
    const measured = keyboard?.height > 0 || unfocusedHeight - height > 80;
    if (measured && bounds.top >= top && bounds.bottom <= bottom) {
      clearPreview();
      return;
    }

    // Some fullscreen Edge builds report an unchanged viewport with the IME open.
    // Show the draft independently of the site's clipped composer in that case.
    const value = typeof field.value === 'string' ? field.value : field.innerText;
    if (!value) {
      clearPreview();
      return;
    }
    if (preview.textContent !== value) preview.textContent = value;
    preview.hidden = false;
    preview.scrollTop = preview.scrollHeight;
  }

  function updateButton() {
    const active = document.fullscreenElement === document.documentElement;
    fitViewport(active);
    unfocusedHeight = window.visualViewport?.height || window.innerHeight;
    lastWidth = window.innerWidth;
    updatePreview();
    button.textContent = active ? '전체화면 해제' : '전체화면';
    button.setAttribute('aria-pressed', String(active));
  }

  function prepareChat() {
    scheduled = false;
    let found = false;
    for (const field of document.querySelectorAll(fieldSelector)) {
      const innerHint = field.isContentEditable ? field.querySelector('[data-placeholder]') : null;
      const hint = [...hintAttributes.map(attr => field.getAttribute(attr)), innerHint?.dataset.placeholder].join(' ');
      if (!chatFields.has(field) && !/메시지|메세지|message/i.test(hint)) continue;
      if (!field.getClientRects().length) continue;
      chatFields.add(field);
      found = true;
      if (field.matches('textarea, input')) field.setAttribute('autocomplete', 'off');
    }
    found ||= document.fullscreenElement === document.documentElement;
    if (found && !host.isConnected) document.body.append(host);
    if (!found && host.isConnected) host.remove();
    updatePreview();
  }

  function schedule() {
    if (scheduled) return;
    scheduled = true;
    requestAnimationFrame(prepareChat);
  }

  button.addEventListener('click', async () => {
    try {
      if (document.fullscreenElement === document.documentElement) {
        await document.exitFullscreen();
      } else {
        await document.documentElement.requestFullscreen({navigationUI: 'hide'});
      }
    } catch {
      button.textContent = '전체화면 사용 불가';
    }
  });
  document.addEventListener('fullscreenchange', updateButton);
  document.addEventListener('focusin', schedule);
  document.addEventListener('focusout', clearPreview);
  document.addEventListener('input', updatePreview, true);
  document.addEventListener('compositionend', updatePreview, true);
  window.addEventListener('resize', updatePreview);
  window.visualViewport?.addEventListener('resize', updatePreview);
  window.visualViewport?.addEventListener('scroll', updatePreview);
  navigator.virtualKeyboard?.addEventListener('geometrychange', updatePreview);
  new MutationObserver(schedule).observe(document.body, {
    childList: true, subtree: true, attributes: true, attributeFilter: hintAttributes
  });
  updateButton();
  prepareChat();
})();
