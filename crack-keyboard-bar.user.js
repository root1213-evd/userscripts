// ==UserScript==
// @name         크랙 키보드 위 검은 띠 우회
// @namespace    https://github.com/root1213-evd/userscripts
// @version      1.0.0
// @description  채팅 입력창의 자동완성을 끄고, 엣지 도구 모음을 숨길 수 있는 전체화면 버튼을 표시합니다.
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
  let scheduled = false;

  function updateButton() {
    const active = document.fullscreenElement === document.documentElement;
    button.textContent = active ? '전체화면 해제' : '전체화면';
    button.setAttribute('aria-pressed', String(active));
  }

  function prepareChat() {
    scheduled = false;
    let found = false;
    for (const field of document.querySelectorAll(fieldSelector)) {
      const innerHint = field.isContentEditable ? field.querySelector('[data-placeholder]') : null;
      const hint = [...hintAttributes.map(attr => field.getAttribute(attr)), innerHint?.dataset.placeholder].join(' ');
      if (!/메시지|메세지|message/i.test(hint) || !field.getClientRects().length) continue;
      found = true;
      if (field.matches('textarea, input')) field.setAttribute('autocomplete', 'off');
    }
    if (found && !host.isConnected) document.body.append(host);
    if (!found && host.isConnected) host.remove();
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
  new MutationObserver(schedule).observe(document.body, {
    childList: true, subtree: true, attributes: true, attributeFilter: hintAttributes
  });
  updateButton();
  prepareChat();
})();
