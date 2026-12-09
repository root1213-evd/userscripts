// ==UserScript==
// @name         크랙 채팅 입력창 글씨 축소
// @namespace    crack-input-font
// @version      1.0.0
// @description  채팅 입력창의 글씨를 기존 크기의 93%로 표시합니다.
// @match        https://crack.wrtn.ai/*
// @run-at       document-end
// @grant        none
// @noframes
// ==/UserScript==

(() => {
  'use strict';

  const scale = 0.93;
  const fields = 'textarea, input[type="text"], [contenteditable="true"], [contenteditable="plaintext-only"], [contenteditable=""]';
  const marker = 'data-crack-input-font';
  const css = document.createElement('style');
  css.textContent = `
    [${marker}], [${marker}]::placeholder,
    [${marker}][contenteditable] :is(p, div, span, strong, em, b, i) {
      font-size: var(--crack-input-font-size) !important;
    }
  `;
  document.head.append(css);

  function isComposer(field) {
    if (field.closest('.__chat_input_textarea')) return true;
    if (!/\/stories\/[^/]+\/episodes\/[^/]+/.test(location.pathname)) return false;
    if (field.closest('dialog, [role="dialog"], [aria-modal="true"]')) return false;

    const hint = ['placeholder', 'aria-label', 'data-placeholder']
      .map(name => field.getAttribute(name) || '').join(' ');
    if (/메[시세]지.{0,10}(입력|보내)|채팅.{0,10}입력|(?:type|send) a message/i.test(hint)) return true;

    // Some versions put the send button and the rich-text editor in sibling rows.
    for (let box = field.parentElement, depth = 0; box && depth < 6; box = box.parentElement, depth++) {
      if (box.matches('main, body, [role="main"]')) break;
      if (box.querySelector('button[aria-label*="전송"], button[aria-label*="보내기"], button[aria-label="Send" i], button[title*="전송"]')) {
        return box.querySelectorAll(fields).length === 1;
      }
    }
    return false;
  }

  function resize(field) {
    if (field.hasAttribute(marker) || !isComposer(field)) return;
    const size = parseFloat(getComputedStyle(field).fontSize);
    if (!(size > 0)) return;
    field.style.setProperty('--crack-input-font-size', (size * scale).toFixed(2) + 'px');
    field.setAttribute(marker, '');
  }

  function scan(node) {
    if (node.nodeType !== Node.ELEMENT_NODE) return;
    if (node.matches(fields)) resize(node);
    node.querySelectorAll(fields).forEach(resize);
  }

  scan(document.body);
  new MutationObserver(records => {
    for (const record of records) record.addedNodes.forEach(scan);
  }).observe(document.body, { childList: true, subtree: true });
  document.addEventListener('focusin', event => {
    if (event.target.matches(fields)) resize(event.target);
  });
})();
