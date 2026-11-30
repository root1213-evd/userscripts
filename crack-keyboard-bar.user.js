// ==UserScript==
// @name         크랙 키보드 위 검은 띠 우회
// @namespace    https://github.com/root1213-evd/userscripts
// @version      1.3.0
// @description  설정 메뉴의 삽화 갤러리 아래에서 전체화면을 전환하고 키보드에 맞춰 채팅 영역을 조절합니다.
// @match        https://crack.wrtn.ai/*
// @run-at       document-idle
// @noframes
// @grant        none
// ==/UserScript==

(() => {
  'use strict';

  const fieldSelector = 'textarea, input[type="text"], [contenteditable="true"], [contenteditable="plaintext-only"], [role="textbox"]';
  const hintAttributes = ['placeholder', 'data-placeholder', 'aria-label'];
  const button = document.createElement('button');
  button.type = 'button';
  button.style.cssText = 'display:flex;align-items:center;gap:8px;width:100%;min-height:52px;box-sizing:border-box;padding:0 10px;color:inherit;background:transparent;border:0;text-align:start;font-family:inherit;cursor:pointer;';
  const icon = document.createElement('span');
  icon.textContent = '⛶';
  icon.setAttribute('aria-hidden', 'true');
  icon.style.cssText = 'display:inline-grid;place-items:center;width:24px;height:24px;font:22px/1 system-ui;';
  const label = document.createElement('span');
  label.className = 'typo-text-sm_leading-none_medium';
  button.append(icon, label);
  const chatFields = new WeakSet();
  let scheduled = false;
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

  function placeMenuRow() {
    const gallery = document.querySelector('#csp-scene-gallery-row, .csp-gallery-row');
    if (!gallery) {
      if (button.isConnected) button.remove();
      return;
    }
    if (gallery.nextElementSibling !== button) gallery.after(button);
  }

  function updateButton() {
    const active = document.fullscreenElement === document.documentElement;
    fitViewport(active);
    schedule();
    label.textContent = active ? '전체화면 해제' : '전체화면';
    button.setAttribute('aria-pressed', String(active));
  }

  function prepareChat() {
    scheduled = false;
    for (const field of document.querySelectorAll(fieldSelector)) {
      const innerHint = field.isContentEditable ? field.querySelector('[data-placeholder]') : null;
      const hint = [...hintAttributes.map(attr => field.getAttribute(attr)), innerHint?.dataset.placeholder].join(' ');
      if (!chatFields.has(field) && !/메시지|메세지|message/i.test(hint)) continue;
      if (!field.getClientRects().length) continue;
      chatFields.add(field);
      if (field.matches('textarea, input')) field.setAttribute('autocomplete', 'off');
    }
    placeMenuRow();
  }

  function schedule() {
    if (scheduled) return;
    scheduled = true;
    requestAnimationFrame(prepareChat);
  }

  button.addEventListener('click', async event => {
    event.stopPropagation();
    try {
      if (document.fullscreenElement === document.documentElement) {
        await document.exitFullscreen();
      } else {
        await document.documentElement.requestFullscreen({navigationUI: 'hide'});
      }
    } catch {
      label.textContent = '전체화면 사용 불가';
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
