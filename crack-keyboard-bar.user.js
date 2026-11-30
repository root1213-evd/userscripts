// ==UserScript==
// @name         크랙 키보드 위 검은 띠 우회
// @namespace    https://github.com/root1213-evd/userscripts
// @version      1.2.0
// @description  크랙 로고 옆에서 전체화면을 전환하고 키보드에 맞춰 채팅 영역을 조절합니다.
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
  host.style.cssText = 'position:fixed;left:calc(50% + 38px);top:calc(env(safe-area-inset-top, 0px) + 28px);transform:translateY(-50%);z-index:2147483647;line-height:0;';
  const shadow = host.attachShadow({mode: 'open'});
  const button = document.createElement('button');
  button.type = 'button';
  button.style.cssText = 'font:500 12px/1.2 system-ui;color:white;background:#242424;border:1px solid #747474;border-radius:18px;white-space:nowrap;padding:6px 8px;cursor:pointer;';
  shadow.append(button);
  const chatFields = new WeakSet();
  let scheduled = false;
  let logo;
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

  function logoBounds(element) {
    if (!element?.isConnected) return null;
    const rect = element.getBoundingClientRect();
    const center = rect.left + rect.width / 2;
    if (rect.width < 24 || rect.width > 165 || rect.height < 9 || rect.height > 64 ||
        rect.top < -2 || rect.bottom > 142 || Math.abs(center - window.innerWidth / 2) > 45) return null;
    return rect;
  }

  function placeButton() {
    if (!host.isConnected) return;
    let rect = logoBounds(logo);
    if (!rect) {
      // Hit-test the center of the top bar; logos may be inline SVG, images or text.
      const x = Math.round(window.innerWidth / 2);
      for (let y = 8; !rect && y <= 120; y += 6) {
        for (const hit of document.elementsFromPoint(x, y)) {
          const graphic = hit.closest('svg,img,picture,canvas');
          const candidate = graphic || hit;
          const bounds = logoBounds(candidate);
          if (!bounds) continue;
          const name = [candidate.getAttribute('aria-label'), candidate.getAttribute('alt'),
            candidate.getAttribute('src'), candidate.textContent?.slice(0, 60)].join(' ');
          const inTopBar = candidate.closest('header,nav,[role="banner"],a[href="/"]');
          if (!/크랙|crack|logo/i.test(name) && !(graphic && (inTopBar || (bounds.width >= bounds.height * 1.5 && y <= 74)))) continue;
          logo = candidate;
          rect = bounds;
          break;
        }
      }
    }
    host.style.left = rect ? Math.round(rect.right + 5) + 'px' : 'calc(50% + 38px)';
    host.style.top = rect ? Math.round(rect.top + rect.height / 2) + 'px' : 'calc(env(safe-area-inset-top, 0px) + 28px)';
  }

  function updateButton() {
    const active = document.fullscreenElement === document.documentElement;
    fitViewport(active);
    schedule();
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
    placeButton();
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
  window.addEventListener('resize', schedule);
  document.addEventListener('scroll', schedule, {capture: true, passive: true});
  window.visualViewport?.addEventListener('resize', schedule);
  document.addEventListener('load', schedule, true);
  new MutationObserver(schedule).observe(document.body, {
    childList: true, subtree: true, attributes: true, attributeFilter: hintAttributes
  });
  updateButton();
  prepareChat();
})();
