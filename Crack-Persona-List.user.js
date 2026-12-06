// ==UserScript==
// @name         크랙 페소 목록 접기
// @namespace    crack-persona-list
// @version      1.0.0
// @description  대화 프로필을 이름으로 접어 보고, 원하는 프로필만 펼칩니다.
// @match        https://crack.wrtn.ai/*
// @run-at       document-idle
// @grant        none
// ==/UserScript==

(() => {
  'use strict';

  const title = '대화 프로필';
  const own = 'data-cpl-ui';
  const listAttr = 'data-cpl-list';
  const cardAttr = 'data-cpl-card';
  const orderVar = '--cpl-position';
  const style = document.createElement('style');
  style.textContent = `
    [data-cpl-list] {
      display: flex !important; flex-direction: column !important;
    }
    [data-cpl-list] > * { order: var(--cpl-position, 0) !important; }
    [data-cpl-list] > [data-cpl-card="closed"] { display: none !important; }
    button[data-cpl-ui="row"] {
      box-sizing: border-box; flex: none; width: 100%; min-height: 44px;
      display: flex; align-items: center; gap: 12px; padding: 9px 14px;
      border: 1px solid rgba(128,128,128,.32); border-radius: 10px;
      background: rgba(128,128,128,.14); color: inherit; font: inherit;
      font-weight: 600; line-height: 1.35; text-align: start; cursor: pointer;
    }
    button[data-cpl-ui="row"] span { flex: 1; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
    button[data-cpl-ui="row"]::after {
      content: ''; width: 7px; height: 7px; margin-inline-end: 3px;
      border-right: 2px solid currentColor; border-bottom: 2px solid currentColor;
      transform: rotate(45deg); opacity: .65;
    }
    button[data-cpl-ui="row"][aria-expanded="true"]::after { transform: rotate(225deg); }
    button[data-cpl-ui="row"]:focus-visible { outline: 2px solid currentColor; }
  `;
  document.head.append(style);

  const norm = s => s.replace(/\s+/g, ' ').trim();
  const headings = new Set();
  const states = new Map();
  const ignored = 'script,style,template,textarea,input,[contenteditable="true"],[' + own + ']';
  const menu = 'button,[role="button"],[aria-haspopup],svg';
  const utility = /^(?:대화 프로필|프로필 (?:추가|생성|만들기)|새 프로필(?: 만들기)?|추가|닫기|취소|확인|선택|편집|삭제|수정|더보기|[+⋯…]+)$/;

  function collectHeadings(node) {
    if (node.nodeType === Node.TEXT_NODE) {
      const parent = node.parentElement;
      if (norm(node.data) === title && parent && !parent.closest(ignored) &&
          !parent.closest('button,a,[role="button"]')) headings.add(parent);
      return;
    }
    if (!(node instanceof Element) || node.closest(ignored)) return;
    const walker = document.createTreeWalker(node, NodeFilter.SHOW_TEXT);
    while (walker.nextNode()) {
      if (norm(walker.currentNode.data) === title) collectHeadings(walker.currentNode);
    }
  }

  // Use the text runs of the original cards so class-name changes do not break the picker.
  function profileName(card) {
    if (card.matches('[' + own + '],script,style,form,input,textarea,hr') ||
        card.querySelector('input,textarea,form,[contenteditable="true"]')) return '';
    const walker = document.createTreeWalker(card, NodeFilter.SHOW_TEXT);
    let first = '';
    let more = false;
    while (walker.nextNode()) {
      const node = walker.currentNode;
      if (node.parentElement.closest('svg,script,style,[hidden],[aria-hidden="true"],[' + own + ']')) continue;
      const parts = node.data.trim().split(/\n/).map(norm).filter(Boolean);
      for (const part of parts) {
        if (/^(?:[⋯….]+|더보기|메뉴 열기)$/.test(part)) continue;
        if (first) { more = true; break; }
        first = part;
      }
      if (more) break;
    }
    if (!first || utility.test(first) || first.length > 120) return '';
    return more ? first : '';
  }

  function locate(heading) {
    // Look in the nearest group of siblings alongside the sheet header.
    let branch = heading;
    for (let depth = 0; branch.parentElement && depth < 10; depth++) {
      const scope = branch.parentElement;
      if (scope === document.body || scope === document.documentElement ||
          scope.matches('#root,#__next,main[role="main"]')) break;
      let best = null;
      function consider(list, children) {
        const cards = children.map(el => [el, profileName(el)]).filter(([, name]) => name);
        if (!cards.length) return;
        const menuCount = cards.filter(([el]) => el.querySelector(menu)).length;
        if (cards.length === 1 && !menuCount && !cards[0][0].matches('button,[role="button"],li')) return;
        const score = (menuCount ? 10 : 0) + Math.min(cards.length, 8) +
          Math.min(menuCount, 8) + cards.length / children.length;
        if (!best || score > best.score) best = { list, cards, score };
      }
      const siblings = [...scope.children].filter(el => el !== branch && !el.hasAttribute(own));
      for (const sibling of siblings) {
        const lists = [sibling, ...sibling.querySelectorAll('div,section,ul,ol,main,[role="list"]')];
        // In a one-profile list, an outer scroll wrapper can have the same score.
        // Visit nested lists first, but skip anything inside a card we already manage.
        for (const list of lists.reverse()) {
          if (list.closest('[' + own + '],[' + cardAttr + ']')) continue;
          consider(list, [...list.children].filter(el => !el.hasAttribute(own)));
        }
      }
      consider(scope, siblings);
      if (best) return best;
      if (scope.matches('dialog,[role="dialog"],[aria-modal="true"]') ||
          getComputedStyle(scope).position === 'fixed') break;
      branch = scope;
    }
    return null;
  }

  function expand(state, selected) {
    state.open = selected;
    for (const [card, button] of state.rows) {
      const expanded = card === selected;
      card.setAttribute(cardAttr, expanded ? 'open' : 'closed');
      button.setAttribute('aria-expanded', String(expanded));
    }
  }

  function clear(state) {
    for (const [card, button] of state.rows) {
      button.remove();
      card.removeAttribute(cardAttr);
    }
    for (const el of state.positioned) el.style.removeProperty(orderVar);
    state.list.removeAttribute(listAttr);
  }

  function render(heading) {
    let state = states.get(heading);
    const found = locate(heading);
    if (state && state.list !== found?.list) {
      clear(state);
      states.delete(heading);
      state = null;
    }
    if (!found) return;
    const { list, cards } = found;
    if (!state) {
      state = { list, rows: new Map(), open: null, positioned: new Set() };
      states.set(heading, state);
    }
    list.setAttribute(listAttr, '');
    const names = new Map(cards);
    for (const [card, row] of state.rows) {
      if (names.has(card)) continue;
      row.remove();
      card.removeAttribute(cardAttr);
      state.rows.delete(card);
      if (state.open === card) state.open = null;
    }
    const children = [...list.children].filter(el => !el.hasAttribute(own));
    const slots = children.map((el, i) => names.has(el) ? i : -1).filter(i => i >= 0);
    for (const el of state.positioned) {
      if (el.parentElement !== list) el.style.removeProperty(orderVar);
    }
    state.positioned = new Set(children);
    for (const [i, el] of children.entries()) {
      if (!names.has(el)) {
        el.style.setProperty(orderVar, String(i * 2));
        continue;
      }
      const position = slots.pop() * 2;
      let row = state.rows.get(el);
      if (!row) {
        row = document.createElement('button');
        row.type = 'button';
        row.setAttribute(own, 'row');
        row.append(document.createElement('span'));
        row.addEventListener('click', event => {
          event.stopPropagation();
          expand(state, state.open === el ? null : el);
          // When the previous card above collapses, keep the tapped name in view.
          if (row.getBoundingClientRect().top < list.parentElement.getBoundingClientRect().top)
            row.scrollIntoView({ block: 'nearest' });
        });
        state.rows.set(el, row);
      }
      if (row.firstChild.textContent !== names.get(el)) row.firstChild.textContent = names.get(el);
      if (row.parentElement !== list) list.insertBefore(row, el);
      row.style.setProperty(orderVar, String(position));
      el.style.setProperty(orderVar, String(position + 1));
    }
    expand(state, state.open);
  }

  let frame = 0;
  function refresh() {
    frame = 0;
    for (const heading of headings) {
      if (heading.isConnected && [...heading.childNodes].some(n =>
        n.nodeType === Node.TEXT_NODE && norm(n.data) === title)) render(heading);
      else {
        if (states.has(heading)) clear(states.get(heading));
        states.delete(heading);
        headings.delete(heading);
      }
    }
  }
  const queue = () => { if (!frame) frame = requestAnimationFrame(refresh); };
  collectHeadings(document.body);
  if (headings.size) queue();
  new MutationObserver(records => {
    let changed = false;
    for (const record of records) {
      const target = record.target.nodeType === 1 ? record.target : record.target.parentElement;
      if (target?.closest('[' + own + ']')) continue;
      if (record.type === 'characterData') collectHeadings(record.target);
      else {
        const nodes = [...record.addedNodes, ...record.removedNodes];
        if (nodes.length && nodes.every(n => n.nodeType === 1 && n.hasAttribute(own))) continue;
        for (const node of record.addedNodes) collectHeadings(node);
      }
      changed = true;
    }
    if (changed && headings.size) queue();
  }).observe(document.body, { childList: true, subtree: true, characterData: true });
})();
