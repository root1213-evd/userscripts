// ==UserScript==
// @name         크랙 페소 목록 접기
// @namespace    crack-persona-list
// @version      1.3.0
// @description  같은 이름의 대화 프로필을 한 줄로 묶고 누르면 상세 카드를 함께 펼칩니다.
// @match        https://crack.wrtn.ai/*
// @updateURL    https://raw.githubusercontent.com/root1213-evd/userscripts/main/Crack-Persona-List.user.js
// @downloadURL  https://raw.githubusercontent.com/root1213-evd/userscripts/main/Crack-Persona-List.user.js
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
    [data-cpl-list] > [data-cpl-ui="groups"] { display: contents !important; }
    [data-cpl-list] > [data-cpl-position], [data-cpl-ui="separator"], button[data-cpl-ui="row"] {
      order: var(--cpl-position) !important;
    }
    [data-cpl-list] > [data-cpl-front]:has([role="menu"], [role="menuitem"], [popover], [data-radix-popper-content-wrapper]) {
      z-index: 1;
    }
    [data-cpl-list] > [data-cpl-card="closed"] { display: none !important; }
    [data-cpl-ui="separator"] {
      flex: none; align-self: stretch; height: 0; margin: 0 2px;
      border: 0; border-top: 1px solid rgba(128,128,128,.55); pointer-events: none;
    }
    button[data-cpl-ui="row"] {
      box-sizing: border-box; flex: none; width: 100%; min-height: 44px;
      display: flex; align-items: center; gap: 12px; padding: 9px 14px;
      border: 1px solid rgba(128,128,128,.32); border-radius: 10px;
      background: rgba(128,128,128,.14); color: inherit; font: inherit;
      font-weight: 600; line-height: 1.35; text-align: start; cursor: pointer;
    }
    button[data-cpl-ui="row"] span { min-width: 0; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
    button[data-cpl-ui="row"] small {
      flex: none; opacity: .75; font-size: .85em; font-weight: 500;
      font-variant-numeric: tabular-nums;
    }
    button[data-cpl-ui="row"]::after {
      content: ''; flex: none; width: 7px; height: 7px; margin-inline-start: auto; margin-inline-end: 3px;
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
  const currentLabel = '현재';
  const currentKey = Symbol('current profile');
  const selectionAttributes = ['aria-current', 'aria-selected', 'aria-checked'];
  const selectedCard = '[aria-current="true"],[aria-selected="true"],[aria-checked="true"]';
  const menu = 'button,[role="button"],[aria-haspopup],svg';
  const layers = '[role="menu"],[role="menuitem"],[role="listbox"],[popover],[data-radix-popper-content-wrapper],dialog,[role="dialog"],[aria-modal="true"]';
  const editor = 'form,input:not([type="checkbox"]):not([type="radio"]):not([type="hidden"]),textarea,[contenteditable="true"]';
  const utility = /^(?:대화 프로필|프로필 (?:추가|생성|만들기)|새 프로필(?: 만들기)?|추가|닫기|취소|확인|선택|편집(?:하기)?|삭제(?:하기)?|수정(?:하기)?|더보기|[+⋯…]+)$/;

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
  function profileInfo(card) {
    if (card.matches('[' + own + '],script,style,hr,' + layers + ',' + editor) ||
        card.querySelector(editor)) return null;
    const walker = document.createTreeWalker(card, NodeFilter.SHOW_TEXT);
    let first = null;
    let badge = null;
    while (walker.nextNode()) {
      const node = walker.currentNode;
      const skip = node.parentElement.closest('svg,script,style,[hidden],[aria-hidden="true"],[' + own + '],' + layers);
      // A native menu can set aria-hidden on the whole picker while it is open.
      if (skip && skip !== card && card.contains(skip)) continue;
      for (const part of node.data.trim().split(/\n/).map(norm).filter(Boolean)) {
        if (/^(?:[⋯….]+|더보기|메뉴 열기)$/.test(part)) continue;
        if (part === currentLabel && !badge) { badge = node; continue; }
        if (first) return { ...first, badge, hasDetails: true };
        if (utility.test(part) || part.length > 120) return null;
        first = { name: part.normalize('NFC'), node };
      }
    }
    if (first && (badge || card.querySelector(menu))) return { ...first, badge };
    return null;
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
        const cards = children.map(el => [el, profileInfo(el)]).filter(([, name]) => name);
        if (!cards.length) return;
        const menuCount = cards.filter(([el]) => el.querySelector(menu)).length;
        if (cards.length === 1 && !menuCount && !cards[0][0].matches('button,[role="button"],li')) return;
        const complete = cards.filter(([el, info]) => info.hasDetails && el.querySelector(menu)).length;
        const score = (complete ? 20 : 0) + (menuCount ? 10 : 0) + Math.min(cards.length, 8) +
          Math.min(menuCount, 8) + cards.length / children.length;
        if (!best || score > best.score) best = { list, cards, score, branch: list === scope ? branch : null };
      }
      const siblings = [...scope.children].filter(el => el !== branch && !el.hasAttribute(own));
      for (const sibling of siblings) {
        const lists = [sibling, ...sibling.querySelectorAll('div,section,ul,ol,main,[role="list"]')];
        // In a one-profile list, an outer scroll wrapper can have the same score.
        // Visit nested lists first, but skip anything inside a card we already manage.
        for (const list of lists.reverse()) {
          const layer = list.closest(layers);
          if ((layer && !layer.contains(heading)) || list.closest('[' + own + '],[' + cardAttr + ']')) continue;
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

  function setAttr(el, key, value) {
    if (el.getAttribute(key) !== value) el.setAttribute(key, value);
  }

  function position(el, number) {
    const next = String(number);
    if (el.style.getPropertyValue(orderVar) !== next) el.style.setProperty(orderVar, next);
  }

  function release(el) {
    el.removeAttribute(cardAttr);
    el.removeAttribute('data-cpl-position');
    el.removeAttribute('data-cpl-front');
    el.style.removeProperty(orderVar);
  }

  function expand(state, name) {
    state.open = name;
    for (const [card, info] of state.cards) {
      const inCurrent = name === currentKey && card === state.current;
      const inGroup = name === info.name && state.positions.has(card);
      setAttr(card, cardAttr, inCurrent || inGroup ? 'open' : 'closed');
      if (inCurrent) position(card, state.top + 1);
      else if (state.positions.has(card)) position(card, state.positions.get(card));
    }
    for (const [key, row] of state.rows)
      setAttr(row, 'aria-expanded', String(key === name));
  }

  function makeState(found) {
    const {list, branch} = found;
    const host = document.createElement('div');
    host.setAttribute(own, 'groups');
    const divider = document.createElement('hr');
    divider.setAttribute(own, 'separator');
    const state = { list, branch, host, divider, current: null, positions: new Map(), top: 0, cards: new Map(), rows: new Map(), open: null,
      positioned: new Set(), front: null };
    // Preserve native targeting. A raised card keeps an inline menu above later cards.
    state.onPress = event => {
      const card = event.target.closest?.('[' + cardAttr + ']');
      if (card === state.front) return;
      state.front?.removeAttribute('data-cpl-front');
      state.front = state.cards.has(card) ? card : null;
      state.front?.setAttribute('data-cpl-front', '');
    };
    list.addEventListener('pointerdown', state.onPress, { capture: true, passive: true });
    list.append(host);
    list.setAttribute(listAttr, '');
    return state;
  }

  function clear(state) {
    state.list.removeEventListener('pointerdown', state.onPress, true);
    state.host.remove();
    for (const el of state.positioned) release(el);
    state.list.removeAttribute(listAttr);
  }

  function makeRow(state, name) {
    const row = document.createElement('button');
    row.type = 'button';
    row.setAttribute(own, 'row');
    const label = document.createElement('span');
    label.textContent = name === currentKey ? currentLabel : name;
    row.append(label);
    if (name !== currentKey) row.append(document.createElement('small'));
    row.addEventListener('click', event => {
      event.stopPropagation();
      expand(state, state.open === name ? null : name);
      if (row.getBoundingClientRect().top < state.list.parentElement.getBoundingClientRect().top)
        row.scrollIntoView({ block: 'nearest' });
    });
    state.host.append(row);
    return row;
  }

  function render(heading) {
    let state = states.get(heading);
    if (state && !state.list.isConnected) {
      clear(state);
      states.delete(heading);
      state = null;
    }
    let cards;
    if (!state) {
      const found = locate(heading);
      if (!found) return;
      state = makeState(found);
      states.set(heading, state);
      cards = new Map(found.cards);
    } else {
      // Once bound, only the original list can supply cards. Never look for a
      // replacement list inside a newly opened action sheet or profile editor.
      cards = new Map();
      for (const el of state.list.children) {
        if (el === state.branch || el === state.host || el.matches(layers)) continue;
        const previous = state.cards.get(el);
        const info = profileInfo(el) || (previous && el.querySelector(editor) ? previous : null);
        if (info) cards.set(el, info);
      }
    }

    const entries = [...cards];
    const active = entries.find(([, info]) => info.badge) ||
      entries.find(([el]) => el.matches(selectedCard));
    state.current = active?.[0] || null;
    // If the site renders a separate summary and saved card for the same ID,
    // use the saved card's native list position and count that profile once.
    const idOf = el => el.getAttribute('data-profile-id') || el.getAttribute('data-persona-id');
    const currentId = state.current && idOf(state.current);
    const hasSavedCopy = currentId && entries.some(([el]) => el !== state.current && idOf(el) === currentId);
    const groups = new Map();
    for (const [el, info] of [...cards].reverse()) {
      if (el === state.current && hasSavedCopy) continue;
      if (!groups.has(info.name)) groups.set(info.name, []);
      groups.get(info.name).push(el);
    }
    if (!groups.has(state.open) && !(state.open === currentKey && state.current)) {
      const renamed = [...state.cards].find(([el, info]) => info.name === state.open && cards.has(el));
      state.open = renamed ? cards.get(renamed[0]).name : null;
    }
    state.cards = cards;
    for (const [name, row] of state.rows) {
      if (!groups.has(name) && !(name === currentKey && state.current)) { row.remove(); state.rows.delete(name); }
    }

    // Use CSS order only. Native cards keep their parents, handlers and DOM indices.
    const children = [...state.list.children].filter(el => el !== state.host);
    const slots = children.map((el, i) => cards.has(el) ? i : -1).filter(i => i >= 0);
    let index = 0;
    const positioned = new Set();
    state.positions.clear();
    state.top = (slots[0] || 0) * 8;
    if (state.current) {
      if (!state.rows.has(currentKey)) state.rows.set(currentKey, makeRow(state, currentKey));
      position(state.rows.get(currentKey), state.top);
      setAttr(state.current, 'data-cpl-position', '');
      positioned.add(state.current);
    }
    if (state.current && groups.size) {
      if (state.divider.parentNode !== state.host) state.host.append(state.divider);
      position(state.divider, state.top + 2);
    } else state.divider.remove();

    for (const [name, members] of groups) {
      if (!state.rows.has(name)) state.rows.set(name, makeRow(state, name));
      const row = state.rows.get(name);
      const count = String(members.length);
      if (row.lastElementChild.textContent !== count) row.lastElementChild.textContent = count;
      setAttr(row, 'aria-label', name + ', ' + count + '개');
      position(row, slots[index] * 8 + 3);
      for (const el of members) {
        setAttr(el, 'data-cpl-position', '');
        state.positions.set(el, slots[index++] * 8 + 4);
        positioned.add(el);
      }
    }
    for (const [i, el] of children.entries()) {
      if (cards.has(el) || el.matches(layers + ',' + editor) || el.querySelector(editor) ||
          /^(absolute|fixed)$/.test(getComputedStyle(el).position)) continue;
      setAttr(el, 'data-cpl-position', '');
      position(el, i * 8);
      positioned.add(el);
      if (el.hasAttribute(cardAttr)) el.removeAttribute(cardAttr);
    }
    for (const el of state.positioned) if (!positioned.has(el)) release(el);
    state.positioned = positioned;
    if (!state.host.isConnected) state.list.append(state.host);
    expand(state, state.open);
  }

  const pending = new Set();
  let frame = 0;
  function flush() {
    frame = 0;
    for (const heading of pending) {
      if (heading.isConnected && [...heading.childNodes].some(n =>
        n.nodeType === Node.TEXT_NODE && norm(n.data) === title)) render(heading);
      else {
        if (states.has(heading)) clear(states.get(heading));
        states.delete(heading);
        headings.delete(heading);
      }
    }
    pending.clear();
  }
  function queue(heading) {
    pending.add(heading);
    if (!frame) frame = requestAnimationFrame(flush);
  }

  collectHeadings(document.body);
  for (const heading of headings) queue(heading);
  new MutationObserver(records => {
    const changes = [];
    for (const record of records) {
      const target = record.target.nodeType === 1 ? record.target : record.target.parentElement;
      if (!target || target.closest('[' + own + ']')) continue;
      if (record.type === 'attributes') {
        if (!target.hasAttribute(cardAttr)) continue;
      } else if (record.type === 'characterData') collectHeadings(record.target);
      else {
        const nodes = [...record.addedNodes, ...record.removedNodes];
        if (nodes.every(n => n.nodeType === 1 && n.hasAttribute(own))) continue;
        for (const node of record.addedNodes) collectHeadings(node);
      }
      changes.push({ record, target });
    }
    if (!changes.length) return;
    for (const heading of headings) {
      const state = states.get(heading);
      if (!state || !heading.isConnected || !state.list.isConnected) { queue(heading); continue; }
      // Menu insertion, typing and edits outside the picker must leave it still.
      for (const {record, target} of changes) {
        if (target === heading || target === state.list) { queue(heading); break; }
        const card = target.closest('[' + cardAttr + ']');
        const info = state.cards.get(card);
        if (info && (record.type === 'attributes' || record.target === info.node || !card.contains(info.node) ||
            record.target === info.badge || (info.badge && !card.contains(info.badge)) ||
            [...record.addedNodes].some(n => norm(n.textContent || '') === currentLabel))) {
          queue(heading); break;
        }
      }
    }
  }).observe(document.body, { childList: true, subtree: true, characterData: true, attributeFilter: selectionAttributes });
})();
