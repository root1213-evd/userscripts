// ==UserScript==
// @name         크랙 모바일 채팅 입력창 하단 밀착
// @namespace    crack-input-dock
// @version      1.5.3
// @description  키보드와 화면 하단에 채팅 입력창을 밀착 고정하고, 입력칸이나 버튼 사이 여백을 탭하면 채팅방 제목줄과 회색 게이지줄을 함께 펼치거나 접습니다.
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
  let card, editor, layer, tappedCard;
  let shift = 0, frame = 0, settleTimer;
  let edgeFrame = 0, trackUntil = 0, layerParent, baseX, baseZ, fixedFooter;
  const locked = new Map();
  const footerObserver = new MutationObserver(records => {
    if (!layer || records.every(r => r.target === layer && r.attributeName === 'style' &&
        layer.getAttribute('style') === lastStyle)) return;
    trackEdge(450);
    schedule();
  });
  let lastStyle;
  let restingHeight = viewport?.height || innerHeight;
  let layoutWidth = document.documentElement.clientWidth;
  let viewportSetting;
  let probe, auditTimer;
  let structureDirty = true;
  let resumeUntil = 0;
  let suspended = false;

  // With the default visual-only resize, moving the input out of a clipped
  // footer can make its bounds look right even though the editor is invisible.
  function enableKeyboardLayout() {
    let meta = document.head.querySelector('meta[name="viewport" i]');
    const created = !meta;
    if (!meta) {
      meta = document.createElement('meta');
      meta.name = 'viewport';
    }
    const original = meta.getAttribute('content');
    const options = (original || '').split(/[,;]/).map(item => item.trim())
      .filter(item => item && !/^interactive-widget\s*=/i.test(item));
    options.push('interactive-widget=resizes-content');
    const applied = options.join(', ');
    if (original === applied) return;
    viewportSetting = {meta, original, applied, created};
    meta.setAttribute('content', applied);
    if (created) document.head.append(meta);
  }

  function restoreViewport() {
    if (!viewportSetting) return;
    const {meta, original, applied, created} = viewportSetting;
    viewportSetting = null;
    if (meta.getAttribute('content') !== applied) return;
    if (created) meta.remove();
    else if (original === null) meta.removeAttribute('content');
    else meta.setAttribute('content', original);
  }

  // Keep the site's most recent inline values, even if the app rewrites
  // the same node. A paused Web Animation can be canceled by the page.
  function owns(name, entry) {
    return entry && layer.style.getPropertyValue(name) === entry.applied &&
      layer.style.getPropertyPriority(name) === 'important';
  }

  function lock(name, value) {
    const style = layer.style;
    let entry = locked.get(name);
    if (!owns(name, entry)) {
      entry = {original: style.getPropertyValue(name), priority: style.getPropertyPriority(name)};
      locked.set(name, entry);
    } else if (entry.request === value) return;
    style.setProperty(name, value, 'important');
    entry.request = value;
    entry.applied = style.getPropertyValue(name);
    lastStyle = layer.getAttribute('style');
  }

  function release() {
    for (const [name, entry] of [...locked].reverse()) {
      if (owns(name, entry)) layer.style.setProperty(name, entry.original, entry.priority);
    }
    locked.clear();
    layerParent = lastStyle = null;
    shift = 0;
  }

  function detach() {
    observer.disconnect();
    footerObserver.disconnect();
    cancelAnimationFrame(edgeFrame);
    edgeFrame = 0;
    release();
    card = editor = layer = tappedCard = null;
    clearTimeout(auditTimer);
    auditTimer = null;
  }

  function reset() {
    clearHeaders();
    detach();
    probe?.remove();
    probe = null;
    restoreViewport();
  }

  // A previous room can remain mounted behind the new one.
  const inactive = '[hidden], [inert], [aria-hidden="true"]';
  // Ignore the site's scroll hint on pinned rows, but still exclude inactive rooms.
  const inactiveBar = '[hidden], [inert], [aria-hidden="true"]:not([data-crack-dock-bar])';
  function inView(node, width, skip = inactive) {
    if (!node?.isConnected || node.closest(skip)) return false;
    const r = node.getBoundingClientRect();
    return r.height > 0 && r.left < width && r.right > 0;
  }

  // Global search can be a separate route or a panel over a still-mounted chat.
  const searchFields = 'input[type="search"], [role="searchbox"], input[placeholder*="검색"], ' +
    'input[placeholder*="Search" i], input[aria-label*="검색"], input[enterkeyhint="search"]';
  const behindSearch = 'data-crack-dock-behind-search';
  let searchMode, searchTimer;

  function findSearch() {
    const width = document.documentElement.clientWidth;
    for (const field of document.querySelectorAll(searchFields)) {
      if (!inView(field, width) || field.closest('[data-message-group-id], .wrtn-markdown')) continue;
      const r = field.getBoundingClientRect();
      if (r.top > 150 || r.bottom <= 0 || r.width < width * .35 || r.height < 16) continue;
      const css = getComputedStyle(field);
      if (css.visibility === 'hidden' || css.opacity === '0') continue;
      const hit = document.elementFromPoint(r.left + r.width / 2, r.top + r.height / 2);
      if (field === document.activeElement || field.contains(hit) || hit?.contains(field)) return field;
    }
    return /(?:^|\/)search(?:\/|$)/i.test(location.pathname) ? true : null;
  }

  function leaveSearch() {
    if (!searchMode) return;
    clearTimeout(searchTimer);
    for (const node of searchMode.nodes) node.removeAttribute(behindSearch);
    searchMode.style.remove();
    if (searchMode.room === roomKey()) {
      headerRoom = searchMode.room;
      titleOpen = searchMode.open;
    }
    searchMode = null;
    structureDirty = true;
  }

  function pauseForSearch(field) {
    if (!searchMode) {
      const style = document.createElement('style');
      style.textContent = '[' + behindSearch + '],[' + behindSearch + '] *{visibility:hidden!important;pointer-events:none!important;transition:none!important}';
      searchMode = {style, nodes: new Set(), room: headerRoom, open: titleOpen, footer: layer};
      gapTarget = null;
      clearTimeout(gapTimer);
      reset();
      document.head.append(style);
    }
    const {nodes} = searchMode;
    let panel = field === true ? null : field.closest('dialog,[role="dialog"],[aria-modal="true"],[role="search"]');
    // Some search sheets have no dialog role. Protect their results as well.
    for (let p = field.parentElement; p && p !== document.body; p = p.parentElement) {
      if (p.contains(searchMode.footer) || p.querySelector('[data-message-group-id], .__chat_input_textarea')) break;
      if (p.getBoundingClientRect().height > innerHeight * .5) panel = p;
    }
    function hide(node) {
      if (!node?.isConnected || nodes.has(node) || node.querySelector(searchFields) || panel?.contains(node)) return;
      node.setAttribute(behindSearch, '');
      nodes.add(node);
    }
    if (structureDirty || searchMode.field !== field) {
      structureDirty = false;
      searchMode.field = field;
      for (const node of nodes) {
        if (!node.isConnected || node.querySelector(searchFields) || panel?.contains(node)) {
          node.removeAttribute(behindSearch);
          nodes.delete(node);
        }
      }
      const box = locate()?.box;
      hide(searchMode.footer);
      hide(box?.closest('footer') || box);
      if (box || searchMode.footer?.isConnected) {
        const groups = document.querySelectorAll('[data-message-group-id]');
        for (const msg of groups.length ? groups : document.querySelectorAll('.wrtn-markdown')) hide(msg);
      }
    }
    // A dismissed panel may stay in the DOM and slide out using CSS only.
    clearTimeout(searchTimer);
    searchTimer = setTimeout(schedule, 250);
  }

  function locate(target) {
    const chatRoute = /\/(?:episodes|chats?)\/[^/]+|^\/u\/[^/]+\/c\/[^/]+/.test(location.pathname);
    const hintPattern = /메[시세]지.{0,10}(보내|입력)|채팅.{0,8}입력|(?:type|send) a message/i;
    for (const field of document.querySelectorAll(fields)) {
      if (!inView(field, document.documentElement.clientWidth) ||
          field.closest('dialog,[role="dialog"],[aria-modal="true"],.wrtn-markdown,[data-message-group-id]')) continue;
      const innerHint = field.querySelector('[data-placeholder]')?.getAttribute('data-placeholder');
      const hint = ['placeholder', 'aria-label', 'data-placeholder'].map(a => field.getAttribute(a)).concat(innerHint).join(' ');
      if (!hintPattern.test(hint) && !field.closest('.__chat_input_textarea') &&
          !(chatRoute && field.matches('.tiptap.ProseMirror'))) continue;

      // Include the complete send row even when toolbar extensions wrap it
      // or insert their own rounded buttons beside the editor.
      const fieldRect = field.getBoundingClientRect();
      let fallback, rounded, bordered;
      for (let box = field.parentElement; box && box !== document.body; box = box.parentElement) {
        if (box.matches('main,[role="main"]') || box.querySelector('[data-message-group-id]')) break;
        const rect = box.getBoundingClientRect();
        if (rect.height > Math.max(300, fieldRect.height + 210) || rect.top < fieldRect.top - 80) break;
        if (rect.bottom <= 0 && box !== card && !box.contains(document.activeElement)) continue;
        if (rect.width < document.documentElement.clientWidth * 0.55 || !box.querySelector(controls)) continue;
        fallback = fallback ?? box;
        const css = getComputedStyle(box);
        const round = parseFloat(css.borderBottomLeftRadius) || parseFloat(css.borderBottomRightRadius);
        if (!round) continue;
        rounded = rounded ?? box;
        if (parseFloat(css.borderBottomWidth)) bordered = bordered ?? box;
        if (box.querySelector('[data-ctbd-row]') && (!target || box.contains(target))) return {box, field};
      }
      const box = bordered || rounded || fallback;
      if (box && (!target || box.contains(target))) return {box, field};
    }
  }

  function viewportBottom() {
    if (!probe?.isConnected) {
      probe = document.createElement('i');
      probe.setAttribute('aria-hidden', 'true');
      probe.style.cssText = 'all:initial!important;position:fixed!important;bottom:0!important;left:0!important;width:0!important;height:0!important;visibility:hidden!important;pointer-events:none!important';
      document.documentElement.append(probe);
    }
    const layoutBottom = probe.getBoundingClientRect().bottom;
    const visualBottom = viewport?.height > 0 ? viewport.height + viewport.offsetTop : layoutBottom;
    const width = document.documentElement.clientWidth;
    if (Math.abs(width - layoutWidth) > 4) {
      layoutWidth = width;
      restingHeight = layoutBottom;
    }
    restingHeight = Math.max(restingHeight, layoutBottom);
    const keys = keyboard?.boundingRect;
    if (keyboard?.overlaysContent && keys?.height > 0 && keys.width >= width * .9 &&
        keys.bottom >= Math.min(layoutBottom, visualBottom) - 2)
      return Math.min(layoutBottom, visualBottom, keys.top);
    // Under resizes-content the browser's fixed bottom already follows the
    // IME, including its accessory row. Ignore stale visual-only insets on
    // return. If only the visual viewport shrinks, use its visible bottom.
    if (restingHeight - layoutBottom > 80 && layoutBottom - visualBottom <= 80) return layoutBottom;
    return Math.min(layoutBottom, visualBottom);
  }

  function attach(nextCard) {
    card = layer = nextCard;
    const rect = card.getBoundingClientRect();
    // Carry the compact footer, including its bottom padding. Moving only
    // the card inside an overflow-hidden footer can clip it behind the IME.
    for (let p = card.parentElement; p && p !== document.body; p = p.parentElement) {
      if (getComputedStyle(layer).position === 'fixed') break;
      const bounds = p.getBoundingClientRect();
      if (!bounds.height || p.matches('main,[role="main"],[role="log"]') ||
          p.querySelector('[data-message-group-id], .wrtn-markdown, [role="log"]') ||
          bounds.height > rect.height + 164 || bounds.top < rect.top - 72 || bounds.bottom > rect.bottom + 112) break;
      layer = p;
    }
    enableKeyboardLayout();
    layerParent = layer.parentElement;
    const css = getComputedStyle(layer);
    fixedFooter = css.position === 'fixed' && layer.getBoundingClientRect().top >= 0;
    // Preserve horizontal centering. CSS transform (including translateX)
    // stays untouched, and only the individual translate Y is controlled.
    readHorizontal(css);
    for (let p = card; p; p = p.parentElement) {
      footerObserver.observe(p, {attributes: true, attributeFilter: ['style', 'class']});
      if (p === document.body) break;
    }
    observer.observe(card);
    if (layer !== card) observer.observe(layer);
    if (layer.parentElement) observer.observe(layer.parentElement);
  }

  function readHorizontal(css) {
    const parts = css.translate?.match(/(?:calc\([^)]*\)|[^\s]+)/g) || [];
    baseX = parts[0] && parts[0] !== 'none' ? parts[0] : '0px';
    baseZ = parts[2] ? ' ' + parts[2] : '';
  }

  function setShift(value) {
    shift = value;
    lock('translate', !shift && baseX === '0px' && !baseZ ? 'none' : baseX + ' ' + shift + 'px' + baseZ);
  }

  function pinEdge() {
    if (!card?.isConnected || !layer?.contains(card)) return;
    // Deny footer slide transitions before setting bottom. Don't change
    // position, stacking order, or the layout of an in-flow composer.
    lock('transition-property', 'none');
    if (fixedFooter) {
      lock('bottom', '0px');
      lock('margin-bottom', '0px');
      // Leave the actual card's internal spacing and button row intact.
      if (layer !== card) lock('padding-bottom', '0px');
    }
    if (!owns('translate', locked.get('translate'))) {
      if (locked.has('translate')) readHorizontal(getComputedStyle(layer));
      setShift(0);
    }
    const target = viewportBottom();
    const r = card.getBoundingClientRect();
    if (target <= 0 || !r.height) return;
    const error = target - r.bottom;
    if (Math.abs(error) < .5) return;
    const bounds = layer.getBoundingClientRect();
    const scale = layer.offsetHeight && bounds.height / layer.offsetHeight || 1;
    const limit = Math.max(innerHeight, restingHeight) / scale;
    const next = Math.max(-limit, Math.min(limit, Math.round((shift + error / scale) * 4) / 4));
    if (next !== shift) {
      setShift(next);
      // Keep following late layout changes until the edge has settled.
      trackUntil = Math.max(trackUntil, performance.now() + 160);
    }
  }

  // During keyboard and scroll movement only read the footer and viewport.
  // Do not continually search the chat tree or re-run the title logic.
  function trackEdge(ms) {
    trackUntil = Math.max(trackUntil, performance.now() + ms);
    if (!edgeFrame && card && !suspended && !document.hidden && !searchMode)
      edgeFrame = requestAnimationFrame(checkEdge);
  }

  function checkEdge() {
    edgeFrame = 0;
    if (suspended || document.hidden || searchMode || !mobile.matches || !card) return;
    if (!card.isConnected || layer.parentElement !== layerParent || !layer.contains(card)) return schedule();
    if (!frame) pinEdge();
    if (performance.now() < trackUntil) edgeFrame = requestAnimationFrame(checkEdge);
  }

  const barMark = 'data-crack-dock-bar';
  const actions = 'button, a, select, label, [role="button"], [role="link"], [aria-haspopup], ' +
    'input:not([type="text"]), [role="switch"], [role="checkbox"], [role="menuitem"], [onclick], svg, img';
  const icons = 'button, [role="button"], a, svg, img';
  const excluded = '[data-message-group-id], .wrtn-markdown, aside, dialog, [role="dialog"], [role="menu"], [aria-modal="true"], [popover], #igx-live-popup, #igx-live-settings';
  let headerRoom, headerWidth, logo, title, shell, sheet, press;
  let titleOpen = false;
  let titleOffset = 0;
  let frameTimer, slideTimer, slideFrame;
  let meter, meterOffset = 0, nextMeterScan = 0;

  const barFrames = new Map();
  function detachBars() {
    cancelAnimationFrame(slideFrame);
    releaseMeter();
    for (const node of barFrames.keys()) node.removeAttribute(barMark);
    barFrames.clear();
    clearTimeout(slideTimer);
    title?.style.removeProperty('--crack-dock-title-offset');
    titleOffset = 0;
    for (const node of [logo, title, shell]) node?.removeAttribute(barMark);
    sheet?.remove();
    logo = title = shell = sheet = null;
  }

  function clearHeaders() {
    detachBars();
    headerRoom = null;
    titleOpen = false;
    press = null;
  }

  function roomKey() {
    return location.pathname + (location.search || '');
  }

  function enterRoom() {
    if (headerRoom === roomKey()) return;
    clearHeaders();
    headerRoom = roomKey();
    structureDirty = true;
  }

  // Some rooms render a separate full-width strip below the title. Its
  // position alone isn't enough to distinguish it from a message or a menu.
  function findMeter(width, start, end) {
    const seen = new Set();
    let best, bestHeight = 0;
    function inspect(node) {
      for (let row = node; row && row !== document.body; row = row.parentElement) {
        if (seen.has(row) || row === title || row === logo) break;
        seen.add(row);
        if (row.closest(excluded + ',[hidden],[inert],footer,[data-ctbd-row]') ||
            row.contains(title) || row.contains(logo) || row.contains(card)) break;
        const r = row.getBoundingClientRect();
        if (best?.contains(row) || r.height < 24 || r.height > 68 || r.height < bestHeight || r.width < width * .86 ||
            r.left > width * .08 || r.right < width * .92 || r.top < start - 10 || r.top > end + 18 ||
            row.querySelector('[data-message-group-id],.wrtn-markdown,textarea,input,h1,h2,[role="heading"]')) continue;
        const label = row.textContent.trim();
        if (label.length > 120) continue;
        const semantic = row.querySelector('progress,meter,[role="progressbar"],[role="meter"],[aria-valuenow]');
        if (!semantic && !/\d/.test(label)) continue;
        let track = false, icon = false;
        for (const part of row.querySelectorAll('div,span,i,svg,img,picture,canvas,progress,meter')) {
          const b = part.getBoundingClientRect();
          if (b.height >= 2 && b.height <= 13 && b.width >= 32 && b.width < r.width * .94 &&
              Math.abs(b.top + b.height / 2 - r.top - r.height / 2) < 12) track = true;
          if (b.left < r.left + r.width * .22 && b.width >= 10 && b.width <= 40 &&
              Math.abs(b.height - b.width) <= 5) icon = true;
        }
        const numeric = /^[\s\d.,•·:+%/−-]+$/.test(label);
        if (!(semantic || (track && (icon || numeric)) || (icon && numeric && /[•·]/.test(label)))) continue;
        best = row;
        bestHeight = r.height;
      }
    }
    // Include non-interactive siblings and portals with their own fixed layer.
    for (let p = title; p && p !== document.body; p = p.parentElement) {
      if (p.contains(card) || p.getBoundingClientRect().height > 220) break;
      const next = p.nextElementSibling;
      if (next) {
        inspect(next);
        if (next.childElementCount <= 6) for (const child of next.children) inspect(child);
      }
    }
    const limit = Math.min(end + 48, card.getBoundingClientRect().top, innerHeight);
    for (let y = Math.max(1, start + 10); y < limit && !best; y += 20) {
      for (const el of document.elementsFromPoint(width * .16, y)) inspect(el);
    }
    return best;
  }

  function clearMeterStyle(node) {
    node.removeAttribute(barMark);
    for (const prop of ['offset', 'clip', 'space']) node.style.removeProperty('--crack-dock-meter-' + prop);
  }

  function releaseMeter() {
    if (meter) {
      clearMeterStyle(meter);
      // A cloned header can inherit the folded position of its predecessor.
      if (!meter.isConnected)
        for (const copy of document.querySelectorAll('[' + barMark + '^="meter-"]')) clearMeterStyle(copy);
    }
    meter = null;
    meterOffset = nextMeterScan = 0;
  }

  function syncMeter(width, verify, initialBottom) {
    if (meter && (!inView(meter, width, inactiveBar) || meter.getBoundingClientRect().width < width * .8 ||
        meter.closest(excluded) || meter.contains(card))) releaseMeter();
    if (meter || (!verify && performance.now() < nextMeterScan)) return;
    nextMeterScan = performance.now() + 800;
    const start = logo.getBoundingClientRect().bottom;
    const end = Math.max(start + title.getBoundingClientRect().height, initialBottom || 0);
    meter = findMeter(width, start, end);
    if (!meter) return;
    const floating = ['absolute', 'fixed'].includes(getComputedStyle(meter).position);
    if (!floating) meter.style.setProperty('--crack-dock-meter-space', -meter.offsetHeight + 'px');
    // Newly mounted strips must start in the current state without flashing.
    meter.setAttribute('data-crack-dock-snap', '');
    meter.setAttribute(barMark, titleOpen ? 'meter-open' : 'meter-closed');
    meter.getBoundingClientRect();
    meter.removeAttribute('data-crack-dock-snap');
  }

  // Follow the actual title animation, including reversals. A sticky row
  // can already move with the title's margin, whereas a fixed one won't.
  function alignMeter(edge, folded) {
    if (!meter?.isConnected) return;
    const r = meter.getBoundingClientRect();
    if (!r.height) return;
    const scale = r.height / (meter.offsetHeight || r.height);
    const delta = edge - folded * r.height - r.top;
    if (Math.abs(delta) >= .25) {
      meterOffset += delta / scale;
      meter.style.setProperty('--crack-dock-meter-offset', meterOffset + 'px');
    }
    const clip = (folded * 100).toFixed(3) + '%';
    if (meter.style.getPropertyValue('--crack-dock-meter-clip') !== clip)
      meter.style.setProperty('--crack-dock-meter-clip', clip);
  }

  // Pick single rows first. A compact wrapper containing both rows must
  // never become the tap target or slide along with the title.
  function topRows(width, visibleOnly = false) {
    const candidates = new Map();
    const logos = new Set();
    const roots = 'header, [role="banner"], nav, .sticky, .fixed';
    const inspected = new Set();
    function inspect(start) {
      for (let el = start; el && el !== document.body; el = el.parentElement) {
        if (inspected.has(el) || el.closest(excluded) || meter?.contains(el)) break;
        if (el.closest(inactive)) continue;
        inspected.add(el);
        const r = el.getBoundingClientRect();
        if (r.height > 84) break;
        if (r.width < width * .8 || r.left > width * .2 || r.right < width * .8 || r.height < 30 || r.top < -160 || r.top > 140 ||
            el.contains(card) || el.querySelector('[data-message-group-id], .wrtn-markdown')) continue;
        const graphics = [...el.querySelectorAll(icons)].map(icon => icon.getBoundingClientRect())
          .filter(box => box.width > 4 && box.width < width * .45 && box.height > 4);
        const right = graphics.some(box => box.right > width * .74);
        if (right && graphics.length >= 2) logos.add(el);
        // A fresh room can have an empty name, or just one menu button.
        // Keep the stricter logo test and relax only the adjacent title row.
        const named = (el.innerText || el.getAttribute('aria-label') || '').trim();
        const compact = el.parentElement?.getBoundingClientRect().height <= 170;
        if (logos.has(el) || (right && (named || compact)) ||
            (el.closest(roots) && (right || (named && el.querySelector('h1,h2,[role="heading"],button')))))
          candidates.set(el, r);
      }
    }
    const bottom = Math.min(184, card.getBoundingClientRect().top);
    for (let y = 12; y < bottom; y += 16) inspect(document.elementFromPoint(width / 2, y));
    function findPair() {
      const nodes = [...candidates.keys()];
      const single = nodes.filter(el => !nodes.some(child =>
        el.contains(child) && candidates.get(child).height < candidates.get(el).height * .65));
      const rows = single.filter(el => !single.some(parent => parent !== el && parent.contains(el)))
        .sort((a, b) => candidates.get(a).top - candidates.get(b).top);
      // Prefer the live header over a cached room translated above it.
      const byTop = [...rows].sort((a, b) => Math.abs(candidates.get(a).top) - Math.abs(candidates.get(b).top));
      for (const first of byTop) {
        const r = candidates.get(first);
        if (!logos.has(first) || r.top > 20) continue;
        const next = rows.find(el => {
          if (el === first) return false;
          const gap = candidates.get(el).top - r.bottom;
          if (gap < -12) return false;
          if (gap < 12) return true;
          // Allow extra header padding without selecting an unrelated content row.
          const shared = first.parentElement.contains(el) && first.parentElement.getBoundingClientRect().height <= 200;
          return shared || (gap <= 48 && (el.closest(roots) || logos.has(el)));
        });
        if (next) return [first, next];
      }
    }
    const pair = findPair();
    if (pair || visibleOnly) return pair;
    // The welcome panel may cover the centre. A wrapper and its child
    // count as two candidates but still represent just one row.
    for (const x of [width * .09, width * .91])
      for (let y = 12; y < bottom; y += 20) inspect(document.elementFromPoint(x, y));
    for (const root of document.querySelectorAll(roots)) {
      const r = root.getBoundingClientRect();
      if (r.height < 30 || r.height > 200 || r.top < -160 || r.top > 140 || root.closest(excluded)) continue;
      inspect(root);
      for (const child of root.children) inspect(child);
      for (const icon of root.querySelectorAll(icons)) inspect(icon);
    }
    return findPair();
  }

  function anchorRule(node, name, nested, revealOffset) {
    const r = node.getBoundingClientRect(), css = getComputedStyle(node);
    const pos = ['fixed', 'absolute'].includes(css.position) ? css.position : nested ? css.position : 'sticky';
    const top = pos === 'relative' ? 0 : pos === 'absolute' && nested ? node.offsetTop : Math.round(r.top + revealOffset);
    return '[' + barMark + '^="' + name + '"]{position:' + pos + '!important;top:' + top +
      'px!important;bottom:auto!important;display:' + css.display + '!important;transform:none!important;' +
      'translate:none!important;margin-top:0!important;opacity:1!important;visibility:visible!important;' +
      'animation:none!important;transition:none!important}';
  }

  // The site can slide a row's parent or its full-width inner bar independently.
  // Only lock the header chain, never the conversation's scroll container.
  function lockFrames(row, width) {
    let rules = '';
    function lock(node, inner) {
      if (barFrames.has(node)) return;
      const name = 'frame-' + barFrames.size;
      barFrames.set(node, name);
      rules += anchorRule(node, name, true, 0) +
        '[' + barMark + '="' + name + '"]{max-height:none!important;overflow:visible!important;' +
        (inner ? 'visibility:inherit!important;min-height:' + getComputedStyle(node).height + '!important;' : '') + '}';
    }
    for (let p = row.parentElement; p && p !== document.body; p = p.parentElement) {
      if (p === shell) continue;
      const r = p.getBoundingClientRect();
      if (r.height > 200 || r.width < width * .8 || p.contains(card) ||
          p.querySelector('[data-message-group-id], .wrtn-markdown, [role="log"]')) break;
      lock(p, false);
    }
    const h = row.getBoundingClientRect().height;
    for (let p = row; p;) {
      const child = [...p.children].find(el => {
        if (el.matches(actions) || !el.querySelector(icons)) return false;
        const r = el.getBoundingClientRect();
        return r.width >= width * .8 && r.height >= h * .65 && r.height <= h + 8;
      });
      if (!child) break;
      lock(child, true);
      p = child;
    }
    return rules;
  }

  function alignTitle() {
    if (!title || !logo) return;
    const rect = title.getBoundingClientRect();
    const logoRect = logo.getBoundingClientRect();
    if (!rect.height || !logoRect.height) return;
    const style = getComputedStyle(title);
    const scale = rect.height / (parseFloat(style.height) || rect.height);
    // Compare the two borders in the same viewport coordinates. Sticky top
    // is local to the scroll container, which can already start below the logo.
    // Subtract the slide in progress so alignment never cancels the animation.
    const slide = style.transform === 'none' ? 0 : new DOMMatrixReadOnly(style.transform).m42;
    const delta = (logoRect.bottom - rect.top) / scale + slide;
    alignMeter(logoRect.bottom + rect.height + slide * scale, Math.min(1, Math.max(0, -slide * scale / rect.height)));
    if (Math.abs(delta * scale) < 0.25) return;
    titleOffset += delta;
    title.style.setProperty('--crack-dock-title-offset', titleOffset + 'px');
  }

  function currentBars(width, verify) {
    if (headerWidth !== width || !sheet?.isConnected || !inView(logo, width, inactiveBar) || !inView(title, width, inactiveBar) ||
        !logo.hasAttribute(barMark) || !title.hasAttribute(barMark) ||
        (shell && (!shell.contains(logo) || !shell.contains(title) || !shell.hasAttribute(barMark)))) return false;
    for (const [node, name] of barFrames) {
      if (!node.isConnected || node.getAttribute(barMark) !== name) return false;
    }
    const a = logo.getBoundingClientRect(), b = title.getBoundingClientRect();
    // A closed title may slide one row above its anchor, even during a reversal.
    if (a.bottom <= 0 || a.top > 32 || a.width < width * .8 || b.width < width * .8 ||
        b.bottom < a.bottom - 12 || b.top > a.bottom + 96) return false;
    if (verify) {
      // React may retain both sets of nodes with identical layout boxes.
      const live = topRows(width, true);
      if (live && (live[0] !== logo || (live[1] !== title && shell?.contains(live[1])))) return false;
    }
    return true;
  }

  function syncHeaders(width, verify = false) {
    if (currentBars(width, verify)) {
      syncMeter(width, verify);
      return alignTitle();
    }
    detachBars();
    headerWidth = width;
    const pair = topRows(width);
    if (!pair) return;
    [logo, title] = pair;
    const logoRect = logo.getBoundingClientRect(), titleRect = title.getBoundingClientRect();
    const height = titleRect.height;
    for (let p = logo.parentElement; p && p !== document.body; p = p.parentElement) {
      if (p.getBoundingClientRect().height > titleRect.bottom - logoRect.top + 12 || p.contains(card)) break;
      if (p.contains(title)) shell = p;
    }
    const motion = '220ms cubic-bezier(.2,.7,.2,1)';
    const revealOffset = Math.max(0, -logoRect.top);
    let css = anchorRule(logo, 'logo', !!shell, revealOffset) + anchorRule(title, 'title', !!shell, revealOffset);
    css += lockFrames(logo, width) + lockFrames(title, width);
    css += '[' + barMark + '="logo"]{box-sizing:border-box!important;min-height:' +
      logoRect.height + 'px!important;flex-shrink:0!important}';
    const inFlow = !['absolute', 'fixed'].includes(getComputedStyle(title).position);
    const titleRule = '[' + barMark + '^="title"]';
    const closed = '[' + barMark + '="title-closed"]';
    if (shell) {
      const gap = Math.max(0, titleRect.top - logoRect.bottom);
      const h = Math.max(logoRect.height + height, shell.getBoundingClientRect().height - gap);
      css += anchorRule(shell, 'shell', false, revealOffset) +
        '[' + barMark + '^="shell"]{box-sizing:border-box!important;min-height:0!important;max-height:none!important;' +
        'height:' + h + 'px!important;transition:height ' + motion + '!important}' +
        '[' + barMark + '="shell-closed"]{height:' + (h - height) + 'px!important}';
    }
    css += titleRule + '{box-sizing:border-box!important;height:' + height + 'px!important;min-height:' + height +
      'px!important;flex-shrink:0!important;clip-path:inset(0 -100vmax -100vmax)!important;' +
      'translate:0 var(--crack-dock-title-offset,0px)!important;transform:translateY(0)!important;' +
      'transition:transform ' + motion + ',clip-path ' + motion + ',margin-bottom ' + motion + ',visibility 0s!important}' +
      closed + '{transform:translateY(-100%)!important;clip-path:inset(100% -100vmax 0)!important;' +
      'pointer-events:none!important;visibility:hidden!important;' +
      'transition-delay:0s,0s,0s,220ms!important;' +
      (inFlow ? 'margin-bottom:-' + height + 'px!important;' : '') + '}' +
      '[' + barMark + '^="meter-"]{transform:none!important;animation:none!important;opacity:1!important;' +
      'visibility:visible!important;flex-shrink:0!important;translate:0 var(--crack-dock-meter-offset,0px)!important;' +
      'clip-path:inset(var(--crack-dock-meter-clip,100%) -100vmax -100vmax)!important;' +
      'transition:margin-bottom ' + motion + ',visibility 0s!important}' +
      '[' + barMark + '="meter-closed"]{margin-bottom:var(--crack-dock-meter-space,0px)!important;pointer-events:none!important;' +
      'visibility:hidden!important;transition-delay:0s,220ms!important;clip-path:inset(var(--crack-dock-meter-clip,100%) -100vmax 0)!important}' +
      '[' + barMark + '="meter-closed"] *{pointer-events:none!important}' +
      '[data-crack-dock-snap][' + barMark + ']{transition:none!important}' +
      '@media(prefers-reduced-motion:reduce){' + titleRule + ',[' + barMark + '^="shell"],[' + barMark + '^="meter-"]{transition:none!important}}';
    sheet = document.createElement('style');
    sheet.textContent = css;
    document.head.append(sheet);
    for (const [node, name] of barFrames) node.setAttribute(barMark, name);
    logo.setAttribute(barMark, 'logo');
    syncMeter(width, true, titleRect.bottom);
    applyTitleState();
  }

  // If the transition clock stalls, finish only the last requested state.
  function finishSlide() {
    if (suspended || document.hidden || !title?.isConnected || !logo?.isConnected) return;
    const r = title.getBoundingClientRect();
    const style = getComputedStyle(title);
    const visible = style.visibility === 'visible';
    const edge = titleOpen ? r.top : r.bottom;
    if (visible === titleOpen && Math.abs(edge - logo.getBoundingClientRect().bottom) < 1) return;
    const nodes = [title, shell, meter].filter(Boolean);
    for (const node of nodes) node.setAttribute('data-crack-dock-snap', '');
    try {
      alignTitle();
      title.getBoundingClientRect();
    } finally {
      for (const node of nodes) node.removeAttribute('data-crack-dock-snap');
    }
  }

  function applyTitleState() {
    clearTimeout(slideTimer);
    cancelAnimationFrame(slideFrame);
    if (title) slideTimer = setTimeout(finishSlide, 360);
    trackEdge(350);
    const state = titleOpen ? '-open' : '-closed';
    title?.setAttribute(barMark, 'title' + state);
    shell?.setAttribute(barMark, 'shell' + state);
    meter?.setAttribute(barMark, 'meter' + state);
    alignTitle();
    if (meter) {
      const until = performance.now() + 270;
      slideFrame = requestAnimationFrame(function follow(now) {
        if (!meter?.isConnected || suspended || document.hidden) return;
        alignTitle();
        if (now < until) slideFrame = requestAnimationFrame(follow);
      });
    }
  }

  function composerTap(event) {
    const el = event.target;
    if (el?.nodeType !== 1 || suspended || document.hidden || !mobile.matches || el.closest(excluded)) return false;

    // A tap can arrive between pageshow / a React replacement and the next frame.
    const cached = !structureDirty && headerRoom === roomKey() && card?.contains(el) && card.contains(editor);
    const {box, field} = cached ? {box: card, field: editor} : locate(el) || {};
    if (!box) return false;
    // An outgoing room may still have a second, connected editor.
    if (box !== card) {
      tappedCard = box;
      structureDirty = true;
      schedule();
    }
    const rect = box.getBoundingClientRect();
    const x = event.clientX, y = event.clientY;
    if (x < rect.left || x > rect.right || y < rect.top || y > rect.bottom) return false;

    // A clickable wrapper around the editor is still part of the input.
    const action = el.closest(actions);
    if (action && box.contains(action) && !action.contains(field) && !action.querySelector(controls)) return false;

    const input = field.getBoundingClientRect();
    // Use the whole lower row, including padding. The small dots and the
    // larger model picker need not intersect the same horizontal scan line.
    let left = false, right = false, rowTop = rect.bottom;
    for (const node of box.querySelectorAll(actions + ', .cursor-pointer')) {
      if (node.contains(field) || field.contains(node) || node.querySelector(controls)) continue;
      // A nested image can have a larger layout box than its clipped button.
      if (node.matches('svg,img') && node.closest(controls)) continue;
      const b = node.getBoundingClientRect();
      if (!b.width || !b.height || b.top >= rect.bottom || b.bottom <= rect.top) continue;
      // Cursor styling is also used on wide layout wrappers and empty spacers.
      if (!node.matches(actions) && (b.width >= rect.width * .55 ||
          !(node.textContent.trim() || node.querySelector('svg,img') || node.hasAttribute('aria-label')))) continue;
      // Even a disabled control with pointer-events:none must not toggle the title.
      if (x >= b.left && x <= b.right && y >= b.top && y <= b.bottom) return false;
      if (b.bottom <= input.top) {
        if (y <= b.bottom) return false; // status/extension strip above the editor
        continue;
      }
      if (b.width >= rect.width * .55) continue;
      // Include the toolbar's own padding, but not the editor wrapper.
      let row = node;
      while (row.parentElement !== box && !row.parentElement.contains(field)) row = row.parentElement;
      const top = row.getBoundingClientRect().top;
      rowTop = Math.min(rowTop, b.top, top > input.top ? top : b.top);
      if (b.right <= x) left = true;
      if (b.left >= x) right = true;
    }
    // The editor's hit box can extend behind the toolbar when the IME is closed.
    if (y < rowTop || rowTop === rect.bottom) return 'input';
    return left && right ? 'gap' : false;
  }

  // Keep the current focus (including no focus) instead of reopening the IME.
  // Cancel the browser's focus transfer and the site's delegated click only
  // for the same blank-space gesture. Never cancel input or button taps.
  let gapTarget, gapTimer;
  function consumeGap(event) {
    if (event.cancelable) event.preventDefault();
    event.stopImmediatePropagation();
  }
  function guardGap(event) {
    if (!gapTarget) return;
    if (event.type === 'click' && !event.detail && !event.pointerType) return;
    // The synthesized click may land on a wrapper after the title moves.
    const point = event.changedTouches?.[0] || event;
    if (event.target !== gapTarget.node &&
        !(Math.hypot(point.clientX - gapTarget.x, point.clientY - gapTarget.y) <= 16)) return;
    consumeGap(event);
    if (event.type === 'click') gapTarget = null;
  }
  window.addEventListener('mousedown', guardGap, true);
  window.addEventListener('mouseup', guardGap, true);
  window.addEventListener('click', guardGap, true);
  window.addEventListener('touchend', guardGap, {capture: true, passive: false});
  window.addEventListener('touchstart', guardGap, {capture: true, passive: false});

  window.addEventListener('pointerdown', event => {
    clearTimeout(gapTimer);
    press = gapTarget = null;
    if (!event.isPrimary || event.button !== 0 || searchMode || findSearch()) return;
    const zone = composerTap(event);
    if (!zone) return;
    enterRoom();
    if (!card?.contains(event.target) || !title?.isConnected) {
      structureDirty = true;
      schedule();
    }
    if (zone === 'gap') {
      gapTarget = {node: event.target, x: event.clientX, y: event.clientY};
      consumeGap(event);
    }
    press = {id: event.pointerId, x: event.clientX, y: event.clientY, time: event.timeStamp,
      tolerance: event.pointerType === 'touch' ? 12 : 8};
  }, {capture: true, passive: false});
  function moved(event) {
    return Math.hypot(event.clientX - press.x, event.clientY - press.y) > press.tolerance;
  }
  window.addEventListener('pointermove', event => {
    if (press && press.id === event.pointerId && moved(event)) press = gapTarget = null;
  }, {capture: true, passive: true});
  window.addEventListener('pointercancel', () => { press = gapTarget = null; }, true);
  window.addEventListener('pointerup', event => {
    // Validate only the initial hit. Opening the keyboard can move the
    // composer before release. Keep focus, selection and clicks native.
    if (!press || press.id !== event.pointerId) return;
    const tap = !moved(event) && event.timeStamp - press.time < 450 && headerRoom === roomKey();
    press = null;
    if (gapTarget) {
      consumeGap(event);
      // Some browsers skip click entirely after a canceled touchend.
      gapTimer = setTimeout(() => { gapTarget = null; }, 600);
    }
    if (!tap) return;
    if (card?.isConnected) syncHeaders(document.documentElement.clientWidth, true);
    titleOpen = !titleOpen;
    applyTitleState();
    if (!title?.isConnected) schedule();
  }, {capture: true, passive: false});

  function update() {
    clearTimeout(frameTimer);
    frame = 0;
    if (document.hidden || suspended) return;
    if (!mobile.matches) {
      leaveSearch();
      return reset();
    }
    const search = findSearch();
    if (search) return pauseForSearch(search);
    leaveSearch();
    enterRoom();
    const resuming = performance.now() < resumeUntil;
    if (resuming) schedule();
    if (structureDirty || !inView(card, document.documentElement.clientWidth) || card.getBoundingClientRect().bottom <= 0 ||
        !editor?.isConnected || !card.contains(editor) || !layer?.contains(card) || layer.parentElement !== layerParent) {
      structureDirty = false;
      const preferred = tappedCard || (card?.contains(document.activeElement) ? card : null);
      const {box: candidate, field} = (preferred && locate(preferred)) || locate() || {};
      tappedCard = null;
      if (!candidate) {
        if (!resuming) {
          const retry = !!card;
          reset();
          if (retry) setTimeout(schedule, 180);
        }
        return;
      }
      if (candidate !== card || !layer?.contains(candidate) || layer.parentElement !== layerParent) {
        if (card && candidate !== card) detachBars();
        detach();
        attach(candidate);
      }
      editor = field;
    }
    // Run the dock independently of header discovery. A title animation
    // can move the chat layout again before the next viewport event.
    if (!auditTimer) auditTimer = setTimeout(() => {
      auditTimer = null;
      enableKeyboardLayout();
      schedule();
    }, 200);
    pinEdge();
    if (performance.now() < trackUntil) trackEdge(0);
    syncHeaders(document.documentElement.clientWidth);
  }

  function schedule() {
    if (frame || document.hidden || suspended) return;
    frame = requestAnimationFrame(update);
    // A foreground tab can retain an undelivered frame after a page restore.
    frameTimer = setTimeout(() => {
      cancelAnimationFrame(frame);
      update();
    }, 250);
  }

  function suspendDock() {
    // A pending animation frame may never run once the tab is backgrounded.
    suspended = true;
    press = gapTarget = null;
    clearTimeout(settleTimer);
    clearTimeout(frameTimer);
    clearTimeout(slideTimer);
    cancelAnimationFrame(slideFrame);
    cancelAnimationFrame(frame);
    frame = 0;
    resumeUntil = trackUntil = 0;
    detach();
  }

  function resumeDock() {
    if (document.hidden) return;
    suspended = false;
    // Re-read the native footer without our old translation, even if the
    // page was restored from the back-forward cache with the editor focused.
    detach();
    clearTimeout(frameTimer);
    clearTimeout(slideTimer);
    if (title) slideTimer = setTimeout(finishSlide, 360);
    cancelAnimationFrame(frame);
    frame = 0;
    resumeUntil = performance.now() + 1200;
    schedule();
  }

  function followKeyboard() {
    trackEdge(850);
    // Edge may finish laying out its bottom bar after the last viewport event.
    schedule();
    clearTimeout(settleTimer);
    settleTimer = setTimeout(schedule, 350);
  }

  new MutationObserver(records => {
    // Re-select the actual bordered card if React replaces the editor or
    // an extension adds the second toolbar row after resuming.
    if (!card || records.some(r => card.contains(r.target) || r.target === card.parentElement)) structureDirty = true;
    schedule();
  }).observe(document.body, {childList: true, subtree: true, attributes: true, attributeFilter: ['class', 'hidden', 'placeholder', 'data-placeholder', 'contenteditable', 'inert', 'aria-hidden', 'type', 'role', 'aria-label']});
  // Client-side navigation may finish before the new editor mounts.
  window.navigation?.addEventListener('currententrychange', followKeyboard);
  window.addEventListener('popstate', followKeyboard);
  document.addEventListener('animationend', schedule, true);
  window.addEventListener('resize', followKeyboard);
  window.addEventListener('scroll', () => {
    trackEdge(300);
    schedule();
  }, {capture: true, passive: true});
  function onFooterMotion(event) {
    if (card && (event.target === card || event.target.contains?.(card))) trackEdge(900);
  }
  document.addEventListener('transitionrun', onFooterMotion, true);
  document.addEventListener('animationstart', onFooterMotion, true);
  viewport?.addEventListener('scrollend', followKeyboard);
  viewport?.addEventListener('resize', followKeyboard);
  viewport?.addEventListener('scroll', followKeyboard);
  keyboard?.addEventListener('geometrychange', followKeyboard);
  function onInputTouch(event) {
    if (!event.target.closest?.(fields + ', ' + searchFields)) return;
    structureDirty = true;
    followKeyboard();
  }
  document.addEventListener('pointerdown', onInputTouch, true);
  document.addEventListener('focusin', onInputTouch, true);
  document.addEventListener('focusout', followKeyboard, true);
  document.addEventListener('transitionend', schedule, true);
  document.addEventListener('visibilitychange', () => document.hidden ? suspendDock() : resumeDock());
  window.addEventListener('pagehide', suspendDock);
  window.addEventListener('pageshow', resumeDock);
  window.addEventListener('focus', resumeDock);
  mobile.addEventListener('change', followKeyboard);
  followKeyboard();
})();
