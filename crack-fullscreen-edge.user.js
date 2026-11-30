// ==UserScript==
// @name         크랙 전체화면 모드
// @namespace    crack-fullscreen
// @version      1.0
// @description  크랙에서 전체화면을 전환해 엣지 하단 도구 모음 공백을 우회하는 테스트
// @match        https://crack.wrtn.ai/*
// @grant        none
// @run-at       document-idle
// ==/UserScript==

(() => {
    'use strict';

    const btn = document.createElement('button');
    btn.textContent = '⛶';
    btn.type = 'button';
    btn.setAttribute('aria-label', '전체화면 전환');
    btn.style.cssText = `
        position: fixed;
        top: 12px;
        right: 12px;
        z-index: 2147483647;
        width: 32px;
        height: 32px;
        border: 1px solid #666;
        border-radius: 50%;
        background: #222c;
        color: white;
        font-size: 20px;
        cursor: pointer;
    `;

    btn.addEventListener('click', async () => {
        try {
            if (document.fullscreenElement) {
                await document.exitFullscreen();
            } else {
                await document.documentElement.requestFullscreen({
                    navigationUI: 'hide'
                });
            }
        } catch (e) {
            alert('전체화면 실행 실패: ' + e.message);
        }
    });

    document.body.appendChild(btn);
})();
