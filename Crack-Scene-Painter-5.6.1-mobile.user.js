
            if (paragraphStart && paragraphStart.editor !== event.target &&
                (paragraphStart.editor.isConnected || !currentScope(paragraphStart)?.contains(event.target))) paragraphStart = null;
// @version      5.7.16
            paragraphStart = null;
// @description  크랙 AI 삽화 + 만화 콘티. 5.7.16: 답변 편집 중 문단 첫머리의 커서가 윗문단 끝으로 튀는 현상을 보정합니다.
        }
        listen('selectionchange', checkParagraphSelection);
        for (const name of ['pointerdown', 'touchstart']) listen(name, () => { pointing = true; release(); });
        for (const name of ['pointerup', 'touchend']) listen(name, () => { pointing = false; });
        for (const name of ['pointercancel', 'touchcancel']) listen(name, () => { pointing = false; release(); });
        for (const name of ['keydown', 'beforeinput']) listen(name, event => {
            const deleting = event.key === 'Backspace' || event.key === 'Delete' || event.inputType?.startsWith('delete');
            if (deleting && paragraphStart) checkParagraphSelection();
            release();
        });
        for (const name of ['contextmenu', 'selectstart']) listen(name, release);
        listen('compositionstart', () => { release(); composing = true; });
        function restore(entry = pending) {
            return entry;
        }

        function collapsedOffset(entry) {
            if (entry.plain) return entry.start === entry.end ? entry.start : -1;
            return entry.anchor.pos === entry.focus.pos ? entry.focus.pos : -1;
        }
    const CSP_VERSION = '5.7.16';
        function isLineGap(text, earlier, later) {
            if (earlier < 0 || earlier >= later) return false;
            const gap = text.slice(earlier, later);
            return /[\r\n]/.test(gap) && /^[\s\u200b\ufeff]+$/.test(gap);
        }

        function rememberParagraph(entry) {
            const pos = collapsedOffset(entry);
            paragraphStart = pos > 0 && /[\r\n]/.test(entry.text[pos - 1]) ? entry : null;
        }

        function checkParagraphSelection() {
            if (composing) return;
            const editor = editorFor(document.activeElement);
            if (!editor || !isEnabled()) { paragraphStart = null; return; }
            const current = snapshot(editor);
            if (!current) { paragraphStart = null; return; }
            const mark = paragraphStart;
            const pos = collapsedOffset(current);
            if (!pointing && mark && mark.plain === current.plain && mark.room === current.room &&
                (mark.editor === editor || (!mark.editor.isConnected && currentScope(mark) === current.scope)) &&
                mark.text === current.text && isLineGap(current.text, pos, collapsedOffset(mark))) {
                restore(mark);
                return;
            }
            rememberParagraph(current);
        }

        function capture(event) {
            cancel();
            if (composing || event.isComposing || event.inputType === 'insertCompositionText') return;
            const editor = editorFor(event.target);
            if (!editor || document.activeElement !== editor || !isEnabled()) return;
            if (event.type === 'click') checkParagraphSelection();
            const entry = snapshot(editor, event);
            if (!entry) return;
            rememberParagraph(entry);
                        // A hit on blank vertical space can resolve to the previous line on Android.
                        if (!isLineGap(entry.text, hit.offset, entry.start)) entry.start = entry.end = hit.offset;
                if (event?.type === 'click' && event.detail === 1 && entry.start === entry.end) {
        function snapshot(editor, event) {
        let paragraphStart = null, pointing = false;