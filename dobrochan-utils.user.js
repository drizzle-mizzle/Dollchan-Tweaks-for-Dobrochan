// ==UserScript==
// @name         Dobrochan Utils
// @namespace    https://rf.dobrochan.net/
// @version      0.3.9
// @description  Дополнения к Dollchan: история черновиков, метки и подсветка постов, скролл-карта, закрепление превью, удаление собственных постов/файлов, жалобы и панель разделов на Dobrochan.
// @author       Dobrochan userscript
// @match        *://rf.dobrochan.net/vichan/*
// @match        https://rf.dobrochan.net/*
// @run-at       document-idle
// @noframes
// @grant        GM_getValue
// @grant        GM_setValue
// @grant        GM_deleteValue
// @grant        GM_listValues
// @grant        GM_addValueChangeListener
// @grant        GM_setClipboard
// @grant        GM_registerMenuCommand
// ==/UserScript==

(() => {
    'use strict';

    const SCRIPT = 'Dobrochan Utils';
    const VERSION = 1;

    const NS = 'ddh:v1:';
    const DRAFT_PREFIX = `${NS}draft:`;
    const PULSE_KEY = `${NS}pulse`;
    const SESSION_TAB_KEY = `${NS}tab-id`;
    const SESSION_DRAFT_KEY = `${NS}current-draft-id`;
    const POST_ACTION_RETURN_KEY = `${NS}post-action-return`;
    const POST_ACTION_RETURN_TTL_MS = 120000;
    const BC_NAME = 'dobrochan-draft-history-v1';
    const LOCK_NAME = 'dobrochan-draft-history-claim-v1';

    const SAVE_DEBOUNCE_MS = 2000;
    const REVISION_INTERVAL_MS = 15000;
    const MAX_REVISIONS = 20;
    const SUBMISSION_TIMEOUT_MS = 20000;
    const SUBMISSION_POLL_MS = 100;
    const HEARTBEAT_MS = 15000;
    const ABANDON_AFTER_MS = 30000;
    const ABANDON_SWEEP_DELAY_MS = 32000;
    const HISTORY_MAX_ITEMS = 500;
    const HISTORY_MAX_AGE_MS = 180 * 24 * 60 * 60 * 1000;

    const STATUS = Object.freeze({
        ACTIVE: 'active',
        SENT: 'sent',
        ABANDONED: 'abandoned'
    });

    let form = null;
    let textarea = null;
    let scope = null;
    let currentDraftId = null;
    let tabId = null;
    let saveTimer = null;
    let heartbeatTimer = null;
    let submissionObserver = null;
    let pendingSubmission = null;
    let suppressInput = false;
    let historyUi = null;
    let historyUiOpen = false;
    let historyRenderTimer = null;
    let pulseListenerId = null;

    let bc = null;
    const probeCollectors = new Map();

    const sleep = ms => new Promise(resolve => setTimeout(resolve, ms));
    const now = () => Date.now();

    function log(...args) {
        console.debug(`[${SCRIPT}]`, ...args);
    }

    function warn(...args) {
        console.warn(`[${SCRIPT}]`, ...args);
    }

    function uuid() {
        if (globalThis.crypto?.randomUUID) {
            return globalThis.crypto.randomUUID();
        }
        const bytes = new Uint8Array(16);
        if (globalThis.crypto?.getRandomValues) {
            globalThis.crypto.getRandomValues(bytes);
            bytes[6] = (bytes[6] & 0x0f) | 0x40;
            bytes[8] = (bytes[8] & 0x3f) | 0x80;
            const h = [...bytes].map(x => x.toString(16).padStart(2, '0')).join('');
            return `${h.slice(0, 8)}-${h.slice(8, 12)}-${h.slice(12, 16)}-${h.slice(16, 20)}-${h.slice(20)}`;
        }
        return `${Date.now().toString(36)}-${Math.random().toString(36).slice(2)}-${Math.random().toString(36).slice(2)}`;
    }

    function safeSessionGet(key) {
        try {
            return sessionStorage.getItem(key);
        } catch {
            return null;
        }
    }

    function safeSessionSet(key, value) {
        try {
            if (value == null) {
                sessionStorage.removeItem(key);
            } else {
                sessionStorage.setItem(key, String(value));
            }
        } catch {
            // sessionStorage is only an optimization; persistent data lives in GM storage.
        }
    }

    function getOrCreateTabId() {
        let id = safeSessionGet(SESSION_TAB_KEY);
        if (!id) {
            id = uuid();
            safeSessionSet(SESSION_TAB_KEY, id);
        }
        return id;
    }

    function draftKey(id) {
        return `${DRAFT_PREFIX}${id}`;
    }

    function isDraft(value) {
        return Boolean(value && typeof value === 'object' && value.id && value.version === VERSION);
    }

    function readDraft(id) {
        if (!id) return null;
        const value = GM_getValue(draftKey(id), null);
        return isDraft(value) ? value : null;
    }

    function loadAllDrafts() {
        const values = [];
        for (const key of GM_listValues()) {
            if (!key.startsWith(DRAFT_PREFIX)) continue;
            const value = GM_getValue(key, null);
            if (isDraft(value)) values.push(value);
        }
        return values;
    }

    function notifyHistoryChanged(id) {
        GM_setValue(PULSE_KEY, {
            id: id || null,
            at: now(),
            tabId
        });
        scheduleHistoryRender();
    }

    function writeDraft(draft, pulse = true) {
        GM_setValue(draftKey(draft.id), draft);
        if (pulse) notifyHistoryChanged(draft.id);
        return draft;
    }

    function deleteDraft(id) {
        GM_deleteValue(draftKey(id));
        notifyHistoryChanged(id);
    }

    function getThreadUrl(board, threadId) {
        if (/^\d+$/.test(String(threadId))) {
            return `${location.origin}/vichan/${encodeURIComponent(board)}/res/${threadId}.html`;
        }
        return `${location.origin}/vichan/${encodeURIComponent(board)}/`;
    }

    function getThreadIdFromLocation() {
        const m = location.pathname.match(/\/res\/(\d+)(?:\+\d+)?\.html/i);
        return m?.[1] || null;
    }

    function detectScope(postForm) {
        const board = postForm.querySelector('input[name="board"]')?.value?.trim();
        const formThread = postForm.querySelector('input[name="thread"]')?.value?.trim();
        const threadId = formThread || getThreadIdFromLocation() || 'new';

        if (!board) return null;

        return {
            board,
            threadId,
            key: `${board}/${threadId}`,
            url: getThreadUrl(board, threadId),
            title: document.querySelector('#de-win-reply .de-win-title')?.textContent?.trim() || document.title || `/${board}/ #${threadId}`
        };
    }

    function sameScope(draft, sc = scope) {
        return Boolean(draft && sc && draft.board === sc.board && String(draft.threadId) === String(sc.threadId));
    }

    async function waitForPostingForm(timeoutMs = 30000) {
        const find = () => {
            const f = document.querySelector('#de-pform form[name="post"]')
                || document.querySelector('form[name="post"][action*="post.php"]');
            const ta = f?.querySelector('textarea[name="body"]');
            return f && ta ? { form: f, textarea: ta } : null;
        };

        const immediate = find();
        if (immediate) return immediate;

        return new Promise(resolve => {
            let done = false;
            const finish = value => {
                if (done) return;
                done = true;
                observer.disconnect();
                clearTimeout(timer);
                resolve(value);
            };

            const observer = new MutationObserver(() => {
                const result = find();
                if (result) finish(result);
            });

            observer.observe(document.documentElement, { childList: true, subtree: true });
            const timer = setTimeout(() => finish(null), timeoutMs);
        });
    }

    function normalizeTextForComparison(value) {
        return String(value || '')
            .replace(/\r\n?/g, '\n')
            .replace(/[ \t]+$/gm, '')
            .trim();
    }

    function maybeAddRevision(draft, newText, force = false) {
        const oldText = String(draft.text || '');
        if (!oldText || oldText === newText) return;

        const t = now();
        const lastRevisionAt = draft.lastRevisionAt || 0;
        const bigDeletion = oldText.length >= 20
            && (newText.length === 0 || newText.length < oldText.length * 0.55);

        if (!force && !bigDeletion && t - lastRevisionAt < REVISION_INTERVAL_MS) return;

        draft.revisions = Array.isArray(draft.revisions) ? draft.revisions : [];
        const last = draft.revisions[draft.revisions.length - 1];
        if (!last || last.text !== oldText) {
            draft.revisions.push({
                at: draft.updatedAt || t,
                text: oldText
            });
            if (draft.revisions.length > MAX_REVISIONS) {
                draft.revisions.splice(0, draft.revisions.length - MAX_REVISIONS);
            }
        }
        draft.lastRevisionAt = t;
    }

    function updateDraftText(draft, newText, { forceRevision = false, pulse = true } = {}) {
        newText = String(newText ?? '');
        const changed = String(draft.text ?? '') !== newText;
        if (changed) {
            maybeAddRevision(draft, newText, forceRevision);
            draft.text = newText;
            draft.updatedAt = now();
        }
        draft.heartbeatAt = now();
        draft.ownerTabId = tabId;
        if (changed || forceRevision) {
            writeDraft(draft, pulse);
        } else {
            writeDraft(draft, false);
        }
        return draft;
    }

    function newDraft(text) {
        const t = now();
        return {
            version: VERSION,
            id: uuid(),
            board: scope.board,
            threadId: scope.threadId,
            threadUrl: scope.url,
            threadTitle: scope.title,
            ownerTabId: tabId,
            status: STATUS.ACTIVE,
            text: String(text ?? ''),
            revisions: [],
            createdAt: t,
            updatedAt: t,
            heartbeatAt: t,
            sentAt: null,
            abandonedAt: null,
            restoredAt: null,
            restoredCount: 0,
            lastRevisionAt: t
        };
    }

    function setCurrentDraft(draft) {
        currentDraftId = draft?.id || null;
        safeSessionSet(SESSION_DRAFT_KEY, currentDraftId);
        if (bc) {
            try {
                bc.postMessage({
                    type: 'state',
                    tabId,
                    bufferId: currentDraftId,
                    scopeKey: scope?.key || null
                });
            } catch {
                // BroadcastChannel is best-effort only.
            }
        }
    }

    function createActiveDraft(text, { pulse = true } = {}) {
        const draft = newDraft(text);
        writeDraft(draft, pulse);
        setCurrentDraft(draft);
        return draft;
    }

    function getCurrentDraft() {
        const draft = readDraft(currentDraftId);
        if (!draft || draft.status !== STATUS.ACTIVE || !sameScope(draft)) return null;
        return draft;
    }

    function ensureCurrentDraft(text) {
        let draft = getCurrentDraft();
        if (!draft) {
            draft = createActiveDraft(text);
        }
        return draft;
    }

    function flushTextNow({ forceRevision = false, reason = 'flush' } = {}) {
        if (!textarea || suppressInput) return null;

        if (pendingSubmission) {
            if (reason === 'pagehide') preservePendingTextareaOnUnload();
            return readDraft(pendingSubmission.draftId);
        }

        const text = textarea.value;
        let draft = getCurrentDraft();

        if (!draft && text === '') return null;
        if (!draft) draft = createActiveDraft(text, { pulse: false });

        updateDraftText(draft, text, { forceRevision, pulse: true });
        return draft;
    }

    function scheduleSave() {
        clearTimeout(saveTimer);
        saveTimer = setTimeout(() => {
            saveTimer = null;
            flushTextNow({ reason: 'debounce' });
        }, SAVE_DEBOUNCE_MS);
    }

    function onTextareaInput() {
        if (suppressInput) return;
        if (pendingSubmission) {
            pendingSubmission.userEditedAfterSubmit = true;
            return;
        }
        scheduleSave();
    }

    function initBroadcastChannel() {
        if (!('BroadcastChannel' in globalThis)) return;

        try {
            bc = new BroadcastChannel(BC_NAME);
            bc.addEventListener('message', event => {
                const msg = event.data;
                if (!msg || typeof msg !== 'object') return;

                if (msg.type === 'probe' && msg.probeId) {
                    const advertised = currentDraftId || safeSessionGet(SESSION_DRAFT_KEY) || null;
                    bc.postMessage({
                        type: 'alive',
                        probeId: msg.probeId,
                        tabId,
                        bufferId: advertised,
                        scopeKey: scope?.key || null
                    });
                    return;
                }

                if (msg.type === 'alive' && msg.probeId) {
                    const collector = probeCollectors.get(msg.probeId);
                    if (collector) {
                        collector.tabIds.add(msg.tabId);
                        if (msg.bufferId) collector.bufferIds.add(msg.bufferId);
                    }
                }
            });
        } catch (error) {
            warn('BroadcastChannel недоступен:', error);
            bc = null;
        }
    }

    async function collectLiveState(waitMs = 250) {
        const result = { tabIds: new Set(), bufferIds: new Set() };
        if (!bc) return result;

        const probeId = uuid();
        probeCollectors.set(probeId, result);
        try {
            bc.postMessage({ type: 'probe', probeId, fromTabId: tabId });
            await sleep(waitMs);
        } finally {
            probeCollectors.delete(probeId);
        }
        return result;
    }

    async function ensureUniqueTabId() {
        if (!bc) return;
        const live = await collectLiveState(180);
        if (live.tabIds.has(tabId)) {
            tabId = uuid();
            safeSessionSet(SESSION_TAB_KEY, tabId);
            log('Обнаружена копия sessionStorage; назначен новый tabId.');
        }
    }

    async function withClaimLock(callback) {
        if (navigator.locks?.request) {
            return navigator.locks.request(LOCK_NAME, { mode: 'exclusive' }, callback);
        }

        // Fallback for browsers without Web Locks. The write/read verification below still
        // makes duplicate claims unlikely, but Web Locks is the preferred path.
        await sleep(50 + Math.floor(Math.random() * 200));
        return callback();
    }

    function claimDraft(draft) {
        const claimToken = uuid();
        draft.ownerTabId = tabId;
        draft.claimToken = claimToken;
        draft.claimedAt = now();
        draft.heartbeatAt = now();
        writeDraft(draft, false);

        const verify = readDraft(draft.id);
        return verify?.claimToken === claimToken ? verify : null;
    }

    async function claimRecoverableDraft() {
        return withClaimLock(async () => {
            const live = await collectLiveState(260);
            const drafts = loadAllDrafts()
                .filter(d => d.status === STATUS.ACTIVE && sameScope(d))
                .sort((a, b) => (b.updatedAt || 0) - (a.updatedAt || 0));

            const sessionDraftId = safeSessionGet(SESSION_DRAFT_KEY);
            let candidate = null;

            if (sessionDraftId) {
                const sessionDraft = drafts.find(d => d.id === sessionDraftId);
                if (sessionDraft && (!live.bufferIds.has(sessionDraft.id) || sessionDraft.ownerTabId === tabId)) {
                    candidate = sessionDraft;
                }
            }

            if (!candidate) {
                if (bc) {
                    candidate = drafts.find(d => !live.bufferIds.has(d.id)) || null;
                } else {
                    const t = now();
                    candidate = drafts.find(d =>
                        t - (d.heartbeatAt || d.updatedAt || d.createdAt || 0) >= ABANDON_AFTER_MS
                    ) || null;
                }
            }

            if (!candidate) return null;

            const currentText = textarea.value;
            if (currentText && normalizeTextForComparison(currentText) !== normalizeTextForComparison(candidate.text)) {
                return null;
            }

            return claimDraft(candidate);
        });
    }

    async function restoreOrStart() {
        const recovered = await claimRecoverableDraft();
        if (recovered) {
            setCurrentDraft(recovered);
            recovered.restoredAt = now();
            recovered.restoredCount = (recovered.restoredCount || 0) + 1;
            recovered.heartbeatAt = now();
            writeDraft(recovered, true);

            if (!textarea.value && recovered.text) {
                suppressInput = true;
                textarea.value = recovered.text;
                textarea.dispatchEvent(new Event('input', { bubbles: true }));
                suppressInput = false;
            }
            log(`Восстановлен буфер ${recovered.id}.`);
            return recovered;
        }

        safeSessionSet(SESSION_DRAFT_KEY, null);
        currentDraftId = null;

        if (textarea.value) {
            const created = createActiveDraft(textarea.value);
            log(`Создан буфер для уже заполненной формы ${created.id}.`);
            return created;
        }

        return null;
    }

    async function sweepAbandonedDrafts() {
        try {
            await withClaimLock(async () => {
                const live = await collectLiveState(350);
                const t = now();
                let changed = false;

                for (const draft of loadAllDrafts()) {
                    if (draft.status !== STATUS.ACTIVE) continue;
                    if (draft.id === currentDraftId) continue;
                    if (live.bufferIds.has(draft.id)) continue;
                    if (t - (draft.heartbeatAt || draft.updatedAt || draft.createdAt || 0) < ABANDON_AFTER_MS) continue;

                    draft.status = STATUS.ABANDONED;
                    draft.abandonedAt = t;
                    draft.ownerTabId = null;
                    draft.claimToken = null;
                    writeDraft(draft, false);
                    changed = true;
                }

                if (changed) notifyHistoryChanged(null);
            });
        } catch (error) {
            warn('Не удалось выполнить анализ брошенных буферов:', error);
        }
    }

    function heartbeat() {
        const draft = getCurrentDraft();
        if (!draft || pendingSubmission) return;
        draft.heartbeatAt = now();
        draft.ownerTabId = tabId;
        writeDraft(draft, false);
    }

    function startHeartbeat() {
        clearInterval(heartbeatTimer);
        heartbeatTimer = setInterval(heartbeat, HEARTBEAT_MS);
    }

    function getThreadContainer() {
        if (/^\d+$/.test(String(scope.threadId))) {
            return document.querySelector(`#thread_${scope.threadId}`) || document.querySelector('.thread');
        }
        return document.querySelector('.thread') || document.body;
    }

    function nodeContainsNewMyPost(node, knownIds) {
        if (!(node instanceof Element)) return false;
        const candidates = [];
        if (node.matches('.de-mypost, .de-mypost-reply')) candidates.push(node);
        candidates.push(...node.querySelectorAll('.de-mypost, .de-mypost-reply'));
        return candidates.some(el => el.id && !knownIds.has(el.id));
    }

    function installSubmissionObserver() {
        const container = getThreadContainer();
        if (!container) return;

        submissionObserver?.disconnect();
        submissionObserver = new MutationObserver(mutations => {
            if (!pendingSubmission) return;
            for (const mutation of mutations) {
                for (const node of mutation.addedNodes) {
                    if (nodeContainsNewMyPost(node, pendingSubmission.myPostIdsBefore)) {
                        pendingSubmission.myPostObserved = true;
                        tryFinalizeSubmission();
                        return;
                    }
                }
            }
        });

        submissionObserver.observe(container, { childList: true, subtree: true });
    }

    function clearPendingSubmissionTimer(pending = pendingSubmission) {
        if (pending?.pollTimer) clearInterval(pending.pollTimer);
        if (pending?.timeoutTimer) clearTimeout(pending.timeoutTimer);
    }

    function beginSubmission() {
        if (!textarea) return;
        const submittedText = textarea.value;
        if (!submittedText && !currentDraftId) return;

        clearTimeout(saveTimer);
        saveTimer = null;

        if (pendingSubmission) {
            failPendingSubmission('new-submit');
        }

        let draft = getCurrentDraft();
        if (!draft && submittedText) draft = createActiveDraft(submittedText, { pulse: false });
        if (!draft) return;

        updateDraftText(draft, submittedText, { forceRevision: false, pulse: true });
        draft.pendingSubmissionAt = now();
        writeDraft(draft, false);

        const myPostIdsBefore = new Set(
            [...document.querySelectorAll('.de-mypost, .de-mypost-reply')]
                .map(el => el.id)
                .filter(Boolean)
        );

        pendingSubmission = {
            draftId: draft.id,
            submittedText,
            startedAt: now(),
            myPostIdsBefore,
            myPostObserved: false,
            textareaCleared: false,
            userEditedAfterSubmit: false,
            pollTimer: null,
            timeoutTimer: null
        };

        pendingSubmission.pollTimer = setInterval(() => {
            if (!pendingSubmission) return;
            if (textarea.value === '') pendingSubmission.textareaCleared = true;
            tryFinalizeSubmission();
        }, SUBMISSION_POLL_MS);

        pendingSubmission.timeoutTimer = setTimeout(() => {
            failPendingSubmission('timeout');
        }, SUBMISSION_TIMEOUT_MS);
    }

    function tryFinalizeSubmission() {
        const pending = pendingSubmission;
        if (!pending) return;

        if (textarea.value === '') pending.textareaCleared = true;
        if (!pending.textareaCleared || !pending.myPostObserved) return;

        finalizeSuccessfulSubmission();
    }

    function finalizeSuccessfulSubmission() {
        const pending = pendingSubmission;
        if (!pending) return;

        clearPendingSubmissionTimer(pending);
        pendingSubmission = null;

        const draft = readDraft(pending.draftId);
        if (draft) {
            draft.status = STATUS.SENT;
            draft.text = pending.submittedText;
            draft.sentAt = now();
            draft.updatedAt = draft.sentAt;
            draft.ownerTabId = null;
            draft.heartbeatAt = null;
            draft.claimToken = null;
            delete draft.pendingSubmissionAt;
            writeDraft(draft, true);
        }

        if (currentDraftId === pending.draftId) {
            setCurrentDraft(null);
        }

        // If the user managed to type the next message before success detection completed,
        // keep that text in a fresh buffer rather than attaching it to the sent one.
        if (textarea.value && textarea.value !== pending.submittedText) {
            createActiveDraft(textarea.value);
        }

        log(`Буфер ${pending.draftId} отмечен как отправленный.`);
    }

    function failPendingSubmission(reason) {
        const pending = pendingSubmission;
        if (!pending) return;

        clearPendingSubmissionTimer(pending);
        pendingSubmission = null;

        const draft = readDraft(pending.draftId);
        if (!draft) return;

        draft.status = STATUS.ACTIVE;
        draft.ownerTabId = tabId;
        draft.heartbeatAt = now();
        draft.claimToken = null;
        delete draft.pendingSubmissionAt;

        // A failed submit should never erase the last known good text merely because
        // the page cleared the textarea unexpectedly. If text is still present, keep it.
        if (textarea.value) {
            maybeAddRevision(draft, textarea.value, false);
            draft.text = textarea.value;
            draft.updatedAt = now();
        }

        writeDraft(draft, true);
        setCurrentDraft(draft);
        log(`Отправка не подтверждена (${reason}); буфер оставлен активным.`);
    }

    function preservePendingTextareaOnUnload() {
        const pending = pendingSubmission;
        if (!pending) return;
        const currentText = textarea.value;
        if (!currentText || currentText === pending.submittedText) return;

        // Preserve a second piece of text rather than risk losing it. On the next start
        // normal claim/abandon logic will decide which orphan can be resumed.
        const extra = newDraft(currentText);
        extra.recoveryNote = 'Text entered while a previous post submission was still pending.';
        writeDraft(extra, true);
    }

    function cleanupHistory() {
        const drafts = loadAllDrafts();
        const t = now();
        const removable = drafts.filter(d => d.status !== STATUS.ACTIVE);
        let changed = false;

        for (const draft of removable) {
            const stamp = draft.sentAt || draft.abandonedAt || draft.updatedAt || draft.createdAt || 0;
            if (t - stamp > HISTORY_MAX_AGE_MS) {
                GM_deleteValue(draftKey(draft.id));
                changed = true;
            }
        }

        const remaining = loadAllDrafts();
        if (remaining.length > HISTORY_MAX_ITEMS) {
            const nonActiveOldest = remaining
                .filter(d => d.status !== STATUS.ACTIVE)
                .sort((a, b) => (a.updatedAt || 0) - (b.updatedAt || 0));
            let toDelete = remaining.length - HISTORY_MAX_ITEMS;
            for (const draft of nonActiveOldest) {
                if (toDelete <= 0) break;
                GM_deleteValue(draftKey(draft.id));
                changed = true;
                toDelete--;
            }
        }

        if (changed) notifyHistoryChanged(null);
    }

    function formatTime(ts) {
        if (!ts) return '—';
        return new Intl.DateTimeFormat('ru-RU', {
            hour: '2-digit', minute: '2-digit', second: '2-digit'
        }).format(new Date(ts));
    }

    function formatDate(ts) {
        if (!ts) return '—';
        return new Intl.DateTimeFormat('ru-RU', {
            day: '2-digit', month: '2-digit', year: 'numeric'
        }).format(new Date(ts));
    }

    function statusLabel(status) {
        switch (status) {
            case STATUS.SENT: return 'Отправлен';
            case STATUS.ABANDONED: return 'Брошен';
            case STATUS.ACTIVE:
            default: return 'Активный';
        }
    }

    function readHistoryPosition() {
        try {
            const raw = sessionStorage.getItem(`${NS}history-position`);
            if (!raw) return null;
            const value = JSON.parse(raw);
            return Number.isFinite(value?.left) && Number.isFinite(value?.top) ? value : null;
        } catch {
            return null;
        }
    }

    function saveHistoryPosition(win) {
        try {
            const rect = win.getBoundingClientRect();
            sessionStorage.setItem(`${NS}history-position`, JSON.stringify({
                left: Math.round(rect.left),
                top: Math.round(rect.top)
            }));
        } catch {
            // Position persistence is only a convenience.
        }
    }

    function clampHistoryWindow(win) {
        if (!win || !historyUiOpen) return;
        const rect = win.getBoundingClientRect();
        const margin = 6;
        const maxLeft = Math.max(margin, window.innerWidth - rect.width - margin);
        const maxTop = Math.max(margin, window.innerHeight - Math.min(rect.height, window.innerHeight - margin * 2) - margin);
        const left = Math.min(Math.max(rect.left, margin), maxLeft);
        const top = Math.min(Math.max(rect.top, margin), maxTop);
        win.style.left = `${Math.round(left)}px`;
        win.style.top = `${Math.round(top)}px`;
        win.style.right = 'auto';
        win.style.bottom = 'auto';
    }

    function positionHistoryWindowNearForm(win, { force = false } = {}) {
        if (!win) return;

        const saved = !force ? readHistoryPosition() : null;
        if (saved) {
            win.style.left = `${saved.left}px`;
            win.style.top = `${saved.top}px`;
            win.style.right = 'auto';
            win.style.bottom = 'auto';
            requestAnimationFrame(() => clampHistoryWindow(win));
            return;
        }

        const replyWindow = document.querySelector('#de-win-reply');
        const anchor = replyWindow?.getBoundingClientRect?.() || form?.getBoundingClientRect?.();
        const rect = win.getBoundingClientRect();
        const gap = 8;
        const margin = 8;

        let left = window.innerWidth - rect.width - 16;
        let top = 36;

        if (anchor && anchor.width && anchor.height) {
            const roomRight = window.innerWidth - anchor.right;
            const roomLeft = anchor.left;
            if (roomRight >= rect.width + gap + margin) {
                left = anchor.right + gap;
            } else if (roomLeft >= rect.width + gap + margin) {
                left = anchor.left - rect.width - gap;
            } else {
                left = Math.min(Math.max(anchor.left, margin), window.innerWidth - rect.width - margin);
            }
            top = Math.min(Math.max(anchor.top, margin), window.innerHeight - Math.min(rect.height, window.innerHeight - margin * 2) - margin);
        }

        win.style.left = `${Math.round(left)}px`;
        win.style.top = `${Math.round(top)}px`;
        win.style.right = 'auto';
        win.style.bottom = 'auto';
        requestAnimationFrame(() => clampHistoryWindow(win));
    }

    function makeHistoryDraggable(win, handle) {
        let drag = null;

        handle.addEventListener('pointerdown', event => {
            if (event.button !== 0) return;
            if (event.target.closest('button, a, input, textarea, select, summary')) return;

            const rect = win.getBoundingClientRect();
            drag = {
                pointerId: event.pointerId,
                offsetX: event.clientX - rect.left,
                offsetY: event.clientY - rect.top
            };
            handle.setPointerCapture?.(event.pointerId);
            document.documentElement.classList.add('ddh-dragging');
            event.preventDefault();
        });

        handle.addEventListener('pointermove', event => {
            if (!drag || event.pointerId !== drag.pointerId) return;
            const rect = win.getBoundingClientRect();
            const margin = 6;
            const maxLeft = Math.max(margin, window.innerWidth - rect.width - margin);
            const maxTop = Math.max(margin, window.innerHeight - Math.min(rect.height, window.innerHeight - margin * 2) - margin);
            const left = Math.min(Math.max(event.clientX - drag.offsetX, margin), maxLeft);
            const top = Math.min(Math.max(event.clientY - drag.offsetY, margin), maxTop);
            win.style.left = `${Math.round(left)}px`;
            win.style.top = `${Math.round(top)}px`;
            win.style.right = 'auto';
            win.style.bottom = 'auto';
        });

        const endDrag = event => {
            if (!drag || event.pointerId !== drag.pointerId) return;
            drag = null;
            document.documentElement.classList.remove('ddh-dragging');
            try { handle.releasePointerCapture?.(event.pointerId); } catch { /* noop */ }
            saveHistoryPosition(win);
        };
        handle.addEventListener('pointerup', endDrag);
        handle.addEventListener('pointercancel', endDrag);
    }

    function createHistoryUi() {
        if (historyUi) return historyUi;

        let style = document.getElementById('ddh-history-style');
        if (!style) {
            style = document.createElement('style');
            style.id = 'ddh-history-style';
            style.textContent = `
                #ddh-history-window {
                    position: fixed !important;
                    z-index: 10003 !important;
                    display: none !important;
                    flex-direction: column;
                    width: min(620px, calc(100vw - 16px));
                    height: min(68vh, 720px);
                    min-width: min(390px, calc(100vw - 16px));
                    min-height: 180px;
                    max-width: calc(100vw - 12px);
                    max-height: calc(100vh - 12px);
                    padding: 0 !important;
                    margin: 0 !important;
                    overflow: hidden !important;
                    resize: both;
                    box-sizing: border-box !important;
                    color: inherit;
                    border: 1px solid gray !important;
                    border-radius: 10px 10px 3px 3px;
                    box-shadow: 0 6px 24px rgba(0, 0, 0, .28);
                    font: 13px/1.35 Arial, sans-serif;
                }
                #ddh-history-window.ddh-open { display: flex !important; }
                #ddh-history-window > .ddh-head {
                    flex: none;
                    display: flex !important;
                    align-items: center;
                    gap: 7px;
                    width: auto !important;
                    min-height: 18px;
                    height: auto !important;
                    padding: 2px 3px 2px 6px !important;
                    user-select: none;
                    touch-action: none;
                    cursor: move !important;
                }
                #ddh-history-window .ddh-title {
                    flex: 1 1 auto;
                    min-width: 0;
                    overflow: hidden;
                    text-overflow: ellipsis;
                    white-space: nowrap;
                }
                #ddh-history-window .ddh-count {
                    flex: none;
                    opacity: .72;
                    font-size: 11px;
                    font-weight: normal;
                    white-space: nowrap;
                }
                #ddh-history-window .ddh-close {
                    width: 18px;
                    height: 18px;
                    min-width: 18px;
                    padding: 0 !important;
                    margin: 0 !important;
                    border: 0 !important;
                    background: transparent !important;
                    color: inherit !important;
                    font: bold 16px/16px Arial, sans-serif !important;
                    cursor: pointer;
                    opacity: .8;
                }
                #ddh-history-window .ddh-close:hover { opacity: 1; background: rgba(127,127,127,.18) !important; }
                #ddh-history-window > .ddh-body {
                    flex: 1 1 auto;
                    min-height: 0;
                    display: flex !important;
                    flex-direction: column;
                    width: auto !important;
                    padding: 2px !important;
                    margin: 0 !important;
                    overflow: hidden !important;
                    border: 0 !important;
                    background: transparent !important;
                }
                #ddh-history-window .ddh-list {
                    flex: 1 1 auto;
                    min-height: 0;
                    overflow: auto;
                    overscroll-behavior: contain;
                    padding: 4px;
                }
                #ddh-history-window .empty {
                    padding: 28px 14px;
                    text-align: center;
                    opacity: .7;
                }
                #ddh-history-window .card {
                    display: block !important;
                    float: none !important;
                    width: auto !important;
                    padding: 0 !important;
                    margin: 0 0 6px !important;
                    overflow: hidden;
                    color: inherit;
                    background: rgba(255,255,255,.18);
                    border: 1px solid rgba(127,127,127,.48) !important;
                    border-radius: 3px;
                    box-shadow: none !important;
                }
                #ddh-history-window .card.other-thread { background: rgba(127,127,127,.13); }
                #ddh-history-window .card.current-tab { outline: 1px solid currentColor; outline-offset: -2px; }
                #ddh-history-window .meta {
                    display: flex;
                    align-items: center;
                    gap: 6px;
                    min-height: 30px;
                    padding: 4px 6px;
                    border-bottom: 1px solid rgba(127,127,127,.34);
                    flex-wrap: wrap;
                }
                #ddh-history-window .badge {
                    display: inline-flex;
                    align-items: center;
                    gap: 5px;
                    padding: 2px 6px;
                    border: 1px solid rgba(127,127,127,.35);
                    border-radius: 3px;
                    font-weight: bold;
                    white-space: nowrap;
                    background: rgba(127,127,127,.08);
                }
                #ddh-history-window .badge::before {
                    content: "";
                    width: 7px;
                    height: 7px;
                    border-radius: 50%;
                    background: currentColor;
                }
                #ddh-history-window .badge.active { color: #b05a00; }
                #ddh-history-window .badge.sent { color: #2f7d32; }
                #ddh-history-window .badge.abandoned { opacity: .7; }
                #ddh-history-window .stamp { opacity: .82; white-space: nowrap; }
                #ddh-history-window .thread-link {
                    margin-left: auto;
                    color: inherit !important;
                    text-decoration: underline;
                    white-space: nowrap;
                    opacity: .9;
                }
                #ddh-history-window .tab-note { opacity: .65; font-size: 11px; }
                #ddh-history-window .actions { display: flex; gap: 3px; margin-left: 2px; }
                #ddh-history-window button.action {
                    min-width: 0 !important;
                    height: 21px !important;
                    padding: 0 5px !important;
                    margin: 0 !important;
                    color: inherit !important;
                    font: 11px/19px Arial, sans-serif !important;
                    cursor: pointer;
                }
                #ddh-history-window button.action.danger:hover { text-decoration: line-through; }
                #ddh-history-window .text {
                    display: block;
                    margin: 0;
                    padding: 7px 8px;
                    max-height: 180px;
                    overflow: auto;
                    white-space: pre-wrap;
                    overflow-wrap: anywhere;
                    color: inherit;
                    background: transparent;
                    font: 13px/1.4 Arial, sans-serif;
                }
                #ddh-history-window .no-text { opacity: .6; font-style: italic; }
                #ddh-history-window details.revisions {
                    border-top: 1px solid rgba(127,127,127,.30);
                    background: rgba(127,127,127,.06);
                }
                #ddh-history-window details.revisions > summary {
                    cursor: pointer;
                    padding: 5px 7px;
                    font-size: 11px;
                    opacity: .8;
                }
                #ddh-history-window .revision-row {
                    display: grid;
                    grid-template-columns: 135px minmax(0, 1fr) auto;
                    gap: 5px;
                    align-items: center;
                    padding: 5px 6px;
                    border-top: 1px solid rgba(127,127,127,.22);
                    font-size: 11px;
                }
                #ddh-history-window .revision-preview {
                    overflow: hidden;
                    text-overflow: ellipsis;
                    white-space: nowrap;
                    opacity: .78;
                }
                #ddh-history-window .revision-actions { display: flex; gap: 3px; }
                #ddh-history-window .toast {
                    position: absolute;
                    left: 50%;
                    bottom: 8px;
                    transform: translateX(-50%);
                    z-index: 2;
                    max-width: calc(100% - 16px);
                    padding: 5px 8px;
                    border: 1px solid rgba(127,127,127,.65);
                    border-radius: 3px;
                    background: inherit;
                    color: inherit;
                    box-shadow: 0 2px 10px rgba(0,0,0,.25);
                    opacity: 0;
                    pointer-events: none;
                    transition: opacity .15s ease;
                    white-space: nowrap;
                    overflow: hidden;
                    text-overflow: ellipsis;
                }
                #ddh-history-window .toast.show { opacity: 1; }
                html.ddh-dragging, html.ddh-dragging * { cursor: move !important; user-select: none !important; }
                @media (max-width: 720px) {
                    #ddh-history-window {
                        width: calc(100vw - 12px);
                        min-width: 0;
                        height: min(70vh, 620px);
                        resize: vertical;
                    }
                    #ddh-history-window .thread-link { margin-left: 0; }
                    #ddh-history-window .actions { width: 100%; margin-left: 0; }
                    #ddh-history-window .revision-row { grid-template-columns: 1fr; }
                }
            `;
            document.head.appendChild(style);
        }

        const win = document.createElement('div');
        win.id = 'ddh-history-window';
        win.className = 'post reply de-win';
        win.setAttribute('role', 'dialog');
        win.setAttribute('aria-label', 'История ввода');
        win.innerHTML = `
            <div class="de-win-head ddh-head">
                <span class="de-win-title ddh-title">История ввода</span>
                <span class="ddh-count"></span>
                <span class="de-win-buttons">
                    <button class="ddh-close" type="button" title="Закрыть" aria-label="Закрыть">×</button>
                </span>
            </div>
            <div class="de-win-body ddh-body">
                <div class="ddh-list"></div>
            </div>
            <div class="toast"></div>
        `;
        document.body.appendChild(win);

        const head = win.querySelector('.ddh-head');
        const close = win.querySelector('.ddh-close');
        close.addEventListener('click', closeHistory);
        win.addEventListener('click', onHistoryAction);
        makeHistoryDraggable(win, head);

        // Keep the floating window usable after viewport changes without snapping it back to the form.
        window.addEventListener('resize', () => {
            if (!historyUiOpen) return;
            requestAnimationFrame(() => clampHistoryWindow(win));
        });

        historyUi = {
            host: win,
            window: win,
            list: win.querySelector('.ddh-list'),
            count: win.querySelector('.ddh-count'),
            toast: win.querySelector('.toast')
        };
        return historyUi;
    }

    function showHistoryToast(message) {
        const ui = createHistoryUi();
        ui.toast.textContent = message;
        ui.toast.classList.add('show');
        clearTimeout(ui.toast._hideTimer);
        ui.toast._hideTimer = setTimeout(() => ui.toast.classList.remove('show'), 1300);
    }

    function openHistory() {
        const ui = createHistoryUi();
        historyUiOpen = true;
        ui.window.classList.add('ddh-open');
        positionHistoryWindowNearForm(ui.window);
        renderHistory();
    }

    function closeHistory() {
        if (!historyUi) return;
        historyUiOpen = false;
        historyUi.window.classList.remove('ddh-open');
    }

    function scheduleHistoryRender() {
        if (!historyUiOpen) return;
        clearTimeout(historyRenderTimer);
        historyRenderTimer = setTimeout(renderHistory, 80);
    }

    function makeButton(label, action, id, extraClass = '') {
        const button = document.createElement('button');
        button.type = 'button';
        button.className = `action ${extraClass}`.trim();
        button.textContent = label;
        button.dataset.action = action;
        if (id) button.dataset.id = id;
        return button;
    }

    function renderRevisionRows(details, draft) {
        const revisions = Array.isArray(draft.revisions) ? [...draft.revisions] : [];
        revisions.reverse();

        revisions.forEach((revision, reverseIndex) => {
            const originalIndex = draft.revisions.length - 1 - reverseIndex;
            const row = document.createElement('div');
            row.className = 'revision-row';

            const stamp = document.createElement('span');
            stamp.textContent = `${formatTime(revision.at)}  ${formatDate(revision.at)}`;

            const preview = document.createElement('span');
            preview.className = 'revision-preview';
            preview.textContent = revision.text || '(пусто)';

            const actions = document.createElement('span');
            actions.className = 'revision-actions';

            const copy = makeButton('Копировать', 'copy-revision', draft.id);
            copy.dataset.revisionIndex = String(originalIndex);
            const restore = makeButton('В форму', 'restore-revision', draft.id);
            restore.dataset.revisionIndex = String(originalIndex);
            actions.append(copy, restore);

            row.append(stamp, preview, actions);
            details.appendChild(row);
        });
    }

    function renderHistory() {
        if (!historyUiOpen) return;
        const ui = createHistoryUi();
        const drafts = loadAllDrafts().sort((a, b) => (b.updatedAt || 0) - (a.updatedAt || 0));
        ui.count.textContent = `${drafts.length} ${drafts.length === 1 ? 'буфер' : 'буферов'}`;
        ui.list.replaceChildren();

        if (!drafts.length) {
            const empty = document.createElement('div');
            empty.className = 'empty';
            empty.textContent = 'Сохранённых буферов пока нет.';
            ui.list.appendChild(empty);
            return;
        }

        for (const draft of drafts) {
            const card = document.createElement('article');
            card.className = 'card';
            if (!sameScope(draft)) card.classList.add('other-thread');
            if (draft.id === currentDraftId) card.classList.add('current-tab');

            const meta = document.createElement('div');
            meta.className = 'meta';

            const badge = document.createElement('span');
            badge.className = `badge ${draft.status}`;
            badge.textContent = statusLabel(draft.status);

            const stamp = document.createElement('span');
            stamp.className = 'stamp';
            stamp.textContent = `${formatTime(draft.updatedAt)}  ${formatDate(draft.updatedAt)}`;

            meta.append(badge, stamp);

            if (draft.restoredCount) {
                const note = document.createElement('span');
                note.className = 'tab-note';
                note.textContent = `восстановлен ×${draft.restoredCount}`;
                meta.appendChild(note);
            }
            if (draft.id === currentDraftId) {
                const note = document.createElement('span');
                note.className = 'tab-note';
                note.textContent = 'эта вкладка';
                meta.appendChild(note);
            }

            const link = document.createElement('a');
            link.className = 'thread-link';
            link.href = draft.threadUrl || getThreadUrl(draft.board, draft.threadId);
            link.target = '_blank';
            link.rel = 'noopener noreferrer';
            link.textContent = /^\d+$/.test(String(draft.threadId))
                ? `/${draft.board}/ #${draft.threadId}`
                : `/${draft.board}/ новый тред`;
            meta.appendChild(link);

            const actions = document.createElement('span');
            actions.className = 'actions';
            actions.append(
                makeButton('Копировать', 'copy', draft.id),
                makeButton('В форму', 'restore', draft.id),
                makeButton('Удалить', 'delete', draft.id, 'danger')
            );
            meta.appendChild(actions);

            const pre = document.createElement('pre');
            pre.className = 'text';
            if (draft.text) {
                pre.textContent = draft.text;
            } else {
                const emptyText = document.createElement('span');
                emptyText.className = 'no-text';
                emptyText.textContent = '(пустой текст)';
                pre.appendChild(emptyText);
            }

            card.append(meta, pre);

            if (Array.isArray(draft.revisions) && draft.revisions.length) {
                const details = document.createElement('details');
                details.className = 'revisions';
                const summary = document.createElement('summary');
                summary.textContent = `Предыдущие версии: ${draft.revisions.length}`;
                details.appendChild(summary);
                renderRevisionRows(details, draft);
                card.appendChild(details);
            }

            ui.list.appendChild(card);
        }
    }

    function copyText(text) {
        try {
            GM_setClipboard(String(text ?? ''), 'text');
            showHistoryToast('Скопировано');
        } catch (error) {
            warn('Не удалось скопировать текст:', error);
        }
    }

    function applyTextToForm(text) {
        text = String(text ?? '');
        if (!textarea) return;
        if (pendingSubmission) {
            alert('Сейчас выполняется отправка поста. Дождитесь её завершения перед восстановлением текста.');
            return;
        }

        const existing = textarea.value;
        if (existing && existing !== text) {
            const ok = confirm('В форме уже есть другой текст. Заменить его выбранной версией? Текущий текст останется в истории версий активного буфера.');
            if (!ok) return;
            flushTextNow({ forceRevision: true, reason: 'manual-restore-before' });
        }

        suppressInput = true;
        textarea.value = text;
        textarea.dispatchEvent(new Event('input', { bubbles: true }));
        suppressInput = false;

        let draft = getCurrentDraft();
        if (!draft) {
            draft = createActiveDraft(text);
        } else {
            updateDraftText(draft, text, { forceRevision: true, pulse: true });
        }
        textarea.focus();
        showHistoryToast('Текст восстановлен в форму');
    }

    function onHistoryAction(event) {
        const button = event.target.closest?.('button[data-action]');
        if (!button) return;

        const action = button.dataset.action;
        const id = button.dataset.id;
        const draft = readDraft(id);
        if (!draft) {
            showHistoryToast('Буфер уже отсутствует');
            renderHistory();
            return;
        }

        let text = draft.text || '';
        if (action.endsWith('-revision')) {
            const index = Number(button.dataset.revisionIndex);
            const revision = draft.revisions?.[index];
            if (!revision) return;
            text = revision.text || '';
        }

        switch (action) {
            case 'copy':
            case 'copy-revision':
                copyText(text);
                break;
            case 'restore':
            case 'restore-revision':
                applyTextToForm(text);
                break;
            case 'delete': {
                const ok = confirm(`Удалить буфер «${statusLabel(draft.status)}» от ${formatDate(draft.updatedAt)} ${formatTime(draft.updatedAt)}?`);
                if (!ok) return;
                if (draft.id === currentDraftId) {
                    clearTimeout(saveTimer);
                    saveTimer = null;
                    setCurrentDraft(null);
                }
                deleteDraft(draft.id);
                renderHistory();
                break;
            }
        }
    }

    function installHistoryButton() {
        if (document.getElementById('ddh-history-button')) return;
        const submit = form.querySelector('input[type="submit"][name="post"], button[type="submit"]');
        const td = submit?.closest('td') || submit?.parentElement;
        if (!td) return;

        const button = document.createElement('button');
        button.id = 'ddh-history-button';
        button.type = 'button';
        button.textContent = 'История ввода';
        button.title = 'Открыть сохранённые буферы текста';
        button.addEventListener('click', openHistory);
        td.appendChild(button);

        const style = document.createElement('style');
        style.id = 'ddh-page-style';
        style.textContent = `
            #ddh-history-button {
                float: right;
                margin: 0 2px 0 12px !important;
                padding: 1px 6px !important;
                min-height: 21px;
                color: inherit !important;
                font: 12px/16px Arial, sans-serif;
                cursor: pointer;
            }
        `;
        document.head.appendChild(style);
    }

    function installEventHandlers() {
        textarea.addEventListener('input', onTextareaInput, true);
        form.addEventListener('submit', beginSubmission, true);

        document.addEventListener('visibilitychange', () => {
            if (document.visibilityState === 'hidden') {
                clearTimeout(saveTimer);
                saveTimer = null;
                if (!pendingSubmission) flushTextNow({ reason: 'visibility-hidden' });
                heartbeat();
            }
        });

        window.addEventListener('pagehide', () => {
            clearTimeout(saveTimer);
            saveTimer = null;
            flushTextNow({ reason: 'pagehide' });
        }, { capture: true });

        document.addEventListener('keydown', event => {
            if (event.key === 'Escape' && historyUiOpen) closeHistory();
        }, true);
    }

    function installPulseListener() {
        try {
            pulseListenerId = GM_addValueChangeListener(PULSE_KEY, (_name, _oldValue, _newValue, remote) => {
                if (remote) scheduleHistoryRender();
            });
        } catch (error) {
            warn('Не удалось включить межвкладочное обновление UI:', error);
        }
    }

    // Dollchan post annotations and document overview, independent of draft storage.
    function installPostIndicators() {
        const MAP_ID = 'ddh-scroll-map';
        const MAP_WIDTH = 15;
        const MARK_HEIGHT = 2;
        const MAP_BACKGROUND = '#EBDDCD';
        const REPLY_COLOR = '#3D9654';
        const MY_POST_COLOR = '#C97933';
        const OVERLAY_SCROLLBAR_OFFSET = 12;
        const PANEL_GAP = 0;
        const REFRESH_DELAY = 100;
        const REPLY_INTRO_SELECTOR = '.de-mypost-reply .intro:not([data-reply-added])';
        const POST_SELECTOR = '.thread .post.de-mypost, .thread .post.de-mypost-reply';
        const root = document.documentElement;
        if (document.getElementById(MAP_ID)) return;

        // Resting marks are 2 CSS pixels tall. The visual enlargement is
        // pointer-transparent; hit-testing always uses the original geometry.
        const style = document.createElement('style');
        style.id = `${MAP_ID}-style`;
        style.textContent = `
            html.ddh-scroll-map-visible #de-panel {
                right: var(--ddh-map-clearance) !important;
                max-width: calc(100% - var(--ddh-map-clearance));
            }
            html.ddh-scroll-map-visible .boardlist > a[title="Настройки"] {
                margin-right: var(--ddh-settings-clearance, var(--ddh-map-clearance)) !important;
            }
            #${MAP_ID} > .ddh-scroll-map-mark {
                position: absolute;
                inset-inline: 0;
                height: ${MARK_HEIGHT}px;
                box-sizing: border-box;
                transform: translateY(-50%);
                pointer-events: none;
                z-index: 1;
                --ddh-mark-color: ${REPLY_COLOR};
            }
            #${MAP_ID} > .ddh-scroll-map-mark[data-kind="own"] {
                --ddh-mark-color: ${MY_POST_COLOR};
                z-index: 2;
            }
            #${MAP_ID} > .ddh-scroll-map-mark::before {
                content: "";
                position: absolute;
                left: 0;
                right: 0;
                top: 50%;
                height: ${MARK_HEIGHT}px;
                transform: translateY(-50%);
                background: var(--ddh-mark-color);
                border-radius: 0;
                pointer-events: none;
                transition: left 40ms linear, height 40ms linear, border-radius 40ms linear;
            }
            #${MAP_ID} > .ddh-scroll-map-mark[data-hovered] {
                z-index: 3;
            }
            #${MAP_ID} > .ddh-scroll-map-mark[data-hovered]::before {
                left: -4px;
                height: 4px;
                border-radius: 1px;
            }
            @media (prefers-reduced-motion: reduce) {
                #${MAP_ID} > .ddh-scroll-map-mark::before { transition: none; }
            }
        `;
        document.head.appendChild(style);

        const rail = document.createElement('div');
        rail.id = MAP_ID;
        rail.setAttribute('role', 'group');
        rail.setAttribute('aria-label', 'Карта ответов и собственных постов');
        Object.assign(rail.style, {
            position: 'fixed',
            top: '0',
            right: '0',
            width: `${MAP_WIDTH}px`,
            height: '0px',
            padding: '0',
            margin: '0',
            border: '0',
            backgroundColor: MAP_BACKGROUND,
            boxSizing: 'border-box',
            overflow: 'visible',
            pointerEvents: 'auto',
            userSelect: 'none',
            cursor: 'pointer',
            zIndex: '9998',
            display: 'none'
        });
        document.body.appendChild(rail);
        const markers = new Map();
        let refreshTimer = null;
        let refreshFrame = null;
        let hovered = null;
        let pointerY = null;

        function getMarker(post) {
            let marker = markers.get(post);
            if (marker) return marker;
            marker = document.createElement('div');
            marker.className = 'ddh-scroll-map-mark';
            markers.set(post, marker);
            rail.appendChild(marker);
            return marker;
        }

        function hitTest(y) {
            let best = null;
            let distance = Infinity;
            for (const [post, marker] of markers) {
                if (!post.isConnected || !marker.isConnected) continue;
                const d = Math.abs(y - Number.parseFloat(marker.style.top));
                // The visual pseudo-element never participates in hit-testing.
                // Resolve nearby/overlapping marks by their nearest resting centre.
                if (d > MARK_HEIGHT / 2) continue;
                if (d < distance || (d === distance && marker.dataset.kind === 'own' && best?.marker.dataset.kind !== 'own')) {
                    best = { post, marker };
                    distance = d;
                }
            }
            return best;
        }

        function setHovered(marker) {
            if (marker === hovered) return;
            hovered?.removeAttribute('data-hovered');
            hovered = marker;
            hovered?.setAttribute('data-hovered', '');
        }

        rail.addEventListener('pointermove', event => {
            pointerY = event.clientY - rail.getBoundingClientRect().top;
            setHovered(hitTest(pointerY)?.marker || null);
        });
        rail.addEventListener('pointerleave', () => {
            pointerY = null;
            setHovered(null);
        });
        rail.addEventListener('mousedown', event => {
            if (event.button === 0) {
                event.preventDefault(); // Keep focus in the posting textarea.
                event.stopPropagation();
            }
        });
        rail.addEventListener('click', event => {
            if (event.button !== 0) return;
            event.preventDefault();
            event.stopPropagation();
            const rect = rail.getBoundingClientRect();
            const y = event.clientY - rect.top;
            const hit = hitTest(y);
            const scrolling = document.scrollingElement || root;
            let top;
            if (hit && hit.post.isConnected && hit.post.getClientRects().length &&
                !hit.post.closest('.de-pview, .de-post-hiddencontent')) {
                top = hit.post.getBoundingClientRect().top + scrolling.scrollTop - 12;
            } else {
                // Empty rail: map the clicked fraction to the full scroll range.
                const fraction = Math.max(0, Math.min(1, y / Math.max(1, rect.height - 1)));
                top = fraction * Math.max(0, scrolling.scrollHeight - scrolling.clientHeight);
            }
            window.scrollTo({ top: Math.max(0, top), behavior: 'instant' });
        });

        function annotateReplies() {
            for (const intro of document.querySelectorAll(REPLY_INTRO_SELECTOR)) {
                // The data attribute is intentionally shared with the standalone (Reply) script.
                const span = document.createElement('span');
                span.className = 'ddh-reply-label';
                span.textContent = ' (Reply)';
                span.style.verticalAlign = '1px';
                span.style.font = 'bold 11px tahoma';
                span.style.color = '#505a7ac2';
                intro.appendChild(span);
                intro.dataset.replyAdded = 'true';
            }
        }

        function drawMap() {
            const scrolling = document.scrollingElement || root;
            const height = Math.min(window.innerHeight, root.clientHeight || window.innerHeight);
            const fullHeight = scrolling.scrollHeight;
            if (height <= 0 || fullHeight <= height || !document.querySelector('.thread')) {
                rail.style.display = 'none';
                root.classList.remove('ddh-scroll-map-visible');
                pointerY = null;
                setHovered(null);
                return;
            }

            // Fixed elements already sit left of a classic scrollbar. Overlay scrollbars
            // reserve no layout space, so leave a small configurable clearance for them.
            const gutter = window.innerWidth - root.clientWidth;
            const offset = gutter > 0 ? 0 : OVERLAY_SCROLLBAR_OFFSET;
            rail.style.right = `${offset}px`;
            const clearance = `${offset + MAP_WIDTH + PANEL_GAP}px`;
            if (root.style.getPropertyValue('--ddh-map-clearance') !== clearance) {
                root.style.setProperty('--ddh-map-clearance', clearance);
            }
            if (!root.classList.contains('ddh-scroll-map-visible')) root.classList.add('ddh-scroll-map-visible');
            rail.style.height = `${height}px`;
            rail.style.display = 'block';

            // The site floats its settings link at the right edge of .boardlist.
            // Measure actual geometry, including the boardlist's own margins/width,
            // instead of assuming its right edge equals the viewport's right edge.
            const settingsRightLimit = rail.getBoundingClientRect().left - PANEL_GAP;
            for (const link of document.querySelectorAll('.boardlist > a[title="Настройки"]')) {
                if (!link.getClientRects().length) continue;
                const right = link.getBoundingClientRect().right;
                const currentMargin = Number.parseFloat(getComputedStyle(link).marginRight) || 0;
                const wanted = Math.max(0, currentMargin + right - settingsRightLimit);
                if (Math.abs(wanted - currentMargin) > 0.5) {
                    link.style.setProperty('--ddh-settings-clearance', `${wanted}px`);
                }
            }

            // Snap the resting marks to device pixels for crisp 2 CSS-px lines.
            const dpr = window.devicePixelRatio || 1;
            const markHeight = Math.min(height, MARK_HEIGHT);
            const available = height - markHeight;
            const scrollTop = scrolling.scrollTop;
            const seen = new Set();

            for (const post of document.querySelectorAll(POST_SELECTOR)) {
                // Dollchan can create previews/clones; the map only represents in-thread posts.
                if (post.closest('.de-pview, .de-post-hiddencontent')) continue;
                const rect = post.getBoundingClientRect();
                if (rect.height <= 0 || rect.width <= 0 || !post.getClientRects().length) continue;
                if (getComputedStyle(post).visibility !== 'visible') continue;
                const position = Math.max(0, Math.min(1, (rect.top + scrollTop) / fullHeight));
                const y = Math.round(position * available * dpr) / dpr + markHeight / 2;
                const own = post.classList.contains('de-mypost');
                const marker = getMarker(post);
                seen.add(post);
                marker.style.top = `${y}px`;
                marker.dataset.kind = own ? 'own' : 'reply';
                const postId = post.id.match(/\d+$/)?.[0];
                marker.setAttribute('aria-label', `${own ? 'Свой пост' : 'Ответ'}${postId ? ` №${postId}` : ''}`);
            }

            // Own posts retain visual priority when resting marks overlap.
            // Retain existing elements to avoid losing hover state during refreshes.
            for (const [post, marker] of markers) {
                if (seen.has(post)) continue;
                marker.remove();
                markers.delete(post);
            }
            setHovered(pointerY === null ? null : hitTest(pointerY)?.marker || null);
        }

        function refresh() {
            refreshFrame = null;
            annotateReplies();
            drawMap();
        }

        function scheduleRefresh() {
            if (refreshTimer !== null || refreshFrame !== null) return;
            refreshTimer = setTimeout(() => {
                refreshTimer = null;
                refreshFrame = requestAnimationFrame(refresh);
            }, REFRESH_DELAY);
        }

        // Ignore the history UI, updater counters, timestamps and our own DOM writes.
        // Observe structural updates and class changes, not every text/timer mutation.
        const ignoredSelector = '#ddh-scroll-map, #ddh-history-window, #ddh-history-button, #de-panel, #de-wrapper-popup, #de-updater-count, time';
        const observer = new MutationObserver(mutations => {
            for (const mutation of mutations) {
                const target = mutation.target;
                if (!(target instanceof Element) || target.closest(ignoredSelector)) continue;
                if (mutation.type === 'attributes') {
                    if (target === root || target === document.body ||
                        target.closest('.thread, #de-pform, .de-mypost-reply')) {
                        scheduleRefresh();
                        return;
                    }
                } else {
                    // Text-only changes can affect layout, but the ResizeObserver handles
                    // document size changes without reacting to every updater tick.
                    const changed = [...mutation.addedNodes, ...mutation.removedNodes];
                    if (changed.some(node => node instanceof Element &&
                        node !== rail && !node.classList.contains('ddh-reply-label') &&
                        !node.matches(ignoredSelector))) {
                        scheduleRefresh();
                        return;
                    }
                }
            }
        });
        observer.observe(root, {
            childList: true,
            subtree: true,
            attributes: true,
            attributeFilter: ['class', 'style', 'hidden']
        });

        // Image loading, expanded/collapsed posts, browser resize and theme/font changes
        // can shift document coordinates even without insertion of new posts.
        if (typeof ResizeObserver === 'function') {
            const resizeObserver = new ResizeObserver(scheduleRefresh);
            resizeObserver.observe(root);
            resizeObserver.observe(document.body);
        }
        window.addEventListener('resize', scheduleRefresh, { passive: true });
        window.addEventListener('pageshow', scheduleRefresh, { passive: true });
        document.addEventListener('load', event => {
            if (event.target instanceof Element && event.target.matches('img, video, iframe, link')) {
                scheduleRefresh();
            }
        }, true);
        document.fonts?.ready.then(scheduleRefresh).catch(() => {});
        document.fonts?.addEventListener?.('loadingdone', scheduleRefresh);
        document.addEventListener('visibilitychange', () => {
            if (!document.hidden) scheduleRefresh();
        });
        refresh();
    }

    // Only the two post-specific rules from the user's CSS. Leave the site theme,
    // links, ordinary posts, form controls and textarea untouched.
    function installPostColors() {
        if (document.getElementById('ddh-post-colors')) return;
        const style = document.createElement('style');
        style.id = 'ddh-post-colors';
        style.textContent = `
            .thread .post.de-mypost {
                background: #ffe9cf !important;
            }
            .thread .post.de-mypost-reply {
                border-color: forestgreen !important;
                background: #f1ffc4 !important;
            }
        `;
        document.head.appendChild(style);
    }

    function forgetPostActionReturn() {
        try {
            sessionStorage.removeItem(POST_ACTION_RETURN_KEY);
            return true;
        } catch { return false; }
    }

    function rememberPostActionReturn(ctx, action) {
        forgetPostActionReturn();
        if (action !== 'delete' && action !== 'files') return;
        const thread = location.pathname.match(/^\/vichan\/([a-zA-Z0-9_-]+)\/res\/(\d+)\.html$/);
        if (!thread || thread[1] !== ctx.board) return;
        // Deleting the opening post also deletes its thread. File-only deletion
        // of the opening post leaves the thread available for the return.
        if (action === 'delete' && ctx.id === thread[2]) return;
        try {
            sessionStorage.setItem(POST_ACTION_RETURN_KEY, JSON.stringify({
                url: location.href,
                board: ctx.board,
                createdAt: Date.now()
            }));
        } catch {
            throw new Error('Не удалось запомнить страницу для возврата. Разрешите хранилище для этого сайта и повторите действие.');
        }
    }

    function completePostActionReturn() {
        let saved;
        try { saved = sessionStorage.getItem(POST_ACTION_RETURN_KEY); } catch { return false; }
        if (!saved) return false;
        // Consume on the first new document, including a server error page.
        // The intermediate board page must not start a new draft-history scope.
        if (!forgetPostActionReturn()) return false;
        let data, target;
        try {
            data = JSON.parse(saved);
            target = new URL(data.url);
        } catch { return false; }
        const age = Date.now() - data.createdAt;
        const thread = target.pathname.match(/^\/vichan\/([a-zA-Z0-9_-]+)\/res\/(\d+)\.html$/);
        if (!Number.isFinite(data.createdAt) || age < 0 || age > POST_ACTION_RETURN_TTL_MS ||
            target.origin !== location.origin || target.username || target.password ||
            !thread || thread[1] !== data.board) return false;
        const board = data.board;
        const landings = new Set([
            '/', '/index.html', '/vichan/', '/vichan/index.html',
            `/${board}`, `/${board}/`, `/${board}/index.html`,
            `/vichan/${board}`, `/vichan/${board}/`, `/vichan/${board}/index.html`
        ]);
        // In particular, leave post.php and its password/error response visible.
        if (!landings.has(location.pathname) || location.search) return false;
        location.replace(target.href);
        return true;
    }

    // Extend Dollchan's own post-reply menu without replacing its handlers.
    // The site validates deletion passwords and handles individual reports.
    function installPostActions() {
        if (document.getElementById('ddh-post-delete-style')) return;
        const style = document.createElement('style');
        style.id = 'ddh-post-delete-style';
        style.textContent = `
            .ddh-delete-action { cursor: pointer; }
            .ddh-delete-action:focus-visible { outline: 1px solid currentColor; }
            #ddh-delete-dialog {
                box-sizing: border-box;
                width: min(390px, calc(100vw - 32px));
                padding: 0;
                margin: auto;
                border: 1px solid #808080;
                border-radius: 8px;
                font: 14px/1.4 Arial, sans-serif;
                color: var(--ddh-dialog-fg, #222);
                background: var(--ddh-dialog-bg, #fff);
                text-align: left;
            }
            #ddh-delete-dialog::backdrop { background: rgba(0,0,0,.24); }
            #ddh-delete-dialog .ddh-delete-body { padding: 12px; }
            #ddh-delete-dialog h3 { margin: 0 0 9px; font-size: 15px; color: inherit; }
            #ddh-delete-dialog p { margin: 0 0 10px; }
            #ddh-delete-dialog input { box-sizing: border-box; width: 100%; margin: 4px 0 10px; }
            #ddh-delete-dialog .ddh-delete-buttons { display: flex; justify-content: flex-end; gap: 8px; }
            #ddh-delete-dialog .ddh-delete-error { color: #b3261e; }
        `;
        document.head.appendChild(style);

        const postSelector = '.thread .post';
        const replyMenuLabels = new Set([
            'Ответить на пост', 'Reply to post', 'Відповісти на пост', 'Відповісти на допис'
        ]);
        let trigger = null;
        const augmentedMenus = new WeakSet();

        function isPost(post) {
            return post instanceof Element && post.isConnected && post.matches(postSelector) &&
                !post.closest('.de-pview, .de-post-hiddencontent') && /^(reply|op)_\d+$/.test(post.id);
        }

        function isOwnPost(post) {
            return isPost(post) && post.classList.contains('de-mypost');
        }

        function rememberTrigger(event) {
            const target = event.target instanceof Element ? event.target.closest('.de-btn-reply') : null;
            if (!target) return;
            const post = target.closest('.post');
            trigger = isPost(post) ? { button: target, post } : null;
        }
        document.addEventListener('mouseover', rememberTrigger, true);
        document.addEventListener('pointerdown', rememberTrigger, true);
        document.addEventListener('focusin', rememberTrigger, true);

        function getActionContext(post, action) {
            const report = action === 'report';
            if (!isPost(post) || (!report && !isOwnPost(post))) return null;
            const id = post.id.match(/\d+$/)[0];
            const checkbox = post.querySelector(`.intro input.delete[type="checkbox"][name="delete_${id}"]`);
            const footer = document.getElementById(report ? 'report-fields' : 'delete-fields');
            const field = report
                ? footer?.querySelector('input[name="reason"], textarea[name="reason"]')
                : footer?.querySelector('input[type="password"][name="password"]');
            const fileOnly = report ? null : footer?.querySelector('input[type="checkbox"][name="file"]');
            const actionName = report ? 'report' : 'delete';
            const submit = footer?.querySelector(`input[type="submit"][name="${actionName}"], button[type="submit"][name="${actionName}"]`);
            const native = submit?.form;
            if (!checkbox?.form || checkbox.disabled || !native || !field || field.disabled ||
                field.form !== native || (!report && (!fileOnly || fileOnly.form !== native)) || submit.disabled) return null;
            const url = new URL(native.getAttribute('action') || location.href, location.href);
            const targetUrl = new URL(checkbox.form.getAttribute('action') || location.href, location.href);
            if (url.origin !== location.origin || url.pathname !== '/vichan/post.php' ||
                targetUrl.origin !== url.origin || targetUrl.pathname !== url.pathname ||
                native.method.toLowerCase() !== 'post') return null;
            const hidden = [...native.elements].filter(el => el.form === native && el.type === 'hidden' && el.name && !el.disabled);
            const targetBoard = [...checkbox.form.elements].find(el => el.type === 'hidden' && el.name === 'board' && !el.disabled)?.value;
            const footerBoard = hidden.find(el => el.name === 'board')?.value;
            const threadBoard = post.closest('.thread')?.dataset.board;
            const board = targetBoard || footerBoard || threadBoard;
            if (!board || !/^[a-zA-Z0-9_-]+$/.test(board) ||
                [targetBoard, footerBoard, threadBoard].some(b => b && b !== board)) return null;
            return { id, board, checkbox, field, fileOnly, submit, native, url, hidden };
        }

        function submitPostAction(post, action, value) {
            const report = action === 'report';
            const ctx = getActionContext(post, action);
            if (!ctx || (!report && !value) || (report && !value.trim())) {
                throw new Error('Штатная форма недоступна или обязательное поле не заполнено.');
            }
            if (ctx.field.maxLength > 0 && value.length > ctx.field.maxLength) {
                throw new Error(`Допустимо не более ${ctx.field.maxLength} символов.`);
            }
            if (pendingSubmission) throw new Error('Дождитесь завершения текущей отправки поста.');
            // Flush the text before navigation. Never include a posting draft, attachments,
            // or other checked posts in the request, and do not persist passwords/reasons.
            flushTextNow({ reason: 'pagehide' });
            const isolated = document.createElement('form');
            isolated.method = 'post';
            isolated.action = ctx.url.href;
            isolated.target = '_self';
            isolated.hidden = true;
            isolated.acceptCharset = ctx.native.acceptCharset || 'UTF-8';
            const add = (name, value) => {
                const field = document.createElement('input');
                field.type = 'hidden';
                field.name = name;
                field.value = value;
                isolated.appendChild(field);
            };
            // Include native hidden tokens belonging to this form, except action flags.
            const reserved = /^(?:board|password|file|delete|delete_.*|report|reason|json_response|post|body|thread)$/;
            for (const field of ctx.hidden) {
                if (!reserved.test(field.name) && !field.closest('#de-pform')) add(field.name, field.value);
            }
            add('board', ctx.board);
            add(ctx.checkbox.name, ctx.checkbox.value);
            if (action === 'files') add(ctx.fileOnly.name, ctx.fileOnly.value);
            add(ctx.field.name, value);
            add(ctx.submit.name, ctx.submit.value || (report ? 'Пожаловаться' : 'Удалить'));
            document.body.appendChild(isolated);
            try {
                // Native, explicit single-post action. The server validates authorization.
                rememberPostActionReturn(ctx, action);
                HTMLFormElement.prototype.submit.call(isolated);
            } catch (error) {
                forgetPostActionReturn();
                throw error;
            } finally {
                isolated.remove();
            }
        }

        function openPostActionDialog(post, action) {
            const report = action === 'report';
            const ctx = getActionContext(post, action);
            if (!ctx) {
                alert('Не удалось определить штатную форму для этого действия.');
                return;
            }
            if (document.getElementById('ddh-delete-dialog')) return;
            const dialog = document.createElement('dialog');
            dialog.id = 'ddh-delete-dialog';
            const theme = getComputedStyle(document.body);
            dialog.style.setProperty('--ddh-dialog-fg', theme.color);
            if (theme.backgroundColor !== 'rgba(0, 0, 0, 0)' && theme.backgroundColor !== 'transparent') {
                dialog.style.setProperty('--ddh-dialog-bg', theme.backgroundColor);
            }
            dialog.innerHTML = `
                <form method="dialog" class="ddh-delete-body">
                    <h3></h3>
                    <p class="ddh-delete-description"></p>
                    <label><span></span><input autocomplete="off" required></label>
                    <p class="ddh-delete-error" hidden></p>
                    <div class="ddh-delete-buttons">
                        <button type="button" class="ddh-delete-cancel">Отмена</button>
                        <button type="submit" class="ddh-delete-confirm"></button>
                    </div>
                </form>`;
            dialog.querySelector('h3').textContent = report ? `Пожаловаться на пост №${ctx.id}?` :
                action === 'files' ? `Удалить файлы из поста №${ctx.id}?` : `Удалить пост №${ctx.id}?`;
            dialog.querySelector('.ddh-delete-description').textContent = (action === 'delete' && post.classList.contains('op')
                ? 'Удаление начального поста может удалить весь тред. ' : '') +
                'Действие затронет только выбранный пост. Страница может перезагрузиться; файлы, прикреплённые к черновику, не сохраняются.';
            const input = dialog.querySelector('input');
            input.type = report ? 'text' : 'password';
            if (ctx.field.maxLength > 0) input.maxLength = ctx.field.maxLength;
            dialog.querySelector('label span').textContent = report
                ? `Причина${input.maxLength > 0 ? ` (до ${input.maxLength} символов)` : ''}` : 'Пароль для удаления';
            if (!report) {
                // Reuse a password already filled by the site; never persist it ourselves.
                input.value = ctx.field.value || document.querySelector('#de-pform form[name="post"] input[type="password"][name="password"]')?.value || '';
            }
            const confirm = dialog.querySelector('.ddh-delete-confirm');
            confirm.textContent = report ? 'Пожаловаться' : 'Удалить';
            const error = dialog.querySelector('.ddh-delete-error');
            dialog.querySelector('.ddh-delete-cancel').addEventListener('click', () => dialog.close());
            dialog.addEventListener('close', () => { input.value = ''; dialog.remove(); }, { once: true });
            dialog.querySelector('form').addEventListener('submit', event => {
                event.preventDefault();
                event.stopPropagation();
                if (!input.value || confirm.disabled) return;
                confirm.disabled = true;
                try {
                    submitPostAction(post, action, input.value);
                    dialog.close();
                } catch (e) {
                    error.textContent = e.message || 'Не удалось отправить запрос.';
                    error.hidden = false;
                    confirm.disabled = false;
                }
            });
            document.body.appendChild(dialog);
            dialog.showModal();
            input.focus();
        }

        function nearTrigger(menu, button) {
            const m = menu.getBoundingClientRect();
            const b = button.getBoundingClientRect();
            return m.width > 0 && m.height > 0 && b.width > 0 && b.height > 0 &&
                m.left <= b.right + 8 && m.right >= b.left - 8 &&
                Math.min(Math.abs(m.top - b.bottom), Math.abs(m.bottom - b.top)) <= 18;
        }

        function augmentMenu(menu) {
            if (augmentedMenus.has(menu) || !trigger || !isPost(trigger.post) ||
                !trigger.button.isConnected || !nearTrigger(menu, trigger.button)) return;
            const items = [...menu.querySelectorAll('.de-menu-item')];
            const labels = items.map(el => el.textContent.trim());
            if (!labels.some(text => replyMenuLabels.has(text))) return;
            const post = trigger.post;
            const actions = [
                ['delete', 'Удалить пост'],
                ['files', 'Удалить прикреплённые файлы'],
                ['report', 'Пожаловаться']
            ].filter(([action]) => getActionContext(post, action));
            if (!actions.length) return;
            augmentedMenus.add(menu);
            const before = menu.getBoundingClientRect();
            const buttonRect = trigger.button.getBoundingClientRect();
            const above = before.bottom <= buttonRect.top + 2;
            for (const [action, label] of actions) {
                const item = document.createElement('div');
                item.className = 'de-menu-item ddh-delete-action';
                item.tabIndex = 0;
                item.setAttribute('role', 'button');
                item.textContent = label;
                const activate = event => {
                    // Do not invoke Dollchan's handler for an unknown menu action.
                    event.preventDefault();
                    event.stopImmediatePropagation();
                    if (!getActionContext(post, action)) return;
                    openPostActionDialog(post, action);
                    // Let the native menu close using its own mouseout handler.
                    menu.dispatchEvent(new MouseEvent('mouseout', { bubbles: true, relatedTarget: document.body }));
                };
                item.addEventListener('click', activate, true);
                item.addEventListener('keydown', event => {
                    if (event.key === 'Enter' || event.key === ' ') activate(event);
                }, true);
                menu.appendChild(item);
            }
            // Dollchan positions the menu before our entries are appended.
            // Keep an upward-opening menu above its trigger and within viewport.
            const after = menu.getBoundingClientRect();
            const top = Number.parseFloat(menu.style.top);
            const left = Number.parseFloat(menu.style.left);
            if (Number.isFinite(top)) {
                const intended = above ? after.top - (after.height - before.height) : after.top;
                const clamped = Math.max(0, Math.min(intended, Math.max(0, innerHeight - after.height)));
                menu.style.top = `${top + clamped - after.top}px`;
            }
            if (Number.isFinite(left)) {
                const clamped = Math.max(0, Math.min(after.left, Math.max(0, document.documentElement.clientWidth - after.width)));
                menu.style.left = `${left + clamped - after.left}px`;
            }
        }

        const observer = new MutationObserver(mutations => {
            for (const mutation of mutations) {
                for (const node of mutation.addedNodes) {
                    if (!(node instanceof Element)) continue;
                    if (node.matches('.de-menu')) augmentMenu(node);
                    for (const menu of node.querySelectorAll('.de-menu')) augmentMenu(menu);
                    const enclosing = node.closest('.de-menu');
                    if (enclosing) augmentMenu(enclosing);
                }
            }
        });
        observer.observe(document.body, { childList: true, subtree: true });
    }

    // Lucide "pin" icon (https://lucide.dev/icons/pin), ISC License.
    // Copyright (c) 2026 Lucide Icons and Contributors
    // Permission to use, copy, modify, and/or distribute this software for any
    // purpose with or without fee is hereby granted, provided that the above
    // copyright notice and this permission notice appear in all copies.
    // THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES
    // WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF
    // MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR
    // ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES
    // WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN
    // ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF
    // OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
    function installPreviewPins() {
        const PREVIEW = '.de-pview';
        const NATIVE = '.de-btn-stick, .de-btn-stick-on';
        const PIN = '.ddh-pview-pin';
        const MARKER = 'data-ddh-pview-native-pin';
        const installed = new WeakMap();
        const RETURN_DELAY_MS = 200;
        let returnTimer = 0;
        let hoveredPreview = null;
        let refreshingNativeHover = false;
        const SVG_NS = 'http://www.w3.org/2000/svg';
        const style = document.createElement('style');
        style.id = 'ddh-preview-pin-css';
        style.textContent = `
            .de-pview.de-mypost {
                box-shadow: 6px 0 2px -2px rgba(97, 107, 134, .25), -6px 0 2px -2px rgba(97, 107, 134, .25) !important;
            }
            .de-pview .ddh-pview-heading {
                display: grid !important;
                grid-template-columns: minmax(0, 1fr) var(--ddh-pview-pin-width, 16px) !important;
                column-gap: 4px !important;
                align-items: first baseline !important;
                box-sizing: border-box !important;
                min-width: calc(var(--ddh-pview-pin-width, 16px) + 7px) !important;
                padding-right: 3px !important;
                white-space: normal !important;
            }
            .de-pview .ddh-pview-heading-content {
                display: block !important;
                min-width: 0 !important;
                max-width: 100% !important;
                white-space: normal !important;
                overflow-wrap: anywhere !important;
            }
            .de-pview .ddh-pview-heading-content :is(label, .name, .subject, .trip, .postertrip) {
                white-space: normal !important;
                overflow-wrap: anywhere !important;
            }
            .de-pview .ddh-pview-heading-content .de-post-btns {
                white-space: normal !important;
                max-width: 100% !important;
                display: inline !important;
            }
            .de-pview [${MARKER}] { display: none !important; }
            .de-pview .ddh-pview-pin-slot {
                display: block !important;
                align-self: first baseline !important;
                justify-self: end !important;
                font: inherit !important;
                line-height: inherit !important;
                white-space: nowrap !important;
            }
            .de-pview .ddh-pview-pin {
                display: inline-block !important;
                appearance: none !important;
                vertical-align: var(--ddh-pview-pin-align, -3px) !important;
                overflow: hidden !important;
                box-sizing: border-box !important;
                width: var(--ddh-pview-pin-width, 16px) !important;
                height: var(--ddh-pview-pin-height, 16px) !important;
                min-width: 0 !important; min-height: 0 !important;
                padding: 0 !important; margin: 0 !important;
                border: 0 !important; border-radius: 0 !important;
                background: transparent !important; color: #fff !important;
                cursor: pointer !important; float: none !important;
                box-shadow: none !important; font-size: 0 !important; line-height: 0 !important;
            }
            .de-pview .ddh-pview-pin-back { fill: var(--ddh-pview-pin-fill, #858585) !important; }
            .de-pview .ddh-pview-pin:hover .ddh-pview-pin-back { fill: #6d6d6d !important; }
            .de-pview .ddh-pview-pin[aria-pressed="true"] .ddh-pview-pin-back { fill: #b83232 !important; }
            .de-pview .ddh-pview-pin[aria-pressed="true"]:hover .ddh-pview-pin-back { fill: #a32626 !important; }
            .de-pview .ddh-pview-pin:focus-visible { outline: 1px solid currentColor !important; outline-offset: 2px !important; }
            .de-pview .ddh-pview-pin > svg { display: block !important; width: 100% !important; height: 100% !important; pointer-events: none !important; }
        `;
        (document.head || document.documentElement).append(style);

        function isLive(preview) {
            // Dollchan may keep already-deleted previews in the DOM while the
            // closing animation runs. They are no longer in its live chain.
            return preview?.isConnected && !preview.classList.contains('de-pview-info') &&
                !String(preview.style.animationName).includes('de-post-close-');
        }

        function sync(state) {
            const pinned = state.native.classList.contains('de-btn-stick-on');
            state.button.setAttribute('aria-pressed', String(pinned));
            state.button.title = pinned ? 'Открепить превью' : 'Закрепить превью';
            state.button.setAttribute('aria-label', state.button.title);
        }

        function matchNativeButton(header, native) {
            // Read the original SVG's metrics, including Dollchan's larger
            // buttons setting. The slot keeps vertical-align in inline layout.
            const css = getComputedStyle(native);
            header.style.setProperty('--ddh-pview-pin-width', parseFloat(css.width) > 0 ? css.width : '16px');
            header.style.setProperty('--ddh-pview-pin-height', parseFloat(css.height) > 0 ? css.height : '16px');
            header.style.setProperty('--ddh-pview-pin-align', css.verticalAlign || '-3px');
            const fill = css.fill;
            header.style.setProperty('--ddh-pview-pin-fill', fill &&
                !['none', 'transparent', 'rgba(0,0,0,0)'].includes(fill.replace(/\s/g, '')) ? fill : '#858585');
        }

        function toggleNative(state, pinned) {
            if (!state?.native.isConnected || !isLive(state.preview)) return;
            if (state.native.classList.contains('de-btn-stick-on') !== pinned) {
                // The original control remains in the DOM so Dollchan's own
                // capture handler can update Pview.isSticky, not just its CSS.
                // Tampermonkey's sandbox window may not be a native Window.
                // Dollchan only needs a bubbling click on its original SVG;
                // no UIEvent.view or page-world privileges are required.
                state.native.dispatchEvent(new MouseEvent('click', {
                    bubbles: true, cancelable: true, button: 0
                }));
            }
            sync(state);
        }

        function enhance(preview) {
            if (!isLive(preview)) return;
            const native = preview.querySelector(NATIVE);
            const header = preview.querySelector('.intro');
            if (!native || !header) return;
            const old = installed.get(preview);
            if (old?.native === native && old.header === header && old.button.isConnected) return;
            old?.observer.disconnect();
            old?.slot.remove();
            if (old && old.native !== native) old.native.removeAttribute(MARKER);

            let content = Array.from(header.children).find(el => el.classList.contains('ddh-pview-heading-content'));
            if (!content) {
                content = document.createElement('span');
                content.className = 'ddh-pview-heading-content';
                // Keep the original DOM nodes, native event listeners and post
                // reference elements; just allocate an independent pin column.
                while (header.firstChild) content.append(header.firstChild);
                header.append(content);
            } else {
                for (const child of Array.from(header.childNodes)) {
                    if (child !== content && !(child instanceof Element && child.matches('.ddh-pview-pin-slot'))) content.append(child);
                }
            }
            header.classList.add('ddh-pview-heading');
            native.setAttribute(MARKER, '');
            matchNativeButton(header, native);

            const slot = document.createElement('span');
            slot.className = 'ddh-pview-pin-slot';
            const button = document.createElement('button');
            button.type = 'button';
            button.className = 'ddh-pview-pin';
            const svg = document.createElementNS(SVG_NS, 'svg');
            svg.setAttribute('viewBox', '0 0 16 16');
            svg.setAttribute('aria-hidden', 'true');
            const background = document.createElementNS(SVG_NS, 'use');
            background.setAttribute('class', 'ddh-pview-pin-back');
            background.setAttribute('href', '#de-symbol-post-back');
            svg.append(background);
            const glyph = document.createElementNS(SVG_NS, 'g');
            glyph.setAttribute('transform', 'translate(3.5 3.5) scale(0.375)');
            glyph.setAttribute('fill', 'none');
            glyph.setAttribute('stroke', 'currentColor');
            glyph.setAttribute('stroke-width', '2.25');
            glyph.setAttribute('stroke-linecap', 'round');
            glyph.setAttribute('stroke-linejoin', 'round');
            for (const d of ['M12 17v5', 'M9 10.76a2 2 0 0 1-1.11 1.79l-1.78.9A2 2 0 0 0 5 15.24V16a1 1 0 0 0 1 1h12a1 1 0 0 0 1-1v-.76a2 2 0 0 0-1.11-1.79l-1.78-.9A2 2 0 0 1 15 10.76V7a1 1 0 0 1 1-1a2 2 0 0 0 0-4H8a2 2 0 0 0 0 4a1 1 0 0 1 1 1z']) {
                const path = document.createElementNS(SVG_NS, 'path');
                path.setAttribute('d', d);
                path.setAttribute('transform', 'rotate(40 12 12)');
                if (d.startsWith('M9 ')) path.setAttribute('fill', 'currentColor');
                glyph.append(path);
            }
            svg.append(glyph);
            button.append(svg);
            slot.append(button);
            header.append(slot);
            const state = { preview, header, native, button, slot, observer: null };
            state.observer = new MutationObserver(() => sync(state));
            state.observer.observe(native, { attributes: true, attributeFilter: ['class'] });
            installed.set(preview, state);
            sync(state);
        }

        // Intercept only our visible button. All other preview interactions,
        // including the actual creation/closing of previews, remain native.
        document.addEventListener('click', event => {
            const button = event.target instanceof Element && event.target.closest(PIN);
            if (!button) return;
            const state = installed.get(button.closest(PREVIEW));
            if (!state || state.button !== button) return;
            event.preventDefault();
            event.stopImmediatePropagation();
            toggleNative(state, !state.native.classList.contains('de-btn-stick-on'));
        }, true);
        document.addEventListener('mousedown', event => {
            if (event.button === 0 && event.target instanceof Element && event.target.closest(PIN)) event.preventDefault();
        }, true);

        function previewOf(node) {
            return node instanceof Element ? node.closest(PREVIEW) : null;
        }

        function cancelReturn() {
            clearTimeout(returnTimer);
            returnTimer = 0;
        }

        function pinnedDescendants(current) {
            const result = [];
            // Dollchan appends the live previews in chain order to one form.
            for (let next = current.nextElementSibling; next; next = next.nextElementSibling) {
                if (!next.matches(PREVIEW) || !isLive(next)) continue;
                const state = installed.get(next);
                if (state?.native.classList.contains('de-btn-stick-on')) result.push(state);
            }
            return result;
        }

        function scheduleReturn(current) {
            cancelReturn();
            if (!pinnedDescendants(current).length) return;
            // A nested preview can be exited only by briefly crossing its
            // parent. Do not interpret that passage as a return to the parent.
            returnTimer = setTimeout(() => {
                returnTimer = 0;
                if (hoveredPreview !== current || !isLive(current) || !current.matches(':hover')) return;
                const descendants = pinnedDescendants(current);
                if (!descendants.length) return;
                descendants.forEach(state => toggleNative(state, false));

                // Native linksOut may have expired while the pins were still
                // on. Restart its normal close timer on the hovered preview.
                refreshingNativeHover = true;
                try {
                    current.dispatchEvent(new MouseEvent('mouseover', {
                        bubbles: true, cancelable: true, relatedTarget: null
                    }));
                } finally {
                    refreshingNativeHover = false;
                }
            }, RETURN_DELAY_MS);
        }

        document.addEventListener('mouseover', event => {
            if (refreshingNativeHover) return;
            const current = previewOf(event.target);
            if (current === previewOf(event.relatedTarget)) return;
            cancelReturn();
            hoveredPreview = isLive(current) ? current : null;
            if (hoveredPreview) scheduleReturn(hoveredPreview);
        }, true);
        document.addEventListener('mouseout', event => {
            const current = previewOf(event.target);
            if (current !== hoveredPreview || current === previewOf(event.relatedTarget)) return;
            cancelReturn();
            hoveredPreview = null;
        }, true);
        document.addEventListener('mousemove', event => {
            // Passing across a wide parent can take longer than the delay.
            // Commit the return only after the pointer pauses inside it.
            if (returnTimer && previewOf(event.target) === hoveredPreview) scheduleReturn(hoveredPreview);
        }, { capture: true, passive: true });
        window.addEventListener('blur', () => {
            cancelReturn();
            hoveredPreview = null;
        });
        document.addEventListener('visibilitychange', () => {
            if (document.hidden) {
                cancelReturn();
                hoveredPreview = null;
            }
        });

        const observer = new MutationObserver(records => {
            const previews = new Set();
            for (const record of records) {
                if (record.target instanceof Element) {
                    const enclosing = record.target.closest(PREVIEW);
                    if (enclosing) previews.add(enclosing);
                }
                for (const node of record.addedNodes) {
                    if (!(node instanceof Element)) continue;
                    if (node.matches(PREVIEW)) previews.add(node);
                    for (const nested of node.querySelectorAll(PREVIEW)) previews.add(nested);
                }
                for (const node of record.removedNodes) {
                    if (!(node instanceof Element)) continue;
                    const dispose = preview => {
                        if (preview.isConnected) return;
                        installed.get(preview)?.observer.disconnect();
                        installed.delete(preview);
                    };
                    if (node.matches(PREVIEW)) dispose(node);
                    for (const nested of node.querySelectorAll(PREVIEW)) dispose(nested);
                }
            }
            for (const preview of previews) enhance(preview);
        });
        observer.observe(document.body, { childList: true, subtree: true });
        document.querySelectorAll(PREVIEW).forEach(enhance);
    }

    function installBoardSidebar() {
        const STYLE_ID = 'ddh-native-sidebar-css';
        if (document.getElementById(STYLE_ID) || !document.body) return;

        const PANEL = 'body > .dcnavi';
        const toggles = [];
        const knownToggles = new WeakSet();
        let panel = null;
        let isClosed = false;
        let savedScrollTop = 0;
        let panelDisplay = null;
        let layout = [];

        const style = document.createElement('style');
        style.id = STYLE_ID;
        style.textContent = `
            .dcnavi > .ddh-sidebar-close {
                position: absolute !important; top: 3px !important; right: 3px !important;
                width: 18px !important; height: 18px !important;
                min-width: 0 !important; min-height: 0 !important;
                box-sizing: border-box !important; margin: 0 !important; padding: 0 !important;
                border: 0 !important; border-radius: 2px !important;
                background: transparent !important; color: inherit !important;
                font: 18px/18px Arial, sans-serif !important;
                cursor: pointer !important; z-index: 1;
            }
            .dcnavi > .ddh-sidebar-close:hover { background: #0001 !important; }
            .dcnavi > .ddh-sidebar-close:focus-visible { outline: 1px solid currentColor; }
        `;
        (document.head || document.documentElement).append(style);

        const readProperty = (element, name) => ({
            value: element.style.getPropertyValue(name),
            priority: element.style.getPropertyPriority(name)
        });
        function writeProperty(element, name, property) {
            if (property.value) element.style.setProperty(name, property.value, property.priority);
            else element.style.removeProperty(name);
        }

        function rememberLayout(alreadyOpen) {
            const targets = [
                [document.body, { 'margin-left': '220px' }],
                [document.querySelector('.boardlist:not(.bottom)'), {
                    'margin-left': '210px', 'padding-left': '0.5em', 'padding-right': '0.5em'
                }]
            ];
            layout = [];
            for (const [element, nativeOpenValues] of targets) {
                if (!element) continue;
                for (const [name, nativeOpenValue] of Object.entries(nativeOpenValues)) {
                    const current = readProperty(element, name);
                    // A late start can see only the open layout. Remove only
                    // the native values verified in Dobrochan's saved HTML.
                    const closed = alreadyOpen && current.value === nativeOpenValue && !current.priority
                        ? { value: '', priority: '' } : current;
                    layout.push({ element, name, closed, open: current });
                }
            }
        }

        function rememberToggles() {
            for (const element of document.querySelectorAll('.boardlist .dcnavi-toggle')) {
                if (knownToggles.has(element)) continue;
                knownToggles.add(element);
                const marker = document.createComment('ddh-sidebar-toggle');
                element.before(marker);
                toggles.push({ element, marker, parent: element.parentNode });
            }
        }

        function createMissingToggle(boardlist) {
            // dcInitNavi removes both native switches. Recreate only that tiny
            // original control when the userscript started after their removal.
            const element = document.createElement('span');
            element.className = 'dcnavi-toggle';
            const link = document.createElement('a');
            link.href = '#';
            link.textContent = 'шайтан-кнопка';
            element.append('[ ', link, ' ]');
            const marker = document.createComment('ddh-sidebar-toggle');
            boardlist.append(' ', marker);
            knownToggles.add(element);
            toggles.push({ element, marker, parent: boardlist });
        }

        function restoreToggles() {
            rememberToggles();
            for (const boardlist of document.querySelectorAll('.boardlist')) {
                if (!toggles.some(item => item.parent === boardlist)) createMissingToggle(boardlist);
            }
            for (const { element, marker, parent } of toggles) {
                if (!parent.isConnected || element.isConnected) continue;
                if (marker.isConnected) marker.after(element);
                else parent.append(element);
            }
        }

        function disableLogoExpansion(root) {
            for (const image of root.querySelectorAll('.horo_logo img[onclick]')) {
                if (!/^\s*this\.src\s*=\s*['"]\/logo3\.png['"]\s*;?\s*$/.test(image.getAttribute('onclick'))) continue;
                image.removeAttribute('onclick');
                if (new URL(image.src, document.baseURI).pathname === '/logo3.png') {
                    image.setAttribute('src', '/logo.png');
                }
            }
        }

        function closePanel() {
            if (!panel?.isConnected || isClosed) return;
            const returnFocus = panel.contains(document.activeElement);
            for (const item of layout) {
                item.open = readProperty(item.element, item.name);
                writeProperty(item.element, item.name, item.closed);
            }
            panelDisplay = readProperty(panel, 'display');
            savedScrollTop = panel.scrollTop;
            panel.style.setProperty('display', 'none', 'important');
            isClosed = true;
            restoreToggles();
            if (returnFocus) {
                toggles.find(item => item.element.isConnected)?.element.querySelector('a')?.focus({ preventScroll: true });
            }
            window.dispatchEvent(new Event('resize'));
        }

        function openPanel() {
            if (!panel?.isConnected || !isClosed) return;
            for (const item of layout) writeProperty(item.element, item.name, item.open);
            writeProperty(panel, 'display', panelDisplay);
            panel.scrollTop = savedScrollTop;
            isClosed = false;
            // Keep the native open-state layout, including its absent switches.
            for (const { element } of toggles) element.remove();
            window.dispatchEvent(new Event('resize'));
        }

        function enhance(candidate) {
            if (!candidate?.isConnected) return;
            if (panel !== candidate) {
                panel = candidate;
                isClosed = false;
            }
            disableLogoExpansion(panel);
            if (Array.from(panel.children).some(child => child.classList.contains('ddh-sidebar-close'))) return;
            const close = document.createElement('button');
            close.type = 'button';
            close.className = 'ddh-sidebar-close';
            close.textContent = '×';
            close.title = 'Закрыть панель разделов';
            close.setAttribute('aria-label', close.title);
            close.addEventListener('click', event => {
                event.preventDefault();
                event.stopPropagation();
                closePanel();
            });
            panel.append(close);
        }

        const initial = document.querySelector(PANEL);
        // dcInitNavi may already have shifted the page and removed its switches
        // while the request for the panel's HTML is still in flight.
        const openingAlready = !!initial || (!document.querySelector('.dcnavi-toggle') &&
            document.body.style.marginLeft === '220px' &&
            document.querySelector('.boardlist:not(.bottom)')?.style.marginLeft === '210px');
        rememberLayout(openingAlready);
        rememberToggles();
        if (initial) enhance(initial);

        document.addEventListener('click', event => {
            if (!(event.target instanceof Element) || !event.target.closest('.dcnavi-toggle a')) return;
            if (panel?.isConnected) {
                event.preventDefault();
                event.stopImmediatePropagation();
                if (isClosed) openPanel();
                else closePanel();
            } else {
                // Let the first opening load the native panel normally.
                rememberLayout(false);
                rememberToggles();
            }
        }, true);

        const observer = new MutationObserver(mutations => {
            for (const mutation of mutations) {
                for (const node of mutation.addedNodes) {
                    if (!(node instanceof Element)) continue;
                    if (node.matches(PANEL)) enhance(node);
                    for (const candidate of node.querySelectorAll(PANEL)) enhance(candidate);
                    const enclosing = node.closest(PANEL);
                    if (enclosing) disableLogoExpansion(enclosing);
                }
            }
        });
        observer.observe(document.body, { childList: true, subtree: true });
    }

    async function init() {
        tabId = getOrCreateTabId();

        const found = await waitForPostingForm();
        if (!found) {
            log('Форма постинга не найдена на этой странице.');
            try {
                GM_registerMenuCommand('История ввода', openHistory);
            } catch {
                // Optional convenience only.
            }
            return;
        }

        form = found.form;
        textarea = found.textarea;
        scope = detectScope(form);
        if (!scope) {
            warn('Не удалось определить доску/тред формы постинга.');
            return;
        }

        initBroadcastChannel();
        await ensureUniqueTabId();

        installHistoryButton();
        createHistoryUi();
        installPulseListener();
        installSubmissionObserver();

        await restoreOrStart();
        installEventHandlers();
        startHeartbeat();

        try {
            GM_registerMenuCommand('История ввода', openHistory);
        } catch {
            // Optional convenience only.
        }

        cleanupHistory();
        setTimeout(sweepAbandonedDrafts, ABANDON_SWEEP_DELAY_MS);

        log(`Запущен для ${scope.key}; tabId=${tabId}; currentDraft=${currentDraftId || 'none'}.`);
    }

    try {
        if (completePostActionReturn()) return;
    } catch (error) {
        warn('Не удалось вернуться в тред после удаления:', error);
    }

    try {
        installPostIndicators();
        installPostColors();
    } catch (error) {
        warn('Не удалось включить индикаторы постов:', error);
    }

    if (location.pathname.startsWith('/vichan/')) {
        try {
            installPostActions();
        } catch (error) {
            warn('Не удалось включить действия в меню постов:', error);
        }
    }

    try {
        installPreviewPins();
    } catch (error) {
        warn('Не удалось включить закрепление превью:', error);
    }

    try {
        installBoardSidebar();
    } catch (error) {
        warn('Не удалось включить закрытие панели разделов:', error);
    }

    // Keep the original draft-history scope; the independent indicators also
    // support the broader HTTPS match of the original (Reply) userscript.
    if (location.pathname.startsWith('/vichan/')) {
        init().catch(error => {
            console.error(`[${SCRIPT}] Ошибка инициализации`, error);
        });
    }
})();
