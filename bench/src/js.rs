//! JavaScript that has to run inside a page.

/// The page a transport sample runs in: the harness alone, with no app.
pub const HARNESS_PAGE: &str = r#"<!doctype html><meta charset="utf-8"><title>anon-rpc bench</title><body><script type="module">
import * as harness from "/host.js";
window.harness = harness;
</script><script src="/sample.js"></script>"#;

/// A page's shape of public calls through the harness, built as the frontend
/// builds it, with no retry above it. `current` is the pool or replacing worker
/// the frontend uses; `simple` replaces a worker only when it has died. The
/// bench wraps `start`, so it sees each worker and every call without changing
/// the harness.
pub const TRANSPORT_SAMPLE: &str = r#"
window.__sample = async ({ id, gateway, asp, seconds, setup, rpcCalls, gap, maxWorkers, spare, extraGroups, outageAt, outageFor, idleClose, openMs, callMs, readyMs }) => {
  const { AnonRpcWorker, ReplacingWorker, WorkerPool, isTorExitFailure, knownWorker, knownWorkerInit } = window.harness;
  const RPC = { 1: "https://ethereum-rpc.publicnode.com", 11155111: "https://ethereum-sepolia-rpc.publicnode.com" };
  const t0 = performance.now();
  const now = () => Math.round(performance.now() - t0);
  const described = (e) => ({ name: e?.name, code: e?.code, torKind: e?.torKind ?? e?.cause?.torKind, exit: (() => { try { return !!isTorExitFailure(e); } catch { return false; } })(), message: String(e?.message ?? e).slice(0, 120) });
  const known = knownWorker(id);
  const rpcUrl = RPC[known.specifierChainId];
  const rpcProvider = { request: async ({ method, params }) => {
    const r = await fetch(rpcUrl, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params: params ?? [] }) });
    const body = await r.json();
    if (body.error) throw new Error(body.error.message);
    return body.result;
  } };
  const config = id === "tor-js" ? { gateways: [gateway] } : openMs ? { tlsOpenTimeoutMs: openMs } : undefined;
  const workers = [], log = {}, calls = new Map(), list = [];
  const startWorker = (signal) => {
    const rec = { n: workers.length, startedAt: now(), readyAt: null, readyError: null, closedAt: null, closedBy: null, diedAt: null, died: null, sent: 0, answered: 0, failed: [], onDied: null };
    workers.push(rec);
    signal?.addEventListener("abort", () => { rec.closedAt ??= now(); rec.closedBy ??= "harness"; }, { once: true });
    const worker = new AnonRpcWorker(knownWorkerInit(id, { rpcProvider, config }));
    worker.ready.then(() => { rec.readyAt = now(); }, (e) => { rec.readyError = described(e); });
    (async () => {
      try {
        for (;;) {
          const { args } = await worker.acceptLog();
          const event = typeof args?.[1] === "string" ? args[1] : "other";
          log[event] = (log[event] ?? 0) + 1;
          if (event === "boot.retry") (log.bootRetries ??= []).push({ at: now(), worker: rec.n, detail: JSON.stringify(args?.slice(2)).slice(0, 300) });
          if (event === "tls.exit.skipped") { const key = `${event}:${args[2]?.reason ?? "?"}`; log[key] = (log[key] ?? 0) + 1; }
        }
      } catch (e) { rec.diedAt = now(); rec.died = described(e); rec.onDied?.(); }
    })();
    return {
      rec, ready: worker.ready,
      close: () => { rec.closedAt ??= now(); rec.closedBy ??= "bench"; worker.close(); },
      fetch: async (input, init) => {
        const url = new URL(String(input.url ?? input));
        const call = calls.get(url.hash.slice(1));
        if (call) call.worker = rec.n;
        rec.sent++;
        try { const response = await worker.fetch(input, init); rec.answered++; return response; }
        catch (e) { rec.failed.push({ at: now(), host: url.host, ...described(e) }); throw e; }
      },
    };
  };
  const deadlined = (send) => async (url, init) => {
    const signal = AbortSignal.timeout(callMs);
    const response = await send(url, { ...init, signal });
    const body = await Promise.race([response.arrayBuffer(), new Promise((_, rej) => signal.addEventListener("abort", () => rej(signal.reason), { once: true }))]);
    return new Response(body, { status: response.status, headers: response.headers });
  };
  const held = () => {
    let current;
    const obtain = () => {
      if (current) return current;
      const worker = startWorker();
      const entry = (current = { worker, ready: Promise.race([worker.ready, new Promise((_, rej) => setTimeout(() => rej(Object.assign(new Error("the worker did not start in time"), { code: "timeout" })), readyMs))]) });
      const leave = () => { if (current === entry) current = undefined; };
      entry.ready.catch(leave);
      worker.rec.onDied = leave;
      entry.ready.catch(() => worker.close());
      return entry;
    };
    return deadlined(async (url, init) => { const { worker, ready } = obtain(); await ready; return worker.fetch(url, init); });
  };
  const keyedInit = (key, init) => (known.isolatesByKey ? { ...init, anonOptions: { isolationKey: key } } : init);
  let groupOf;
  if (setup === "current") {
    if (known.isolatesByKey) {
      const replacing = new ReplacingWorker({ start: startWorker, callTimeoutMs: callMs, readyTimeoutMs: readyMs });
      groupOf = (key) => ({ fetch: (url, init) => replacing.fetch(url, keyedInit(key, init)) });
    } else {
      const pool = new WorkerPool({ start: startWorker, callTimeoutMs: callMs, readyTimeoutMs: readyMs, maxWorkers, spare, idleCloseMs: idleClose });
      groupOf = (key) => pool.group(key);
    }
  } else {
    if (setup !== "simple") throw new Error(`unknown setup ${setup}`);
    const one = known.isolatesByKey ? held() : null;
    const groups = new Map();
    groupOf = (key) => {
      if (one) return { fetch: (url, init) => one(url, keyedInit(key, init)) };
      if (!groups.has(key)) groups.set(key, { fetch: held() });
      return groups.get(key);
    };
  }
  const send = async (group, label, url, init) => {
    const id_ = `c${list.length}`;
    const c = { id: id_, group, label, sentAt: now(), worker: null, headAt: null, doneAt: null, status: null, error: null };
    calls.set(id_, c);
    list.push(c);
    try {
      const r = await groupOf(group).fetch(`${url}#${id_}`, init);
      c.headAt = now(); c.status = r.status;
      await r.arrayBuffer();
      c.doneAt = now();
    } catch (e) { c.error = described(e); c.doneAt = now(); }
  };
  let aspOrigin = asp;
  const json = { headers: { accept: "application/json" } };
  const burst = () => [
    send("public:asp", "assets-stats", `${aspOrigin}/all/public/assets-stats`, json),
    send("public:asp", "statistics", `${aspOrigin}/global/public/statistics`, json),
    ...Array.from({ length: rpcCalls }, () => send("public:rpc", "block", RPC[1], { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "eth_blockNumber", params: [] }) })),
    send("public:prices", "prices", `${asp}/global/public/token-prices`, json),
    ...Array.from({ length: extraGroups }, (_, i) => send(`extra:${i}`, "extra", `${asp}/global/public/token-prices`, json)),
  ];
  if (outageAt !== null) {
    setTimeout(() => { aspOrigin = "https://anon-rpc-bench-fault.invalid"; }, outageAt * 1000);
    setTimeout(() => { aspOrigin = asp; }, (outageAt + outageFor) * 1000);
  }
  const pending = [...burst()];
  for (let waited = gap; waited < seconds; waited += gap) {
    await new Promise((r) => setTimeout(r, gap * 1000));
    pending.push(...burst());
  }
  await Promise.all(pending);
  return { calls: list, workers: workers.map(({ onDied, ...w }) => w), log, endedAt: now() };
};
window.__run = (args) => {
  window.__state = { done: false };
  window.__sample(args).then((result) => { window.__state = { done: true, result }; }, (e) => { window.__state = { done: true, thrown: String(e?.stack ?? e).slice(0, 400) }; });
};
"#;

/// The app's check screen's result, once it has one.
pub const E2E_RESULT: &str = r#"(() => { const t = document.querySelector('[data-testid="anon-rpc-e2e-result"]')?.textContent; return t && t !== "running" ? t : null; })()"#;

/// The harness's stored records, by key as a size and a hash, its Web Locks, and
/// whether APYs show. The guard state lives in these records.
pub const STORAGE_SNAPSHOT: &str = r#"(async () => {
  const db = await new Promise((resolve, reject) => { const r = indexedDB.open("anon-rpc-harness"); r.onsuccess = () => resolve(r.result); r.onerror = () => reject(r.error); });
  const records = {};
  if (db.objectStoreNames.contains("kv")) {
    const store = db.transaction("kv").objectStore("kv");
    const all = (q) => new Promise((resolve, reject) => { q.onsuccess = () => resolve(q.result); q.onerror = () => reject(q.error); });
    const [keys, values] = await Promise.all([all(store.getAllKeys()), all(store.getAll())]);
    for (let i = 0; i < keys.length; i++) {
      const key = Array.isArray(keys[i]) ? keys[i].join("|") : String(keys[i]);
      if (!/guard/i.test(key)) continue;
      const v = values[i];
      const bytes = v instanceof Uint8Array ? v : new TextEncoder().encode(JSON.stringify(v));
      const hash = [...new Uint8Array(await crypto.subtle.digest("SHA-256", bytes))].slice(0, 8).map((b) => b.toString(16).padStart(2, "0")).join("");
      records[key] = `${bytes.byteLength}:${hash}`;
    }
  }
  db.close();
  const locks = navigator.locks ? await navigator.locks.query() : null;
  return { guards: records, held: locks?.held.map((l) => l.name) ?? null, pending: locks?.pending.map((l) => l.name) ?? null };
})()"#;

/// Counts WebAssembly instantiations in the top document, which should stay at
/// zero: a worker's own iframe and Web Worker have documents of their own.
pub const COUNT_HOST_WASM: &str = r#"if (window === window.top) { window.__hostWasm = 0; for (const name of ["instantiate", "instantiateStreaming", "compile", "compileStreaming"]) { const real = WebAssembly[name]; if (real) WebAssembly[name] = function (...args) { window.__hostWasm++; return real.apply(this, args); }; } }"#;

/// The page's last fetches and its frames, as text.
pub const RESOURCES: &str = r#"JSON.stringify({ frames: [...document.querySelectorAll('iframe')].map((f) => (f.src || 'srcdoc').slice(0, 80)), fetched: performance.getEntriesByType('resource').slice(-30).map((e) => `${e.name.slice(0, 90)} ${Math.round(e.duration)}ms ${e.responseStatus ?? ''}`) })"#;
