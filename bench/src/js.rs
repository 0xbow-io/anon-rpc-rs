//! JavaScript that has to run inside a page.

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
