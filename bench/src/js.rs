//! JavaScript that has to run inside a page.

/// Counts WebAssembly instantiations in the top document, which should stay at
/// zero: a worker's own iframe and Web Worker have documents of their own.
pub const COUNT_HOST_WASM: &str = r#"if (window === window.top) { window.__hostWasm = 0; for (const name of ["instantiate", "instantiateStreaming", "compile", "compileStreaming"]) { const real = WebAssembly[name]; if (real) WebAssembly[name] = function (...args) { window.__hostWasm++; return real.apply(this, args); }; } }"#;

/// The page's last fetches and its frames, as text.
pub const RESOURCES: &str = r#"JSON.stringify({ frames: [...document.querySelectorAll('iframe')].map((f) => (f.src || 'srcdoc').slice(0, 80)), fetched: performance.getEntriesByType('resource').slice(-30).map((e) => `${e.name.slice(0, 90)} ${Math.round(e.duration)}ms ${e.responseStatus ?? ''}`) })"#;
