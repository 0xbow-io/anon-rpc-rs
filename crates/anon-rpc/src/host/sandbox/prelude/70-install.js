// The guest prelude, part 70: installing the platform. The parts are one script,
// joined in order by thread.rs; this one is not valid on its own.
  /* --- install ------------------------------------------------------------ */

  def("TextEncoder", TextEncoder);
  def("TextDecoder", TextDecoder);
  def("AbortController", AbortController);
  def("AbortSignal", AbortSignal);
  def("ReadableStream", ReadableStream);
  def("WritableStream", WritableStream);
  def("Headers", Headers);
  def("Response", Response);
  def("URL", URL);
  def("URLSearchParams", URLSearchParams);
  def("crypto", cryptoObj);
  def("console", consoleObj);
  def("setTimeout", setTimeout_);
  def("clearTimeout", clearTimeout_);
  def("setInterval", setInterval_);
  def("clearInterval", clearTimeout_);
  def("queueMicrotask", (fn) => void Promise.resolve().then(() => guarded(fn)));
  def("reportError", reportError);
  def("structuredClone", (v) => deepClone(v, new Map()));
  if (capabilities.fetch) def("fetch", makeFetch());
  def("anonRpcWorker", anonRpcWorker);

  function deepClone(v, seen) {
    if (v === null || typeof v !== "object") return v;
    if (seen.has(v)) return seen.get(v);
    let out;
    if (v instanceof Uint8Array) out = v.slice();
    else if (v instanceof ArrayBuffer) out = v.slice(0);
    else if (v instanceof Date) out = new Date(v.getTime());
    else if (Array.isArray(v)) {
      out = [];
      seen.set(v, out);
      for (const x of v) out.push(deepClone(x, seen));
      return out;
    } else if (v instanceof Map) {
      out = new Map();
      seen.set(v, out);
      for (const [k, x] of v) out.set(deepClone(k, seen), deepClone(x, seen));
      return out;
    } else if (v instanceof Set) {
      out = new Set();
      seen.set(v, out);
      for (const x of v) out.add(deepClone(x, seen));
      return out;
    } else {
      out = {};
      seen.set(v, out);
      // Defined, not assigned, so a `__proto__` key stays an own property.
      for (const k of Object.keys(v)) {
        Object.defineProperty(out, k, {
          value: deepClone(v[k], seen),
          writable: true,
          enumerable: true,
          configurable: true,
        });
      }
      return out;
    }
    seen.set(v, out);
    return out;
  }
})(
  globalThis.__host_send,
  globalThis.__host_request,
  globalThis.__host_random,
  globalThis.__host_url,
  globalThis.__host_capabilities,
);
