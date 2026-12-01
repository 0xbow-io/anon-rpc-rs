// The guest prelude, part 50: crypto and the console. The parts are one script,
// joined in order by thread.rs; this one is not valid on its own.
  /* --- crypto ------------------------------------------------------------ */

  // Entropy is authority-free but cannot be manufactured inside the isolate,
  // so it is bridged — synchronously, because getRandomValues is synchronous
  // and an anonymizing client needs it for nonces and key material.
  const cryptoObj = {
    getRandomValues(view) {
      if (!ArrayBuffer.isView(view)) throw new TypeError("getRandomValues: not a TypedArray");
      // Web Crypto's limit, which is also the most hostRandom returns.
      if (view.byteLength > 65536) {
        const e = new Error("getRandomValues: more than 65536 bytes requested");
        e.name = "QuotaExceededError";
        throw e;
      }
      const bytes = new Uint8Array(hostRandom(view.byteLength));
      new Uint8Array(view.buffer, view.byteOffset, view.byteLength).set(bytes);
      return view;
    },
    randomUUID() {
      const b = new Uint8Array(hostRandom(16));
      b[6] = (b[6] & 0x0f) | 0x40;
      b[8] = (b[8] & 0x3f) | 0x80;
      const h = [...b].map((x) => x.toString(16).padStart(2, "0")).join("");
      return `${h.slice(0, 8)}-${h.slice(8, 12)}-${h.slice(12, 16)}-${h.slice(16, 20)}-${h.slice(20)}`;
    },
    // Deliberately absent rather than faked: SubtleCrypto is a large surface
    // and a worker needs to feature-detect it, not get a stub that lies. A
    // future version bridges it; see README.
    subtle: undefined,
  };

  /* --- console → §13 log ------------------------------------------------- */

  // §13: arguments are snapshotted here, at call time, into the LogArg shape:
  // strings, finite numbers, booleans, null and arrays cross as JSON;
  // `undefined`, other numbers, Uint8Arrays (as a range of the event's bytes)
  // and objects (as ordered entries) as tagged objects. Anything else becomes
  // a string, so nothing with a getter or a toJSON runs on the host's thread.
  const fmt = (v) => {
    if (typeof v === "bigint") return `${v}n`;
    if (typeof v === "function") return `[Function: ${v.name || "anonymous"}]`;
    if (typeof v === "symbol") return v.toString();
    if (v instanceof Error) return `${v.name}: ${v.message}`;
    return String(v);
  };

  function snapshot(args) {
    const chunks = [];
    let length = 0;
    const seen = new Set();
    const snap = (v, depth) => {
      if (v === undefined) return { undefined: true };
      if (v === null || typeof v === "string" || typeof v === "boolean") return v;
      if (typeof v === "number") return Number.isFinite(v) ? v : { number: String(v) };
      if (typeof v !== "object" || v instanceof Error) return fmt(v);
      if (v instanceof Uint8Array) {
        chunks.push(v.slice());
        const range = [length, v.length];
        length += v.length;
        return { bytes: range };
      }
      if (seen.has(v)) return "[Circular]";
      if (depth > 16) return "[...]";
      seen.add(v);
      try {
        if (Array.isArray(v)) return v.map((x) => snap(x, depth + 1));
        return { object: Object.keys(v).map((k) => [k, snap(v[k], depth + 1)]) };
      } catch {
        return "[unprintable]";
      } finally {
        seen.delete(v);
      }
    };
    const encoded = args.map((a) => snap(a, 0));
    const bytes = new Uint8Array(length);
    let at = 0;
    for (const c of chunks) {
      bytes.set(c, at);
      at += c.length;
    }
    return { encoded, bytes: length ? bytes.buffer : null };
  }

  const logAt = (level) => (...args) => {
    const { encoded, bytes } = snapshot(args);
    post("log", { level, args: encoded }, bytes);
  };
  const consoleObj = {
    log: logAt("info"),
    info: logAt("info"),
    debug: logAt("debug"),
    warn: logAt("warn"),
    error: logAt("error"),
    trace: logAt("debug"),
  };

