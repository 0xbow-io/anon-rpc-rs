// The guest prelude, part 20: abort and timers. The parts are one script,
// joined in order by thread.rs; this one is not valid on its own.
  /* --- abort ------------------------------------------------------------- */

  // A small EventTarget-shaped AbortSignal. Workers use `signal.aborted`,
  // `addEventListener("abort")` and `throwIfAborted`; the full EventTarget
  // contract (capture, once, bubbling) is not part of that.
  class AbortSignal {
    constructor() {
      this.aborted = false;
      this.reason = undefined;
      this.onabort = null;
      Object.defineProperty(this, "_listeners", { value: [], enumerable: false });
    }
    addEventListener(type, fn) {
      if (type === "abort" && typeof fn === "function") this._listeners.push(fn);
    }
    removeEventListener(type, fn) {
      if (type !== "abort") return;
      const i = this._listeners.indexOf(fn);
      if (i >= 0) this._listeners.splice(i, 1);
    }
    throwIfAborted() {
      if (this.aborted) throw this.reason;
    }
    static abort(reason) {
      const c = new AbortController();
      c.abort(reason);
      return c.signal;
    }
    static timeout(ms) {
      const c = new AbortController();
      setTimeout(() => c.abort(codedError("timeout", "The operation was aborted due to timeout")), ms);
      return c.signal;
    }
  }

  class AbortController {
    constructor() {
      Object.defineProperty(this, "signal", { value: new AbortSignal(), enumerable: true });
    }
    abort(reason) {
      const s = this.signal;
      if (s.aborted) return;
      s.aborted = true;
      if (reason === undefined) {
        const e = new Error("The operation was aborted.");
        e.name = "AbortError";
        reason = e;
      }
      s.reason = reason;
      const evt = { type: "abort", target: s };
      for (const fn of [s.onabort, ...s._listeners]) {
        // A listener that throws is reported, and does not stop the others.
        if (typeof fn === "function") guarded(() => fn.call(s, evt));
      }
    }
  }

  /**
   * Fails the worker with `e`, as a browser reports an uncaught error from a
   * callback (§5). A callback run in a promise reaction needs this: the
   * reaction would otherwise swallow its throw.
   */
  function reportError(e) {
    const message = e !== null && typeof e === "object" ? `${e.name}: ${e.message}` : String(e);
    post("worker.error", { message });
  }

  function guarded(run) {
    try {
      run();
    } catch (e) {
      reportError(e);
    }
  }

  /* --- timers ------------------------------------------------------------ */

  // The isolate has no clock of its own to wait on, so a timer is a host
  // request that resolves late. `Date.now()` works without help (QuickJS reads
  // it through its own host binding), so only the *waiting* needs bridging.
  let nextTimer = 1;
  const liveTimers = new Set();

  function setTimeout_(fn, ms, ...args) {
    if (typeof fn !== "function") throw new TypeError("setTimeout: callback is not a function");
    const id = nextTimer++;
    liveTimers.add(id);
    askValue("timer", { id, ms: Math.max(0, Number(ms) || 0) }).then(
      () => {
        if (!liveTimers.delete(id)) return; // cleared while pending
        guarded(() => fn(...args));
      },
      () => void liveTimers.delete(id),
    );
    return id;
  }

  function clearTimeout_(id) {
    if (liveTimers.delete(id)) post("timer.cancel", { id });
  }

  // setInterval is setTimeout that re-arms, so that a cleared interval stops
  // re-arming rather than accumulating host timers.
  function setInterval_(fn, ms, ...args) {
    const id = nextTimer++;
    liveTimers.add(id);
    const tick = () => {
      if (!liveTimers.has(id)) return;
      askValue("timer", { id, ms: Math.max(0, Number(ms) || 0) }).then(() => {
        if (!liveTimers.has(id)) return;
        guarded(() => fn(...args));
        tick();
      }, noop);
    };
    tick();
    return id;
  }

  const noop = () => {};

