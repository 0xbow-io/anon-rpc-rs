// The guest prelude, part 30: streams. The parts are one script,
// joined in order by thread.rs; this one is not valid on its own.
  /* --- streams ----------------------------------------------------------- */

  // A pull-based ReadableStream: enough for §9 bodies and §10 streams.
  // Deliberately NOT the full standard — no tee, no pipeThrough,
  // no BYOB — because those are not what crosses an anon-rpc boundary, and a
  // half-correct full implementation is worse than a correct small one.
  class ReadableStream {
    constructor(source = {}, _strategy) {
      const self = this;
      Object.defineProperty(this, "_s", {
        enumerable: false,
        value: {
          source,
          queue: [],
          closed: false,
          errored: undefined,
          locked: false,
          pullPending: false,
          waiters: [],
        },
      });
      const controller = {
        enqueue(chunk) {
          const s = self._s;
          if (s.closed) throw new TypeError("stream is closed");
          s.queue.push(chunk);
          s.waiters.shift()?.();
        },
        close() {
          const s = self._s;
          s.closed = true;
          while (s.waiters.length) s.waiters.shift()();
        },
        error(e) {
          const s = self._s;
          s.errored = e;
          while (s.waiters.length) s.waiters.shift()();
        },
        get desiredSize() {
          return Math.max(0, 1 - self._s.queue.length);
        },
      };
      Object.defineProperty(this, "_controller", { value: controller, enumerable: false });
      if (typeof source.start === "function") {
        try {
          Promise.resolve(source.start(controller)).catch((e) => controller.error(e));
        } catch (e) {
          controller.error(e);
        }
      }
    }

    get locked() {
      return this._s.locked;
    }

    getReader() {
      const s = this._s;
      if (s.locked) throw new TypeError("ReadableStream is already locked");
      s.locked = true;
      const stream = this;
      return {
        async read() {
          for (;;) {
            if (s.errored !== undefined) throw s.errored;
            if (s.queue.length) return { value: s.queue.shift(), done: false };
            if (s.closed) return { value: undefined, done: true };
            // Ask the source for more, then park until something arrives.
            if (typeof s.source.pull === "function" && !s.pullPending) {
              s.pullPending = true;
              try {
                await s.source.pull(stream._controller);
              } catch (e) {
                s.errored = e;
              } finally {
                s.pullPending = false;
              }
              continue;
            }
            await new Promise((res) => s.waiters.push(res));
          }
        },
        async cancel(reason) {
          s.closed = true;
          s.queue.length = 0;
          if (typeof s.source.cancel === "function") await s.source.cancel(reason);
        },
        releaseLock() {
          s.locked = false;
        },
        get closed() {
          return Promise.resolve();
        },
      };
    }

    async cancel(reason) {
      const r = this.getReader();
      await r.cancel(reason);
      r.releaseLock();
    }

    // `for await (const chunk of stream)` is how most worker code reads one.
    [Symbol.asyncIterator]() {
      const reader = this.getReader();
      return {
        async next() {
          const r = await reader.read();
          if (r.done) reader.releaseLock();
          return r;
        },
        async return() {
          await reader.cancel();
          reader.releaseLock();
          return { done: true, value: undefined };
        },
        [Symbol.asyncIterator]() {
          return this;
        },
      };
    }
  }

  class WritableStream {
    constructor(sink = {}, _strategy) {
      Object.defineProperty(this, "_sink", { value: sink, enumerable: false });
      Object.defineProperty(this, "_state", { value: { locked: false }, enumerable: false });
    }
    get locked() {
      return this._state.locked;
    }
    getWriter() {
      if (this._state.locked) throw new TypeError("WritableStream is already locked");
      this._state.locked = true;
      const sink = this._sink;
      const state = this._state;
      const controller = { error: noop, signal: new AbortController().signal };
      return {
        async write(chunk) {
          if (typeof sink.write === "function") await sink.write(chunk, controller);
        },
        async close() {
          if (typeof sink.close === "function") await sink.close();
        },
        async abort(reason) {
          if (typeof sink.abort === "function") await sink.abort(reason);
        },
        releaseLock() {
          state.locked = false;
        },
        get desiredSize() {
          return 1;
        },
        get ready() {
          return Promise.resolve();
        },
        get closed() {
          return Promise.resolve();
        },
      };
    }
  }

  /** Drain any §9 byte body to a single Uint8Array. */
  async function readAllBody(body) {
    if (body === undefined || body === null) return new Uint8Array(0);
    if (body instanceof Uint8Array) return body;
    if (body instanceof ArrayBuffer) return new Uint8Array(body);
    if (typeof body === "string") return new TextEncoder().encode(body);
    if (typeof body.getReader !== "function") {
      throw new TypeError("body is neither bytes nor a ReadableStream");
    }
    const chunks = [];
    let total = 0;
    const reader = body.getReader();
    for (;;) {
      const { value, done } = await reader.read();
      if (done) break;
      if (value) {
        const u = value instanceof Uint8Array ? value : new Uint8Array(value);
        chunks.push(u);
        total += u.length;
      }
    }
    const out = new Uint8Array(total);
    let off = 0;
    for (const c of chunks) {
      out.set(c, off);
      off += c.length;
    }
    return out;
  }

  /** Any §9 byte value other than a stream, as a Uint8Array. */
  function toBytes(body) {
    if (body instanceof Uint8Array) return body;
    if (body instanceof ArrayBuffer) return new Uint8Array(body);
    if (ArrayBuffer.isView(body)) return new Uint8Array(body.buffer, body.byteOffset, body.byteLength);
    if (typeof body === "string") return new TextEncoder().encode(body);
    throw new TypeError("body is neither bytes nor a ReadableStream");
  }

  /** Exactly these bytes as a standalone ArrayBuffer, which is what crosses. */
  const exact = (bytes) => bytes.slice().buffer;

  /**
   * A ReadableStream whose chunks the host answers `method` with, until it
   * answers `{done: true}`. `onEnd` runs once the host ends or fails it.
   */
  function hostStream(method, args, onCancel, onEnd) {
    return new ReadableStream({
      async pull(c) {
        const r = await ask(method, args).catch((e) => {
          if (onEnd) onEnd();
          throw e;
        });
        if (r.value && r.value.done) {
          c.close();
          if (onEnd) onEnd();
        } else if (r.bytes && r.bytes.length) c.enqueue(r.bytes);
      },
      cancel(reason) {
        if (onCancel) return onCancel(reason);
      },
    });
  }

  /** Send each chunk of `stream` with `method`, awaiting the host for each. */
  async function pump(stream, method, args) {
    const reader = stream.getReader();
    for (;;) {
      const { value, done } = await reader.read();
      if (done) return;
      if (value && value.length) await ask(method, args, exact(toBytes(value)));
    }
  }

