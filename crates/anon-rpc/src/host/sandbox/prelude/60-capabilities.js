// The guest prelude, part 60: the §7 capability API. The parts are one script,
// joined in order by thread.rs; this one is not valid on its own.
  /* --- §7 capability API -------------------------------------------------- */

  // §10 and §11 are host requests. A host that does not implement one answers
  // `unsupported` (§12), so the capability is present and fails with a
  // documented error rather than missing: a worker may assume a spec-mandated
  // capability exists.
  let nextSeq = 1;

  /**
   * Register `signal` for an abortable host request: its abort asks the host
   * to end the request, which then rejects it, unless it already settled.
   */
  function abortable(signal) {
    const seq = nextSeq++;
    if (signal) {
      if (signal.aborted) throw signal.reason;
      signal.addEventListener("abort", () => post("kps.abort", { seq }));
    }
    return seq;
  }

  /** A §12 reason the host can carry on the wire. */
  const reasonOf = (r) =>
    r && typeof r === "object"
      ? {
          code: typeof r.code === "string" ? r.code : undefined,
          message: typeof r.message === "string" ? r.message : undefined,
        }
      : undefined;

  function makeStream(stream) {
    const done = () => {};
    return {
      readable: hostStream("kps.read", { stream }, (reason) =>
        askValue("kps.cancelRead", { stream, reason: reasonOf(reason) }).then(done),
      ),
      writable: new WritableStream({
        write: (chunk) => ask("kps.write", { stream }, exact(toBytes(chunk))).then(done),
        close: () => askValue("kps.closeWrite", { stream }).then(done),
        abort: (reason) => askValue("kps.resetWrite", { stream, reason: reasonOf(reason) }).then(done),
      }),
      closeWrite: () => askValue("kps.closeWrite", { stream }).then(done),
      cancelRead: (reason) => askValue("kps.cancelRead", { stream, reason: reasonOf(reason) }).then(done),
      resetWrite: (reason) => askValue("kps.resetWrite", { stream, reason: reasonOf(reason) }).then(done),
      close: (reason) => askValue("kps.closeStream", { stream, reason: reasonOf(reason) }).then(done),
      closed: askValue("kps.streamClosed", { stream }),
    };
  }

  function makeConn(conn, remoteAddress) {
    return {
      remoteAddress,
      async openStream(opts) {
        const seq = abortable(opts && opts.signal);
        return makeStream((await askValue("kps.open", { conn, seq })).stream);
      },
      async acceptStream(opts) {
        const seq = abortable(opts && opts.signal);
        return makeStream((await askValue("kps.accept", { conn, seq })).stream);
      },
      async sendDatagram(data, opts) {
        if (opts && opts.signal && opts.signal.aborted) throw opts.signal.reason;
        await ask("kps.send", { conn }, exact(toBytes(data)));
      },
      async receiveDatagram(opts) {
        const seq = abortable(opts && opts.signal);
        return (await ask("kps.receive", { conn, seq })).bytes || new Uint8Array(0);
      },
      async close(reason) {
        await askValue("kps.close", { conn, reason: reasonOf(reason) });
      },
      closed: askValue("kps.closed", { conn }),
    };
  }

  const kps = {
    async dial(addr, opts) {
      const seq = abortable(opts && opts.signal);
      const v = await askValue("kps.dial", { addr: String(addr), seq });
      return makeConn(v.conn, v.remoteAddress);
    },
    async openStream(addr, opts) {
      const seq = abortable(opts && opts.signal);
      return makeStream((await askValue("kps.openStream", { addr: String(addr), seq })).stream);
    },
  };

  const prefixOf = (opts) => (opts && opts.prefix !== undefined ? String(opts.prefix) : "");
  const storage = {
    async get(key) {
      const r = await ask("storage.get", { key: String(key) });
      return r.value && r.value.found ? r.bytes || new Uint8Array(0) : undefined;
    },
    async set(key, value) {
      if (!(value instanceof Uint8Array)) throw new TypeError("storage.set: value must be a Uint8Array");
      await ask("storage.set", { key: String(key) }, exact(value));
    },
    async delete(key) {
      await ask("storage.delete", { key: String(key) });
    },
    async has(key) {
      return !!(await askValue("storage.has", { key: String(key) })).has;
    },
    list(opts) {
      const prefix = prefixOf(opts);
      return {
        async *[Symbol.asyncIterator]() {
          let after;
          for (;;) {
            const page = await askValue("storage.list", { prefix, after });
            for (const key of page.keys) yield key;
            if (!page.more || !page.keys.length) return;
            after = page.keys[page.keys.length - 1];
          }
        },
      };
    },
    async clear(opts) {
      await ask("storage.clear", { prefix: prefixOf(opts) });
    },
  };

  /**
   * A granted `fetch`. Under this isolation strategy `fetch` is a CAPABILITY,
   * not a platform fact: a bare isolate has none, and the host installs this
   * only when it chose to. That is the substantive difference from the browser
   * harness and from the vm-based one, where `fetch` was ambient and the best
   * we could do was confine what it reached.
   *
   * A stream body is sent chunk by chunk with `fetch.write` and ended with
   * `fetch.end`. A host that answers with `body: "stream"` streams the
   * response through `fetch.read`; otherwise its bytes are the whole body.
   */
  let nextFetch = 1;

  function makeFetch() {
    return async function fetch(input, init) {
      const url = typeof input === "string" ? input : String(input && input.url ? input.url : input);
      const i = init || {};
      const headers =
        i.headers instanceof Headers
          ? i.headers.toList()
          : Array.isArray(i.headers)
            ? i.headers.map(([k, v]) => [String(k).toLowerCase(), String(v)])
            : i.headers
              ? Object.keys(i.headers).map((k) => [k.toLowerCase(), String(i.headers[k])])
              : [];
      const signal = i.signal;
      if (signal && signal.aborted) throw signal.reason;

      const id = nextFetch++;
      const streamed = i.body !== undefined && i.body !== null && typeof i.body.getReader === "function";
      const bytes = streamed || i.body === undefined || i.body === null ? undefined : toBytes(i.body);
      if (signal) signal.addEventListener("abort", () => post("fetch.abort", { id }));

      const head = ask(
        "fetch",
        { id, url, method: i.method || "GET", headers, redirect: i.redirect, body: streamed ? "stream" : undefined },
        bytes && bytes.length ? exact(bytes) : null,
      );
      if (streamed) {
        pump(i.body, "fetch.write", { id }).then(
          () => post("fetch.end", { id }),
          () => post("fetch.abort", { id }),
        );
      }
      let r;
      try {
        r = await head;
      } catch (e) {
        throw signal && signal.aborted ? signal.reason : e;
      }
      const body =
        r.value.body === "stream"
          ? hostStream("fetch.read", { id }, () => post("fetch.cancel", { id }))
          : r.bytes || new Uint8Array(0);
      return new Response(body, {
        status: r.value.status,
        statusText: r.value.statusText,
        headers: new Headers(r.value.headers),
        url: r.value.url,
      });
    };
  }

  let failed = false;
  let readied = false;
  let nextInboundSeq = 1;
  const inFlight = new Map();

  const anonRpcWorker = {
    config: capabilities.config,
    kps,
    storage,
    log: {
      debug: logAt("debug"),
      info: logAt("info"),
      warn: logAt("warn"),
      error: logAt("error"),
    },

    signalReady() {
      if (failed || readied) return; // §7: failure is final
      readied = true;
      post("worker.ready");
    },

    signalFailed(reason) {
      if (failed) return;
      failed = true;
      post("worker.failed", reason ? { code: reason.code, message: reason.message } : null);
    },

    async acceptCall(opts) {
      const signal = opts && opts.signal;
      const seq = nextInboundSeq++;
      if (signal) {
        if (signal.aborted) throw signal.reason;
        signal.addEventListener("abort", () => post("call.accept.abort", { seq }));
      }
      // `ask`, not `askValue`: an inbound request BODY arrives in the bytes
      // slot alongside the JSON, and dropping it silently turns every POST
      // into an empty one.
      const reply = await ask("call.accept", { seq });
      const accepted = reply.value;

      // The host cannot send an AbortSignal — nothing but JSON and bytes
      // crosses — so it sends an abort EVENT and the signal is synthesised on
      // this side, which is what §9 requires the worker to receive.
      const ac = new AbortController();
      inFlight.set(accepted.id, ac);

      // §9.1: forwarded entries sit beside the modeled fields, under their own
      // keys (the host never forwards a modeled one). Spread defines rather
      // than assigns, so a forwarded "__proto__" stays an own key.
      const { forwarded, ...modeled } = accepted.requestInit || {};
      const requestInit = { ...(forwarded ? decodePlain(forwarded) : {}), ...modeled, signal: ac.signal };
      if (accepted.body === "stream") requestInit.body = hostStream("call.read", { id: accepted.id });
      else if (reply.bytes && reply.bytes.length) requestInit.body = reply.bytes;

      let responded = false;
      return {
        kind: "fetch",
        url: accepted.url,
        requestInit,
        respond(response) {
          // §8: at most once.
          if (responded) throw new Error("respond() was already called for this call");
          responded = true;
          // §8: respond takes a value or a promise and the worker need not
          // await it, so the settling is handled here. A stream body is sent
          // chunk by chunk, and the call stays in flight until it ends.
          const id = accepted.id;
          Promise.resolve(response).then(
            async (r) => {
              const head = {
                id,
                status: r.status,
                headers: r.headers instanceof Headers ? r.headers.toList() : r.headers || [],
                url: r.url,
              };
              try {
                const body = r && r.body;
                if (body && typeof body.getReader === "function") {
                  post("call.respond", Object.assign(head, { body: "stream" }));
                  await pump(body, "call.write", { id });
                  post("call.end", { id });
                } else {
                  const bytes = await readAllBody(body);
                  post("call.respond", head, bytes.length ? exact(bytes) : null);
                }
              } catch (e) {
                post("call.fail", { id, error: errToWire(e) });
              } finally {
                inFlight.delete(id);
              }
            },
            (e) => {
              inFlight.delete(id);
              post("call.fail", { id, error: errToWire(e) });
            },
          );
        },
      };
    },
  };

  // The properties a failed call's details never set on an error, since the
  // error has them; `generate --check` holds this list to the catalog's.
  const RESERVED_DETAIL_KEYS = new Set(["name", "message", "code", "stack"]);

  // A failed call's error for the host (§8): its name, message and string
  // code, and as details every other own enumerable property whose value is
  // plain (§9.4). A property that is not plain is left out.
  function errToWire(e) {
    const wire =
      e instanceof Error
        ? { name: e.name, message: e.message, code: typeof e.code === "string" ? e.code : undefined }
        : { name: "Error", message: String(e) };
    if (e === null || typeof e !== "object") return wire;
    const details = ["o"];
    for (const key of Object.keys(e)) {
      if (RESERVED_DETAIL_KEYS.has(key)) continue;
      try {
        details.push(key, encodePlain(e[key]));
      } catch {
        // Not plain, or a getter that threw: diagnostics, so leave it out.
      }
    }
    if (details.length > 1) wire.details = details;
    return wire;
  }

  // The host's abort for an accepted call becomes a real signal in here.
  globalThis.__onCallAbort = (id) => {
    const ac = inFlight.get(id);
    if (ac) {
      ac.abort();
      inFlight.delete(id);
    }
  };

