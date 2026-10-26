"use strict";
(() => {
  // src/test-worker.ts
  var KPS_ECHO_PREFIX = "kps+echo://";
  (async () => {
    const { log } = anonRpcWorker;
    log.info("test-worker starting");
    anonRpcWorker.signalReady();
    for (; ; ) {
      let call;
      try {
        call = await anonRpcWorker.acceptCall();
      } catch (e) {
        log.error("acceptCall failed:", e?.message ?? String(e));
        return;
      }
      if (call.kind !== "fetch") continue;
      call.respond(handleCall(call.url, call.requestInit));
    }
  })();
  async function handleCall(url, init) {
    const count = await bumpCallCount();
    const resp = await handleFetch(url, init);
    resp.headers.push(["x-anon-rpc-call-count", String(count)]);
    if (anonRpcWorker.config !== void 0) {
      resp.headers.push(["x-anon-rpc-config", JSON.stringify(anonRpcWorker.config)]);
    }
    if (init?.anonOptions !== void 0) {
      resp.headers.push(["x-anon-rpc-anon-options", JSON.stringify(init.anonOptions)]);
    }
    if (init?.custom !== void 0) {
      const { bytes, ...rest } = init.custom;
      const described = { ...rest, bytes: bytes instanceof Uint8Array ? `u8:${[...bytes].join(",")}` : typeof bytes };
      resp.headers.push(["x-anon-rpc-custom", JSON.stringify(described)]);
    }
    return resp;
  }
  async function bumpCallCount() {
    const { storage } = anonRpcWorker;
    const prev = await storage.get("stats/call-count");
    const count = (prev ? Number(new TextDecoder().decode(prev)) : 0) + 1;
    await storage.set("stats/call-count", new TextEncoder().encode(String(count)));
    return count;
  }
  async function handleFetch(url, init) {
    if (url.startsWith(KPS_ECHO_PREFIX)) {
      return kpsEcho(url.slice(KPS_ECHO_PREFIX.length), init);
    }
    return passthrough(url, init);
  }
  async function kpsEcho(addr, init) {
    anonRpcWorker.log.debug("routing over kps to", addr);
    const viaDial = init?.headers?.some(([k, v]) => k.toLowerCase() === "x-kps-via" && v === "dial");
    const headers = [["content-type", "application/octet-stream"]];
    let stream;
    let closeConn;
    if (viaDial) {
      const conn = await anonRpcWorker.kps.dial(addr);
      headers.push(["x-kps-remote", `${conn.remoteAddress.ip}:${conn.remoteAddress.port}`]);
      stream = await conn.openStream();
      closeConn = () => conn.close();
    } else {
      stream = await anonRpcWorker.kps.openStream(addr);
    }
    const body = await readAll(init?.body);
    const writer = stream.writable.getWriter();
    if (body.byteLength) await writer.write(body);
    await writer.close();
    const echoed = await readAll(stream.readable);
    await stream.close();
    await closeConn?.();
    return { status: 200, headers, body: echoed };
  }
  async function passthrough(url, init) {
    const resp = await fetch(url, await toFetchInit(init));
    const buf = new Uint8Array(await resp.arrayBuffer());
    const headers = [];
    resp.headers.forEach((v, k) => headers.push([k, v]));
    return { status: resp.status, headers, body: buf, url: resp.url };
  }
  async function toFetchInit(init) {
    if (!init) return void 0;
    const out = {};
    if (init.method) out.method = init.method;
    if (init.headers) out.headers = init.headers;
    if (init.body) {
      out.body = init.body instanceof ReadableStream ? await readAll(init.body) : init.body;
    }
    if (init.redirect) out.redirect = init.redirect;
    if (init.signal) out.signal = init.signal;
    return out;
  }
  async function readAll(body) {
    if (!body) return new Uint8Array(0);
    if (body instanceof Uint8Array) return body;
    const reader = body.getReader();
    const chunks = [];
    let total = 0;
    for (; ; ) {
      const { value, done } = await reader.read();
      if (done) break;
      if (value) {
        chunks.push(value);
        total += value.byteLength;
      }
    }
    const out = new Uint8Array(total);
    let off = 0;
    for (const c of chunks) {
      out.set(c, off);
      off += c.byteLength;
    }
    return out;
  }
})();
