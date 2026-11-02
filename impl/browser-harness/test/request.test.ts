import { test } from "node:test";
import assert from "node:assert/strict";
import { normalizeRequest } from "../src/host/request.js";

const dec = new TextDecoder();

async function drain(body: Uint8Array | ReadableStream<Uint8Array> | undefined): Promise<string> {
  if (!body) return "";
  if (body instanceof Uint8Array) return dec.decode(body);
  return dec.decode(new Uint8Array(await new Response(body).arrayBuffer()));
}

test("bare string URL carries only the empty user-agent", async () => {
  const n = await normalizeRequest("http://x.test/a");
  assert.equal(n.url, "http://x.test/a");
  assert.deepEqual(n.requestInit, { headers: [["user-agent", ""]] });
  assert.equal(n.signal, undefined);
});

test("a host's user-agent, in any case, becomes one empty user-agent after the other headers", async () => {
  const n = await normalizeRequest("http://x.test/", {
    headers: [
      ["x-first", "1"],
      ["User-Agent", "host/1.0"],
      ["x-last", "2"],
    ],
  });
  assert.deepEqual(n.requestInit?.headers, [
    ["x-first", "1"],
    ["x-last", "2"],
    ["user-agent", ""],
  ]);
});

test("URL object input", async () => {
  const n = await normalizeRequest(new URL("http://x.test/b?q=1"));
  assert.equal(n.url, "http://x.test/b?q=1");
});

test("init with method/headers/string body", async () => {
  const n = await normalizeRequest("http://x.test/", {
    method: "POST",
    headers: { "x-a": "1" },
    body: "hello",
  });
  assert.equal(n.requestInit?.method, "POST");
  assert.deepEqual(n.requestInit?.headers, [
    ["content-type", "text/plain;charset=UTF-8"],
    ["x-a", "1"],
    ["user-agent", ""],
  ]);
  assert.ok(n.requestInit?.body instanceof Uint8Array);
  assert.equal(await drain(n.requestInit?.body), "hello");
  assert.equal(n.requestInit?.hasSignal, undefined);
});

test("tuple headers become strings, and one that cannot fails the request", async () => {
  const n = await normalizeRequest("http://x.test/", { headers: [[123, 4], ["x-a", true]] as unknown as HeadersInit });
  assert.deepEqual(n.requestInit?.headers, [["123", "4"], ["x-a", "true"], ["user-agent", ""]]);
  const unconvertible = { toString: null, valueOf: null };
  await assert.rejects(normalizeRequest("http://x.test/", { headers: [["x-a", unconvertible]] as unknown as HeadersInit }), TypeError);
});

test("init signal is surfaced and flagged", async () => {
  const ac = new AbortController();
  const n = await normalizeRequest("http://x.test/", { signal: ac.signal });
  assert.equal(n.signal, ac.signal);
  assert.equal(n.requestInit?.hasSignal, true);
});

test("ReadableStream body is passed through for the relay, not buffered or transferred", async () => {
  const stream = new Blob(["streamed"]).stream();
  const n = await normalizeRequest("http://x.test/", { method: "POST", body: stream });
  assert.equal(n.requestInit?.body, stream);
  assert.deepEqual(n.transfer, []);
});

test("buffered URLSearchParams body keeps its derived content-type", async () => {
  const n = await normalizeRequest("http://x.test/", {
    method: "POST",
    body: new URLSearchParams({ a: "1", b: "2" }),
  });
  const ct = n.requestInit?.headers?.find(([k]) => k === "content-type")?.[1];
  assert.match(ct ?? "", /application\/x-www-form-urlencoded/);
  assert.equal(await drain(n.requestInit?.body), "a=1&b=2");
});

test("buffered FormData body keeps its multipart boundary content-type", async () => {
  const fd = new FormData();
  fd.append("field", "value");
  const n = await normalizeRequest("http://x.test/", { method: "POST", body: fd });
  const ct = n.requestInit?.headers?.find(([k]) => k === "content-type")?.[1];
  assert.match(ct ?? "", /multipart\/form-data; boundary=/);
});

test("caller-set content-type is not overridden by the derived one", async () => {
  const n = await normalizeRequest("http://x.test/", {
    method: "POST",
    headers: { "Content-Type": "text/custom" },
    body: new URLSearchParams({ a: "1" }),
  });
  const cts = n.requestInit?.headers?.filter(([k]) => k.toLowerCase() === "content-type");
  assert.deepEqual(cts, [["content-type", "text/custom"]]);
});

test("fresh buffers are transferred; caller-owned bytes are copied at call time", async () => {
  const fromString = await normalizeRequest("http://x.test/", { method: "POST", body: "abc" });
  assert.ok(
    fromString.transfer?.includes((fromString.requestInit?.body as Uint8Array).buffer as ArrayBuffer),
    "string-derived body buffer should be in the transfer list",
  );

  const backing = new Uint8Array([0, 1, 2, 3]);
  for (const mine of [backing.subarray(1), Buffer.from(new Uint8Array([1, 2, 3]).buffer), new Uint8Array([1, 2, 3]).buffer]) {
    const pending = normalizeRequest("http://x.test/", { method: "POST", body: mine });
    new Uint8Array(mine instanceof ArrayBuffer ? mine : mine.buffer).fill(9);
    const fromBytes = await pending;
    const body = fromBytes.requestInit?.body as Uint8Array;
    assert.deepEqual(fromBytes.transfer, [body.buffer], "only the copy is transferred, never the caller's buffer");
    assert.deepEqual([...body], [1, 2, 3]);
  }
});

test("Request input carries method/headers/body/signal (§5 typeof fetch)", async () => {
  const req = new Request("http://x.test/req", {
    method: "POST",
    headers: { "x-b": "2" },
    body: "req-body",
  });
  const n = await normalizeRequest(req);
  assert.equal(n.url, "http://x.test/req");
  assert.equal(n.requestInit?.method, "POST");
  assert.ok(n.requestInit?.headers?.some(([k, v]) => k === "x-b" && v === "2"));
  assert.equal(n.requestInit?.hasSignal, true);
  assert.equal(n.signal, req.signal);
  // Request bodies are streams: kept as one for the relay, not transferred.
  assert.ok(n.requestInit?.body instanceof ReadableStream);
  assert.deepEqual(n.transfer, []);
  assert.equal(await drain(n.requestInit?.body), "req-body");
});

test("a Request body reaches the wire where the engine has no Request.body (Firefox)", async () => {
  const withoutStream = (req: Request) => Object.defineProperty(req, "body", { value: undefined });
  const post = withoutStream(new Request("http://x.test/req", { method: "POST", body: "req-body" }));
  const n = await normalizeRequest(post);
  assert.ok(n.requestInit?.body instanceof Uint8Array);
  assert.equal(new TextDecoder().decode(n.requestInit?.body as Uint8Array), "req-body");
  assert.equal(n.transfer?.length, 1);
  const get = await normalizeRequest(withoutStream(new Request("http://x.test/req")));
  assert.equal(get.requestInit?.body, undefined);
  const empty = await normalizeRequest(withoutStream(new Request("http://x.test/req", { method: "POST" })));
  assert.equal(empty.requestInit?.body, undefined);
});

test("a body already read or locked is refused before the call is queued", async () => {
  const read = new Request("http://x.test/req", { method: "POST", body: "once" });
  await read.text();
  await assert.rejects(normalizeRequest(read), TypeError);
  // A replacement body, even an empty one, is what is sent instead.
  const replaced = await normalizeRequest(read, { body: "" });
  assert.equal(replaced.requestInit?.method, "POST");
  const streamed = new Blob(["again"]).stream();
  const restreamed = await normalizeRequest(read, { body: streamed });
  assert.equal(restreamed.requestInit?.body, streamed);
  const locked = new ReadableStream<Uint8Array>();
  locked.getReader();
  await assert.rejects(normalizeRequest("http://x.test/", { method: "POST", body: locked }), TypeError);
});

test("init overrides a Request input's fields", async () => {
  const req = new Request("http://x.test/req", { method: "POST", body: "orig" });
  const n = await normalizeRequest(req, { method: "PUT", body: "override" });
  assert.equal(n.requestInit?.method, "PUT");
  assert.equal(await drain(n.requestInit?.body), "override");
});

test("init entries §9.1 does not model are forwarded as plain values", async () => {
  const anonOptions = { isolationKey: "k1" };
  const n = await normalizeRequest("http://x.test/", {
    method: "POST",
    cache: "no-store",
    anonOptions,
    custom: { bytes: new Uint8Array([1]), missing: undefined },
  } as RequestInit);
  assert.deepEqual(n.requestInit?.forwarded, {
    cache: "no-store",
    anonOptions: { isolationKey: "k1" },
    custom: { bytes: new Uint8Array([1]), missing: undefined },
  });
  assert.notEqual(n.requestInit?.forwarded?.anonOptions, anonOptions, "copied, not shared");
  assert.equal(n.requestInit?.method, "POST");
  assert.ok(!("method" in (n.requestInit?.forwarded ?? {})), "modeled fields are not forwarded");
});

test("an init with no forwarded entries carries none", async () => {
  const n = await normalizeRequest("http://x.test/", { method: "GET" });
  assert.equal(n.requestInit?.forwarded, undefined);
});

test("forwarded values are copied when fetch is called, before any await", async () => {
  const anonOptions = { isolationKey: "before" };
  const pending = normalizeRequest("http://x.test/", {
    method: "POST",
    body: new Blob(["buffered asynchronously"]),
    anonOptions,
  } as RequestInit);
  anonOptions.isolationKey = "after";
  const n = await pending;
  assert.deepEqual(n.requestInit?.forwarded, { anonOptions: { isolationKey: "before" } });
});

test("a forwarded value that is not plain rejects with a TypeError", async () => {
  await assert.rejects(
    normalizeRequest("http://x.test/", { anonOptions: { isolationKey: 1n } } as unknown as RequestInit),
    { name: "TypeError", message: /init\.anonOptions\.isolationKey/ },
  );
  const cyclic: Record<string, unknown> = {};
  cyclic.self = cyclic;
  await assert.rejects(
    normalizeRequest("http://x.test/", { custom: cyclic } as RequestInit),
    TypeError,
  );
});

test("Request input: only init contributes forwarded entries", async () => {
  const req = new Request("http://x.test/req", { anonOptions: { isolationKey: "lost" } } as RequestInit);
  assert.equal((await normalizeRequest(req)).requestInit?.forwarded, undefined);
  const n = await normalizeRequest(req, { anonOptions: { isolationKey: "k" } } as RequestInit);
  assert.deepEqual(n.requestInit?.forwarded, { anonOptions: { isolationKey: "k" } });
});

test("the platform validates a call as fetch would", async () => {
  const n = await normalizeRequest("http://x.test/", { method: "post", body: "x" });
  assert.equal(n.requestInit?.method, "POST");
  for (const method of ["CONNECT", "TRACE", "TRACK"]) {
    await assert.rejects(normalizeRequest("http://x.test/", { method }), TypeError, method);
  }
  await assert.rejects(normalizeRequest("http://x.test/", { body: "x" }), TypeError);
  await assert.rejects(normalizeRequest("http://x.test/", { body: new Blob(["x"]).stream() }), TypeError);
  await assert.rejects(normalizeRequest("http://x.test/", { method: "HEAD", body: new Blob(["x"]).stream() }), TypeError);
  await assert.rejects(normalizeRequest("http://x.test/", { redirect: "sideways" as RequestRedirect }), TypeError);
  await assert.rejects(normalizeRequest("not a url"), TypeError);
});

test("a header a page may not set still reaches the worker", async () => {
  const n = await normalizeRequest("http://x.test/", { headers: { Cookie: "a=1" } });
  assert.deepEqual(n.requestInit?.headers, [["cookie", "a=1"], ["user-agent", ""]]);
});
