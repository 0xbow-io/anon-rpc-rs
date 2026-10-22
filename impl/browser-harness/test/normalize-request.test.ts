import { test } from "node:test";
import assert from "node:assert/strict";
import { runInNewContext } from "node:vm";
import { normalizeRequest } from "../src/host/normalize-request.js";

const dec = new TextDecoder();

async function drain(body: Uint8Array | ReadableStream<Uint8Array> | undefined): Promise<string> {
  if (!body) return "";
  if (body instanceof Uint8Array) return dec.decode(body);
  return dec.decode(new Uint8Array(await new Response(body).arrayBuffer()));
}

test("bare string URL produces no requestInit", async () => {
  const n = await normalizeRequest("http://x.test/a");
  assert.equal(n.url, "http://x.test/a");
  assert.equal(n.requestInit, undefined);
  assert.equal(n.signal, undefined);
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
  assert.deepEqual(n.requestInit?.headers, [["x-a", "1"]]);
  assert.ok(n.requestInit?.body instanceof Uint8Array);
  assert.equal(await drain(n.requestInit?.body), "hello");
  assert.equal(n.requestInit?.hasSignal, undefined);
});

test("tuple headers become strings, and one that cannot fails the request", async () => {
  const n = await normalizeRequest("http://x.test/", { headers: [[123, 4], ["x-a", true]] as unknown as HeadersInit });
  assert.deepEqual(n.requestInit?.headers, [["123", "4"], ["x-a", "true"]]);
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
  assert.deepEqual(cts, [["Content-Type", "text/custom"]]);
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

test("worker-defined fields cross, and Fetch members and undefined do not (§9.3)", async () => {
  const init = {
    method: "POST",
    mode: "cors",
    credentials: "include",
    cache: "no-store",
    referrer: "https://host.test/page",
    referrerPolicy: "no-referrer",
    integrity: "sha256-x",
    keepalive: true,
    priority: "high",
    window: null,
    duplex: "half",
    isolationKey: "account-1",
    nested: { a: [1, "two", null, true], b: new Uint8Array([7]) },
    absent: undefined,
  } as unknown as RequestInit;
  const n = await normalizeRequest("http://x.test/", init);
  assert.equal(n.requestInit?.method, "POST");
  assert.deepEqual(n.requestInit?.fields, {
    isolationKey: "account-1",
    nested: { a: [1, "two", null, true], b: new Uint8Array([7]) },
  });
});

test("a field whose value is not a worker value stays behind, and the call is still sent", async () => {
  const cyclic: Record<string, unknown> = {};
  cyclic.self = cyclic;
  const init = {
    keep: "yes",
    fn: () => 1,
    date: new Date(0),
    map: new Map(),
    nan: Number.NaN,
    inf: Number.POSITIVE_INFINITY,
    big: 1n,
    sym: Symbol("s"),
    instance: new (class Thing {})(),
    cyclic,
    hole: [1, , 3],
    nestedUndefined: { a: undefined },
    nestedFn: { a: [() => 1] },
  } as unknown as RequestInit;
  const n = await normalizeRequest("http://x.test/", init);
  assert.deepEqual(n.requestInit?.fields, { keep: "yes" });
});

test("fields are copied when the call is made, and __proto__ stays a member", async () => {
  const bytes = new Uint8Array([1, 2, 3]);
  const init = JSON.parse('{"__proto__": {"polluted": true}}') as Record<string, unknown>;
  init.bytes = bytes;
  const n = await normalizeRequest("http://x.test/", init as RequestInit);
  bytes[0] = 9;
  const fields = n.requestInit?.fields as Record<string, unknown>;
  assert.deepEqual(fields.bytes, new Uint8Array([1, 2, 3]));
  assert.ok(Object.hasOwn(fields, "__proto__"));
  assert.equal(Object.getPrototypeOf(fields), Object.prototype);
  assert.equal((fields as { polluted?: unknown }).polluted, undefined);
});

test("only init carries fields when the input is a Request", async () => {
  const req = new Request("http://x.test/req", { headers: { "x-a": "1" } });
  const n = await normalizeRequest(req, { isolationKey: "k" } as RequestInit);
  assert.deepEqual(n.requestInit?.headers, [["x-a", "1"]]);
  assert.deepEqual(n.requestInit?.fields, { isolationKey: "k" });
  const bare = await normalizeRequest(req);
  assert.equal(bare.requestInit?.fields, undefined);
});

test("an init with only fields still has a requestInit, and one with none has no fields", async () => {
  const n = await normalizeRequest("http://x.test/", { isolationKey: "k" } as RequestInit);
  assert.deepEqual(n.requestInit, { fields: { isolationKey: "k" } });
  const plain = await normalizeRequest("http://x.test/", { method: "GET" });
  assert.equal(plain.requestInit?.fields, undefined);
});

test("fields are read when the call is made, before a body is buffered", async () => {
  const init = { method: "POST", body: new Blob(["x"]), isolationKey: "a" };
  const pending = normalizeRequest("http://x.test/", init as RequestInit);
  init.isolationKey = "b";
  assert.deepEqual((await pending).requestInit?.fields, { isolationKey: "a" });
});

test("each field value is read once, so the check and the copy see the same value", async () => {
  let reads = 0;
  const nested = {
    get value() {
      return reads++ === 0 ? "string" : () => 1;
    },
  };
  const n = await normalizeRequest("http://x.test/", { nested } as unknown as RequestInit);
  assert.deepEqual(n.requestInit?.fields, { nested: { value: "string" } });
  assert.equal(reads, 1);
});

test("bytes and plain objects from another realm cross, and its class instances do not", async () => {
  const foreign = runInNewContext("({ bytes: new Uint8Array([1]), plain: { a: 1 }, date: new Date(0), map: new Map() })");
  const n = await normalizeRequest("http://x.test/", foreign as RequestInit);
  assert.deepEqual(n.requestInit?.fields, { bytes: new Uint8Array([1]), plain: { a: 1 } });
});

test("a toStringTag cannot pass other bytes off as a Uint8Array, nor keep a plain object out", async () => {
  const signed = Object.defineProperty(new Int8Array([-1]), Symbol.toStringTag, { value: "Uint8Array" });
  const options = { a: 1, [Symbol.toStringTag]: "Options" };
  const n = await normalizeRequest("http://x.test/", { signed, options } as unknown as RequestInit);
  assert.deepEqual(n.requestInit?.fields, { options: { a: 1 } });
});
