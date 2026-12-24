// `plainRequest` against `new Request`, over seeded requests: whenever it
// makes a request, `new Request` makes the same one.

import assert from "node:assert/strict";
import { test } from "node:test";

import { plainRequest } from "../dist/worker.js";

const SEED = 0x5eed_2026;
const CASES = 4000;

function generator(seed: number): (n: number) => number {
  let state = seed >>> 0;
  return (n) => {
    state = (Math.imul(state, 1_664_525) + 1_013_904_223) >>> 0;
    return state % n;
  };
}

const URLS = [
  "http://127.0.0.1:8545/",
  "https://rpc.example/path?q=1#f",
  "HTTP://Example.COM:80/a/../b",
  "http://user:pass@example.com/",
  "/relative",
  "not a url",
  " http://example.com/ ",
  "http://[::1]:8080/x",
];
const METHODS = [undefined, "GET", "get", "Post", "POST", "patch", "PATCH", "delete", "options", "head", "CONNECT", "track", "bad method", "", "M\u00e9thode", 7];
const BODIES = [
  () => undefined,
  () => null,
  () => '{"jsonrpc":"2.0","id":1,"method":"eth_chainId","params":[]}',
  () => "",
  () => "lone \ud800 surrogate",
  () => new Uint8Array([1, 2, 3, 250]),
  () => new Uint8Array([9, 8, 7, 6, 5]).subarray(1, 4),
  () => new Uint8Array([4, 5]).buffer,
  () => new DataView(new Uint8Array([1, 2, 3]).buffer, 1, 2),
  () => new Blob(["blob"]),
  () => new URLSearchParams("a=1&b=2"),
];
const HEADERS = [
  () => undefined,
  () => ({ "content-type": "application/json" }),
  () => ({ "Content-Type": "application/json", Accept: "*/*", "x-b": "2", "x-a": "1" }),
  () => [["x-dup", "1"], ["X-Dup", "2"], ["set-cookie", "a"], ["set-cookie", "b"]],
  () => new Headers({ "x-h": " padded " }),
  () => ({ "bad header": "x" }),
  () => ({ "x-ok": "line\nbreak" }),
];
const REDIRECTS = [undefined, "follow", "manual", "error", "bogus"];
const EXTRAS: Record<string, unknown>[] = [
  {},
  {},
  {},
  { mode: "cors" },
  { cache: "no-store" },
  { keepalive: false },
  { credentials: "omit" },
  { anonOptions: { isolationKey: "k" } },
];

function pick<T>(next: (n: number) => number, items: readonly T[]): T {
  return items[next(items.length)]!;
}

type Made = { method: string; url: string; headers: [string, string][]; redirect: string; bytes: number[] | undefined };

async function viaRequest(input: string | URL, init: RequestInit): Promise<Made | "throws"> {
  let request: Request;
  try {
    request = new Request(input, init);
  } catch {
    return "throws";
  }
  const bytes = request.body === null ? undefined : [...new Uint8Array(await request.arrayBuffer())];
  return { method: request.method, url: request.url, headers: [...request.headers], redirect: request.redirect, bytes };
}

test("a plain request is the one new Request makes", async () => {
  const next = generator(SEED);
  let made = 0;
  for (let index = 0; index < CASES; index++) {
    const url = pick(next, URLS);
    const input = next(4) === 0 && URL.canParse(url) ? new URL(url) : url;
    const init: Record<string, unknown> = { ...pick(next, EXTRAS) };
    const method = pick(next, METHODS);
    if (method !== undefined) init.method = method;
    const body = pick(next, BODIES)();
    if (body !== undefined) init.body = body;
    const headers = pick(next, HEADERS)();
    if (headers !== undefined) init.headers = headers;
    const redirect = pick(next, REDIRECTS);
    if (redirect !== undefined) init.redirect = redirect;
    if (next(3) === 0) init.signal = next(2) === 0 ? new AbortController().signal : null;
    const label = `seed ${SEED} case ${index}: ${String(input)} ${JSON.stringify({ ...init, body: String(body) })}`;
    let plain;
    try {
      plain = plainRequest(input, init as RequestInit);
    } catch (error) {
      assert.equal(await viaRequest(input, init as RequestInit), "throws", label);
      assert.ok(error instanceof TypeError, label);
      continue;
    }
    if (plain === undefined) continue;
    made++;
    const expected = await viaRequest(input, init as RequestInit);
    assert.notEqual(expected, "throws", label);
    assert.deepEqual(
      {
        method: plain.method,
        url: plain.url,
        headers: plain.headers,
        redirect: plain.redirect,
        bytes: plain.bytes === undefined ? undefined : [...plain.bytes],
      },
      expected,
      label,
    );
    assert.equal(plain.signal, init.signal ?? undefined, label);
  }
  assert.ok(made > CASES / 20, `only ${made} of ${CASES} requests were plain`);
});
