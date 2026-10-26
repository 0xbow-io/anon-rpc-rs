// Exercises the worker-side capability proxies over a real MessageChannel
// against a scripted "host" PortRpc, covering the acceptCall/respond wire
// contract without a browser.

import { test } from "node:test";
import assert from "node:assert/strict";
import { PortRpc } from "../src/protocol.js";
import { makeWorkerApi } from "../src/worker/anon-rpc-worker-api.js";
import type { AnonRpcWorkerApi } from "../src/spec-types.js";

function setup(): { host: PortRpc; api: AnonRpcWorkerApi; close: () => void } {
  const ch = new MessageChannel();
  const host = new PortRpc(ch.port1 as unknown as MessagePort);
  const api = makeWorkerApi(new PortRpc(ch.port2 as unknown as MessagePort));
  return {
    host,
    api,
    close: () => {
      ch.port1.close();
      ch.port2.close();
    },
  };
}

test("config lands on the api; absent config is undefined (§7.1)", () => {
  const ch = new MessageChannel();
  const cfg = { network: "test", nested: { deep: [1, 2] } };
  const withCfg = makeWorkerApi(new PortRpc(ch.port1 as unknown as MessagePort), cfg);
  assert.deepEqual(withCfg.config, cfg);
  const without = makeWorkerApi(new PortRpc(ch.port2 as unknown as MessagePort));
  assert.equal(without.config, undefined);
  ch.port1.close();
  ch.port2.close();
});

test("signalReady reaches the host as an event", async () => {
  const { host, api, close } = setup();
  try {
    const ready = new Promise((resolve) => host.onEvent("ready", resolve));
    api.signalReady();
    await ready;
  } finally {
    close();
  }
});

test("signalFailed reaches the host with the structured reason (§7)", async () => {
  const { host, api, close } = setup();
  try {
    const failed = new Promise((resolve) => host.onEvent("failed", resolve));
    api.signalFailed({ code: "bad-config", message: "no network configured" });
    assert.deepEqual(await failed, { reason: { code: "bad-config", message: "no network configured" } });
  } finally {
    close();
  }
});

test("acceptCall delivers a fetch call; respond round-trips the response", async () => {
  const { host, api, close } = setup();
  try {
    host.on("acceptCall", () => ({
      value: { callId: 1, url: "https://t.test/", requestInit: { method: "POST" } },
    }));
    const responded = new Promise<any>((resolve) =>
      host.on("respond", (msg) => {
        resolve(msg);
        return { value: undefined };
      }),
    );

    const call = await api.acceptCall();
    assert.equal(call.kind, "fetch");
    assert.equal(call.url, "https://t.test/");
    assert.equal(call.requestInit?.method, "POST");

    call.respond({ status: 200, headers: [], body: new Uint8Array([1, 2]) });
    const msg = await responded;
    assert.equal(msg.ok, true);
    assert.equal(msg.response.status, 200);
  } finally {
    close();
  }
});

test("forwarded entries sit beside the modeled fields in requestInit (§9.1)", async () => {
  const { host, api, close } = setup();
  try {
    host.on("acceptCall", () => ({
      value: {
        callId: 1,
        url: "https://t.test/",
        requestInit: {
          method: "POST",
          // With a signal: that path rebuilds requestInit, and must keep these.
          hasSignal: true,
          forwarded: JSON.parse('{"anonOptions": {"isolationKey": "k"}, "__proto__": 1}'),
        },
      },
    }));
    const call = await api.acceptCall();
    assert.equal(call.requestInit?.method, "POST");
    assert.deepEqual(call.requestInit?.anonOptions, { isolationKey: "k" });
    assert.ok(Object.hasOwn(call.requestInit!, "__proto__"), "forwarded __proto__ stays an own key");
    assert.equal(Object.getPrototypeOf(call.requestInit), Object.prototype);
    assert.ok(!("forwarded" in call.requestInit!), "the wire envelope does not leak through");
    assert.ok(call.requestInit?.signal instanceof AbortSignal);
  } finally {
    close();
  }
});

test("a rejected respond carries name/message/code to the host (§12)", async () => {
  const { host, api, close } = setup();
  try {
    host.on("acceptCall", () => ({ value: { callId: 2, url: "u" } }));
    const responded = new Promise<any>((resolve) =>
      host.on("respond", (msg) => {
        resolve(msg);
        return { value: undefined };
      }),
    );

    const call = await api.acceptCall();
    const err = new Error("conn reset");
    err.name = "KpsError";
    (err as { code?: string }).code = "reset";
    call.respond(Promise.reject(err));

    const msg = await responded;
    assert.equal(msg.ok, false);
    assert.deepEqual(msg.error, { name: "KpsError", message: "conn reset", code: "reset" });
  } finally {
    close();
  }
});

test("respond throws on second invocation", async () => {
  const { host, api, close } = setup();
  try {
    host.on("acceptCall", () => ({ value: { callId: 3, url: "u" } }));
    host.on("respond", () => ({ value: undefined }));
    const call = await api.acceptCall();
    call.respond({ status: 200, headers: [], body: new Uint8Array(0) });
    assert.throws(() => call.respond({ status: 200, headers: [], body: new Uint8Array(0) }));
  } finally {
    close();
  }
});

test("call-abort racing ahead of delivery still aborts the call's signal", async () => {
  const { host, api, close } = setup();
  try {
    host.on("acceptCall", () => {
      // The host's abort event is posted BEFORE the acceptCall response, so it
      // arrives at the worker first — the pre-abort race.
      host.emit("call-abort", { callId: 9 });
      return { value: { callId: 9, url: "u", requestInit: { hasSignal: true } } };
    });
    const call = await api.acceptCall();
    assert.equal(call.requestInit?.signal?.aborted, true);
  } finally {
    close();
  }
});

test("call-abort after delivery aborts the live signal", async () => {
  const { host, api, close } = setup();
  try {
    host.on("acceptCall", () => ({
      value: { callId: 10, url: "u", requestInit: { hasSignal: true } },
    }));
    const call = await api.acceptCall();
    const signal = call.requestInit!.signal!;
    assert.equal(signal.aborted, false);
    const aborted = new Promise((resolve) => signal.addEventListener("abort", resolve));
    host.emit("call-abort", { callId: 10 });
    await aborted;
  } finally {
    close();
  }
});

test("acceptCall abort that loses the delivery race keeps the call for the next acceptCall (§8)", async () => {
  const { host, api, close } = setup();
  try {
    let accepts = 0;
    host.on("acceptCall", async () => {
      accepts++;
      await new Promise((r) => setTimeout(r, 30)); // deliver AFTER the abort below
      const body = new TextEncoder().encode("abc");
      return { value: { callId: 5, url: "late", requestInit: { body } }, transfer: [body.buffer] };
    });

    const ac = new AbortController();
    const p = api.acceptCall({ signal: ac.signal });
    setTimeout(() => ac.abort(), 5);
    await assert.rejects(p, (e: Error) => e.name === "AbortError");
    await new Promise((r) => setTimeout(r, 60)); // the late delivery lands
    // The late delivery is the next call, body intact, without asking the host again.
    const call = await api.acceptCall();
    assert.equal(call.url, "late");
    assert.equal(await new Response(call.requestInit!.body as BodyInit).text(), "abc");
    assert.equal(accepts, 1);
  } finally {
    close();
  }
});

test("a late delivery goes to an acceptCall already waiting (§8)", async () => {
  const { host, api, close } = setup();
  try {
    let accepts = 0;
    host.on("acceptCall", async () => {
      // The first request delivers after its acceptCall is aborted; the
      // second never delivers.
      if (accepts++ > 0) return new Promise(() => {});
      await new Promise((r) => setTimeout(r, 30));
      return { value: { callId: 7, url: "late" } };
    });

    const ac = new AbortController();
    const first = api.acceptCall({ signal: ac.signal });
    ac.abort();
    await assert.rejects(first, (e: Error) => e.name === "AbortError");
    let timer: ReturnType<typeof setTimeout> | undefined;
    const second = await Promise.race([
      api.acceptCall(),
      new Promise<never>((_, reject) => {
        timer = setTimeout(() => reject(new Error("the late call never reached the waiting acceptCall")), 2000);
      }),
    ]).finally(() => clearTimeout(timer));
    assert.equal(second.url, "late");
  } finally {
    close();
  }
});

test("respond transfers a Uint8Array body instead of cloning it", async () => {
  const { host, api, close } = setup();
  try {
    host.on("acceptCall", () => ({ value: { callId: 6, url: "u" } }));
    const responded = new Promise<any>((resolve) =>
      host.on("respond", (msg) => {
        resolve(msg);
        return { value: undefined };
      }),
    );
    const call = await api.acceptCall();
    const body = new Uint8Array([9, 9, 9]);
    call.respond({ status: 200, headers: [], body });
    const msg = await responded;
    assert.deepEqual([...msg.response.body], [9, 9, 9]); // bytes arrived
    assert.equal(body.byteLength, 0, "source view should be detached (transferred), not cloned");
  } finally {
    close();
  }
});

test("storage proxies forward abort signals (§11 declared surface)", async () => {
  const { host, api, close } = setup();
  try {
    host.on("storage.get", (_args, { signal }) => {
      // Never resolves on its own; only the forwarded abort can end it.
      return new Promise((_res, rej) => {
        signal.addEventListener("abort", () => rej(signal.reason));
      });
    });
    const ac = new AbortController();
    const p = api.storage.get("k", { signal: ac.signal });
    setTimeout(() => ac.abort(), 10);
    await assert.rejects(p, (e: Error) => e.name === "AbortError");
  } finally {
    close();
  }
});

test("log calls arrive as events with level and args", async () => {
  const { host, api, close } = setup();
  try {
    const got = new Promise<any>((resolve) => host.onEvent("log", resolve));
    api.log.warn("careful", 42);
    assert.deepEqual(await got, { level: "warn", args: ["careful", 42] });
  } finally {
    close();
  }
});

/* --- §11 storage read-ahead ----------------------------------------------- */

// A scripted host backed by a Map, counting each storage method it serves and
// every value it hands out.
function storageHost(host: PortRpc, entries: [string, string][]) {
  const data = new Map(entries.map(([k, v]) => [k, new TextEncoder().encode(v)]));
  const calls: Record<string, number> = {};
  let served = 0;
  const count = (m: string) => (calls[m] = (calls[m] ?? 0) + 1);
  host.on("storage.list", ({ prefix = "" }) => {
    count("list");
    return { value: [...data.keys()].filter((k) => k.startsWith(prefix)).sort() };
  });
  host.on("storage.get", ({ key }) => {
    count("get");
    served++;
    return { value: data.get(key) };
  });
  host.on("storage.getMany", ({ keys }: { keys: string[] }) => {
    count("getMany");
    served += keys.length;
    return { value: keys.map((k) => data.get(k)) };
  });
  host.on("storage.set", ({ key, value }) => {
    count("set");
    data.set(key, value);
    return { value: undefined };
  });
  return { data, calls, served: () => served };
}

const keyed = (n: number): [string, string][] =>
  Array.from({ length: n }, (_, i) => [`dir:md:${String(i).padStart(5, "0")}`, `value-${i}`]);
const decode = (b?: Uint8Array) => (b ? new TextDecoder().decode(b) : undefined);

test("reading back a listing in order takes a few round trips, not one per key (§11)", async () => {
  const { host, api, close } = setup();
  try {
    const store = storageHost(host, keyed(1000));
    const got: [string, string | undefined][] = [];
    for await (const k of api.storage.list({ prefix: "dir:" })) got.push([k, decode(await api.storage.get(k))]);
    assert.deepEqual(got, keyed(1000));
    const roundTrips = (store.calls.get ?? 0) + (store.calls.getMany ?? 0);
    assert.ok(roundTrips <= 12, `${roundTrips} round trips for 1000 keys`);
    assert.equal(store.served(), 1000, "every key read exactly once");
  } finally {
    close();
  }
});

test("reads out of listing order fetch only what they read (§11)", async () => {
  const { host, api, close } = setup();
  try {
    const entries = keyed(200);
    const store = storageHost(host, entries);
    const keys: string[] = [];
    for await (const k of api.storage.list()) keys.push(k);
    const order = keys.filter((_, i) => i % 7 === 3).reverse();
    for (const k of order) assert.equal(decode(await api.storage.get(k)), new Map(entries).get(k));
    assert.equal(store.served(), order.length);
    assert.equal(store.calls.getMany, undefined);
  } finally {
    close();
  }
});

test("a write drops values read ahead, so the worker reads its own write (§11)", async () => {
  const { host, api, close } = setup();
  try {
    storageHost(host, keyed(8));
    const keys: string[] = [];
    for await (const k of api.storage.list()) keys.push(k);
    await api.storage.get(keys[0]); // read ahead: keys[1] now held
    await api.storage.set(keys[1], new TextEncoder().encode("rewritten"));
    assert.equal(decode(await api.storage.get(keys[1])), "rewritten");
    assert.equal(decode(await api.storage.get(keys[2])), "value-2");
  } finally {
    close();
  }
});

test("a value read ahead and left too long is read again (§11)", async () => {
  const { host, api, close } = setup();
  const realNow = performance.now.bind(performance);
  let skew = 0;
  performance.now = () => realNow() + skew;
  try {
    const store = storageHost(host, keyed(8));
    const keys: string[] = [];
    for await (const k of api.storage.list()) keys.push(k);
    await api.storage.get(keys[0]); // read ahead: keys[1] now held
    store.data.set(keys[1], new TextEncoder().encode("changed elsewhere"));
    skew = 60_000;
    assert.equal(decode(await api.storage.get(keys[1])), "changed elsewhere");
  } finally {
    performance.now = realNow;
    close();
  }
});

test("a get of a key not held drops the values read ahead (§11)", async () => {
  const { host, api, close } = setup();
  try {
    const store = storageHost(host, keyed(8));
    const keys: string[] = [];
    for await (const k of api.storage.list()) keys.push(k);
    await api.storage.get(keys[0]); // read ahead: keys[1] now held
    await api.storage.get(keys[5]);
    store.data.set(keys[1], new TextEncoder().encode("changed elsewhere"));
    assert.equal(decode(await api.storage.get(keys[1])), "changed elsewhere");
  } finally {
    close();
  }
});

test("a failed read-ahead fails only the get that asked for it (§11)", async () => {
  const { host, api, close } = setup();
  try {
    const store = storageHost(host, keyed(8));
    let failNext = false;
    host.on("storage.getMany", ({ keys }: { keys: string[] }) => {
      if (failNext) {
        failNext = false;
        throw new Error("disk on fire");
      }
      return { value: keys.map((k) => store.data.get(k)) };
    });
    const keys: string[] = [];
    for await (const k of api.storage.list()) keys.push(k);
    failNext = true;
    await assert.rejects(api.storage.get(keys[0]), /disk on fire/);
    // keys[1] was in the failed batch; its get asks again and succeeds.
    assert.equal(decode(await api.storage.get(keys[1])), "value-1");
  } finally {
    close();
  }
});

test("aborting one get leaves the read-ahead it shares to the others (§11)", async () => {
  const { host, api, close } = setup();
  try {
    const store = storageHost(host, keyed(8));
    let release!: () => void;
    const gate = new Promise<void>((r) => (release = r));
    let gated = false;
    host.on("storage.getMany", async ({ keys }: { keys: string[] }) => {
      if (gated) await gate;
      return { value: keys.map((k) => store.data.get(k)) };
    });
    const keys: string[] = [];
    for await (const k of api.storage.list()) keys.push(k);
    await api.storage.get(keys[0]);
    await api.storage.get(keys[1]); // read ahead: keys[0..1]; the next fetches keys[2..5]
    gated = true;
    const ac = new AbortController();
    const first = api.storage.get(keys[2], { signal: ac.signal });
    const second = api.storage.get(keys[3]);
    ac.abort();
    await assert.rejects(first, (e: Error) => e.name === "AbortError");
    release();
    assert.equal(decode(await second), "value-3");
  } finally {
    close();
  }
});
