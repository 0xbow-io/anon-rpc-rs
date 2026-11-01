// The live test's background page (test/live-firefox.mjs): each published
// worker, booted from its onchain specifier through the extension harness's
// AnonRpcWorker, reporting what happened to the test server.

import { AnonRpcWorker, knownWorker, knownWorkerInit, type KnownWorkerId } from "@0xbow/anon-rpc-rs-browser-extension-harness";

type Case = { id: KnownWorkerId; bootstrap: string; wrongBootstrap: string; config?: unknown };

// Substituted at build time (identifiers, so esbuild's `define` rewrites them).
declare const __REPORT_ORIGIN__: string;
declare const __CASES__: Case[];
declare const __MAINNET__: string;
declare const __ECHO__: string;
declare const __BOOT_LIMIT_MS__: number;
declare const __POLL_MS__: number;

const provider = (url: string) => ({
  methods: [] as string[],
  async request(this: { methods: string[] }, { method, params }: { method: string; params?: unknown[] }) {
    this.methods.push(method);
    const res = await fetch(url, {
      method: "POST",
      headers: { "content-type": "application/json" },
      body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params: params ?? [] }),
    });
    const json = await res.json();
    if (json.error) throw new Error(json.error.message);
    return json.result;
  },
});

async function report(name: string, outcome: unknown): Promise<void> {
  await fetch(`${__REPORT_ORIGIN__}/report/${name}`, { method: "POST", body: JSON.stringify(outcome) });
}

const t0 = performance.now();
/** A progress line the test prints as it arrives, with the page's age. */
const step = (id: string, what: string) =>
  report("progress", { id, what, at: Math.round(performance.now() - t0) }).catch(() => {});

// Firefox fires onSuspend just before it unloads an idle event page; a beacon
// is the one request that outlives the page.
declare const chrome: { runtime: { onSuspend?: { addListener(f: () => void): void } } };
chrome.runtime.onSuspend?.addListener(() => {
  const at = Math.round(performance.now() - t0);
  navigator.sendBeacon(`${__REPORT_ORIGIN__}/report/progress`, JSON.stringify({ id: "page", what: "suspended", at }));
});

await report("started", true);

/** One worker: the wrong-chain refusal, then a boot, a mainnet call and the egress address. */
async function run(c: Case): Promise<Record<string, unknown>> {
  const out: Record<string, unknown> = {};
  await step(c.id, "wrong-chain check");
  // The other chain's RPC: refused before the specifier is read.
  const wrong = provider(c.wrongBootstrap);
  const refused = new AnonRpcWorker(knownWorkerInit(c.id, { rpcProvider: wrong, config: c.config }));
  out.wrongChain = await refused.ready.then(
    () => "booted",
    (e: Error) => `${e.name}: ${e.message}`,
  );
  out.wrongChainMethods = wrong.methods;
  refused.close();

  await step(c.id, "boot");
  const right = provider(c.bootstrap);
  const worker = new AnonRpcWorker(knownWorkerInit(c.id, { rpcProvider: right, config: c.config }));
  const bootStart = performance.now();
  try {
    await Promise.race([
      worker.ready,
      new Promise((_, reject) => setTimeout(() => reject(new Error("boot timed out")), __BOOT_LIMIT_MS__)),
    ]);
    out.bootMs = Math.round(performance.now() - bootStart);
    await step(c.id, "calls");
    const call = await worker.fetch(__MAINNET__, {
      method: "POST",
      headers: { "content-type": "application/json" },
      body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "eth_chainId", params: [] }),
    });
    out.carriedChainId = (await call.json()).result;
    out.egress = (await (await worker.fetch(__ECHO__)).json()).ip;
    if (knownWorker(c.id).isolatesByKey) {
      await step(c.id, "isolation keys");
      const egress = async (isolationKey: string) =>
        (await (await worker.fetch(__ECHO__, { anonOptions: { isolationKey } })).json()).ip;
      // Two exits can be the same relay by chance, so a third key gets a second draw.
      const keyed = [await egress("live-a"), await egress("live-b")];
      if (keyed[1] === keyed[0]) keyed.push(await egress("live-c"));
      out.keyed = keyed;
      out.reused = await egress("live-a");
      out.emptyKey = await worker.fetch(__ECHO__, { anonOptions: { isolationKey: "" } }).then(
        () => "answered",
        (e: Error) => `${e.name}: ${e.message}`,
      );
      // A documentation address drops every SYN, so the exit times out.
      out.exitFailure = await worker.fetch("https://198.51.100.1/", { anonOptions: { isolationKey: "live-blackhole" } }).then(
        () => ({ answered: true }),
        (e: { code?: string; torKind?: string }) => ({ code: e.code, torKind: e.torKind }),
      );
      // The application's remedy: the same call under a new key gets a new circuit.
      out.rotated = await egress("live-blackhole~1").catch(describe);
    }
  } catch (e) {
    out.error = describe(e);
  } finally {
    worker.close();
    out.framesAfterClose = document.querySelectorAll("iframe").length;
  }
  return out;
}

const describe = (e: unknown) => (e instanceof Error ? `${e.name}: ${e.message}` : String(e));

/**
 * A wallet's pattern: one worker kept open, a short call every 5 s. Each call
 * is far shorter than Firefox's 30 s idle limit, and the page must outlive it.
 */
async function poll(c: Case): Promise<Record<string, unknown>> {
  const worker = new AnonRpcWorker(knownWorkerInit(c.id, { rpcProvider: provider(c.bootstrap), config: c.config }));
  try {
    await worker.ready;
    let calls = 0;
    const first = performance.now();
    for (const end = first + __POLL_MS__; performance.now() < end; calls++) {
      const res = await worker.fetch(__MAINNET__, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "eth_blockNumber", params: [] }),
      });
      await res.json();
      await step(c.id, `poll ${calls + 1}`);
      await new Promise((r) => setTimeout(r, 5_000));
    }
    return { calls, spanMs: Math.round(performance.now() - first) };
  } finally {
    worker.close();
  }
}

for (const c of __CASES__) {
  await report(c.id, await run(c).catch((e: unknown) => ({ error: describe(e) })));
}
if (__POLL_MS__ > 0) await report("poll", await poll(__CASES__[0]).catch((e: unknown) => ({ error: describe(e) })));
await report("done", true);
