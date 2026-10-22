// Runs inside the offscreen document. This is where the browser harness
// actually lives — the service worker only remotes to it.
//
// The offscreen document is a real extension page: it has a DOM, so it can hold
// the sandboxed iframe §6 isolation is built from, and it has `fetch`,
// `IndexedDB` (§11) and WebRTC (§10) for the capabilities the harness
// implements. What it does not have is any extension API except
// `chrome.runtime`, which is all this needs.
//
// Two things here are not just plumbing:
//
//   * The bundle is fetched and hash-verified HERE, not in the service worker.
//     §4's provider call is proxied outward instead. That inverts the obvious
//     arrangement on purpose: the provider call is a short JSON round trip,
//     while the bundle is the one large binary payload, and keeping it off a
//     channel that base64s bytes is worth a little indirection.
//   * Booted workers OUTLIVE the service worker that asked for them. An MV3
//     service worker is killed after ~30s idle and restarted on demand, so a
//     worker tied to its lifetime would re-read the specifier and re-fetch the
//     bundle every time the extension woke up. Keyed by address+config, they
//     are reused instead.

import {
  AnonRpcWorker,
  normalizeWorkerHash,
  SpecifierChainError,
  WorkerHashMismatchError,
} from "@0xbow/anon-rpc-rs-browser-harness";
import type { RpcProvider } from "@0xbow/anon-rpc-rs-browser-harness";
import {
  PORT_NAME,
  decodeConfig,
  fromB64,
  toB64,
  toWireError,
  type FromOffscreen,
  type ToOffscreen,
  type WireConfig,
} from "../wire.js";

import { chromeApi, type RuntimePort } from "../chrome-types.js";

type Entry = {
  worker: AnonRpcWorker;
  /** How many service-worker connections are currently using it. */
  refs: number;
  /** Settled once the worker signalled ready (§7), or rejected on failure. */
  ready: Promise<void>;
  /** Pending release, armed when the last connection drops. */
  reaper?: ReturnType<typeof setTimeout>;
};

export type MountOptions = {
  /**
   * How long a booted worker survives with no service worker attached, before
   * it is closed. The point of a non-zero value is MV3's service-worker
   * lifecycle: the worker should outlive the idle timeout that killed the
   * service worker, or the reuse is pointless. Default 10 minutes; `Infinity`
   * keeps workers until the offscreen document itself goes away.
   */
  idleMs?: number;
};

const DEFAULT_IDLE_MS = 10 * 60 * 1000;

/**
 * Serve `AnonRpcWorker` instances to the extension's service worker.
 *
 * Call once, at the top level of the offscreen document's script. Safe to call
 * from an offscreen document that does other things too — it only claims ports
 * named `anon-rpc.worker`.
 */
export function mountOffscreenHost(opts: MountOptions = {}): void {
  const runtime = chromeApi().runtime;
  if (!runtime.onConnect) {
    throw new Error("mountOffscreenHost must run in an extension page with chrome.runtime.onConnect");
  }
  const idleMs = opts.idleMs ?? DEFAULT_IDLE_MS;
  const cache = new Map<string, Entry>();

  runtime.onConnect.addListener((port) => {
    if (port.name !== PORT_NAME) return; // not ours; another feature's port
    serve(port, cache, idleMs);
  });
}

function serve(port: RuntimePort, cache: Map<string, Entry>, idleMs: number): void {
  const send = (msg: FromOffscreen) => {
    try {
      port.postMessage(msg);
    } catch {
      // The service worker was killed between our deciding to answer and
      // answering. Nothing to do: its next incarnation reconnects.
    }
  };

  // §4 provider calls travel out to the service worker, which owns the
  // pre-existing RPC connection.
  let nextProviderId = 1;
  const providerCalls = new Map<number, { resolve: (v: unknown) => void; reject: (e: unknown) => void }>();
  const provider: RpcProvider = {
    request: ({ method, params }) =>
      new Promise((resolve, reject) => {
        const id = nextProviderId++;
        providerCalls.set(id, { resolve, reject });
        send({ t: "provider.request", id, method, params });
      }),
  };

  let entry: Entry | undefined;
  let key: string | undefined;
  let closed = false;
  const inFlight = new Map<number, AbortController>();
  // Withdraws this connection's pending acceptLog() when it goes, so a dead
  // connection takes no entry with it (§13.1).
  const gone = new AbortController();
  const failed = (e: unknown): FromOffscreen => ({
    t: "failed",
    error: toWireError(e),
    ...(e instanceof SpecifierChainError ? { chain: { expected: e.expectedChainId, actual: e.actualChainId } } : {}),
    ...(e instanceof WorkerHashMismatchError ? { pin: { expected: e.expectedWorkerHash, actual: e.actualWorkerHash } } : {}),
  });

  const detach = () => {
    if (closed) return;
    closed = true;
    gone.abort();
    for (const ac of inFlight.values()) ac.abort();
    inFlight.clear();
    for (const p of providerCalls.values()) p.reject(new Error("service worker disconnected"));
    providerCalls.clear();
    if (!entry || !key) return;
    if (--entry.refs > 0) return;
    // Last one out arms the reaper rather than closing: the usual reason a
    // connection drops is MV3 killing an idle service worker, and the next
    // incarnation should find the worker still booted.
    const e = entry;
    const k = key;
    if (idleMs === Infinity) return;
    e.reaper = setTimeout(() => {
      if (e.refs === 0 && cache.get(k) === e) {
        cache.delete(k);
        e.worker.close();
      }
    }, idleMs);
    // Node and the DOM disagree about the return type; unref where it exists so
    // a pending reaper cannot hold a test process open.
    (e.reaper as unknown as { unref?: () => void }).unref?.();
  };

  port.onDisconnect.addListener(detach);

  port.onMessage.addListener((raw) => {
    const msg = raw as ToOffscreen;
    switch (msg?.t) {
      case "boot": {
        // A distinct config is a distinct worker: §7.1 fixes config for the
        // worker's lifetime, so two configs cannot share one. iframeUrl is in
        // the key for the same reason — it is part of how the worker was
        // constructed, and leaving it out meant a caller asking for a
        // different isolation document silently got a worker built with the
        // previous one.
        // The chain and the expected hash are in it too: a worker booted
        // without either check, or against another value, is not the one this
        // caller asked for. The hash is validated before the lookup, so a
        // malformed one is refused here rather than matched to a worker that
        // was booted for another value.
        let pin: string | undefined;
        try {
          pin = msg.expectedWorkerHash === undefined ? undefined : normalizeWorkerHash(msg.expectedWorkerHash);
        } catch (e) {
          send(failed(e));
          break;
        }
        const cacheKey = `${msg.address.toLowerCase()}::${msg.specifierChainId ?? ""}::${pin ?? ""}::${msg.iframeUrl}::${stableStringify(msg.config)}`;
        key = cacheKey;
        const hit = msg.reuse ? cache.get(cacheKey) : undefined;
        if (hit) {
          clearTimeout(hit.reaper);
          hit.reaper = undefined;
          hit.refs++;
          entry = hit;
        } else {
          cache.get(cacheKey)?.worker.close(); // a re-boot replaces any existing one
          const worker = new AnonRpcWorker({
            address: msg.address,
            config: msg.config === undefined ? undefined : decodeConfig(msg.config),
            preExisting: { rpcProvider: provider },
            iframeUrl: msg.iframeUrl,
            specifierChainId: msg.specifierChainId,
            expectedWorkerHash: pin,
          });
          entry = { worker, refs: 1, ready: worker.ready };
          cache.set(cacheKey, entry);
          // A worker that never became ready must NOT stay in the cache. Its
          // `ready` is already rejected, so every later request for the same
          // address+config would be answered with the original failure — and
          // the usual cause of a boot failure is a setting the user is about
          // to correct, which would then appear not to help. Evicting makes
          // the retry a real retry.
          const booting = entry;
          void booting.ready.catch(() => {
            if (cache.get(cacheKey) === booting) cache.delete(cacheKey);
            booting.worker.close();
          });
        }
        const served = entry;
        served.ready.then(
          () => send({ t: "ready" }),
          (e) => send(failed(e)),
        );
        // The log stream ends when the worker fails or closes. A failure after
        // `ready` is otherwise invisible here: evict the worker so the next
        // boot is a real one, and tell this connection, whose `ready` has
        // already resolved.
        pumpLogs(served.worker, send, gone.signal, (e) => {
          if (closed) return;
          if (cache.get(cacheKey) === served) cache.delete(cacheKey);
          send(failed(e));
        });
        return;
      }

      case "fetch": {
        if (!entry) {
          send({ t: "response", callId: msg.callId, ok: false, error: { name: "Error", message: "not booted" } });
          return;
        }
        const ac = new AbortController();
        inFlight.set(msg.callId, ac);
        const body = fromB64(msg.body);
        const worker = entry.worker;
        void (async () => {
          // One try for the call and the body read: a body that fails partway
          // (§9.2) must answer the call too, or the service worker's fetch
          // never settles.
          try {
            // Fields first, so that a member of §9.1 keeps its meaning; the
            // in-page harness applies §9.3 to them again.
            const fields = msg.request.fields === undefined ? {} : (decodeConfig(msg.request.fields) as object);
            const res = await worker.fetch(msg.url, {
              ...fields,
              method: msg.request.method,
              headers: msg.request.headers,
              ...(body ? { body: body as BodyInit } : {}),
              ...(msg.request.redirect ? { redirect: msg.request.redirect } : {}),
              signal: ac.signal,
            });
            const bytes = new Uint8Array(await res.arrayBuffer());
            const headers: [string, string][] = [];
            res.headers.forEach((v, k2) => headers.push([k2, v]));
            send({
              t: "response",
              callId: msg.callId,
              ok: true,
              status: res.status,
              headers,
              url: res.url || undefined,
              body: toB64(bytes),
            });
          } catch (e) {
            send({ t: "response", callId: msg.callId, ok: false, error: toWireError(e) });
          } finally {
            inFlight.delete(msg.callId);
          }
        })();
        return;
      }

      case "abort":
        inFlight.get(msg.callId)?.abort();
        inFlight.delete(msg.callId);
        return;

      case "provider.result": {
        const call = providerCalls.get(msg.id);
        if (!call) return;
        providerCalls.delete(msg.id);
        if (msg.ok) call.resolve(msg.value);
        else {
          const e = new Error(msg.error.message);
          e.name = msg.error.name;
          if (msg.error.code) (e as Error & { code: string }).code = msg.error.code;
          call.reject(e);
        }
        return;
      }

      case "close": {
        // An explicit close is the caller saying they are done with this
        // worker, not MV3 reclaiming an idle service worker — so it really
        // closes, rather than arming the reaper.
        if (entry && key) {
          entry.refs--;
          if (entry.refs <= 0 && cache.get(key) === entry) {
            cache.delete(key);
            entry.worker.close();
          }
          entry = undefined;
        }
        detach();
        return;
      }
    }
  });
}

/**
 * Drain the worker's §13 log entries out to the service worker, for as long as
 * this connection lasts.
 *
 * Without this the service worker's `acceptLog()` would never resolve and the
 * entries would pile up in the offscreen document — a context with no
 * devtools entry of its own, so "the logs go to the console" would mean the
 * logs go nowhere.
 *
 * One pump per connection, not per worker: a reused worker gets a second pump
 * when a new service worker attaches, and the two compete for entries. That is
 * acceptable and the alternative is worse — a pump tied to the worker would
 * outlive every connection and swallow entries with nowhere to send them.
 *
 * The stream ending without the connection going is the worker closing or
 * failing; `ended` receives the reason.
 */
function pumpLogs(
  worker: AnonRpcWorker,
  send: (m: FromOffscreen) => void,
  gone: AbortSignal,
  ended: (reason: unknown) => void,
): void {
  void (async () => {
    while (!gone.aborted) {
      let entry;
      try {
        entry = await worker.acceptLog({ signal: gone });
      } catch (e) {
        // The connection went (nothing to do), or the worker closed or failed
        // with its retained entries drained.
        if (!gone.aborted) ended(e);
        return;
      }
      send({ t: "log", level: entry.level, args: entry.args.map(renderLogArg) });
    }
  })();
}

/**
 * A §13 LogArg as a string, because this boundary is JSON (see wire.ts).
 *
 * Bytes are described rather than transcribed, at any depth: a log line is
 * diagnostics, a base64'd megabyte helps nobody, and §14 notes that log bytes
 * may be secrets. Everything else round-trips through JSON, a BigInt as its
 * digits.
 */
function renderLogArg(a: unknown): string {
  if (typeof a === "string") return a;
  if (a instanceof Uint8Array) return describeBytes(a);
  if (a === undefined) return "undefined";
  try {
    return JSON.stringify(a, jsonLogValue) ?? String(a);
  } catch {
    // A cycle. String() would print an array's nested bytes, so say only what
    // it was.
    return Array.isArray(a) ? "[unserializable array]" : String(a);
  }
}

function jsonLogValue(_key: string, v: unknown): unknown {
  if (v instanceof Uint8Array) return describeBytes(v);
  if (typeof v === "bigint") return String(v);
  return v;
}

function describeBytes(a: Uint8Array): string {
  return `<${a.byteLength} bytes>`;
}

/**
 * Key-order-independent JSON, so `{a:1,b:2}` and `{b:2,a:1}` are one cache
 * entry. Two structurally identical configs producing two workers would be a
 * silent doubling of everything the harness does.
 */
function stableStringify(v: WireConfig | undefined): string {
  if (v === undefined) return "\u0000undefined";
  return JSON.stringify(v, (_k, val) => {
    // An encoded plain object (wire.ts) lists its entries; sort them by key.
    if (val && typeof val === "object" && Array.isArray((val as { object?: unknown }).object)) {
      const entries = [...(val as { object: [string, unknown][] }).object];
      return { object: entries.sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0)) };
    }
    return val;
  });
}
