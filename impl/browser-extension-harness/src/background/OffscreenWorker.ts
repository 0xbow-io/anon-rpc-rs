// §5 — the offscreen-document mode of `AnonRpcWorker`, for an MV3 service worker.
//
// Same shape as the browser harness's `AnonRpcWorker`, and it is not a
// reimplementation: the real one runs in the offscreen document and this
// remotes to it. What lives here is the part that has to be in the service
// worker — the §5 surface the extension's own code calls, and the pre-existing
// RPC provider §4 reads the specifier through.
//
// The reason for the split is that MV3 replaced the background PAGE with a
// service worker, which has no DOM. §6 isolation is a null-origin iframe, and
// there is nowhere to put one. The offscreen document is the DOM the extension
// is allowed to have.
//
// The service worker's own lifecycle is the other half of it. Chrome kills an
// idle service worker after ~30s, so a worker held in a module-level
// variable simply stops existing, and the next event constructs a new one. That
// is why boot is cheap here: the offscreen document keeps the booted worker and
// hands the same one back, so a reconnect costs a message rather than a
// specifier read, a bundle fetch and a keccak verification.

import type { AnonFetch, LogEntry, RpcProvider, WorkerInit } from "@0xbow/anon-rpc-rs-browser-harness";
import { IssueOrder, markWorkerFailure, normalizeRequest, toResponse, type Place } from "@0xbow/anon-rpc-rs-browser-harness/request";
import { ensureOffscreenDocument } from "./offscreen.js";
import { chromeApi, type RuntimePort } from "../chrome-types.js";
import {
  PORT_NAME,
  decodePlain,
  encodePlain,
  fromB64,
  toB64,
  toWireError,
  type FromOffscreen,
  type ToOffscreen,
  type WirePlain,
  type WireRequest,
} from "../wire.js";
import { ASSET_PATH, assertAssetPresent } from "./assets.js";
import { resolveIframeUrl } from "../iframe-url.js";
import {
  LogQueue,
  RpcError,
  SpecifierChainError,
  WorkerHashMismatchError,
  abortReason,
  checkAddress,
  normalizeWorkerHash,
  renderLogArg,
} from "@0xbow/anon-rpc-rs-harness-core";
import { BodyStreams } from "../body-stream.js";

/**
 * Default packaged paths — inside the version-stamped directory the install
 * step copies into the extension, e.g. `anon-rpc/0.3.1-1a2b3c4d/`.
 *
 * The stamp is not decoration. These two files are copies, and the code that
 * speaks to them is rebuilt from node_modules on every install, so an upgrade
 * can pair mismatched halves. Resolving the path from the build makes a stale
 * copy a missing file instead of a subtly wrong one — see assets.ts.
 *
 * Override both if you put the assets somewhere else.
 */
export const DEFAULT_OFFSCREEN_URL = `${ASSET_PATH}/offscreen.html`;
export const DEFAULT_IFRAME_URL = `${ASSET_PATH}/sandbox.html`;

export type ExtensionWorkerInit = WorkerInit & {
  /**
   * The packaged offscreen document to create, or `false` to create none.
   *
   * `false` is for an extension that already has an offscreen document of its
   * own — only one is allowed per extension — which must then call
   * `mountOffscreenHost()` itself.
   */
  offscreenUrl?: string | false;
  /**
   * The packaged page that hosts the worker — §5's `iframeUrl`, as an
   * extension-relative path.
   *
   * It MUST be listed in the manifest's `sandbox.pages`. That is what gives it
   * its own Content Security Policy, which is the only relaxable one an
   * extension has and the only way the worker's `blob:` chain can run at all.
   * The harness also applies the iframe's `sandbox` attribute regardless (§6),
   * so a missing manifest entry degrades to "opaque origin but no eval" rather
   * than to "worker code with your permissions" — but do not rely on that.
   */
  iframeUrl?: string;
  /**
   * Reuse a worker the offscreen document already booted for this
   * address+config. On by default, and the main reason this survives MV3's
   * service-worker lifecycle gracefully. Set false to force a fresh boot —
   * a re-verification of the bundle, which is what you want after an update.
   */
  reuse?: boolean;
};

type Pending = {
  resolve: (r: Response) => void;
  reject: (e: unknown) => void;
  cleanup?: () => void;
};


export class OffscreenWorker {
  readonly ready: Promise<void>;
  fetch: AnonFetch;

  #port?: RuntimePort;
  #provider?: RpcProvider;
  #calls = new Map<number, Pending>();
  #nextCallId = 1;
  #order = new IssueOrder();
  #readyResolve!: () => void;
  #readyReject!: (e: unknown) => void;
  #failed = false;
  #failure?: unknown;
  /** Buffered until the port exists, so a fetch before boot is not dropped (§8). */
  #outbox: ToOffscreen[] = [];
  // §13.1: entries forwarded from the offscreen document, where the harness
  // that produced them actually runs.
  #logs = new LogQueue<LogEntry>();
  #logsClaimed = false;
  // §9 bodies in flight across the port, both directions (body-stream.ts).
  #bodies = new BodyStreams((m) => this.#send(m));

  constructor(init: ExtensionWorkerInit) {
    // §7.1: a config that is not a §9.4 plain value fails construction. Encoded
    // now, so later host mutation cannot reach the worker.
    const config = encodePlain(init.config, "config");
    this.ready = new Promise<void>((res, rej) => {
      this.#readyResolve = res;
      this.#readyReject = rej;
    });
    // A caller need not await `ready`; this keeps the rejection from being
    // "unhandled" while awaiting callers still observe it.
    this.ready.catch(() => {});
    // §5: `fetch` MUST be this-bound so it works as a free function.
    this.fetch = this.#fetch.bind(this);
    this.#boot(init, config).catch((e) => this.#fail(e));
  }

  async #boot(init: ExtensionWorkerInit, config: WirePlain): Promise<void> {
    const provider = init.preExisting?.rpcProvider;
    if (!provider) throw new Error("preExisting.rpcProvider is required to read the specifier (§4)");
    this.#provider = provider;
    // Refused here, as the browser harness refuses them, so each keeps its TypeError.
    if (init.expectedWorkerHash !== undefined) normalizeWorkerHash(init.expectedWorkerHash);
    checkAddress(init.address);

    const chrome = chromeApi();
    const offscreenUrl = init.offscreenUrl ?? DEFAULT_OFFSCREEN_URL;
    const iframeUrl = resolveIframeUrl(init.iframeUrl ?? DEFAULT_IFRAME_URL);

    // Before anything is created: a missing asset is the one failure on this
    // path that would otherwise be a hang rather than an error (assets.ts).
    // Only OUR origin is checked — a cross-origin iframeUrl is §6's to reject,
    // with §6's message, and fetching it here would answer a different
    // question badly.
    const ownOrigin = chrome.runtime.getURL("");
    await Promise.all([
      offscreenUrl === false
        ? undefined
        : assertAssetPresent(chrome.runtime.getURL(offscreenUrl), "offscreen document"),
      iframeUrl.startsWith(ownOrigin) ? assertAssetPresent(iframeUrl, "sandboxed page") : undefined,
    ]);
    // Closed while checking: nothing is created for a worker nobody wants.
    if (this.#failed) return;

    if (offscreenUrl !== false) {
      await ensureOffscreenDocument(chrome.runtime.getURL(offscreenUrl));
      if (this.#failed) return;
    }

    const port = chrome.runtime.connect({ name: PORT_NAME });
    this.#port = port;
    port.onMessage.addListener((m) => this.#onMessage(m as FromOffscreen));
    port.onDisconnect.addListener(() => {
      // Either the offscreen document went away or this service worker is
      // being torn down. Both are fatal to THIS instance; a new one reconnects
      // and, thanks to reuse, usually finds the same worker still booted.
      this.#fail(new Error("offscreen document disconnected"));
    });

    this.#send({
      t: "boot",
      address: init.address,
      config,
      specifierChainId: init.specifierChainId,
      expectedWorkerHash: init.expectedWorkerHash,
      iframeUrl,
      reuse: init.reuse ?? true,
    });
    for (const queued of this.#outbox.splice(0)) this.#send(queued);
  }

  #send(msg: ToOffscreen): void {
    if (!this.#port) {
      this.#outbox.push(msg);
      return;
    }
    try {
      this.#port.postMessage(msg);
    } catch (e) {
      this.#fail(e);
    }
  }

  #onMessage(msg: FromOffscreen): void {
    if (this.#bodies.route(msg)) return;
    switch (msg?.t) {
      case "ready":
        this.#readyResolve();
        return;

      case "failed":
        this.#fail(
          msg.chain
            ? Object.assign(new SpecifierChainError(msg.chain.expected, msg.chain.actual), { message: msg.error.message })
            : msg.pin
              ? new WorkerHashMismatchError(msg.pin.expected, msg.pin.actual)
              : new RpcError(msg.error),
        );
        return;

      case "response": {
        const call = this.#calls.get(msg.callId);
        if (!call) return; // aborted before the answer arrived
        this.#calls.delete(msg.callId);
        if (msg.ok) {
          // The body streams in behind the headers, as the caller reads it. The
          // abort listener stays attached until the body is done — an abort
          // mid-body must still reach the worker and error the stream (#fetch)
          // — and is removed then, so a long-lived signal shared by many calls
          // does not collect a listener per call.
          const done = () => call.cleanup?.();
          const body = msg.hasBody ? this.#bodies.receive("response", msg.callId, done).stream : null;
          if (!body) done();
          call.resolve(toResponse({ status: msg.status, headers: msg.headers, body, url: msg.url }));
        } else {
          call.cleanup?.();
          const err = new RpcError(msg.error);
          // A request body still streaming has nowhere to go: stop reading the
          // caller's stream and release it, rather than leave it locked.
          this.#bodies.abort(msg.callId, err);
          call.reject(err);
        }
        return;
      }

      case "provider.request": {
        // §4: the offscreen document reads the specifier through the provider
        // the host already has, which is here.
        void Promise.resolve()
          .then(() => this.#provider!.request({ method: msg.method, params: msg.params }))
          .then(
            (value) => this.#send({ t: "provider.result", id: msg.id, ok: true, value }),
            (e) => this.#send({ t: "provider.result", id: msg.id, ok: false, error: toWireError(e) }),
          );
        return;
      }

      case "log": {
        const args = msg.args.map(decodePlain) as LogEntry["args"];
        this.#logs.push({ level: msg.level as LogEntry["level"], args });
        if (this.#logsClaimed) return;
        // §13: diagnostics. Prefixed, never parsed. This is where they go
        // when no host collects them — into the service worker's console,
        // which is at least a console someone can open.
        const fn = (console as unknown as Record<string, typeof console.log>)[msg.level] ?? console.log;
        fn.call(console, "[anon-rpc worker]", ...args.map((a) => renderLogArg(a)));
        return;
      }
    }
  }

  async #fetch(input: RequestInfo | URL, init?: Parameters<AnonFetch>[1]): Promise<Response> {
    if (this.#failed) throw this.#failure;
    // The place is taken before the body is read. Only sending waits for its
    // turn, and a call that settles before then gives the place up.
    const place = this.#order.take();
    return this.#call(place, input, init).finally(place.done);
  }

  async #call(place: Place, input: RequestInfo | URL, init?: Parameters<AnonFetch>[1]): Promise<Response> {
    const { url, requestInit: wire = {}, signal } = await normalizeRequest(input, init);
    // Closed or failed while the body was read: a call registered now would
    // never be answered or rejected.
    if (this.#failed) throw this.#failure;
    const request: WireRequest = { method: wire.method ?? "GET" };
    if (wire.headers) request.headers = wire.headers;
    if (wire.redirect) request.redirect = wire.redirect;
    // A stream body crosses chunk by chunk as the worker reads it
    // (body-stream.ts); any other crosses whole.
    const streamBody = wire.body instanceof ReadableStream ? wire.body : undefined;
    const body = wire.body instanceof Uint8Array ? wire.body : undefined;
    const forwarded = wire.forwarded && encodePlain(wire.forwarded);

    const callId = this.#nextCallId++;

    return new Promise<Response>((resolve, reject) => {
      if (signal?.aborted) {
        reject(abortReason(signal));
        return;
      }
      const pending: Pending = { resolve, reject };
      this.#calls.set(callId, pending);
      let sent = false;

      if (signal) {
        const onAbort = () => {
          // Tell the far side so it can abort the worker's call (§9), then
          // fail locally regardless — an unresponsive worker must not keep the
          // caller blocked.
          const reason = abortReason(signal);
          if (sent) this.#send({ t: "abort", callId });
          // After the headers, the abort lands on the bodies instead.
          this.#bodies.abort(callId, reason);
          if (this.#calls.delete(callId)) reject(reason);
        };
        signal.addEventListener("abort", onAbort, { once: true });
        pending.cleanup = () => signal.removeEventListener("abort", onAbort);
      }

      void place.turn.then(() => {
        if (!this.#calls.has(callId)) return;
        // Locked by the caller since fetch: it cannot be read for the worker.
        if (streamBody?.locked) {
          this.#calls.delete(callId);
          pending.cleanup?.();
          reject(new TypeError("the body stream was locked before the worker took the call"));
          return;
        }
        sent = true;
        this.#send({
          t: "fetch",
          callId,
          url,
          request,
          body: toB64(body),
          ...(streamBody ? { bodyStream: true as const } : {}),
          ...(forwarded ? { forwarded } : {}),
        });
        // After the fetch message, so the offscreen side knows the call before
        // its first pull arrives (port messages are delivered in order).
        if (streamBody) this.#bodies.send("request", callId, streamBody);
        place.done();
      });
    });
  }

  /**
   * §5/§13.1: the next log entry, forwarded from the offscreen document.
   *
   * The first call claims them, which stops them also being printed to the
   * service worker's console — the only console they had before, and one a
   * popup cannot read anyway.
   */
  acceptLog(opts?: { signal?: AbortSignal }): Promise<LogEntry> {
    this.#logsClaimed = true;
    return this.#logs.take(opts?.signal);
  }

  /**
   * Release this instance's claim on the worker. Pending and later calls fail
   * with "worker closed", code `closed`.
   *
   * The offscreen document is NOT closed: it is extension-wide, and may be
   * serving other workers or other features. The worker itself is closed once
   * nothing is using it.
   */
  close(): void {
    this.#send({ t: "close" });
    try {
      this.#port?.disconnect();
    } catch {
      /* already gone */
    }
    // §12: code "closed", as the browser harness reports it in the in-page mode.
    this.#fail(new RpcError({ name: "Error", message: "worker closed", code: "closed" }));
  }

  #fail(err: unknown): void {
    if (this.#failed) return; // failure is final (§7)
    this.#failed = true;
    this.#failure = err;
    markWorkerFailure(err);
    // Released, so the offscreen side drops this connection's claim.
    try {
      this.#port?.disconnect();
    } catch {
      /* already gone */
    }
    this.#readyReject(err);
    for (const call of this.#calls.values()) {
      call.cleanup?.();
      call.reject(err);
    }
    this.#bodies.closeAll(err);
    // §13.1: retained entries stay readable after the failure they explain.
    this.#logs.close(err);
    this.#calls.clear();
  }
}
