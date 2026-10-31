// §5 — the in-page mode of `AnonRpcWorker`, for an extension page that has a DOM.
//
// Firefox has no offscreen documents, and has no need for them: its MV3
// background is an event *page*, with a document that can hold the §6 iframe
// directly. So here the browser harness runs in place — no offscreen document
// and no remoting — pointed at the same packaged sandbox page the offscreen
// path uses.
//
// On Firefox the isolation boundary is the iframe's `sandbox` attribute, which
// §6 requires and the browser harness always applies: it places the frame at
// an opaque origin with no extension APIs. Firefox (measured on 140 and 157)
// applies NO Content Security Policy inside an extension frame that carries the
// attribute — not the extension's, and not the manifest's `sandbox` policy even
// for a page listed in `sandbox.pages` (that policy only applies to the page
// loaded without the attribute, which §6 does not allow). So list the page
// anyway, so it is right if Firefox starts applying that policy, but do not
// read the policy as a constraint on the worker there today.

import { AnonRpcWorker as BrowserHarnessWorker } from "@0xbow/anon-rpc-rs-browser-harness";
import type { AnonFetch, LogEntry } from "@0xbow/anon-rpc-rs-browser-harness";
import { assertAssetPresent } from "../background/assets.js";
import { DEFAULT_IFRAME_URL, type ExtensionWorkerInit } from "../background/OffscreenWorker.js";
import { chromeApi } from "../chrome-types.js";
import { resolveIframeUrl } from "../iframe-url.js";
import { whileHeld } from "./keep-alive.js";
import { RpcError, copyPlainValue } from "@0xbow/anon-rpc-rs-harness-core";
import { initNow } from "@0xbow/anon-rpc-rs-browser-harness/request";

export class PageWorker {
  readonly ready: Promise<void>;
  fetch: AnonFetch;

  #inner: Promise<BrowserHarnessWorker>;
  // Aborted by close(). Checked once the asset check is done, so a worker
  // closed before then is never constructed: constructing one starts its boot,
  // and the specifier read with it.
  #closed = new AbortController();
  // The worker once constructed, so close() can reach it synchronously.
  #worker?: BrowserHarnessWorker;

  /**
   * Takes the same init as the offscreen mode; `offscreenUrl` and `reuse` have
   * no meaning here (there is no offscreen document to create or to reuse a
   * booted worker from), and `iframeUrl` should be listed in `sandbox.pages`.
   */
  constructor(init: ExtensionWorkerInit) {
    // §7.1: checked here, synchronously — the browser harness would check it
    // too, but only once the asset check below lets it be constructed, which
    // would turn the constructor's TypeError into a rejected `ready`.
    const config = copyPlainValue(init.config, "config");
    // An absolute URL passes through untouched, so a cross-origin one reaches
    // the browser harness's §6 same-origin check instead of being rewritten
    // into a same-origin-looking extension URL (see resolveIframeUrl).
    const iframeUrl = resolveIframeUrl(init.iframeUrl ?? DEFAULT_IFRAME_URL);
    const isOwnPage = iframeUrl.startsWith(chromeApi().runtime.getURL(""));

    // Settles with close(), so a close during the asset check ends that wait.
    const closed = new Promise<never>((_, reject) => {
      this.#closed.signal.addEventListener("abort", () => reject(this.#closed.signal.reason), { once: true });
    });
    closed.catch(() => {});
    this.#inner = (async () => {
      // Before the iframe exists: a missing page would otherwise surface as a
      // `ready` that never settles (assets.ts). Only our own pages are checked;
      // anything else is §6's to reject, with §6's message.
      if (isOwnPage) await Promise.race([assertAssetPresent(iframeUrl, "sandboxed page"), closed]);
      this.#closed.signal.throwIfAborted();
      const { address, preExisting, specifierChainId, expectedWorkerHash } = init;
      this.#worker = new BrowserHarnessWorker({ address, config, preExisting, iframeUrl, specifierChainId, expectedWorkerHash });
      return this.#worker;
    })();

    // The page stays loaded while the worker boots and while a call is in
    // flight (keep-alive.ts).
    this.ready = whileHeld(this.#inner.then((worker) => worker.ready));
    // A caller need not await `ready`; this keeps the rejection from being
    // "unhandled" while awaiting callers still observe it.
    this.ready.catch(() => {});
    // §5: `fetch` MUST be this-bound so it works as a free function. Calls made
    // before the asset check finishes wait for it, as the browser harness
    // buffers calls made before its worker is ready (§8).
    //
    // §9.1 copies forwarded entries when fetch is called — but the browser
    // harness only sees the call after #inner settles, by which time the host
    // may have changed them (an options object reused across accounts would
    // send this call under the next account's isolationKey). So they are
    // copied here, synchronously, and the harness is handed the copies.
    this.fetch = (input, requestInit) => {
      let init: RequestInit | undefined;
      try {
        init = requestInit && initNow(requestInit);
      } catch (e) {
        return Promise.reject(e);
      }
      return whileHeld(this.#inner.then((worker) => worker.fetch(input, init)));
    };
  }

  /** §5/§13.1: the next log entry from the worker. */
  async acceptLog(opts?: { signal?: AbortSignal }): Promise<LogEntry> {
    return (await this.#inner).acceptLog(opts);
  }

  /**
   * Tears down the iframe and worker before returning, as the browser harness
   * does, or keeps them from being created if the asset check is still running.
   */
  close(): void {
    // §12: code "closed", as the worker itself and the offscreen mode report it.
    this.#closed.abort(new RpcError({ name: "Error", message: "worker closed", code: "closed" }));
    this.#worker?.close();
  }
}
