// The background entry: the §5 API the extension calls, from a Chromium service
// worker or a Firefox background page alike.
export { AnonRpcWorker } from "./AnonRpcWorker.js";
export { DEFAULT_OFFSCREEN_URL, DEFAULT_IFRAME_URL } from "./OffscreenWorker.js";
export type { ExtensionWorkerInit } from "./OffscreenWorker.js";
export { ensureOffscreenDocument, closeOffscreenDocument } from "./offscreen.js";
export { ASSET_PATH, PKG_VERSION, assetUrl } from "./assets.js";
// The published workers, the error classes, and the Tor exit failure test, as
// the browser harness defines them; an ExtensionWorkerInit takes what
// knownWorkerInit returns.
export {
  KNOWN_WORKERS,
  RpcError,
  TOR_EXIT_FAILURE_KINDS,
  isTorExitFailure,
  knownWorker,
  knownWorkerInit,
  SpecifierChainError,
  WorkerHashMismatchError,
} from "@0xbow/anon-rpc-rs-browser-harness";
export type * from "@0xbow/anon-rpc-rs-browser-harness";
