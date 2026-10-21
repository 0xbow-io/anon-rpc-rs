// Bundled for web by web-resolution.mjs: records what the package's
// import resolves to.
import * as harness from "@0xbow/anon-rpc-rs-browser-harness";
import * as entry from "@0xbow/anon-rpc-rs-react-native";

(globalThis as { webProbe?: unknown }).webProbe = {
  // The types are the native entry's; the bundle holds the web entry.
  worker: (entry.AnonRpcWorker as unknown) === harness.AnonRpcWorker,
  error: (entry.RpcError as unknown) === harness.RpcError,
  replacing: (entry.ReplacingWorker as unknown) === harness.ReplacingWorker,
  pool: (entry.WorkerPool as unknown) === harness.WorkerPool,
  tor: typeof entry.AnonRpcWorker.tor,
};
