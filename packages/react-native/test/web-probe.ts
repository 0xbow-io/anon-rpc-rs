// Bundled for web by web-resolution.mjs: records what the package's
// import resolves to.
import * as harness from "@0xbow/anon-rpc-rs-browser-harness";
import * as entry from "@0xbow/anon-rpc-rs-react-native";

(globalThis as { webProbe?: unknown }).webProbe = {
  // The types are the native entry's; the bundle holds the web entry.
  worker: (entry.AnonRpcWorker as unknown) === harness.AnonRpcWorker,
  error: (entry.RpcError as unknown) === harness.RpcError,
  // The web entry's take a `start` description and run the harness's.
  replacing: entry.ReplacingWorker.prototype instanceof harness.ReplacingWorker,
  pool: entry.WorkerPool.prototype instanceof harness.WorkerPool,
  tor: typeof entry.AnonRpcWorker.tor,
  // A start that names two forms is refused, as the native entry's crate does.
  ambiguous: (() => {
    try {
      new entry.ReplacingWorker({ start: { tor: {}, specifier: {} } as never });
      return "accepted";
    } catch (error) {
      return (error as { code?: string }).code;
    }
  })(),
};
