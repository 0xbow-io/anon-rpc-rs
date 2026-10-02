// Bundled for the web by web-resolution.mjs: records what the package's
// import resolves to.
import * as harness from "@0xbow-io/anon-rpc-rs-browser-harness";
import * as entry from "@0xbow-io/anon-rpc-rs-react-native";

(globalThis as { webProbe?: unknown }).webProbe = {
  // The types are the native entry's; the bundle holds the web entry.
  worker: (entry.AnonRpcWorker as unknown) === harness.AnonRpcWorker,
  error: (entry.RpcError as unknown) === harness.RpcError,
  tor: typeof entry.AnonRpcWorker.tor,
};
