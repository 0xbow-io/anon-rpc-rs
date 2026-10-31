// `@0xbow/anon-rpc-rs-node`: the browser harness's `AnonRpcWorker` API over the
// `anon-rpc` crate's embedded worker host and native Tor client.

export { ErrorCode } from "./error-code.g.js";
export { TOR_EXIT_FAILURE_KINDS, isTorExitFailure } from "./tor-kinds.g.js";
export type { AnonFetch, AnonOptions, PlainValue } from "./plain-values.js";
export { RpcError, type AnonRpcValue, type LogArg, type LogEntry, type LogLevel } from "./wire.g.js";
export type {
  BundleInit,
  HostOptions,
  ReplacingWorkerOptions,
  RpcProvider,
  TorConfig,
  Value,
  WorkerGroup,
  WorkerInit,
  WorkerPoolOptions,
  WorkerStart,
} from "./start.js";
export { AnonRpcWorker } from "./worker.js";
export { ReplacingWorker, WorkerPool } from "./pool.js";
