// `@0xbow/anon-rpc-rs-node`: the browser harness's `AnonRpcWorker` API over the
// `anon-rpc` crate's embedded worker host and native Tor client.

export { ErrorCode } from "./error-code.g.js";
export type { AnonFetch, AnonOptions, PlainValue } from "./plain-values.js";
export { RpcError, type AnonRpcValue, type LogArg, type LogEntry, type LogLevel } from "./wire.g.js";
export {
  AnonRpcWorker,
  type BundleInit,
  type HostOptions,
  type RpcProvider,
  type TorConfig,
  type Value,
  type WorkerInit,
  type WorkerStart,
} from "./worker.js";
export {
  ReplacingWorker,
  WorkerPool,
  type ReplacingWorkerOptions,
  type WorkerGroup,
  type WorkerPoolOptions,
} from "./pool.js";
