// The browser harness's ReplacingWorker and WorkerPool, failing with this
// package's RpcError.
//
// The harness's classes make their own `timeout` and `closed` failures with
// the harness's RpcError, which is not the class this entry exports, so
// `error instanceof RpcError` would miss them. Each such failure is remade as
// this package's RpcError; any other failure, a worker's or a start's, passes
// through as it is.

import {
  ReplacingWorker as HarnessReplacingWorker,
  RpcError as HarnessRpcError,
  WorkerPool as HarnessWorkerPool,
  type ReplaceableWorker,
  type ReplacingWorkerOptions,
  type WorkerGroup,
  type WorkerPoolOptions,
} from "@0xbow/anon-rpc-rs-browser-harness/replacing-worker";
import { RpcError } from "./wire.g";

export type { ReplaceableWorker, ReplacingWorkerOptions, WorkerGroup, WorkerPoolOptions };

function remake(error: unknown): never {
  if (!(error instanceof HarnessRpcError)) throw error;
  throw new RpcError({ name: error.name, message: error.message, code: error.code });
}

export class ReplacingWorker<W extends ReplaceableWorker = ReplaceableWorker> extends HarnessReplacingWorker<W> {
  constructor(options: ReplacingWorkerOptions<W>) {
    super(options);
    const fetch = this.fetch;
    (this as { fetch: typeof fetch }).fetch = (input, init) => fetch(input, init).catch(remake);
  }

  override ready(): Promise<void> {
    return super.ready().catch(remake);
  }
}

export class WorkerPool<W extends ReplaceableWorker = ReplaceableWorker> extends HarnessWorkerPool<W> {
  override group(key: string, options?: { idleCloseMs?: number }): WorkerGroup {
    let group: WorkerGroup;
    try {
      group = super.group(key, options);
    } catch (error) {
      remake(error);
    }
    return {
      fetch: (input, init) => group.fetch(input, init).catch(remake),
      ready: () => group.ready().catch(remake),
      close: () => group.close(),
    };
  }
}
