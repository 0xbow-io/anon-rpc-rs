// The browser harness's ReplacingWorker, failing with this package's RpcError.
//
// The harness's class makes its own `timeout` and `closed` failures with the
// harness's RpcError, which is not the class this entry exports, so
// `error instanceof RpcError` would miss them. Each such failure is remade as
// this package's RpcError; any other failure, a worker's or a start's, passes
// through as it is.

import {
  ReplacingWorker as HarnessReplacingWorker,
  RpcError as HarnessRpcError,
  type ReplaceableWorker,
  type ReplacingWorkerOptions,
} from "@0xbow/anon-rpc-rs-browser-harness/replacing-worker";
import { RpcError } from "./wire.g";

export type { ReplaceableWorker, ReplacingWorkerOptions };

export class ReplacingWorker<W extends ReplaceableWorker = ReplaceableWorker> extends HarnessReplacingWorker<W> {
  constructor(options: ReplacingWorkerOptions<W>) {
    super(options);
    const fetch = this.fetch;
    (this as { fetch: typeof fetch }).fetch = (input, init) =>
      fetch(input, init).catch((error: unknown) => {
        if (!(error instanceof HarnessRpcError)) throw error;
        throw new RpcError({ name: error.name, message: error.message, code: error.code });
      });
  }
}
