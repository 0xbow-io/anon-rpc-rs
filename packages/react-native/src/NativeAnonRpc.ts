import type { TurboModule } from "react-native";
import { TurboModuleRegistry } from "react-native";

/**
 * The native module over the Swift and Kotlin SDKs. Workers and calls are
 * numbered by the JavaScript side; values cross as JSON, text bodies as
 * strings, and other bytes as base64.
 * A failed promise rejects with the error's code (or the worker's own code)
 * as its `code`. The `create` calls, `poolGroup`, `close` and `closePool`
 * are synchronous, so they run in the order JavaScript makes them: each
 * returns `null`, or its failure as `Failure` JSON.
 */
export interface Spec extends TurboModule {
  /** A Tor worker from `TorInit` JSON. */
  createTor(workerId: number, initJson: string): string | null;
  /** A Nym worker from `NymInit` JSON. */
  createNym(workerId: number, initJson: string): string | null;
  /** A worker over the Nox demo network from `NoxInit` JSON. */
  createNox(workerId: number, initJson: string): string | null;
  /** A worker without a private network, as the Swift and Kotlin `AnonRpcWorker.direct()`: for tests only. */
  createDirect(workerId: number): string | null;
  /** A replacing worker (SPEC §5.1) from `ReplacingInit` JSON. */
  createReplacing(workerId: number, initJson: string): string | null;
  /** A worker pool (SPEC §5.2) from `PoolInit` JSON. */
  createPool(poolId: number, initJson: string): string | null;
  /** Register the pool's group that `PoolGroup` JSON names as worker `workerId`. */
  poolGroup(poolId: number, workerId: number, groupJson: string): string | null;
  closePool(poolId: number): string | null;
  ready(workerId: number, callId: number): Promise<void>;
  /**
   * Sends `BufferedRequest` JSON, `{"head", "body", "text", "text_response"}`
   * with the body as a string in `text` or as base64 in `body`, which the
   * library validates and decodes. Resolves with `BufferedResponse` JSON,
   * `{"status", "headers", "url", "body", "text"}`, once the whole body has
   * arrived: a UTF-8 body in `text`, any other in `body` as base64.
   */
  fetch(workerId: number, callId: number, requestJson: string): Promise<string>;
  /** Resolves with `{"level", "args"}` JSON, args tagged as in the C ABI. */
  acceptLog(workerId: number, callId: number): Promise<string>;
  /** Cancel a pending `fetch` or `acceptLog`, which then rejects with `cancelled`. */
  cancel(callId: number): void;
  close(workerId: number): string | null;
}

export default TurboModuleRegistry.getEnforcing<Spec>("AnonRpc");
