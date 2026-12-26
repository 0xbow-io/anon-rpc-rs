/*
 * anon_rpc.h: the C ABI of anon-rpc.
 *
 * Handles. Workers, pools, operations, response bodies, request bodies
 * and completion queues are opaque uint64_t handles. A handle is never 0 and never reused. A
 * freed, unknown or mistyped handle yields ANON_RPC_STATUS_INVALID_HANDLE.
 * The caller frees each handle it receives, once, with its kind's _free.
 *
 * Statuses. Every export but anon_rpc_abi_version and anon_rpc_buffer_free
 * returns an AnonRpcStatus: ANON_RPC_STATUS_OK, a status naming a §12
 * error code of the anon-rpc specification, or
 * ANON_RPC_STATUS_INVALID_HANDLE. A panic inside the library returns
 * ANON_RPC_STATUS_INTERNAL_ERROR.
 *
 * Buffers. JSON results and errors arrive in an AnonRpcBuffer the caller
 * frees with anon_rpc_buffer_free. An export with an error buffer empties
 * it on entry and, when it fails with a §12 status, fills it with
 * {"code": ..., "message": ...}. Messages never contain request or
 * response content; branch on the code.
 *
 * Threads. Every export may be called from any thread. The blocking
 * exports (anon_rpc_operation_wait, anon_rpc_body_read,
 * anon_rpc_request_body_write and anon_rpc_queue_wait) need a thread of the
 * caller's that is not running an asynchronous runtime;
 * anon_rpc_operation_cancel, anon_rpc_body_cancel, anon_rpc_worker_close
 * and anon_rpc_queue_close wake them from another thread. An operation
 * runs on its worker's network thread; a replacing worker shares one with
 * the workers it starts. Calls of a pool's groups run on the library's own
 * event-loop thread, anon-rpc-c-abi, started on first use. The library
 * never calls back into the caller. A blocking export called on one of the
 * library's threads fails with ANON_RPC_STATUS_INTERNAL_ERROR rather than
 * wait on itself.
 *
 * Completion queues. One caller thread can serve every operation and body:
 * anon_rpc_operation_notify and anon_rpc_body_notify post the caller's
 * token to a queue once the operation's wait or the body's next read would
 * not block, and anon_rpc_queue_wait takes a batch of posted tokens.
 * anon_rpc_body_try_read reads without blocking when the body's next read
 * would not block, so a caller can try it before it notifies.
 *
 * Workers. ABI 2 starts Tor workers and the replacing workers and pools
 * built on them. anon_rpc_worker_new, anon_rpc_worker_from_bundle, and a
 * specifier or bundle start check their JSON, then fail with
 * ANON_RPC_STATUS_UNSUPPORTED: this library runs no worker bundles. A Tor
 * worker's failure carries the client's kind of failure as the torKind
 * entry of the error JSON's "details".
 *
 * Memory. The caller passes live memory of the sizes it states. A pointer
 * may be null only where its export says so, or where its length is 0.
 */
