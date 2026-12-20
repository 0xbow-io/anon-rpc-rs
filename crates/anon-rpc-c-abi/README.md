# anon-rpc-c-abi

`anon-rpc-c-abi` is the C ABI of `anon-rpc`. It exports `AnonRpcWorker` and `WorkerPool` for Swift, Kotlin and any other caller that can link a C library.

`cargo xtask generate` writes the header, `include/anon_rpc.h`, from this crate with cbindgen. The header opens with the rules for handles, statuses, buffers, threads and memory. `c_abi_exports` in `anon-rpc-catalog` lists every export, and `tests/exports.rs` holds that table, the header and the built library's symbols equal.

Metadata crosses the boundary as JSON and bodies as bytes. Every handle is an opaque `uint64_t`. Nothing calls back into the caller: a caller waits for an operation with a blocking call on a thread of its own. A caller can call every export from any thread.

## Statuses

Every export but `anon_rpc_abi_version` and `anon_rpc_buffer_free` returns an `AnonRpcStatus`.

| Status | Value | Meaning |
| --- | --- | --- |
| `ANON_RPC_STATUS_OK` | 0 | Success. |
| `ANON_RPC_STATUS_CANCELLED` | 1 | §12 `cancelled`. |
| `ANON_RPC_STATUS_CLOSED` | 2 | §12 `closed`. |
| `ANON_RPC_STATUS_RESET` | 3 | §12 `reset`. |
| `ANON_RPC_STATUS_TIMEOUT` | 4 | §12 `timeout`. |
| `ANON_RPC_STATUS_NETWORK_ERROR` | 5 | §12 `network-error`. |
| `ANON_RPC_STATUS_PROTOCOL_ERROR` | 6 | §12 `protocol-error`. |
| `ANON_RPC_STATUS_UNSUPPORTED` | 7 | §12 `unsupported`, which includes malformed input. |
| `ANON_RPC_STATUS_TOO_LARGE` | 8 | §12 `too-large`. |
| `ANON_RPC_STATUS_QUEUE_FULL` | 9 | §12 `queue-full`. |
| `ANON_RPC_STATUS_PERMISSION_DENIED` | 10 | §12 `permission-denied`. |
| `ANON_RPC_STATUS_INTERNAL_ERROR` | 11 | §12 `internal-error`, which includes a panic inside the library. |
| `ANON_RPC_STATUS_INVALID_HANDLE` | 100 | The handle is unknown, already freed, or of another kind. It reports a fault in the caller and isn't a §12 code. |

A §12 status is the code's position in `ERROR_CODES` plus one. Each export runs inside a panic boundary, so a panic returns `ANON_RPC_STATUS_INTERNAL_ERROR` and never unwinds into the caller.

An export with an error buffer empties it on entry. When the export fails with a §12 status, the buffer holds `{"code": ..., "message": ...}`. The error JSON of a worker's own failure also carries the code it failed with as `"worker_code"`. A failure with details (§8), such as `torKind`, carries them as `"details"`, a tagged plain object. A message the library writes never contains request or response content. A worker's message is the worker's own.

## Buffers and handles

An `AnonRpcBuffer` holds bytes the library allocated. The caller owns them and frees them with `anon_rpc_buffer_free`, a single time, which ignores an empty buffer. An empty buffer has a null `ptr`.

A handle is never 0 and never reused. The caller frees each handle it receives with its kind's `_free`, a single time. Dropping a worker or a pool closes it.

`anon_rpc_abi_version` returns `ANON_RPC_ABI_VERSION`, the version of the header the caller compiled against.

## Workers

Each constructor returns at once. On success, `*out_worker` receives a worker handle, which the caller frees with `anon_rpc_worker_free`.

- `anon_rpc_worker_tor` starts a worker over a native Tor client and bootstraps it in the background. Its JSON is `{"state_dir", "cache_dir", "data_root", "cache_root"}`, every field optional. A directory left out goes inside the `anon-rpc` directory under the app's data or cache root, or under the platform's directory without one.
- `anon_rpc_worker_direct` starts a worker that sends every call straight from this device, without Tor, as `AnonRpcWorker::direct_for_tests` does in Rust, and takes only its output pointers. Its calls reach loopback and private networks, and it anonymizes nothing, so use it only in tests.
- `anon_rpc_worker_new` starts a worker from its specifier contract. The worker reads the contract's `workerHash()` and `workerResolvers()` through an RPC provider the caller serves, fetches the bundle with that hash, and runs it in a sandbox. Its JSON is `{"address", "config", "specifier_chain_id", "expected_worker_hash", "storage_dir", "data_root", "allow_private_networks"}`, where only `address` is required. `*out_provider` receives the provider handle, which the caller frees with `anon_rpc_provider_free`.
- `anon_rpc_worker_from_bundle` starts a worker from bundle bytes, whose keccak256 hash is its identity. Its JSON is `{"config", "storage_dir", "data_root", "allow_private_networks"}`, every field optional.
- `anon_rpc_worker_replacing` starts a replacing worker (§5.1). It starts a worker at the first call, and starts a new one when the worker's route stops carrying calls. Its JSON is `{"start", "call_timeout_ms", "ready_timeout_ms"}`, where only `start` is required. The replacing worker's `anon_rpc_worker_accept_log` fails with `unsupported`.

A `start` holds exactly one way to start each worker. `{"tor": {...}}` takes what `anon_rpc_worker_tor` takes, `{"direct": true}` starts what `anon_rpc_worker_direct` starts, `{"specifier": {...}}` what `anon_rpc_worker_new` takes, and `{"bundle": {...}}` what `anon_rpc_worker_from_bundle` takes. A `direct` of `false` names no start. A bundle start also takes the bundle bytes, which must be empty for any other start. For a specifier start, `*out_provider` receives a provider handle that every worker started reads its specifier through. For any other start, it receives 0.

A specifier worker's storage left out goes inside the `anon-rpc` directory under `data_root`, or under the platform's local data directory without one. With `specifier_chain_id`, the worker first asks the provider for `eth_chainId` and fails with `protocol-error` on any other chain. With `expected_worker_hash` (`0x` and 64 hex digits), the worker fails with `protocol-error` before it fetches a bundle when the specifier pins another hash. An absent `config` delivers `undefined`. A config value is a tagged plain value (§9.4), as `anon-rpc-wire` describes.

On iOS, the library creates each Tor state and worker storage directory before a worker uses it. It excludes the directory from iCloud and device backups, because Tor state and worker storage belong to the device. A directory it can't create or exclude fails the worker. The empty path, which a worker refuses, is left alone.

`anon_rpc_init_check` checks a constructor's JSON, as the constructor that its `kind` selects checks it (`ANON_RPC_INIT_TOR`, `ANON_RPC_INIT_SPECIFIER`, `ANON_RPC_INIT_BUNDLE`, `ANON_RPC_INIT_REPLACING` or `ANON_RPC_INIT_POOL`), and starts nothing. The check fails with that constructor's failure and succeeds where that constructor succeeds. It doesn't check bundle bytes. A host that looks up its directories before it constructs uses the check to refuse a malformed init when the host's constructor is called. An unknown `kind` fails with `unsupported`.

## Calls

Each call writes an operation handle to `*out_operation`, which the caller frees with `anon_rpc_operation_free`.

- `anon_rpc_worker_ready` waits for the worker to be ready. Its result is `null`.
- `anon_rpc_worker_accept_log` takes the worker's next log entry, `{"level", "args"}`. An argument is a tagged log argument, as `anon-rpc-wire` describes. An embedded worker writes the arguments, so they can contain request content. Cancelling the operation before it finishes consumes no entry. After the worker closes, it still delivers retained entries, then fails with `closed`.
- `anon_rpc_worker_fetch` starts a fetch. Its head is `{"method", "url", "headers", "redirect", "fields"}`, where only `url` is required and `redirect` is `follow`, `manual` or `error`. `fields` are the forwarded entries of §9.1 as a tagged `map`, and a name §9.1 models fails the call with `unsupported`. A Tor worker reads `anonOptions.isolationKey` (§9.3), a string of 1 to 256 bytes, and calls with different keys share no circuit, connection or TLS session. The result is the response head, `{"status", "headers", "url", "body"}`, when the headers arrive. The caller owns the body handle, which outlives the operation.
- `anon_rpc_worker_fetch_buffered` starts a fetch whose request and response cross whole, for a host that can't stream them, such as the React Native module. Its request is `{"head", "body"}`, where `body` is base64 and optional. A body that isn't base64 fails with `unsupported`. The result is the whole response, `{"status", "headers", "url", "body"}`, with the body in base64.
- `anon_rpc_worker_close` admits no new fetches, and fails in-flight operations and unread bodies with `closed`. The handle stays valid until `anon_rpc_worker_free`, so that retained log entries can still be taken. Closing twice has no further effect.
- `anon_rpc_worker_free` closes the worker and frees its handle. Operations and bodies keep their handles and fail with `closed`. Freeing the handle of a pool's group leaves the group open for the pool's other handles to it.

A fetch's `body_kind` is one of these:

| Body kind | Request body |
| --- | --- |
| `ANON_RPC_BODY_NONE` | None. |
| `ANON_RPC_BODY_BYTES` | The given bytes, which the library copies and a redirect can resend. |
| `ANON_RPC_BODY_STREAM` | Bytes the caller writes through a request body handle, which `*out_request_body` receives. A redirect that needs to resend the body fails with `unsupported`. |

For any other kind, `*out_request_body` receives 0, and the pointer can be null.

## Operations and bodies

- `anon_rpc_operation_wait` blocks until the operation finishes. It returns the JSON result on success, or the error JSON with a §12 status on failure. Waiting again returns the same result. Any number of threads can wait at once.
- `anon_rpc_operation_cancel` cancels the operation unless it has finished. A blocked or later wait fails with `cancelled`, and a fetch's transfer ends.
- `anon_rpc_operation_free` frees the operation handle and cancels an operation that hasn't finished. A response body handle already returned stays valid.
- `anon_rpc_body_read` blocks until response bytes arrive, then copies up to `capacity` of them into the caller's buffer, which holds at least 1 byte. A count of 0 marks the end of the body. A failed transfer returns its status and error JSON, and so does every later read. Concurrent reads of one body take turns. A cancelled body serves none of a chunk that a read took in part.
- `anon_rpc_body_cancel` cancels the body's transfer. A blocked or later read fails with `cancelled`.
- `anon_rpc_body_free` frees the body handle and cancels a transfer that hasn't ended.
- `anon_rpc_request_body_write` blocks until the request takes the bytes, which the library copies. After the fetch ends, a write fails with the fetch's error or `cancelled`, and an empty write reports that failure too. After `anon_rpc_request_body_finish`, a write fails with `unsupported`. Write from one thread at a time.
- `anon_rpc_request_body_finish` ends the request body.
- `anon_rpc_request_body_free` frees the request body handle. An unfinished body ends in an error, which fails its fetch.

The blocking exports need a thread that isn't running an asynchronous runtime's tasks. `anon_rpc_operation_cancel`, `anon_rpc_body_cancel` and `anon_rpc_worker_close` wake them from another thread. The library runs one event-loop thread of its own, `anon-rpc-c-abi`, started on first use. A blocking export called on that thread fails with `internal-error` rather than wait on itself.

## Providers

A specifier worker reads its contract through a provider the caller serves:

- `anon_rpc_provider_next` waits for the worker's next RPC request, `{"id", "method", "params"}`. It fails with `closed` when the worker stops reading through the provider, after it has its bundle or after it closes.
- `anon_rpc_provider_respond` answers request `id` with `{"result": ...}`, the JSON-RPC result, or `{"error": message}`, which fails the worker's read with `network-error`. A response that's neither fails the read with `network-error` too, so the read never waits for an answer that can't parse, and fails the call with `unsupported`. Answering a request the worker stopped waiting for succeeds. Answering an ID never issued, or answering twice, fails with `unsupported`.
- `anon_rpc_provider_free` frees the provider handle. Outstanding and later requests fail with `network-error`, which fails a worker still reading its specifier. Operations waiting for the next request fail with `closed`.

The plain HTTP provider posts JSON-RPC requests over the plain network, without anonymity:

- `anon_rpc_http_provider_new` takes `{"url"}` and returns an HTTP provider handle, which the caller frees with `anon_rpc_http_provider_free`.
- `anon_rpc_http_provider_request` takes `{"method", "params"}` and returns an operation whose result is the JSON-RPC result. A JSON-RPC error, an HTTP error status or an unreachable endpoint fails the operation with `network-error`.
- `anon_rpc_http_provider_free` frees the handle. Requests in flight keep their operations.

## Pools

- `anon_rpc_pool_new` creates a worker pool (§5.2): replacing workers for isolation groups under one budget of live workers. Its JSON is `{"start", "max_workers", "spare", "idle_close_ms", "call_timeout_ms", "ready_timeout_ms"}`, where `start` and `max_workers` are required. `start`, the bundle bytes and `*out_provider` are as for `anon_rpc_worker_replacing`. It fails with `unsupported` when `max_workers` is 0 or `spare` exceeds it.
- `anon_rpc_pool_group` returns the pool's isolation group for `{"key", "idle_close_ms"}` as a worker handle, which the caller frees with `anon_rpc_worker_free`. `idle_close_ms` replaces the pool's for a group this call makes. Every handle for one key refers to one group until the group closes. Each call returns a handle of its own. `anon_rpc_worker_close` closes the group and frees its place, and freeing a handle leaves it open. After the pool closes, the call fails with `closed`.
- `anon_rpc_pool_close` closes every group and spare of the pool. Calls waiting for a place and later calls on its groups fail with `closed`. Closing twice has no further effect.
- `anon_rpc_pool_free` frees the pool handle, which closes the pool.

## Building

cbindgen reads the export modules in the order `src/abi/mod.rs` declares them, and the header lists the exports in that order. Blank lines between the declarations keep rustfmt from sorting them.

On Apple targets, `build.rs` makes the shared library's install name relative to the loading binary's run paths. An app that bundles the library then finds it in its own frameworks directory, not at the path it was built at. The header keeps room for a bundler, such as Flutter's, to rewrite the name to a longer one.

## Tests

The tests in `src/tests/` call the exports as a C caller does. They check what crosses the boundary: JSON in and out, handles, statuses, buffers, blocking calls woken from another thread, and the provider bridge. `tests/exports.rs` holds the export table, the header and the library's symbols equal.
