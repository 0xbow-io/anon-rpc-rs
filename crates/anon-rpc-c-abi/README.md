# anon-rpc-c-abi

`anon-rpc-c-abi` is the C ABI of `anon-rpc`. It exports `AnonRpcWorker` and `WorkerPool` for Swift, Kotlin and any other caller that can link a C library.

`cargo xtask generate` writes the header, `include/anon_rpc.h`, from this crate's Rust declarations: its public integer constants, type aliases and `#[repr(C)]` structs, and its `#[unsafe(no_mangle)] extern "C"` functions with their documentation. The header opens with `preamble.h`, the rules for handles, statuses, buffers, threads and memory. `c_abi_exports` in `anon-rpc-catalog` lists every export with its shape. `cargo xtask generate` fails when an export's Rust signature doesn't match its shape, and `tests/exports.rs` holds that table, the header and the built library's symbols equal.

Metadata crosses the boundary as JSON and bodies as bytes. Every handle is an opaque `uint64_t`. Nothing calls back into the caller. A caller waits for an operation with a blocking call on a thread of its own, or serves every operation from one thread with a [completion queue](#completion-queues). A caller can call every export from any thread.

`anon_rpc_functions` returns a table of every other export's address, `AnonRpcFunctions`, under each export's name without `anon_rpc_`. A caller that resolves each symbol at a cost, such as Dart's `@Native`, binds the table once instead. The table opens with its `size` in bytes and its `version`, which is `ANON_RPC_ABI_VERSION`. Check both before reading an entry. Entries are only appended, so a newer library's table is larger. `cargo xtask generate` writes the table from `c_abi_exports`, and `tests/exports.rs` holds each entry equal to its symbol.

## Statuses

Every export but `anon_rpc_abi_version`, `anon_rpc_buffer_free` and `anon_rpc_functions` returns an `AnonRpcStatus`.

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

An export with an error buffer empties it on entry. When the export fails with a §12 status, the buffer holds `{"code": ..., "message": ...}`. A failure with details (§8), such as `torKind`, carries them as `"details"`, a tagged plain object. A message never contains request or response content.

## Buffers and handles

An `AnonRpcBuffer` holds bytes the library allocated. The caller owns them and frees them with `anon_rpc_buffer_free`, a single time, which ignores an empty buffer. An empty buffer has a null `ptr`.

A handle is never 0 and never reused. The caller frees each handle it receives with its kind's `_free`, a single time. Dropping a worker or a pool closes it.

`anon_rpc_abi_version` returns `ANON_RPC_ABI_VERSION`, the version of the header the caller compiled against. ABI 3 drops the specifier and bundle constructors and the provider exports that ABIs 1 and 2 carried, and adds `anon_rpc_worker_direct`. ABI 4 adds the completion queue exports and `anon_rpc_body_try_read`, and changes no export of ABI 3. It also has `anon_rpc_worker_nym` and `anon_rpc_worker_nox`. A `specifier` or `bundle` start fails with `unsupported`, as [Workers](#workers) describes.

## Workers

Each constructor returns at once. On success, `*out_worker` receives a worker handle, which the caller frees with `anon_rpc_worker_free`.

- `anon_rpc_worker_tor` starts a worker over a native Tor client and bootstraps it in the background. Its JSON is `{"state_dir", "cache_dir", "data_root", "cache_root"}`, every field optional. A directory left out goes inside the `anon-rpc` directory under the app's data or cache root, or under the platform's directory without one. Where neither gives a directory, the worker fails with `unsupported`. Workers on the same pair of directories share one Tor client, which closes with the last of them; [Tor state](#tor-state) describes what it keeps on disk.
- `anon_rpc_worker_nym` starts a worker over a native client of the Nym mixnet. Its JSON is that of `anon_rpc_worker_tor` plus `"max_clients"`, an integer, and `"cover"`, which is `"full"` or `"reduced"`. [The crate's README](https://github.com/0xbow-io/anon-rpc-rs/tree/main/crates/anon-rpc#nym-and-nox) describes both and gives their defaults.
- `anon_rpc_worker_nox` starts a worker over a native client of Nox, a demo network of 10 nodes that one team runs. Its JSON is that of `anon_rpc_worker_tor` plus `"max_clients"`.
- `anon_rpc_worker_direct` starts a worker that sends every call straight from this device, without Tor, as `AnonRpcWorker::direct_for_tests` does in Rust, and takes only its output pointers. Its calls reach loopback and private networks, and it anonymizes nothing, so use it only in tests.
- `anon_rpc_worker_replacing` starts a replacing worker (§5.1). It starts a worker at the first call, and starts a new one when the worker's route stops carrying calls. Its JSON is `{"start", "call_timeout_ms", "ready_timeout_ms"}`, where only `start` is required. A Tor worker whose bootstrap waits to retry at `ready_timeout_ms` fails with `timeout` and a message that gives the bootstrap's last failure, and with that failure's `torKind` unless it's the kind of an exit failure. The replacing worker's `anon_rpc_worker_accept_log` fails with `unsupported`.

A `start` holds exactly one way to start each worker. `{"tor": {...}}`, `{"nym": {...}}` and `{"nox": {...}}` take what `anon_rpc_worker_tor`, `anon_rpc_worker_nym` and `anon_rpc_worker_nox` take, and `{"direct": true}` starts what `anon_rpc_worker_direct` starts. A `direct` of `false` names no start. The wire catalog's `{"specifier": {...}}` and `{"bundle": {...}}` starts fail with `unsupported`, because worker bundles run only in the browser harnesses.

On iOS, the library creates each state directory before a worker uses it. It excludes the directory from iCloud and device backups, because the state belongs to the device. A directory it can't create or exclude fails the worker. The empty path, which a worker refuses, is left alone.

`anon_rpc_init_check` checks a constructor's JSON, as the constructor that its `kind` selects checks it (`ANON_RPC_INIT_TOR`, `ANON_RPC_INIT_NYM`, `ANON_RPC_INIT_NOX`, `ANON_RPC_INIT_REPLACING` or `ANON_RPC_INIT_POOL`), and starts nothing. The check fails with that constructor's failure and succeeds where that constructor succeeds. A host that looks up its directories before it constructs uses the check to refuse a malformed init when the host's constructor is called. An unknown `kind` fails with `unsupported`.

### Tor state

The Tor client keeps two kinds of files:

- `state_dir` holds `guards` and `build-times`, the guards it chose and its circuit build times.
- `cache_dir` holds `consensus-microdesc`, `authority-certs` and `microdescs`, the directory documents it can download again. A later start uses a stored consensus that is still current, with the stored certificates and microdescriptors, instead of downloading them.

The client on a pair of directories takes an exclusive lock on `state_dir/state.lock` and writes the state. A client in another process that finds the lock held reads the state but doesn't write it. When the client can't load a state file, the worker moves every state file that exists, `guards` and `build-times`, aside to `<name>.<n>` with the first unused `n` from 0, logs a warning that names each, and bootstraps again once. It moves files only while its client holds the lock. Otherwise, or when the next bootstrap fails too, the worker fails with `permission-denied` and `torKind` `PersistentStateCorrupted`.

### Tor failures

A Tor worker's failure carries the client's kind of failure as the `torKind` detail, a string. The kinds are Arti's `ErrorKind` names, a public contract that every package shares, and each failure's status follows from its kind:

| Status | `torKind` |
| --- | --- |
| `permission-denied` | `FsPermissions`, `PersistentStateAccessFailed`, `PersistentStateCorrupted`, `CacheAccessFailed`, `CacheCorrupted` |
| `unsupported` | `SoftwareDeprecated`: the Tor network requires a protocol this release lacks. The worker fails every later call too, and the message asks for an update. The process keeps running. |
| `network-error` | Every other kind: `BadApiUsage`, `BootstrapRequired`, `CircuitCollapse`, `CircuitRefused`, `ClockSkew`, `ExitPolicyRejected`, `ExitTimeout`, `ForbiddenStreamTarget`, `Internal`, `InvalidStreamTarget`, `LocalNetworkError`, `NoPath`, `OnionServiceConnectionFailed`, `OnionServiceMissingClientAuth`, `OnionServiceNotFound`, `OnionServiceProtocolViolation`, `RelayIdMismatch`, `RelayTooBusy`, `RemoteConnectionRefused`, `RemoteHostNotFound`, `RemoteHostResolutionFailed`, `RemoteNetworkFailed`, `RemoteNetworkTimeout`, `RemoteStreamClosed`, `RemoteStreamError`, `RemoteStreamReset`, `TorAccessFailed`, `TorDirectoryError`, `TorNetworkTimeout`, `TorProtocolViolation`, `TransientFailure` |

A socket error before the client names a kind fails with `network-error` and no `torKind`. `ready` fails with `ClockSkew` when the device's clock disagrees with the Tor network's, which a new worker or key doesn't fix until the clock is set.

`anon_rpc_catalog::TOR_EXIT_FAILURE_KINDS` lists the kinds that mean the circuit's exit didn't open the stream. A call that failed with one can be sent again under a new `anonOptions.isolationKey`, which gets a new circuit.

### Nym and Nox failures

A Nym or Nox worker's failure carries its kind as the `nymKind` or `noxKind` detail. [The crate's README](https://github.com/0xbow-io/anon-rpc-rs/tree/main/crates/anon-rpc#nym-and-nox) lists the kinds. `ClientLimit` comes with the status `queue-full`, `PersistentStateAccessFailed` with `permission-denied`, and every other kind with `network-error`.

## Calls

Each call writes an operation handle to `*out_operation`, which the caller frees with `anon_rpc_operation_free`.

- `anon_rpc_worker_ready` waits for the worker to be ready. Its result is `null`.
- `anon_rpc_worker_accept_log` takes the worker's next log entry, `{"level", "args"}`. An argument is a tagged log argument, as `anon-rpc-wire` describes. A Tor worker logs what its client reports, such as a state file it moved aside. Cancelling the operation before it finishes consumes no entry. After the worker closes, it still delivers retained entries, then fails with `closed`.
- `anon_rpc_worker_fetch` starts a fetch. Its head is `{"method", "url", "headers", "redirect", "fields"}`, where only `url` is required and `redirect` is `follow`, `manual` or `error`. `fields` are the forwarded entries of §9.1 as a tagged `map`, and a name §9.1 models fails the call with `unsupported`. A Tor worker reads `anonOptions.isolationKey` (§9.3), a string of 1 to 256 bytes, and calls with different keys share no circuit, connection or TLS session. The result is the response head, `{"status", "headers", "url", "body"}`, when the headers arrive. The caller owns the body handle, which outlives the operation.
- `anon_rpc_worker_fetch_buffered` starts a fetch whose request and response cross whole, for a host that can't stream them, such as the React Native module. Its request is `{"head", "body", "text", "text_response"}`, where the optional body is base64 in `body` or a string in `text`, which crosses as its UTF-8 bytes. A body that isn't base64, or a request with both, fails with `unsupported`. The result is the whole response, `{"status", "headers", "url", "body", "text"}`. When the request sets `text_response` and the body is valid UTF-8, `text` holds the body and `body` is empty. Otherwise `body` holds it in base64.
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

- `anon_rpc_operation_wait` blocks until the operation finishes. It returns the JSON result on success, or the error JSON with a §12 status on failure. Waiting again returns the same result. While one thread waits, up to 64 more can wait beside it, and a wait past that fails with `queue-full`.
- `anon_rpc_operation_cancel` cancels the operation unless it has finished. A blocked or later wait fails with `cancelled`, and a fetch's transfer ends.
- `anon_rpc_operation_free` frees the operation handle and cancels an operation that hasn't finished. A response body handle already returned stays valid.
- `anon_rpc_body_read` blocks until response bytes arrive, then copies up to `capacity` of them into the caller's buffer, which holds at least 1 byte. A count of 0 marks the end of the body. A failed transfer returns its status and error JSON, and so does every later read. Concurrent reads of one body take turns, up to 64 waiting behind the one that reads, and a read past that fails with `queue-full`. A cancelled body serves none of a chunk that a read took in part.
- `anon_rpc_body_cancel` cancels the body's transfer. A blocked or later read fails with `cancelled`.
- `anon_rpc_body_free` frees the body handle and cancels a transfer that hasn't ended.
- `anon_rpc_request_body_write` blocks until the request takes the bytes, which the library copies. When the request stops reading, a write fails at once: with the fetch's error once the fetch has recorded it, and with `cancelled` before that. The operation reports the fetch's error either way. An empty write reports that failure too. After `anon_rpc_request_body_finish`, a write fails with `unsupported`. Write from one thread at a time.
- `anon_rpc_request_body_finish` ends the request body.
- `anon_rpc_request_body_free` frees the request body handle. An unfinished body ends in an error, which fails its fetch.

The blocking exports need a thread that isn't running an asynchronous runtime's tasks. `anon_rpc_operation_cancel`, `anon_rpc_body_cancel`, `anon_rpc_worker_close` and `anon_rpc_queue_close` wake them from another thread. An operation runs on its worker's network thread, so a call crosses one thread boundary each way. A replacing worker runs on one network thread with every worker it starts. Calls of a pool's groups run on the library's own event-loop thread, `anon-rpc-c-abi`, started on first use. A blocking export called on a network thread, the library's or a worker's, fails with `internal-error` rather than wait on itself.

## Completion queues

A thread blocked in `anon_rpc_operation_wait` or `anon_rpc_body_read` serves one operation or body. A completion queue lets one thread serve all of them: the caller asks for a token when an operation or body is ready, and waits for a batch of tokens.

- `anon_rpc_queue_new` creates a queue, which the caller frees with `anon_rpc_queue_free`.
- `anon_rpc_operation_notify` posts the caller's `token` to the queue when the operation finishes, or at once if it has. After the token arrives, `anon_rpc_operation_wait` returns the result without blocking. Cancelling the operation finishes it, so its token still arrives, and so does the token of an operation freed first, whose wait then reports `ANON_RPC_STATUS_INVALID_HANDLE`.
- `anon_rpc_body_notify` posts the token once response bytes, the end of the body or its failure have arrived, or at once if they have. After the token arrives, the next `anon_rpc_body_read` returns without blocking, unless another read took the bytes first. A cancelled or freed body posts its token too.
- `anon_rpc_body_try_read` reads as `anon_rpc_body_read` does when the bytes, the end of the body or its failure are in hand, and sets `*out_ready` to 1. Otherwise it returns `ANON_RPC_STATUS_OK` at once with `*out_ready` 0, and the caller notifies. A host tries first, because a body's bytes usually arrive with its head, and a read in hand skips the queue's post, wake and thread hop.
- `anon_rpc_queue_wait` blocks until at least one token is posted or `timeout_ms` passes, then copies up to `capacity` tokens into the caller's array and writes their count to `*out_len`. A timeout returns `ANON_RPC_STATUS_OK` with a count of 0. One thread waits on a queue at a time; a second fails with `unsupported`.
- `anon_rpc_queue_close` wakes the waiting thread and refuses later notifies with `closed`. After a close, a wait never blocks: it returns the tokens already posted, or fails with `closed` when there are none. A notify accepted before the close still posts its token, and a wait returns it even though the close was posted first. `anon_rpc_queue_free` closes the queue and frees its handle.

A notify that finds the result or the bytes in hand posts its token before it returns, on the caller's thread; otherwise a task on the worker's network thread posts it when they arrive. Each successful notify posts its token exactly once, and a notify that fails posts nothing. A token is any `uint64_t`; the library doesn't read it. A queue holds at most 4,096 tokens that are pending, or posted and not taken, and a notify past that fails with `queue-full`. One operation or body holds at most 64 pending notifies. A worker runs at most 1,024 operations and notifies at once on its network thread. An operation past that ends with `queue-full`, and a notify past it posts its token at once, so the caller's wait gets the result.

## Pools

- `anon_rpc_pool_new` creates a worker pool (§5.2): replacing workers for isolation groups under one budget of live workers. Its JSON is `{"start", "max_workers", "spare", "idle_close_ms", "call_timeout_ms", "ready_timeout_ms"}`, where `start` and `max_workers` are required. `start` is as for `anon_rpc_worker_replacing`. It fails with `unsupported` when `max_workers` is 0 or `spare` exceeds it.
- `anon_rpc_pool_group` returns the pool's isolation group for `{"key", "idle_close_ms", "call_timeout_ms"}` as a worker handle, which the caller frees with `anon_rpc_worker_free`. `idle_close_ms` and `call_timeout_ms` replace the pool's for a group this call makes. Every handle for one key refers to one group until the group closes. Each call returns a handle of its own. `anon_rpc_worker_close` closes the group and frees its place, and freeing a handle leaves it open. After the pool closes, the call fails with `closed`.
- `anon_rpc_pool_close` closes every group and spare of the pool. Calls waiting for a place and later calls on its groups fail with `closed`. Closing twice has no further effect.
- `anon_rpc_pool_free` frees the pool handle, which closes the pool.

## Building

`cargo xtask generate` reads the export modules in the order `src/abi/mod.rs` declares them, and the header lists the exports in that order. Blank lines between the declarations keep rustfmt from sorting them. The generator refuses a declaration under a `cfg`, because the header can't depend on the target, and any Rust type without a C name.

On Apple targets, `build.rs` makes the shared library's install name relative to the loading binary's run paths. An app that bundles the library then finds it in its own frameworks directory, not at the path it was built at. The header keeps room for a bundler, such as Flutter's, to rewrite the name to a longer one.

## Tests

The tests in `src/tests/` call the exports as a C caller does. They check what crosses the boundary: JSON in and out, handles, statuses, buffers, and blocking calls woken from another thread. They also check the tokens a completion queue posts when its operations and bodies finish, are cancelled, or are freed. `tests/exports.rs` holds the export table, the header and the library's symbols equal.
