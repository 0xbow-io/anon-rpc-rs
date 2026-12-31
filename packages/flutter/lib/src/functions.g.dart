// Generated from anon_rpc_catalog::c_abi::c_abi_exports by `cargo xtask generate`.
// ignore_for_file: type=lint

import 'dart:ffi' as ffi;

import 'bindings.g.dart' as b;

/// The library's exports, bound once from `anon_rpc_functions`: one
/// native lookup for the package rather than one for each export.
final class Exports {
  Exports._(b.AnonRpcFunctions table)
      : anon_rpc_abi_version = table.abi_version.asFunction<int Function()>(),
        anon_rpc_worker_tor = table.worker_tor.asFunction<int Function(ffi.Pointer<ffi.Uint8>, int, ffi.Pointer<ffi.Uint64>, ffi.Pointer<b.AnonRpcBuffer>)>(),
        anon_rpc_worker_direct = table.worker_direct.asFunction<int Function(ffi.Pointer<ffi.Uint64>, ffi.Pointer<b.AnonRpcBuffer>)>(),
        anon_rpc_worker_replacing = table.worker_replacing.asFunction<int Function(ffi.Pointer<ffi.Uint8>, int, ffi.Pointer<ffi.Uint64>, ffi.Pointer<b.AnonRpcBuffer>)>(),
        anon_rpc_worker_ready = table.worker_ready.asFunction<int Function(int, ffi.Pointer<ffi.Uint64>)>(),
        anon_rpc_worker_accept_log = table.worker_accept_log.asFunction<int Function(int, ffi.Pointer<ffi.Uint64>)>(),
        anon_rpc_worker_fetch = table.worker_fetch.asFunction<int Function(int, ffi.Pointer<ffi.Uint8>, int, int, ffi.Pointer<ffi.Uint8>, int, ffi.Pointer<ffi.Uint64>, ffi.Pointer<ffi.Uint64>, ffi.Pointer<b.AnonRpcBuffer>)>(),
        anon_rpc_worker_fetch_buffered = table.worker_fetch_buffered.asFunction<int Function(int, ffi.Pointer<ffi.Uint8>, int, ffi.Pointer<ffi.Uint64>, ffi.Pointer<b.AnonRpcBuffer>)>(),
        anon_rpc_worker_close = table.worker_close.asFunction<int Function(int)>(),
        anon_rpc_worker_free = table.worker_free.asFunction<int Function(int)>(),
        anon_rpc_operation_wait = table.operation_wait.asFunction<int Function(int, ffi.Pointer<b.AnonRpcBuffer>)>(),
        anon_rpc_operation_cancel = table.operation_cancel.asFunction<int Function(int)>(),
        anon_rpc_operation_free = table.operation_free.asFunction<int Function(int)>(),
        anon_rpc_body_read = table.body_read.asFunction<int Function(int, ffi.Pointer<ffi.Uint8>, int, ffi.Pointer<ffi.Size>, ffi.Pointer<b.AnonRpcBuffer>)>(),
        anon_rpc_body_try_read = table.body_try_read.asFunction<int Function(int, ffi.Pointer<ffi.Uint8>, int, ffi.Pointer<ffi.Size>, ffi.Pointer<ffi.Uint32>, ffi.Pointer<b.AnonRpcBuffer>)>(),
        anon_rpc_body_cancel = table.body_cancel.asFunction<int Function(int)>(),
        anon_rpc_body_free = table.body_free.asFunction<int Function(int)>(),
        anon_rpc_request_body_write = table.request_body_write.asFunction<int Function(int, ffi.Pointer<ffi.Uint8>, int, ffi.Pointer<b.AnonRpcBuffer>)>(),
        anon_rpc_request_body_finish = table.request_body_finish.asFunction<int Function(int)>(),
        anon_rpc_request_body_free = table.request_body_free.asFunction<int Function(int)>(),
        anon_rpc_queue_new = table.queue_new.asFunction<int Function(ffi.Pointer<ffi.Uint64>, ffi.Pointer<b.AnonRpcBuffer>)>(),
        anon_rpc_queue_wait = table.queue_wait.asFunction<int Function(int, ffi.Pointer<ffi.Uint64>, int, int, ffi.Pointer<ffi.Size>, ffi.Pointer<b.AnonRpcBuffer>)>(),
        anon_rpc_operation_notify = table.operation_notify.asFunction<int Function(int, int, int, ffi.Pointer<b.AnonRpcBuffer>)>(),
        anon_rpc_body_notify = table.body_notify.asFunction<int Function(int, int, int, ffi.Pointer<b.AnonRpcBuffer>)>(),
        anon_rpc_queue_close = table.queue_close.asFunction<int Function(int)>(),
        anon_rpc_queue_free = table.queue_free.asFunction<int Function(int)>(),
        anon_rpc_pool_new = table.pool_new.asFunction<int Function(ffi.Pointer<ffi.Uint8>, int, ffi.Pointer<ffi.Uint64>, ffi.Pointer<b.AnonRpcBuffer>)>(),
        anon_rpc_pool_group = table.pool_group.asFunction<int Function(int, ffi.Pointer<ffi.Uint8>, int, ffi.Pointer<ffi.Uint64>, ffi.Pointer<b.AnonRpcBuffer>)>(),
        anon_rpc_pool_close = table.pool_close.asFunction<int Function(int)>(),
        anon_rpc_pool_free = table.pool_free.asFunction<int Function(int)>(),
        anon_rpc_init_check = table.init_check.asFunction<int Function(int, ffi.Pointer<ffi.Uint8>, int, ffi.Pointer<b.AnonRpcBuffer>)>(),
        anon_rpc_buffer_free = table.buffer_free.asFunction<void Function(b.AnonRpcBuffer)>(),
        anon_rpc_worker_nym = table.worker_nym.asFunction<int Function(ffi.Pointer<ffi.Uint8>, int, ffi.Pointer<ffi.Uint64>, ffi.Pointer<b.AnonRpcBuffer>)>(),
        anon_rpc_worker_nox = table.worker_nox.asFunction<int Function(ffi.Pointer<ffi.Uint8>, int, ffi.Pointer<ffi.Uint64>, ffi.Pointer<b.AnonRpcBuffer>)>();

  final int Function() anon_rpc_abi_version;
  final int Function(ffi.Pointer<ffi.Uint8>, int, ffi.Pointer<ffi.Uint64>, ffi.Pointer<b.AnonRpcBuffer>) anon_rpc_worker_tor;
  final int Function(ffi.Pointer<ffi.Uint64>, ffi.Pointer<b.AnonRpcBuffer>) anon_rpc_worker_direct;
  final int Function(ffi.Pointer<ffi.Uint8>, int, ffi.Pointer<ffi.Uint64>, ffi.Pointer<b.AnonRpcBuffer>) anon_rpc_worker_replacing;
  final int Function(int, ffi.Pointer<ffi.Uint64>) anon_rpc_worker_ready;
  final int Function(int, ffi.Pointer<ffi.Uint64>) anon_rpc_worker_accept_log;
  final int Function(int, ffi.Pointer<ffi.Uint8>, int, int, ffi.Pointer<ffi.Uint8>, int, ffi.Pointer<ffi.Uint64>, ffi.Pointer<ffi.Uint64>, ffi.Pointer<b.AnonRpcBuffer>) anon_rpc_worker_fetch;
  final int Function(int, ffi.Pointer<ffi.Uint8>, int, ffi.Pointer<ffi.Uint64>, ffi.Pointer<b.AnonRpcBuffer>) anon_rpc_worker_fetch_buffered;
  final int Function(int) anon_rpc_worker_close;
  final int Function(int) anon_rpc_worker_free;
  final int Function(int, ffi.Pointer<b.AnonRpcBuffer>) anon_rpc_operation_wait;
  final int Function(int) anon_rpc_operation_cancel;
  final int Function(int) anon_rpc_operation_free;
  final int Function(int, ffi.Pointer<ffi.Uint8>, int, ffi.Pointer<ffi.Size>, ffi.Pointer<b.AnonRpcBuffer>) anon_rpc_body_read;
  final int Function(int, ffi.Pointer<ffi.Uint8>, int, ffi.Pointer<ffi.Size>, ffi.Pointer<ffi.Uint32>, ffi.Pointer<b.AnonRpcBuffer>) anon_rpc_body_try_read;
  final int Function(int) anon_rpc_body_cancel;
  final int Function(int) anon_rpc_body_free;
  final int Function(int, ffi.Pointer<ffi.Uint8>, int, ffi.Pointer<b.AnonRpcBuffer>) anon_rpc_request_body_write;
  final int Function(int) anon_rpc_request_body_finish;
  final int Function(int) anon_rpc_request_body_free;
  final int Function(ffi.Pointer<ffi.Uint64>, ffi.Pointer<b.AnonRpcBuffer>) anon_rpc_queue_new;
  final int Function(int, ffi.Pointer<ffi.Uint64>, int, int, ffi.Pointer<ffi.Size>, ffi.Pointer<b.AnonRpcBuffer>) anon_rpc_queue_wait;
  final int Function(int, int, int, ffi.Pointer<b.AnonRpcBuffer>) anon_rpc_operation_notify;
  final int Function(int, int, int, ffi.Pointer<b.AnonRpcBuffer>) anon_rpc_body_notify;
  final int Function(int) anon_rpc_queue_close;
  final int Function(int) anon_rpc_queue_free;
  final int Function(ffi.Pointer<ffi.Uint8>, int, ffi.Pointer<ffi.Uint64>, ffi.Pointer<b.AnonRpcBuffer>) anon_rpc_pool_new;
  final int Function(int, ffi.Pointer<ffi.Uint8>, int, ffi.Pointer<ffi.Uint64>, ffi.Pointer<b.AnonRpcBuffer>) anon_rpc_pool_group;
  final int Function(int) anon_rpc_pool_close;
  final int Function(int) anon_rpc_pool_free;
  final int Function(int, ffi.Pointer<ffi.Uint8>, int, ffi.Pointer<b.AnonRpcBuffer>) anon_rpc_init_check;
  final void Function(b.AnonRpcBuffer) anon_rpc_buffer_free;
  final int Function(ffi.Pointer<ffi.Uint8>, int, ffi.Pointer<ffi.Uint64>, ffi.Pointer<b.AnonRpcBuffer>) anon_rpc_worker_nym;
  final int Function(ffi.Pointer<ffi.Uint8>, int, ffi.Pointer<ffi.Uint64>, ffi.Pointer<b.AnonRpcBuffer>) anon_rpc_worker_nox;
}

/// The exports of the linked library. Throws a [StateError] when the
/// library has no table, or one of another ABI version or a smaller size.
Exports bindExports() {
  final ffi.Pointer<b.AnonRpcFunctions> table;
  try {
    table = b.anon_rpc_functions();
  } catch (_) {
    throw StateError(_mismatch);
  }
  if (table == ffi.nullptr ||
      table.ref.version != b.ANON_RPC_ABI_VERSION ||
      table.ref.size < ffi.sizeOf<b.AnonRpcFunctions>()) {
    throw StateError(_mismatch);
  }
  return Exports._(table.ref);
}

const _mismatch = 'the anon-rpc native library does not match this package; rebuild it';
