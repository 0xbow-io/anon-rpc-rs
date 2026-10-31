import 'dart:convert';
import 'dart:ffi';
import 'dart:isolate';
import 'dart:typed_data';

import 'package:ffi/ffi.dart';

import 'bindings.g.dart';
import 'error.dart';
import 'error_code.g.dart';
import 'wire.g.dart';

/// Throws when the linked library is not the one these bindings were
/// generated for, before any handle is made: every call would otherwise
/// cross a mismatched ABI.
void requireMatchingLibrary() {
  if (!_libraryMatches) {
    throw StateError('the anon-rpc native library does not match this package; rebuild it');
  }
}

final bool _libraryMatches = anon_rpc_abi_version() == ANON_RPC_ABI_VERSION;

/// The bytes of a buffer the library returned, which this frees.
Uint8List take(AnonRpcBuffer buffer) {
  if (buffer.ptr == nullptr) return Uint8List(0);
  final bytes = Uint8List.fromList(buffer.ptr.asTypedList(buffer.len));
  anon_rpc_buffer_free(buffer);
  return bytes;
}

/// Throws the failure [status] reports, with the error JSON in [error]; by
/// the status alone when there is none, or it does not parse.
void check(int status, [Uint8List? error]) {
  if (status == ANON_RPC_STATUS_OK) return;
  if (status == ANON_RPC_STATUS_INVALID_HANDLE) {
    throw AnonRpcException(ErrorCode.internalError, 'invalid anon-rpc handle');
  }
  final Failure failure;
  try {
    failure = Failure.fromJson(parseWire(error ?? const [], 'failure'));
  } on AnonRpcException {
    throw AnonRpcException(errorCodeOfStatus(status), 'anon-rpc status $status');
  }
  throw AnonRpcException(
    ErrorCode.fromCode(failure.code) ?? ErrorCode.internalError,
    failure.message,
    workerCode: failure.workerCode,
    details: switch (failure.details) {
      final Map<String, Object?> details => details,
      _ => const {},
    },
  );
}

/// Calls [body] with the bytes of [data] in native memory.
T withBytes<T>(List<int> data, T Function(Pointer<Uint8>, int) body) {
  if (data.isEmpty) return body(nullptr, 0);
  final pointer = malloc<Uint8>(data.length);
  try {
    pointer.asTypedList(data.length).setAll(0, data);
    return body(pointer, data.length);
  } finally {
    malloc.free(pointer);
  }
}

/// Runs [call], which takes an error buffer, and throws its failure.
void checked(int Function(Pointer<AnonRpcBuffer>) call) {
  final error = calloc<AnonRpcBuffer>();
  try {
    check(call(error), take(error.ref));
  } finally {
    calloc.free(error);
  }
}

/// Runs [call], which takes an error buffer, and ignores its failure.
void unchecked(int Function(Pointer<AnonRpcBuffer>) call) {
  final error = calloc<AnonRpcBuffer>();
  try {
    call(error);
    take(error.ref);
  } finally {
    calloc.free(error);
  }
}

/// Starts an operation with [start], which stores its handle, then waits
/// for its JSON result and frees it.
Future<Uint8List> runOperation(int Function(Pointer<Uint64>) start) {
  final out = calloc<Uint64>();
  try {
    check(start(out));
    return finishOperation(out.value);
  } finally {
    calloc.free(out);
  }
}

/// Waits for [operation]'s JSON result on an isolate of its own, then frees
/// the operation.
Future<Uint8List> finishOperation(int operation) async {
  try {
    final (status, json) = await Isolate.run(() => _wait(operation));
    check(status, json);
    return json;
  } finally {
    anon_rpc_operation_free(operation);
  }
}

(int, Uint8List) _wait(int operation) {
  final json = calloc<AnonRpcBuffer>();
  try {
    final status = anon_rpc_operation_wait(operation, json);
    return (status, take(json.ref));
  } finally {
    calloc.free(json);
  }
}

/// Waits on an isolate of its own until body bytes arrive; an empty list
/// marks the end.
Future<Uint8List> readBody(int body) async {
  final (status, bytes, error) = await Isolate.run(() => _read(body));
  check(status, error);
  return bytes;
}

(int, Uint8List, Uint8List) _read(int body) {
  const capacity = 64 * 1024;
  final buffer = malloc<Uint8>(capacity);
  final count = calloc<Size>();
  final error = calloc<AnonRpcBuffer>();
  try {
    final status = anon_rpc_body_read(body, buffer, capacity, count, error);
    return (status, Uint8List.fromList(buffer.asTypedList(count.value)), take(error.ref));
  } finally {
    malloc.free(buffer);
    calloc.free(count);
    calloc.free(error);
  }
}

/// Waits on an isolate of its own until the request takes [data].
Future<void> writeRequestBody(int requestBody, List<int> data) async {
  final bytes = Uint8List.fromList(data);
  final (status, error) = await Isolate.run(() => _write(requestBody, bytes));
  check(status, error);
}

(int, Uint8List) _write(int requestBody, Uint8List bytes) {
  final error = calloc<AnonRpcBuffer>();
  try {
    final status = withBytes(
      bytes,
      (pointer, length) => anon_rpc_request_body_write(requestBody, pointer, length, error),
    );
    return (status, take(error.ref));
  } finally {
    calloc.free(error);
  }
}

/// Excludes the directory at [path] from iCloud and device backups, through
/// Core Foundation, which every iOS app links.
void excludeFromBackup(String path) {
  final process = DynamicLibrary.process();
  final urlFromPath = process
      .lookupFunction<
        Pointer<Void> Function(Pointer<Void>, Pointer<Uint8>, Long, Uint8),
        Pointer<Void> Function(Pointer<Void>, Pointer<Uint8>, int, int)
      >('CFURLCreateFromFileSystemRepresentation');
  final setProperty = process
      .lookupFunction<
        Uint8 Function(Pointer<Void>, Pointer<Void>, Pointer<Void>, Pointer<Void>),
        int Function(Pointer<Void>, Pointer<Void>, Pointer<Void>, Pointer<Void>)
      >('CFURLSetResourcePropertyForKey');
  final release = process.lookupFunction<Void Function(Pointer<Void>), void Function(Pointer<Void>)>('CFRelease');
  final key = process.lookup<Pointer<Void>>('kCFURLIsExcludedFromBackupKey').value;
  final yes = process.lookup<Pointer<Void>>('kCFBooleanTrue').value;

  final url = withBytes(utf8.encode(path), (bytes, length) => urlFromPath(nullptr, bytes, length, 1));
  if (url == nullptr) return;
  try {
    setProperty(url, key, yes, nullptr);
  } finally {
    release(url);
  }
}
