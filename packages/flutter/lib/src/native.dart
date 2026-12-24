import 'dart:async';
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

/// Waits for [operation]'s JSON result on the completion queue, then frees
/// the operation.
Future<Uint8List> finishOperation(int operation) async {
  try {
    await completions.ready((queue, token, error) => anon_rpc_operation_notify(operation, queue, token, error));
    final (status, json) = _wait(operation);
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

/// The completion queue of this isolate. One helper isolate waits on it
/// for every pending operation and body read, and ends [_lingerMs] after
/// the last one finishes, when the queue is freed.
final completions = Completions._();

class Completions {
  Completions._();

  /// How long the helper stays after the last wait finishes.
  static const _lingerMs = 1000;

  int? _queue;
  int _nextToken = 0;
  final _waiting = <int, Completer<void>>{};
  Timer? _linger;

  /// Calls [notify] with the queue, a new token and an error buffer, and
  /// completes when the library posts the token. A notify that fails throws
  /// its failure and posts nothing.
  Future<void> ready(int Function(int queue, int token, Pointer<AnonRpcBuffer> error) notify) {
    _linger?.cancel();
    _linger = null;
    final queue = _queue ?? _start();
    final token = _nextToken++;
    final ready = Completer<void>();
    _waiting[token] = ready;
    try {
      checked((error) => notify(queue, token, error));
    } catch (_) {
      _waiting.remove(token);
      _idle();
      rethrow;
    }
    return ready.future;
  }

  int _start() {
    final out = calloc<Uint64>();
    final int queue;
    try {
      checked((error) => anon_rpc_queue_new(out, error));
      queue = out.value;
    } finally {
      calloc.free(out);
    }
    _queue = queue;
    final replies = ReceivePort();
    replies.listen((message) {
      switch (message) {
        case final Uint64List tokens:
          for (final token in tokens) {
            _waiting.remove(token)?.complete();
          }
          _idle();
        case (final int status, final Uint8List error):
          replies.close();
          if (_queue == queue) {
            _queue = null;
            anon_rpc_queue_free(queue);
            _failAll(status, error);
          }
        default:
          replies.close();
      }
    });
    Isolate.spawn(_serveQueue, (queue, replies.sendPort)).catchError((Object error) {
      replies.close();
      if (_queue == queue) {
        _queue = null;
        anon_rpc_queue_free(queue);
        _failAll(ANON_RPC_STATUS_INTERNAL_ERROR, Uint8List(0));
      }
      return Isolate.current;
    });
    return queue;
  }

  void _failAll(int status, Uint8List error) {
    final failed = _waiting.values.toList();
    _waiting.clear();
    for (final waiter in failed) {
      try {
        check(status == ANON_RPC_STATUS_OK ? ANON_RPC_STATUS_INTERNAL_ERROR : status, error);
      } catch (failure, stack) {
        waiter.completeError(failure, stack);
      }
    }
  }

  /// Frees the queue [_lingerMs] after the last wait finishes, which ends
  /// the helper's wait.
  void _idle() {
    if (_waiting.isNotEmpty || _queue == null || _linger != null) return;
    _linger = Timer(const Duration(milliseconds: _lingerMs), () {
      _linger = null;
      final queue = _queue;
      if (_waiting.isNotEmpty || queue == null) return;
      _queue = null;
      anon_rpc_queue_free(queue);
    });
  }
}

/// The helper isolate's loop: waits on [queue] without a timeout and sends
/// each batch of tokens, until the queue is closed or freed.
void _serveQueue((int, SendPort) start) {
  final (queue, replies) = start;
  const batchMax = 64;
  const forever = 0xFFFFFFFF;
  final tokens = malloc<Uint64>(batchMax);
  final count = calloc<Size>();
  final error = calloc<AnonRpcBuffer>();
  try {
    for (;;) {
      final status = anon_rpc_queue_wait(queue, tokens, batchMax, forever, count, error);
      if (status != ANON_RPC_STATUS_OK) {
        replies.send((status, take(error.ref)));
        return;
      }
      replies.send(Uint64List.fromList(tokens.asTypedList(count.value)));
    }
  } finally {
    malloc.free(tokens);
    calloc.free(count);
    calloc.free(error);
  }
}

/// The blocking writes of one request body, run one at a time on an
/// isolate that lasts as long as the body.
class BodyIsolate {
  BodyIsolate._(this._requests, this._replies);

  final SendPort _requests;
  final StreamIterator<Object?> _replies;

  static Future<BodyIsolate> spawn() async {
    final replies = ReceivePort();
    try {
      await Isolate.spawn(_serve, replies.sendPort);
    } catch (_) {
      replies.close();
      rethrow;
    }
    final iterator = StreamIterator<Object?>(replies);
    await iterator.moveNext();
    return BodyIsolate._(iterator.current! as SendPort, iterator);
  }

  Future<Object?> _ask(Object message) async {
    _requests.send(message);
    await _replies.moveNext();
    return _replies.current;
  }

  /// Waits until the request body [requestBody] takes [data].
  Future<void> write(int requestBody, List<int> data) async {
    final bytes = TransferableTypedData.fromList([data is Uint8List ? data : Uint8List.fromList(data)]);
    final (status, error) = await _ask((requestBody, bytes)) as (int, Uint8List);
    check(status, error);
  }

  /// Ends the isolate.
  void close() {
    _requests.send(null);
    unawaited(_replies.cancel());
  }
}

void _serve(SendPort replies) {
  final error = calloc<AnonRpcBuffer>();
  final requests = ReceivePort();
  replies.send(requests.sendPort);
  requests.listen((message) {
    // A call that succeeds leaves the error buffer as it finds it.
    error.ref
      ..ptr = nullptr
      ..len = 0;
    switch (message) {
      case (final int requestBody, final TransferableTypedData data):
        final status = withBytes(
          data.materialize().asUint8List(),
          (pointer, length) => anon_rpc_request_body_write(requestBody, pointer, length, error),
        );
        replies.send((status, take(error.ref)));
      default:
        requests.close();
        calloc.free(error);
    }
  });
}

/// The reads of one response body, into one native buffer, each after the
/// completion queue says it will not block.
class BodyReader {
  BodyReader(this._body);

  static const _capacity = 64 * 1024;

  final int _body;
  final _buffer = malloc<Uint8>(_capacity);
  final _count = calloc<Size>();

  /// Waits until bytes of the body arrive; an empty list marks the end.
  /// Bytes already in hand return without a trip through the queue.
  Future<Uint8List> read() async {
    final ready = calloc<Uint32>();
    final inHand = calloc<AnonRpcBuffer>();
    try {
      final status = anon_rpc_body_try_read(_body, _buffer, _capacity, _count, ready, inHand);
      check(status, take(inHand.ref));
      if (ready.value == 1) return Uint8List.fromList(_buffer.asTypedList(_count.value));
    } finally {
      calloc.free(ready);
      calloc.free(inHand);
    }
    await completions.ready((queue, token, error) => anon_rpc_body_notify(_body, queue, token, error));
    final error = calloc<AnonRpcBuffer>();
    try {
      final status = anon_rpc_body_read(_body, _buffer, _capacity, _count, error);
      check(status, take(error.ref));
      return Uint8List.fromList(_buffer.asTypedList(_count.value));
    } finally {
      calloc.free(error);
    }
  }

  /// Frees the buffer.
  void close() {
    malloc.free(_buffer);
    calloc.free(_count);
  }
}
