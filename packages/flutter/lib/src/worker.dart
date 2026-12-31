import 'dart:async';
import 'dart:ffi';
import 'dart:io' show Directory, Platform;

import 'bindings.g.dart';
import 'error.dart';
import 'error_code.g.dart';
import 'native.dart';
import 'native_memory.dart';
import 'types.dart';
import 'wire.g.dart';

part 'pool.dart';

/// Frees the native handles of objects that are no longer referenced.
final _workers = Finalizer<int>((handle) => abi.anon_rpc_worker_free(handle));
final _bodies = Finalizer<int>((handle) => abi.anon_rpc_body_free(handle));
final _pools = Finalizer<int>((handle) => abi.anon_rpc_pool_free(handle));

/// The pool of each pool's group, which the group keeps open.
final _groupPools = Expando<WorkerPool>();

/// The worker behind each response body's controller, which its stream's
/// subscription retains. A finalized worker is closed, which fails its
/// unread bodies, so a body keeps its worker reachable for as long as the
/// body is.
final _bodyWorkers = Expando<AnonRpcWorker>();

/// An anon-rpc worker: a `fetch` served by a native Tor, Nym or Nox client.
///
/// The constructors return at once. A malformed init, such as a negative
/// deadline, throws [ErrorCode.unsupported] from the constructor, as in the
/// Swift and Kotlin packages; a failure to start fails [ready] and every
/// call. Calls made before readiness wait for it. Blocking native calls run
/// on isolates of their own, never on the calling one.
class AnonRpcWorker {
  late final Future<int> _handle;
  bool _closed = false;

  /// Start a worker over a native Tor client, which begins bootstrapping in
  /// the background. Its state lives in [stateDirectory] and its directory
  /// cache in [cacheDirectory], by default `anon-rpc/tor-state` in the app's
  /// data directory and `anon-rpc/tor-cache` in the platform cache
  /// directory.
  AnonRpcWorker.tor({String? stateDirectory, String? cacheDirectory}) {
    final start = AnonRpcWorkerStart.tor(stateDirectory: stateDirectory, cacheDirectory: cacheDirectory);
    _check(ANON_RPC_INIT_TOR, start._document().tor!.toJson());
    _startNetwork(() async => (await start._rooted()).tor!.toJson(), abi.anon_rpc_worker_tor);
  }

  /// Start a worker over a native Nym client, which begins connecting in the
  /// background. Its state lives in [stateDirectory] and its verified
  /// directory in [cacheDirectory], by default `anon-rpc/nym-state` and
  /// `anon-rpc/nym-cache` beside the Tor client's. At most [maxClients]
  /// clients are open at once, one for each isolation key: at the limit a new
  /// key closes the client that has been idle longest, and waits when none is
  /// idle. [cover] is how much cover traffic each open client sends,
  /// [NymCover.full] by default.
  AnonRpcWorker.nym({String? stateDirectory, String? cacheDirectory, int? maxClients, NymCover? cover}) {
    final start = AnonRpcWorkerStart.nym(
      stateDirectory: stateDirectory,
      cacheDirectory: cacheDirectory,
      maxClients: maxClients,
      cover: cover,
    );
    _check(ANON_RPC_INIT_NYM, start._document().nym!.toJson());
    _startNetwork(() async => (await start._rooted()).nym!.toJson(), abi.anon_rpc_worker_nym);
  }

  /// Start a worker over a native client of the Nox demo network, a testnet of
  /// a few nodes that one team runs. Don't rely on it for privacy. Its
  /// parameters are those of [AnonRpcWorker.nym], with `nox-state` and
  /// `nox-cache` as the directories.
  AnonRpcWorker.nox({String? stateDirectory, String? cacheDirectory, int? maxClients}) {
    final start = AnonRpcWorkerStart.nox(
      stateDirectory: stateDirectory,
      cacheDirectory: cacheDirectory,
      maxClients: maxClients,
    );
    _check(ANON_RPC_INIT_NOX, start._document().nox!.toJson());
    _startNetwork(() async => (await start._rooted()).nox!.toJson(), abi.anon_rpc_worker_nox);
  }

  void _startNetwork(
    Future<Object?> Function() init,
    int Function(Pointer<Uint8>, int, Pointer<Uint64>, Pointer<AnonRpcBuffer>) create,
  ) => _start(() async => _create(await init(), create));

  /// Start a worker that sends every request straight from this device,
  /// without Tor, as the Rust crate's `AnonRpcWorker::direct_for_tests`
  /// does. It is for tests: run your code against local servers without
  /// bootstrapping Tor. Its requests reach loopback and private networks,
  /// and it anonymizes nothing.
  AnonRpcWorker.direct() {
    requireMatchingLibrary();
    _start(() async {
      final out = calloc<Uint64>();
      try {
        checked((error) => abi.anon_rpc_worker_direct(out, error));
        return out.value;
      } finally {
        calloc.free(out);
      }
    });
  }

  /// A worker that starts a worker as [start] says at its first call, and
  /// starts a new one when that worker has failed or its route stops carrying
  /// calls, as the anon-rpc specification's `ReplacingWorker` does (§5.1).
  ///
  /// Among calls without an `anonOptions.isolationKey`, a worker is replaced
  /// when a call has failed or timed out with none answering since (the second
  /// such call, once one has answered), and either no call to another host is
  /// still waiting or the call timed out with no call answering meanwhile. A
  /// call under a key counts for nothing unless the worker has failed. Replacing
  /// closes the old worker, which fails the calls still on it with
  /// [ErrorCode.closed]. A call not done [callTimeout] after the worker is
  /// ready fails with [ErrorCode.timeout], its response body included. A
  /// worker not ready within [readyTimeout] is closed, and the next call
  /// starts another. No call is sent twice. [acceptLog] fails with
  /// [ErrorCode.unsupported].
  AnonRpcWorker.replacing(
    AnonRpcWorkerStart start, {
    Duration? callTimeout,
    Duration? readyTimeout,
  }) {
    ReplacingInit init(WorkerStart wire) => ReplacingInit(
      start: wire,
      callTimeoutMs: _milliseconds(callTimeout),
      readyTimeoutMs: _milliseconds(readyTimeout),
    );
    _check(ANON_RPC_INIT_REPLACING, init(start._document()).toJson());
    _start(() async => _create(init(await start._rooted()).toJson(), anon_rpc_worker_replacing));
  }

  AnonRpcWorker._group(WorkerPool pool, String key, Duration? idleClose, Duration? callTimeout) {
    _groupPools[this] = pool;
    _start(() async {
      final handle = await pool._handle;
      final group = PoolGroup(
        key: key,
        idleCloseMs: _milliseconds(idleClose),
        callTimeoutMs: _milliseconds(callTimeout),
      );
      final out = calloc<Uint64>();
      try {
        withBytes(renderWire(group.toJson()), (pointer, length) {
          checked((error) => abi.anon_rpc_pool_group(handle, pointer, length, out, error));
        });
        return out.value;
      } finally {
        calloc.free(out);
      }
    });
  }

  void _start(Future<int> Function() create) {
    _handle = create().then((handle) {
      _workers.attach(this, handle);
      if (_closed) abi.anon_rpc_worker_close(handle);
      return handle;
    });
    _handle.ignore();
  }

  /// The app's data directory on Android (`Context.getDataDir()`), under
  /// which the library keeps its own `anon-rpc` directories, as the Kotlin
  /// SDK does. The engine sets dart:io's temporary directory to
  /// `Context.getCodeCacheDir()`, or to `getCacheDir()` when that has none,
  /// and both are children of the data directory.
  static String _androidData() => Directory.systemTemp.parent.path;

  /// Completes when the worker is ready, or fails with the error that stops
  /// it becoming ready. Each read asks again: a replacing worker or a pool
  /// group starts a worker when it has none.
  Future<void> get ready async {
    final handle = await _handle;
    await runOperation((out) => abi.anon_rpc_worker_ready(handle, out));
  }

  /// Send [request] through the worker, completing once the response
  /// headers arrive; the body streams. [abortTrigger] completing cancels the
  /// fetch, or its body's transfer.
  Future<AnonRpcResponse> fetch(AnonRpcRequest request, {Future<void>? abortTrigger}) async {
    final handle = await _handle;
    final body = request.body;
    final head = renderWire(
      RequestHead(
        method: request.method,
        url: request.url.toString(),
        headers: request.headers,
        redirect: request.redirect,
        fields: request.fields.isEmpty ? null : request.fields,
      ).toJson(),
    );
    final out = calloc<Uint64>(2);
    final int operation;
    final int writer;
    try {
      withBytes(head, (head, headLength) {
        withBytes(body is List<int> ? body : const [], (bytes, bytesLength) {
          final kind = switch (body) {
            null => ANON_RPC_BODY_NONE,
            List<int>() => ANON_RPC_BODY_BYTES,
            _ => ANON_RPC_BODY_STREAM,
          };
          checked(
            (error) => abi.anon_rpc_worker_fetch(handle, head, headLength, kind, bytes, bytesLength, out, out + 1, error),
          );
        });
      });
      operation = out[0];
      writer = out[1];
    } finally {
      calloc.free(out);
    }
    // The upload starts before the headers arrive: a server may read the
    // whole body before it answers.
    if (body is Stream<List<int>>) unawaited(_upload(body, writer));

    int? responseBody;
    var aborted = false;
    abortTrigger?.then((_) {
      aborted = true;
      if (responseBody case final body?) {
        abi.anon_rpc_body_cancel(body);
      } else {
        abi.anon_rpc_operation_cancel(operation);
      }
    });
    final response = ResponseHead.fromJson(parseWire(await finishOperation(operation), 'response head'));
    // An abort that landed as the head arrived fails the fetch.
    if (aborted) {
      abi.anon_rpc_body_free(response.body);
      throw AnonRpcException(ErrorCode.cancelled, 'operation cancelled');
    }
    responseBody = response.body;
    return AnonRpcResponse.internal(
      status: response.status,
      headers: response.headers,
      url: Uri.parse(response.url),
      body: _body(response.body, this),
    );
  }

  /// Feed [body] to the request as the request reads it. A failed body
  /// fails its fetch.
  static Future<void> _upload(Stream<List<int>> body, int writer) async {
    BodyIsolate? writes;
    try {
      writes = await BodyIsolate.spawn();
      await for (final chunk in body) {
        await writes.write(writer, chunk);
      }
      abi.anon_rpc_request_body_finish(writer);
    } catch (_) {
      // Freeing an unfinished body fails the fetch.
    } finally {
      writes?.close();
      abi.anon_rpc_request_body_free(writer);
    }
  }

  /// The response body [handle] as a stream that reads only while it has a
  /// listener that is not paused, and keeps [worker] reachable.
  static Stream<List<int>> _body(int handle, AnonRpcWorker worker) {
    var cancelled = false;
    Completer<void>? resumed;
    late final StreamController<List<int>> controller;
    controller = StreamController<List<int>>(
      onListen: () async {
        final reads = BodyReader(handle);
        try {
          for (;;) {
            final chunk = await reads.read();
            if (cancelled || chunk.isEmpty) break;
            controller.add(chunk);
            if (controller.isPaused) await (resumed = Completer()).future;
          }
        } catch (error, stack) {
          if (!cancelled) controller.addError(error, stack);
        } finally {
          reads.close();
          _bodies.detach(controller);
          abi.anon_rpc_body_free(handle);
          if (!cancelled) unawaited(controller.close());
        }
      },
      onPause: () {},
      onResume: () => resumed?.complete(),
      onCancel: () {
        cancelled = true;
        abi.anon_rpc_body_cancel(handle);
        resumed?.complete();
      },
    );
    _bodies.attach(controller, handle, detach: controller);
    _bodyWorkers[controller] = worker;
    return controller.stream;
  }

  /// The next log entry, waiting for one if none is retained. After the
  /// worker fails or closes, retained entries are still delivered; then
  /// this throws.
  Future<LogEntry> acceptLog() async {
    final handle = await _handle;
    final json = await runOperation((out) => abi.anon_rpc_worker_accept_log(handle, out));
    return LogEntry.fromJson(parseWire(json, 'log entry'));
  }

  /// Close the worker: no new fetches are admitted, and in-flight fetches
  /// and unread bodies fail with [ErrorCode.closed].
  void close() {
    _closed = true;
    _handle.then(anon_rpc_worker_close, onError: (_) => 0);
  }
}

/// How a replacing worker or a [WorkerPool] starts each worker: the options
/// of one of [AnonRpcWorker]'s constructors.
class AnonRpcWorkerStart {
  AnonRpcWorkerStart._(this._document, this._dataRoot, this._cacheRoot);

  /// The start document, naming the app's roots once they are known.
  final WorkerStart Function({String? dataRoot, String? cacheRoot}) _document;

  /// Whether the start leaves a directory to the library under the app's
  /// data root, and under its cache root.
  final bool _dataRoot, _cacheRoot;

  /// The start document under this device's roots, named only for a
  /// directory the caller leaves out. On Android the data root is the
  /// no-backup directory (`Context.getNoBackupFilesDir()`) and the cache
  /// root `Context.getCacheDir()`, as for the Kotlin SDK. On iOS and macOS
  /// the library picks both roots, as it does for the Swift SDK, and on iOS
  /// excludes its `anon-rpc` directory from backup.
  Future<WorkerStart> _rooted() async {
    if (!Platform.isAndroid) return _document();
    final data = AnonRpcWorker._androidData();
    return _document(dataRoot: _dataRoot ? '$data/no_backup' : null, cacheRoot: _cacheRoot ? '$data/cache' : null);
  }

  /// As [AnonRpcWorker.tor].
  factory AnonRpcWorkerStart.tor({String? stateDirectory, String? cacheDirectory}) => AnonRpcWorkerStart._(
    ({dataRoot, cacheRoot}) => WorkerStart(
      tor: TorInit(stateDir: stateDirectory, cacheDir: cacheDirectory, dataRoot: dataRoot, cacheRoot: cacheRoot),
    ),
    stateDirectory == null,
    cacheDirectory == null,
  );

  /// As [AnonRpcWorker.nym].
  factory AnonRpcWorkerStart.nym({
    String? stateDirectory,
    String? cacheDirectory,
    int? maxClients,
    NymCover? cover,
  }) => AnonRpcWorkerStart._(
    ({dataRoot, cacheRoot}) => WorkerStart(
      nym: NymInit(
        stateDir: stateDirectory,
        cacheDir: cacheDirectory,
        dataRoot: dataRoot,
        cacheRoot: cacheRoot,
        maxClients: maxClients?.toDouble(),
        cover: cover,
      ),
    ),
    stateDirectory == null,
    cacheDirectory == null,
  );

  /// As [AnonRpcWorker.nox], over a demo network.
  factory AnonRpcWorkerStart.nox({String? stateDirectory, String? cacheDirectory, int? maxClients}) =>
      AnonRpcWorkerStart._(
        ({dataRoot, cacheRoot}) => WorkerStart(
          nox: NoxInit(
            stateDir: stateDirectory,
            cacheDir: cacheDirectory,
            dataRoot: dataRoot,
            cacheRoot: cacheRoot,
            maxClients: maxClients?.toDouble(),
          ),
        ),
        stateDirectory == null,
        cacheDirectory == null,
      );

  /// As [AnonRpcWorker.direct]: for tests only.
  factory AnonRpcWorkerStart.direct() =>
      AnonRpcWorkerStart._(({dataRoot, cacheRoot}) => const WorkerStart(direct: true), false, false);
}

/// Throws what the constructor [kind] names would throw for [init], before
/// any directory is looked up, so that a malformed init fails the call that
/// made it.
void _check(int kind, Object? init) {
  requireMatchingLibrary();
  withBytes(renderWire(init), (pointer, length) {
    checked((error) => abi.anon_rpc_init_check(kind, pointer, length, error));
  });
}

/// Create a replacing worker or a pool from [init] with [create], returning
/// its handle.
int _create(
  Object? init,
  int Function(Pointer<Uint8>, int, Pointer<Uint64>, Pointer<AnonRpcBuffer>) create,
) {
  final out = calloc<Uint64>();
  try {
    withBytes(renderWire(init), (init, initLength) {
      checked((error) => create(init, initLength, out, error));
    });
    return out.value;
  } finally {
    calloc.free(out);
  }
}

/// [duration] in the wire's milliseconds, fractions included; the library
/// checks the deadline.
double? _milliseconds(Duration? duration) => duration == null ? null : duration.inMicroseconds / 1000;
