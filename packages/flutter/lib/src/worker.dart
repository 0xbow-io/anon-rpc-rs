import 'dart:async';
import 'dart:ffi';
import 'dart:io' show Directory, Platform;

import 'package:ffi/ffi.dart';
import 'package:http/http.dart' as http;
import 'package:path_provider/path_provider.dart';

import 'bindings.g.dart';
import 'client.dart';
import 'error.dart';
import 'error_code.g.dart';
import 'native.dart';
import 'provider.dart';
import 'types.dart';
import 'wire.g.dart';

/// Frees the native handles of objects that are no longer referenced.
final _workers = Finalizer<int>((handle) => anon_rpc_worker_free(handle));
final _providers = Finalizer<int>((handle) => anon_rpc_provider_free(handle));
final _bodies = Finalizer<int>((handle) => anon_rpc_body_free(handle));
final _pools = Finalizer<int>((handle) => anon_rpc_pool_free(handle));

/// The pool of each pool's group, which the group keeps open.
final _groupPools = Expando<WorkerPool>();

/// The worker behind each response body's controller, which its stream's
/// subscription retains. A finalized worker is closed, which fails its
/// unread bodies, so a body keeps its worker reachable for as long as the
/// body is.
final _bodyWorkers = Expando<AnonRpcWorker>();

/// An anon-rpc worker: a `fetch` served by a hash-pinned worker bundle in an
/// embedded sandbox, or by a native Tor client.
///
/// The constructors return at once. A failure to start, such as an invalid
/// address, fails [ready] and every call. Calls made before readiness wait
/// for it. Blocking native calls run on isolates of their own, never on the
/// calling one.
class AnonRpcWorker {
  late final Future<int> _handle;
  bool _closed = false;

  /// Start a worker from its specifier contract, as the JavaScript
  /// `new AnonRpcWorker({address, preExisting: {rpcProvider}})` does.
  ///
  /// The worker reads the contract's `workerHash()` and `workerResolvers()`
  /// through [rpcProvider], fetches the bundle with that hash, and runs it.
  /// When [specifierChainId] is set, the worker first asks [rpcProvider] for
  /// `eth_chainId`, and [ready] fails with `protocol-error` on any chain but
  /// the one the specifier is published on. When [expectedWorkerHash] (`0x`
  /// and 64 hex digits) is set, [ready] fails with `protocol-error`, before
  /// any bundle is fetched, when the specifier pins another hash. See
  /// [AnonRpcWorker.bundle] for [config], [storageDirectory] and
  /// [allowPrivateNetworks].
  AnonRpcWorker({
    required String address,
    Object? config = absent,
    required RpcProvider rpcProvider,
    int? specifierChainId,
    String? expectedWorkerHash,
    String? storageDirectory,
    bool allowPrivateNetworks = false,
  }) {
    final start = AnonRpcWorkerStart.specifier(
      address: address,
      config: config,
      rpcProvider: rpcProvider,
      specifierChainId: specifierChainId,
      expectedWorkerHash: expectedWorkerHash,
      storageDirectory: storageDirectory,
      allowPrivateNetworks: allowPrivateNetworks,
    );
    _start(() async {
      final (init, _, _) = await start._wire();
      final out = calloc<Uint64>(2);
      try {
        withBytes(renderWire(init.specifier!.toJson()), (pointer, length) {
          checked((error) => anon_rpc_worker_new(pointer, length, out, out + 1, error));
        });
        final provider = out[1];
        _providers.attach(this, provider);
        unawaited(serve(rpcProvider, provider));
        return out[0];
      } finally {
        calloc.free(out);
      }
    });
  }

  /// Start a worker from [bundle], whose keccak256 hash is its identity.
  ///
  /// [config] reaches the worker as `anonRpcWorker.config`. It is null, a
  /// `bool`, a finite `num`, a `String`, a `Uint8List` (bytes), or a `List`
  /// or `Map<String, Object?>` of these; a map keeps its order and arrives
  /// as a plain object. Leaving it out delivers `undefined`.
  ///
  /// Storage lives in [storageDirectory], by default `anon-rpc/worker-storage`
  /// in the app's private data directory, with one namespace per
  /// specifier address or bundle hash. The worker's own `fetch` refuses
  /// loopback and private networks unless [allowPrivateNetworks] is set.
  AnonRpcWorker.bundle(
    List<int> bundle, {
    Object? config = absent,
    String? storageDirectory,
    bool allowPrivateNetworks = false,
  }) {
    final start = AnonRpcWorkerStart.bundle(
      bundle,
      config: config,
      storageDirectory: storageDirectory,
      allowPrivateNetworks: allowPrivateNetworks,
    );
    _start(() async {
      final (init, _, _) = await start._wire();
      final out = calloc<Uint64>();
      try {
        withBytes(bundle, (bundle, bundleLength) {
          withBytes(renderWire(init.bundle!.toJson()), (init, initLength) {
            checked((error) => anon_rpc_worker_from_bundle(bundle, bundleLength, init, initLength, out, error));
          });
        });
        return out.value;
      } finally {
        calloc.free(out);
      }
    });
  }

  /// Start a worker over a native Tor client, which begins bootstrapping in
  /// the background. Its state lives in [stateDirectory] and its directory
  /// cache in [cacheDirectory], by default `anon-rpc/tor-state` in the app's
  /// private data directory and `anon-rpc/tor-cache` in the platform cache
  /// directory.
  AnonRpcWorker.tor({String? stateDirectory, String? cacheDirectory}) {
    final start = AnonRpcWorkerStart.tor(stateDirectory: stateDirectory, cacheDirectory: cacheDirectory);
    _start(() async {
      final (init, _, _) = await start._wire();
      final out = calloc<Uint64>();
      try {
        withBytes(renderWire(init.tor!.toJson()), (pointer, length) {
          checked((error) => anon_rpc_worker_tor(pointer, length, out, error));
        });
        return out.value;
      } finally {
        calloc.free(out);
      }
    });
  }

  /// A worker that starts a worker as [start] says at its first call, and
  /// starts a new one when that worker's route stops carrying calls, as the
  /// anon-rpc specification's `ReplacingWorker` does (§5.1).
  ///
  /// A worker is replaced when a call has failed or timed out with none
  /// answering since (the second such call, for a worker that has answered
  /// before), and either no call to another host is still waiting or the
  /// call timed out with no call to any host answering meanwhile. Replacing
  /// closes the old worker, which fails the calls still on it with
  /// [ErrorCode.closed]. A call still waiting [callTimeout] after the worker
  /// is ready fails with [ErrorCode.timeout]; a worker not ready within
  /// [readyTimeout] is closed, and the next call starts another.
  /// [acceptLog] fails with [ErrorCode.unsupported].
  AnonRpcWorker.replacing(AnonRpcWorkerStart start, {Duration? callTimeout, Duration? readyTimeout}) {
    _start(() async {
      final (wire, bundle, rpcProvider) = await start._wire();
      final init = ReplacingInit(
        start: wire,
        callTimeoutMs: _milliseconds(callTimeout),
        readyTimeoutMs: _milliseconds(readyTimeout),
      );
      final (handle, provider) = _create(bundle, init.toJson(), anon_rpc_worker_replacing);
      if (provider != 0) {
        _providers.attach(this, provider);
        if (rpcProvider != null) unawaited(serve(rpcProvider, provider));
      }
      return handle;
    });
  }

  AnonRpcWorker._group(WorkerPool pool, String key, Duration? idleClose) {
    _groupPools[this] = pool;
    _start(() async {
      final handle = await pool._handle;
      final group = PoolGroup(key: key, idleCloseMs: _milliseconds(idleClose));
      final out = calloc<Uint64>();
      try {
        withBytes(renderWire(group.toJson()), (pointer, length) {
          checked((error) => anon_rpc_pool_group(handle, pointer, length, out, error));
        });
        return out.value;
      } finally {
        calloc.free(out);
      }
    });
  }

  void _start(Future<int> Function() create) {
    requireMatchingLibrary();
    _handle = create().then((handle) {
      _workers.attach(this, handle);
      if (_closed) anon_rpc_worker_close(handle);
      return handle;
    });
    _handle.ignore();
  }

  /// The app's data root on this device, under which the library keeps its
  /// own `anon-rpc` directory, as the Kotlin and Swift SDKs do: on Android
  /// the no-backup directory (`Context.getNoBackupFilesDir()`, the
  /// `no_backup` sibling of the files directory); elsewhere the
  /// application-support directory, whose `anon-rpc` directory this
  /// excludes from backup on iOS.
  static Future<String> _dataRoot() async {
    final support = await getApplicationSupportDirectory();
    if (Platform.isAndroid) return '${support.parent.path}/no_backup';
    if (Platform.isIOS) {
      final own = Directory('${support.path}/anon-rpc');
      await own.create(recursive: true);
      excludeFromBackup(own.path);
    }
    return support.path;
  }

  /// Completes when the worker is ready, or fails with the error that stops
  /// it becoming ready. Each read asks again: a replacing worker or a pool
  /// group starts a worker when it has none.
  Future<void> get ready async {
    final handle = await _handle;
    await runOperation((out) => anon_rpc_worker_ready(handle, out));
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
            (error) => anon_rpc_worker_fetch(handle, head, headLength, kind, bytes, bytesLength, out, out + 1, error),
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
    abortTrigger?.then((_) {
      if (responseBody case final body?) {
        anon_rpc_body_cancel(body);
      } else {
        anon_rpc_operation_cancel(operation);
      }
    });
    final response = ResponseHead.fromJson(parseWire(await finishOperation(operation), 'response head'));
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
    try {
      await for (final chunk in body) {
        await writeRequestBody(writer, chunk);
      }
      anon_rpc_request_body_finish(writer);
    } catch (_) {
      // Freeing an unfinished body fails the fetch.
    } finally {
      anon_rpc_request_body_free(writer);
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
        try {
          for (;;) {
            final chunk = await readBody(handle);
            if (cancelled || chunk.isEmpty) break;
            controller.add(chunk);
            if (controller.isPaused) await (resumed = Completer()).future;
          }
        } catch (error, stack) {
          if (!cancelled) controller.addError(error, stack);
        } finally {
          _bodies.detach(controller);
          anon_rpc_body_free(handle);
          if (!cancelled) unawaited(controller.close());
        }
      },
      onPause: () {},
      onResume: () => resumed?.complete(),
      onCancel: () {
        cancelled = true;
        anon_rpc_body_cancel(handle);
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
    final json = await runOperation((out) => anon_rpc_worker_accept_log(handle, out));
    return LogEntry.fromJson(parseWire(json, 'log entry'));
  }

  /// Close the worker: no new fetches are admitted, and in-flight fetches
  /// and unread bodies fail with [ErrorCode.closed].
  void close() {
    _closed = true;
    _handle.then(anon_rpc_worker_close, onError: (_) => 0);
  }

  /// A `package:http` client that sends every request through this worker.
  /// Closing it leaves the worker open.
  late final http.Client client = WorkerClient(this);
}

/// How a replacing worker or a [WorkerPool] starts each worker: the options
/// of one of [AnonRpcWorker]'s constructors.
class AnonRpcWorkerStart {
  AnonRpcWorkerStart._(this._wire);

  /// The start document, the bundle bytes, and the provider a specifier
  /// start reads through.
  final Future<(WorkerStart, List<int>, RpcProvider?)> Function() _wire;

  /// As [AnonRpcWorker.tor].
  factory AnonRpcWorkerStart.tor({String? stateDirectory, String? cacheDirectory}) => AnonRpcWorkerStart._(
    () async => (
      WorkerStart(
        tor: TorInit(
          stateDir: stateDirectory,
          cacheDir: cacheDirectory,
          // Asked of the platform only for a directory the caller leaves out.
          dataRoot: stateDirectory == null ? await AnonRpcWorker._dataRoot() : null,
          cacheRoot: cacheDirectory == null ? (await getApplicationCacheDirectory()).path : null,
        ),
      ),
      const <int>[],
      null,
    ),
  );

  /// As [AnonRpcWorker.new]; every worker reads its specifier through
  /// [rpcProvider].
  factory AnonRpcWorkerStart.specifier({
    required String address,
    Object? config = absent,
    required RpcProvider rpcProvider,
    int? specifierChainId,
    String? expectedWorkerHash,
    String? storageDirectory,
    bool allowPrivateNetworks = false,
  }) => AnonRpcWorkerStart._(() async {
    final init = SpecifierInit(
      address: address,
      config: config,
      specifierChainId: specifierChainId,
      expectedWorkerHash: expectedWorkerHash,
      storageDir: storageDirectory,
      dataRoot: storageDirectory == null ? await AnonRpcWorker._dataRoot() : null,
      allowPrivateNetworks: allowPrivateNetworks,
    );
    return (WorkerStart(specifier: init), const <int>[], rpcProvider);
  });

  /// As [AnonRpcWorker.bundle].
  factory AnonRpcWorkerStart.bundle(
    List<int> bundle, {
    Object? config = absent,
    String? storageDirectory,
    bool allowPrivateNetworks = false,
  }) => AnonRpcWorkerStart._(() async {
    final settings = WorkerSettings(
      config: config,
      storageDir: storageDirectory,
      dataRoot: storageDirectory == null ? await AnonRpcWorker._dataRoot() : null,
      allowPrivateNetworks: allowPrivateNetworks,
    );
    return (WorkerStart(bundle: settings), bundle, null);
  });
}

/// Workers for isolation groups under one budget, as the anon-rpc
/// specification's `WorkerPool` (§5.2).
///
/// Each group is a replacing worker of its own ([AnonRpcWorker.replacing]),
/// so calls in two groups never share a worker, and the pool counts every
/// worker alive, spares included, against `maxWorkers`. A group whose worker
/// would pass the budget waits, first come first served, until a group
/// closes, idles out or retires a worker; the wait counts towards
/// `readyTimeout`. While it waits, the least recently used group gives up its
/// worker once that worker's calls and response bodies are done, or at the
/// call deadline. The pool keeps up to `spare` workers started for groups
/// that have none, and closes a group's worker after `idleClose` with no call
/// pending. Which traffic shares a group is yours to decide.
///
/// The constructor returns at once. An invalid budget (`maxWorkers` below
/// 1, or `spare` above it) fails every group's [AnonRpcWorker.ready] and
/// calls with [ErrorCode.unsupported]. The pool closes once it and every
/// worker from its groups are unreachable.
class WorkerPool {
  WorkerPool(
    AnonRpcWorkerStart start, {
    required int maxWorkers,
    int spare = 0,
    Duration? idleClose,
    Duration? callTimeout,
    Duration? readyTimeout,
  }) {
    _handle = () async {
      final (wire, bundle, rpcProvider) = await start._wire();
      final init = PoolInit(
        start: wire,
        maxWorkers: maxWorkers.toDouble(),
        spare: spare.toDouble(),
        idleCloseMs: _milliseconds(idleClose),
        callTimeoutMs: _milliseconds(callTimeout),
        readyTimeoutMs: _milliseconds(readyTimeout),
      );
      final (handle, provider) = _create(bundle, init.toJson(), anon_rpc_pool_new);
      _pools.attach(this, handle);
      if (provider != 0) {
        _providers.attach(this, provider);
        if (rpcProvider != null) unawaited(serve(rpcProvider, provider));
      }
      if (_closed) anon_rpc_pool_close(handle);
      return handle;
    }();
    _handle.ignore();
  }

  late final Future<int> _handle;
  bool _closed = false;

  /// The group named [key], made on first use. Every worker returned for one
  /// key serves one group until it is closed; [AnonRpcWorker.close] on any
  /// of them closes it and frees its place. [idleClose] replaces the pool's
  /// for a group this call makes. Once the pool is closed, this throws
  /// [ErrorCode.closed], and the calls of every worker it returned fail with
  /// it.
  AnonRpcWorker group(String key, {Duration? idleClose}) {
    if (_closed) throw AnonRpcException(ErrorCode.closed, 'worker pool closed');
    return AnonRpcWorker._group(this, key, idleClose);
  }

  /// Close every group and spare; calls waiting for a place and later calls
  /// fail with [ErrorCode.closed].
  void close() {
    _closed = true;
    _handle.then(anon_rpc_pool_close, onError: (_) => 0);
  }
}

/// Create a replacing worker or a pool from [bundle] and [init] with
/// [create], returning its handle and its provider handle or 0.
(int, int) _create(
  List<int> bundle,
  Object? init,
  int Function(Pointer<Uint8>, int, Pointer<Uint8>, int, Pointer<Uint64>, Pointer<Uint64>, Pointer<AnonRpcBuffer>)
  create,
) {
  requireMatchingLibrary();
  final out = calloc<Uint64>(2);
  try {
    withBytes(bundle, (bundle, bundleLength) {
      withBytes(renderWire(init), (init, initLength) {
        checked((error) => create(bundle, bundleLength, init, initLength, out, out + 1, error));
      });
    });
    return (out[0], out[1]);
  } finally {
    calloc.free(out);
  }
}

/// [duration] in the wire's milliseconds, fractions included; the library
/// checks the deadline.
double? _milliseconds(Duration? duration) => duration == null ? null : duration.inMicroseconds / 1000;
