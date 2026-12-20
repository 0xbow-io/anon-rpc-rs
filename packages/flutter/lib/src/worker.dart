import 'dart:async';
import 'dart:ffi';
import 'dart:io' show Platform;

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

part 'pool.dart';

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
/// The constructors return at once. A malformed init, such as an invalid
/// address, throws [ErrorCode.unsupported] from the constructor, as in the
/// Swift and Kotlin packages; a failure to start fails [ready] and every
/// call. Calls made before readiness wait for it. Blocking native calls run
/// on isolates of their own, never on the calling one.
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
    _check(ANON_RPC_INIT_SPECIFIER, start._document().specifier!.toJson());
    _start(() async {
      final init = (await start._rooted()).specifier!;
      final out = calloc<Uint64>(2);
      try {
        withBytes(renderWire(init.toJson()), (pointer, length) {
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
  /// in the app's data directory, with one namespace per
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
    _check(ANON_RPC_INIT_BUNDLE, start._document().bundle!.toJson());
    _start(() async {
      final settings = (await start._rooted()).bundle!;
      final out = calloc<Uint64>();
      try {
        withBytes(bundle, (bundle, bundleLength) {
          withBytes(renderWire(settings.toJson()), (init, initLength) {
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
  /// data directory and `anon-rpc/tor-cache` in the platform cache
  /// directory.
  AnonRpcWorker.tor({String? stateDirectory, String? cacheDirectory}) {
    final start = AnonRpcWorkerStart.tor(stateDirectory: stateDirectory, cacheDirectory: cacheDirectory);
    _check(ANON_RPC_INIT_TOR, start._document().tor!.toJson());
    _start(() async {
      final init = (await start._rooted()).tor!;
      final out = calloc<Uint64>();
      try {
        withBytes(renderWire(init.toJson()), (pointer, length) {
          checked((error) => anon_rpc_worker_tor(pointer, length, out, error));
        });
        return out.value;
      } finally {
        calloc.free(out);
      }
    });
  }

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
        checked((error) => anon_rpc_worker_direct(out, error));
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
  /// starts another. No call is sent twice. When the
  /// bundle hash of a specifier start is refused, no other worker starts and
  /// every call fails with that error until [close]. [acceptLog] fails with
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
    _start(() async {
      final wire = init(await start._rooted()).toJson();
      final (handle, provider) = _create(start._bundle, wire, anon_rpc_worker_replacing);
      if (provider != 0) {
        _providers.attach(this, provider);
        if (start._rpcProvider case final rpcProvider?) unawaited(serve(rpcProvider, provider));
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
    _handle = create().then((handle) {
      _workers.attach(this, handle);
      if (_closed) anon_rpc_worker_close(handle);
      return handle;
    });
    _handle.ignore();
  }

  /// The app's data root on this device, under which the library keeps its
  /// own `anon-rpc` directory, as the Kotlin SDK does: on Android the
  /// no-backup directory (`Context.getNoBackupFilesDir()`, the `no_backup`
  /// sibling of the files directory); elsewhere the application-support
  /// directory.
  static Future<String?> _dataRoot() async {
    final support = await getApplicationSupportDirectory();
    if (Platform.isAndroid) return support.parent.uri.resolve('no_backup').toFilePath();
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
    var aborted = false;
    abortTrigger?.then((_) {
      aborted = true;
      if (responseBody case final body?) {
        anon_rpc_body_cancel(body);
      } else {
        anon_rpc_operation_cancel(operation);
      }
    });
    final response = ResponseHead.fromJson(parseWire(await finishOperation(operation), 'response head'));
    // An abort that landed as the head arrived fails the fetch.
    if (aborted) {
      anon_rpc_body_free(response.body);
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
      anon_rpc_request_body_finish(writer);
    } catch (_) {
      // Freeing an unfinished body fails the fetch.
    } finally {
      writes?.close();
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
        BodyIsolate? reads;
        try {
          reads = await BodyIsolate.spawn();
          for (;;) {
            final chunk = await reads.read(handle);
            if (cancelled || chunk.isEmpty) break;
            controller.add(chunk);
            if (controller.isPaused) await (resumed = Completer()).future;
          }
        } catch (error, stack) {
          if (!cancelled) controller.addError(error, stack);
        } finally {
          reads?.close();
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
  AnonRpcWorkerStart._(this._document, this._bundle, this._rpcProvider, this._dataRoot, this._cacheRoot);

  /// The start document, naming the app's roots once they are known.
  final WorkerStart Function({String? dataRoot, String? cacheRoot}) _document;

  /// The bundle bytes of a bundle start; empty for any other.
  final List<int> _bundle;

  /// The provider a specifier start reads through.
  final RpcProvider? _rpcProvider;

  /// Whether the start leaves a directory to the library under the app's
  /// data root, and under its cache root.
  final bool _dataRoot, _cacheRoot;

  /// The start document under this device's roots, asked of the platform
  /// only for a directory the caller leaves out. On iOS and macOS the
  /// library picks both roots, as it does for the Swift SDK, and on iOS
  /// excludes its `anon-rpc` directory from backup.
  Future<WorkerStart> _rooted() async => Platform.isIOS || Platform.isMacOS
      ? _document()
      : _document(
          dataRoot: _dataRoot ? await AnonRpcWorker._dataRoot() : null,
          cacheRoot: _cacheRoot ? (await getApplicationCacheDirectory()).path : null,
        );

  /// As [AnonRpcWorker.tor].
  factory AnonRpcWorkerStart.tor({String? stateDirectory, String? cacheDirectory}) => AnonRpcWorkerStart._(
    ({dataRoot, cacheRoot}) => WorkerStart(
      tor: TorInit(stateDir: stateDirectory, cacheDir: cacheDirectory, dataRoot: dataRoot, cacheRoot: cacheRoot),
    ),
    const [],
    null,
    stateDirectory == null,
    cacheDirectory == null,
  );

  /// As [AnonRpcWorker.direct]: for tests only.
  factory AnonRpcWorkerStart.direct() =>
      AnonRpcWorkerStart._(({dataRoot, cacheRoot}) => const WorkerStart(direct: true), const [], null, false, false);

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
  }) => AnonRpcWorkerStart._(
    ({dataRoot, cacheRoot}) => WorkerStart(
      specifier: SpecifierInit(
        address: address,
        config: config,
        specifierChainId: specifierChainId,
        expectedWorkerHash: expectedWorkerHash,
        storageDir: storageDirectory,
        dataRoot: dataRoot,
        allowPrivateNetworks: allowPrivateNetworks,
      ),
    ),
    const [],
    rpcProvider,
    storageDirectory == null,
    false,
  );

  /// As [AnonRpcWorker.bundle].
  factory AnonRpcWorkerStart.bundle(
    List<int> bundle, {
    Object? config = absent,
    String? storageDirectory,
    bool allowPrivateNetworks = false,
  }) => AnonRpcWorkerStart._(
    ({dataRoot, cacheRoot}) => WorkerStart(
      bundle: WorkerSettings(
        config: config,
        storageDir: storageDirectory,
        dataRoot: dataRoot,
        allowPrivateNetworks: allowPrivateNetworks,
      ),
    ),
    bundle,
    null,
    storageDirectory == null,
    false,
  );
}

/// Throws what the constructor [kind] names would throw for [init], before
/// any directory is looked up, so that a malformed init fails the call that
/// made it.
void _check(int kind, Object? init) {
  requireMatchingLibrary();
  withBytes(renderWire(init), (pointer, length) {
    checked((error) => anon_rpc_init_check(kind, pointer, length, error));
  });
}

(int, int) _create(
  List<int> bundle,
  Object? init,
  int Function(Pointer<Uint8>, int, Pointer<Uint8>, int, Pointer<Uint64>, Pointer<Uint64>, Pointer<AnonRpcBuffer>)
  create,
) {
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
