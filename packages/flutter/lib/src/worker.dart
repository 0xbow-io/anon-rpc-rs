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
    _start(() async {
      if (specifierChainId != null && specifierChainId <= 0) {
        throw AnonRpcException(ErrorCode.unsupported, 'specifierChainId must be a positive integer, got $specifierChainId');
      }
      final init = SpecifierInit(
        address: address,
        config: config,
        specifierChainId: specifierChainId,
        expectedWorkerHash: expectedWorkerHash,
        storageDir: await _storage(storageDirectory),
        allowPrivateNetworks: allowPrivateNetworks,
      );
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
  /// in the app's private data directory, with one namespace per
  /// specifier address or bundle hash. The worker's own `fetch` refuses
  /// loopback and private networks unless [allowPrivateNetworks] is set.
  AnonRpcWorker.bundle(
    List<int> bundle, {
    Object? config = absent,
    String? storageDirectory,
    bool allowPrivateNetworks = false,
  }) {
    _start(() async {
      final init = WorkerSettings(
        config: config,
        storageDir: await _storage(storageDirectory),
        allowPrivateNetworks: allowPrivateNetworks,
      );
      final out = calloc<Uint64>();
      try {
        withBytes(bundle, (bundle, bundleLength) {
          withBytes(renderWire(init.toJson()), (init, initLength) {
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
    _start(() async {
      final config = TorInit(
        stateDir: stateDirectory ?? '${await _dataDirectory()}/tor-state',
        cacheDir: cacheDirectory ?? '${(await getApplicationCacheDirectory()).path}/anon-rpc/tor-cache',
      );
      final out = calloc<Uint64>();
      try {
        withBytes(renderWire(config.toJson()), (pointer, length) {
          checked((error) => anon_rpc_worker_tor(pointer, length, out, error));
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

  static Future<String> _storage(String? storageDirectory) async =>
      storageDirectory ?? '${await _dataDirectory()}/worker-storage';

  /// The `anon-rpc` directory for state that stays on this device, as in the
  /// Kotlin and Swift SDKs. On Android it is in the no-backup directory
  /// (`Context.getNoBackupFilesDir()`, the `no_backup` sibling of the files
  /// directory); elsewhere in the application-support directory, which on
  /// iOS this excludes from backup.
  static Future<String> _dataDirectory() async {
    final support = await getApplicationSupportDirectory();
    if (Platform.isAndroid) return '${support.parent.path}/no_backup/anon-rpc';
    final root = Directory('${support.path}/anon-rpc');
    if (Platform.isIOS) {
      await root.create(recursive: true);
      excludeFromBackup(root.path);
    }
    return root.path;
  }

  /// Completes when the worker is ready, or fails with the error that stops
  /// it becoming ready.
  late final Future<void> ready = () async {
    final handle = await _handle;
    await runOperation((out) => anon_rpc_worker_ready(handle, out));
  }();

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
      url: Uri.parse(response.url ?? request.url.toString()),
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
