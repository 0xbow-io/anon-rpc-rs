part of 'worker.dart';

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
