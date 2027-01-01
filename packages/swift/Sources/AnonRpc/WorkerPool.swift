import AnonRpcC
import Foundation

extension AnonRpcWorker {
    /// How a replacing worker or a pool starts each worker: the options of
    /// one of `AnonRpcWorker`'s constructors.
    public enum Start: Sendable {
        /// As `tor(config:)`.
        case tor(TorConfig = .default)
        /// As `nym(config:)`.
        case nym(NymConfig = .default)
        /// As `nox(config:)`, over a demo network.
        case nox(NoxConfig = .default)
        /// As `direct()`: for tests only.
        case direct

        /// The start document.
        func wire() -> WorkerStart {
            switch self {
            case .tor(let config):
                WorkerStart(
                    tor: TorInit(stateDir: config.stateDirectory?.path, cacheDir: config.cacheDirectory?.path))
            case .nym(let config):
                WorkerStart(
                    nym: NymInit(
                        stateDir: config.stateDirectory?.path, cacheDir: config.cacheDirectory?.path,
                        maxClients: config.maxClients.map(Double.init), cover: config.cover))
            case .nox(let config):
                WorkerStart(
                    nox: NoxInit(
                        stateDir: config.stateDirectory?.path, cacheDir: config.cacheDirectory?.path,
                        maxClients: config.maxClients.map(Double.init)))
            case .direct:
                WorkerStart(direct: true)
            }
        }
    }

    /// A worker that starts a worker as `start` says at its first call, and
    /// starts a new one when that worker has failed or its route stops
    /// carrying calls, as the anon-rpc specification's `ReplacingWorker` does
    /// (§5.1). Returns at once.
    ///
    /// Among calls without an `anonOptions.isolationKey`, a worker is replaced
    /// when a call has failed or timed out with none answering since (the
    /// second such call, once one has answered), and either no call to another
    /// host is still waiting or the call timed out with no call answering
    /// meanwhile. A call under a key counts for nothing unless the worker has
    /// failed.
    /// Replacing closes the old worker, which fails the calls still on it
    /// with `closed`. A call fails with `timeout` when it has no response
    /// `callTimeout` seconds after the worker is ready; a body still open
    /// then fails with `timeout`. A worker not ready
    /// within `readyTimeout` seconds is closed, and the next call starts
    /// another. No call is sent twice.
    /// `acceptLog()` throws `unsupported`. Throws `unsupported` for a
    /// malformed start or a negative deadline.
    public static func replacing(
        _ start: Start, callTimeout: TimeInterval? = nil, readyTimeout: TimeInterval? = nil
    ) throws -> AnonRpcWorker {
        let document = ReplacingInit(
            start: start.wire(), callTimeoutMs: milliseconds(callTimeout),
            readyTimeoutMs: milliseconds(readyTimeout))
        return try replacing(wire: document)
    }

    /// `replacing(_:callTimeout:readyTimeout:)` from its wire document.
    /// Directories the start leaves out are this device's. A specifier or
    /// bundle start fails with `unsupported`.
    @_spi(AnonRpcWire) public static func replacing(wire document: ReplacingInit) throws -> AnonRpcWorker {
        AnonRpcWorker(handle: try create(try document.wire(), anon_rpc_worker_replacing))
    }
}

/// Workers for isolation groups under one budget, as the anon-rpc
/// specification's `WorkerPool` (§5.2).
///
/// Each group is a replacing worker of its own
/// (`AnonRpcWorker.replacing(_:callTimeout:readyTimeout:)`), so calls in two
/// groups never share a worker, and the pool counts every worker alive,
/// spares included, against `maxWorkers`. A group whose worker would pass the
/// budget waits, first come first served, until a group closes, idles out or
/// retires a worker; the wait counts towards `readyTimeout`. While it waits,
/// the least recently used group gives up its worker once that worker's calls
/// and response bodies are done, or at the call deadline. Which traffic
/// shares a group is yours to decide. The pool closes once it and every
/// worker from its groups are released.
public final class WorkerPool: Sendable {
    let handle: UInt64

    /// A pool whose groups start each worker as `start` says, keeping up to
    /// `spare` workers started for groups that have none and closing a
    /// group's worker after `idleClose` seconds with no call pending. Throws
    /// `unsupported` when `maxWorkers` is below 1, `spare` is negative or
    /// exceeds it, or a deadline is negative.
    public convenience init(
        start: AnonRpcWorker.Start, maxWorkers: Int, spare: Int = 0,
        idleClose: TimeInterval? = nil, callTimeout: TimeInterval? = nil,
        readyTimeout: TimeInterval? = nil
    ) throws {
        let document = PoolInit(
            start: start.wire(), maxWorkers: Double(maxWorkers), spare: Double(spare),
            idleCloseMs: milliseconds(idleClose), callTimeoutMs: milliseconds(callTimeout),
            readyTimeoutMs: milliseconds(readyTimeout))
        try self.init(wire: document)
    }

    /// The pool from its wire document. Directories the start leaves out are
    /// this device's. A specifier or bundle start fails with `unsupported`.
    @_spi(AnonRpcWire) public init(wire document: PoolInit) throws {
        handle = try create(try document.wire(), anon_rpc_pool_new)
    }

    deinit {
        anon_rpc_pool_free(handle)
    }

    /// The group named `key`, made on first use. Every worker returned for
    /// one key serves one group until it is closed; releasing them leaves
    /// it open, and `close()` on any of them closes it and frees its place.
    /// `idleClose` and `callTimeout` replace the pool's for a group this call
    /// makes. Throws `closed` once the pool is closed.
    public func group(
        _ key: String, idleClose: TimeInterval? = nil, callTimeout: TimeInterval? = nil
    ) throws -> AnonRpcWorker {
        try group(
            wire: PoolGroup(
                key: key, idleCloseMs: milliseconds(idleClose), callTimeoutMs: milliseconds(callTimeout)))
    }

    /// `group(_:idleClose:callTimeout:)` from its wire document.
    @_spi(AnonRpcWire) public func group(wire group: PoolGroup) throws -> AnonRpcWorker {
        let json = try group.wire()
        var worker: UInt64 = 0
        var error = AnonRpcBuffer()
        let status = withBytes(of: json) { anon_rpc_pool_group(handle, $0, $1, &worker, &error) }
        try check(status, error)
        return AnonRpcWorker(handle: worker, pool: self)
    }

    /// Close every group and spare; calls waiting for a place and later
    /// calls fail with `closed`. Closing twice has no further effect.
    public func close() {
        anon_rpc_pool_close(handle)
    }
}

/// Create a replacing worker or a pool from `json` with `export`, returning
/// its handle.
private func create(
    _ json: Data,
    _ export: (
        UnsafePointer<UInt8>?, Int, UnsafeMutablePointer<UInt64>?, UnsafeMutablePointer<AnonRpcBuffer>?
    ) -> AnonRpcStatus
) throws -> UInt64 {
    requireMatchingLibrary()
    var handle: UInt64 = 0
    var error = AnonRpcBuffer()
    let status = withBytes(of: json) { json, jsonLength in
        export(json, jsonLength, &handle, &error)
    }
    try check(status, error)
    return handle
}

/// `seconds` in the wire's milliseconds; the library checks the deadline.
private func milliseconds(_ seconds: TimeInterval?) -> Double? {
    seconds.map { $0 * 1000 }
}
