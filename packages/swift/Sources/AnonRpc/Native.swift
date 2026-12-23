import AnonRpcC
import Foundation

/// Stops the process when the linked library is not the one these sources
/// were generated for, before any handle is made: every call would
/// otherwise cross a mismatched ABI.
func requireMatchingLibrary() {
    _ = libraryMatches
}

private let libraryMatches: Void = precondition(
    anon_rpc_abi_version() == UInt32(ANON_RPC_ABI_VERSION),
    "AnonRpcC.xcframework does not match the AnonRpc sources; rebuild it"
)

/// Takes the bytes of a buffer the library returned, and frees it.
func take(_ buffer: AnonRpcBuffer) -> Data {
    guard let pointer = buffer.ptr else { return Data() }
    let data = Data(bytes: pointer, count: buffer.len)
    anon_rpc_buffer_free(buffer)
    return data
}

/// Throws the failure a status reports, with the error JSON in `error`, and
/// frees `error`.
func check(_ status: AnonRpcStatus, _ error: AnonRpcBuffer = AnonRpcBuffer()) throws {
    let json = take(error)
    if status == ANON_RPC_STATUS_OK {
        return
    }
    if status == ANON_RPC_STATUS_INVALID_HANDLE {
        throw AnonRpcError(code: .internalError, message: "invalid anon-rpc handle")
    }
    if let failure = try? Failure(wire: json) {
        throw AnonRpcError(
            code: ErrorCode(rawValue: failure.code) ?? .internalError,
            message: failure.message,
            workerCode: failure.workerCode,
            details: details(failure.details)
        )
    }
    throw AnonRpcError(code: .fromStatus(status), message: "anon-rpc status \(status)")
}

/// The entries of a failure's details; anything other than a plain object
/// has none.
func details(_ value: AnonRpcValue?) -> [String: AnonRpcValue] {
    guard case let .map(entries)? = value else { return [:] }
    return Dictionary(entries.map { ($0.key, $0.value) }, uniquingKeysWith: { _, last in last })
}

/// The completion queue that one thread serves for every waiting operation
/// and body. The thread starts when a wait begins, and ends after
/// `lingerMs` with nothing to wait for.
final class Completions: @unchecked Sendable {
    static let shared = Completions()

    /// Tokens taken from the library in one wait.
    private static let batchMax = 64
    /// How long the thread stays after its last wait ends.
    private static let lingerMs: UInt32 = 1000
    /// The longest wait while a wait is pending, so that a long one, such
    /// as `acceptLog`, costs no wakeups.
    private static let pendingMs = UInt32.max

    private let lock = NSLock()
    private var queue: UInt64 = 0
    private var nextToken: UInt64 = 0
    private var serving = false
    private var waiting: [UInt64: CheckedContinuation<Void, Error>] = [:]

    /// Calls `notify` with the queue and a new token, and returns when the
    /// library posts the token. `notify` returns a status and fills the
    /// error buffer it is given, as `anon_rpc_operation_notify` does.
    func ready(
        _ notify: (_ queue: UInt64, _ token: UInt64, _ error: UnsafeMutablePointer<AnonRpcBuffer>)
            -> AnonRpcStatus
    ) async throws {
        try await withCheckedThrowingContinuation { (continuation: CheckedContinuation<Void, Error>) in
            let queue: UInt64
            let token: UInt64
            do {
                (queue, token) = try enter(continuation)
            } catch {
                continuation.resume(throwing: error)
                return
            }
            var error = AnonRpcBuffer()
            let status = notify(queue, token, &error)
            if status == ANON_RPC_STATUS_OK {
                return
            }
            lock.lock()
            let failed = waiting.removeValue(forKey: token)
            lock.unlock()
            do {
                try check(status, error)
            } catch {
                failed?.resume(throwing: error)
            }
        }
    }

    private func enter(_ continuation: CheckedContinuation<Void, Error>) throws -> (UInt64, UInt64) {
        lock.lock()
        defer { lock.unlock() }
        if queue == 0 {
            var created: UInt64 = 0
            var error = AnonRpcBuffer()
            try check(anon_rpc_queue_new(&created, &error), error)
            queue = created
        }
        let token = nextToken
        nextToken &+= 1
        waiting[token] = continuation
        if !serving {
            serving = true
            let queue = queue
            let thread = Thread { [self] in serve(queue) }
            thread.name = "anon-rpc.completions"
            thread.start()
        }
        return (queue, token)
    }

    private func serve(_ queue: UInt64) {
        var tokens = [UInt64](repeating: 0, count: Self.batchMax)
        while true {
            lock.lock()
            let timeoutMs = waiting.isEmpty ? Self.lingerMs : Self.pendingMs
            lock.unlock()
            var count = 0
            var error = AnonRpcBuffer()
            let status = anon_rpc_queue_wait(queue, &tokens, tokens.count, timeoutMs, &count, &error)
            let failure = Result { try check(status, error) }.failure
            lock.lock()
            var ready = tokens[..<count].compactMap { waiting.removeValue(forKey: $0) }
            if failure != nil {
                ready += waiting.values
                waiting.removeAll()
            }
            let done = failure != nil || (count == 0 && waiting.isEmpty)
            if done {
                serving = false
            }
            lock.unlock()
            for continuation in ready {
                if let failure { continuation.resume(throwing: failure) } else { continuation.resume() }
            }
            if done {
                return
            }
        }
    }
}

extension Result {
    var failure: Failure? {
        if case .failure(let failure) = self { failure } else { nil }
    }
}

/// Starts an operation with `start`, which stores its handle or throws,
/// then waits for its JSON result on the completion queue and frees it.
/// Task cancellation cancels it.
func run(_ start: (UnsafeMutablePointer<UInt64>) throws -> Void) async throws -> Data {
    var started: UInt64 = 0
    try start(&started)
    let operation = started
    defer { anon_rpc_operation_free(operation) }
    try await withTaskCancellationHandler {
        try await Completions.shared.ready { anon_rpc_operation_notify(operation, $0, $1, $2) }
    } onCancel: {
        anon_rpc_operation_cancel(operation)
    }
    var json = AnonRpcBuffer()
    let status = anon_rpc_operation_wait(operation, &json)
    if status != ANON_RPC_STATUS_OK {
        try check(status, json)
    }
    return take(json)
}

/// Calls `body` with the bytes of `data`, or a null pointer when it is empty.
func withBytes<T>(of data: Data, _ body: (UnsafePointer<UInt8>?, Int) -> T) -> T {
    data.withUnsafeBytes { bytes in
        body(bytes.bindMemory(to: UInt8.self).baseAddress, bytes.count)
    }
}
