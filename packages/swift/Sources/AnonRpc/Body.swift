import AnonRpcC
import Foundation

extension AnonRpcWorker {
    /// A response body that streams from the network as it arrives, as
    /// chunks of `Data`.
    ///
    /// Cancelling the reading task cancels the transfer, and so does
    /// releasing the body before its end.
    public final class Body: AsyncSequence, @unchecked Sendable {
        public typealias Element = Data

        let handle: UInt64
        /// The worker the body streams from, kept open while the body lives.
        private let worker: AnonRpcWorker
        /// Reads copy into `buffer`, one at a time.
        private let reads = NSLock()
        private let buffer = UnsafeMutableBufferPointer<UInt8>.allocate(capacity: 64 * 1024)

        init(handle: UInt64, worker: AnonRpcWorker) {
            self.handle = handle
            self.worker = worker
        }

        deinit {
            anon_rpc_body_free(handle)
            buffer.deallocate()
        }

        /// The next chunk, empty at the end of the body. It takes bytes
        /// already in hand at once; otherwise it waits on the completion
        /// queue, then reads without blocking.
        func read() async throws -> Data {
            let handle = handle
            if Task.isCancelled {
                anon_rpc_body_cancel(handle)
            }
            if let chunk = try copyInHand() {
                return chunk
            }
            try await withTaskCancellationHandler {
                try await Completions.shared.ready { anon_rpc_body_notify(handle, $0, $1, $2) }
            } onCancel: {
                anon_rpc_body_cancel(handle)
            }
            return try copy()
        }

        /// The bytes in hand, the end of the body as an empty chunk, or nil
        /// when a read would block.
        private func copyInHand() throws -> Data? {
            reads.lock()
            defer { reads.unlock() }
            var count = 0
            var ready: UInt32 = 0
            var error = AnonRpcBuffer()
            let status = anon_rpc_body_try_read(handle, buffer.baseAddress, buffer.count, &count, &ready, &error)
            try check(status, error)
            return ready == 1 ? Data(buffer[..<count]) : nil
        }

        private func copy() throws -> Data {
            reads.lock()
            defer { reads.unlock() }
            var count = 0
            var error = AnonRpcBuffer()
            let status = anon_rpc_body_read(handle, buffer.baseAddress, buffer.count, &count, &error)
            try check(status, error)
            return Data(buffer[..<count])
        }

        public func makeAsyncIterator() -> Iterator {
            Iterator(body: self)
        }

        public struct Iterator: AsyncIteratorProtocol {
            let body: Body

            /// The next chunk, or `nil` at the end of the body.
            public mutating func next() async throws -> Data? {
                let chunk = try await body.read()
                return chunk.isEmpty ? nil : chunk
            }
        }
    }
}
