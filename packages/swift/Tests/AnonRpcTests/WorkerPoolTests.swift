import AnonRpc
import Foundation
import Testing

/// Replacing workers and pools through the shipped C ABI, over the
/// passthrough guest, which forwards each call with its own `fetch`.
@Suite struct WorkerPoolTests {
    static let start = AnonRpcWorker.Start.bundle(
        WorkerHostTests.passthrough, storageDirectory: temporaryStorage(), allowPrivateNetworks: true)

    /// A server that answers every request `ok`.
    static func ok() -> LocalServer {
        LocalServer { connection in
            _ = connection.readHead()
            connection.write("HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nok")
        }
    }

    static func text(_ worker: AnonRpcWorker, _ url: URL) async throws -> String {
        String(decoding: try await worker.data(for: URLRequest(url: url)).0, as: UTF8.self)
    }

    @Test func aReplacingWorkerAnswersAfterAFailedCall() async throws {
        let worker = try AnonRpcWorker.replacing(Self.start, callTimeout: 5)
        // Nothing listens on port 1, so the first call fails; the crate's tests cover replacement.
        await #expect(throws: AnonRpcError.self) {
            try await Self.text(worker, URL(string: "http://127.0.0.1:1/")!)
        }
        let server = Self.ok()
        #expect(try await Self.text(worker, server.url()) == "ok")
        await #expect { _ = try await worker.acceptLog() } throws: { code(of: $0) == .unsupported }
    }

    @Test func aReplacingSpecifierWorkerReadsThroughItsProvider() async throws {
        let bundle = WorkerHostTests.passthrough
        let resolver = LocalServer { connection in
            _ = connection.readHead()
            connection.write("HTTP/1.1 200 OK\r\ncontent-length: \(bundle.count)\r\n\r\n")
            _ = bundle.withUnsafeBytes { send(connection.socket, $0.baseAddress, $0.count, 0) }
        }
        let worker = try AnonRpcWorker.replacing(
            .specifier(
                address: WorkerHostTests.address,
                rpcProvider: WorkerHostTests.Specifier(resolver: resolver.url("/w.js")),
                storageDirectory: temporaryStorage(), allowPrivateNetworks: true))
        try await worker.ready()
        let server = Self.ok()
        #expect(try await Self.text(worker, server.url()) == "ok")
    }

    @Test func aPoolGivesEachKeyOneGroupAndClosesThemAll() async throws {
        let pool = try WorkerPool(start: Self.start, maxWorkers: 1)
        let server = Self.ok()
        var first: AnonRpcWorker? = try pool.group("a")
        #expect(try await Self.text(first!, server.url()) == "ok")
        // A second worker for the key serves the same group, which releasing
        // the first leaves open; with a budget of one, another group's worker
        // would wait.
        let again = try pool.group("a", idleClose: 60)
        first = nil
        #expect(try await Self.text(again, server.url()) == "ok")

        pool.close()
        await #expect { try await Self.text(again, server.url()) } throws: { code(of: $0) == .closed }
        #expect { try pool.group("b") } throws: { code(of: $0) == .closed }
    }

    @Test func aPoolRefusesABudgetItCannotKeep() {
        #expect { try WorkerPool(start: Self.start, maxWorkers: 0) } throws: { code(of: $0) == .unsupported }
        #expect { try WorkerPool(start: Self.start, maxWorkers: 1, spare: 2) } throws: { code(of: $0) == .unsupported }
        #expect { try WorkerPool(start: Self.start, maxWorkers: 1, idleClose: -1) } throws: { code(of: $0) == .unsupported }
        #expect { try WorkerPool(start: Self.start, maxWorkers: 1, idleClose: 1e300) } throws: { code(of: $0) == .unsupported }
    }
}
