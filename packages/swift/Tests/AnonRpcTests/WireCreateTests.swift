@_spi(AnonRpcWire) import AnonRpc
import Foundation
import Testing

/// Workers created from their wire documents, as the React Native bridge
/// creates them.
@Suite struct WireCreateTests {
    static func ok() -> LocalServer {
        LocalServer { connection in
            _ = connection.readHead()
            connection.write("HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nok")
        }
    }

    @Test func aBundleDocumentStartsAWorker() async throws {
        let worker = try AnonRpcWorker(
            wire: WorkerSettings(storageDir: temporaryStorage().path, allowPrivateNetworks: true),
            bundle: WorkerHostTests.passthrough)
        try await worker.ready()
        let server = Self.ok()
        #expect(try await worker.data(for: URLRequest(url: server.url())).0 == Data("ok".utf8))
    }

    @Test func aSpecifierDocumentStartsAWorker() async throws {
        let bundle = WorkerHostTests.passthrough
        let resolver = LocalServer { connection in
            _ = connection.readHead()
            connection.write("HTTP/1.1 200 OK\r\ncontent-length: \(bundle.count)\r\n\r\n")
            _ = bundle.withUnsafeBytes { send(connection.socket, $0.baseAddress, $0.count, 0) }
        }
        let worker = try AnonRpcWorker(
            wire: SpecifierInit(
                address: WorkerHostTests.address, storageDir: temporaryStorage().path,
                allowPrivateNetworks: true),
            rpcProvider: WorkerHostTests.Specifier(resolver: resolver.url("/w.js")))
        try await worker.ready()
        let server = Self.ok()
        #expect(try await worker.data(for: URLRequest(url: server.url())).0 == Data("ok".utf8))
    }

    @Test func aSpecifierDocumentWithChainIdZeroIsUnsupported() {
        #expect {
            try AnonRpcWorker(
                wire: SpecifierInit(address: WorkerHostTests.address, specifierChainId: 0),
                rpcProvider: WorkerHostTests.Mainnet())
        } throws: { code(of: $0) == .unsupported }
    }
}
