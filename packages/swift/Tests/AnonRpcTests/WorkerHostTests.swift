import AnonRpc
import Foundation
import Testing

/// A direct worker through the shipped C ABI, against local servers: the
/// package's fetch, bodies and logs, without Tor.
@Suite struct WorkerHostTests {
    static let address = "0x4fd77be300f31c5fe6ab266d35d27750a3478d27"

    @Test func readsABodyBeforeTheServerEndsIt() async throws {
        let rest = Signal()
        let server = LocalServer { connection in
            _ = connection.readHead()
            connection.write("HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n5\r\nfirst\r\n")
            _ = rest.wait()
            connection.write("4\r\nrest\r\n0\r\n\r\n")
        }
        // The body keeps its worker open once the caller lets the worker go.
        let (body, _) = try await AnonRpcWorker.direct().bytes(for: URLRequest(url: server.url()))
        var chunks = body.makeAsyncIterator()
        #expect(try await chunks.next() == Data("first".utf8))
        rest.fire()
        var tail = Data()
        while let chunk = try await chunks.next() { tail += chunk }
        #expect(tail == Data("rest".utf8))
    }

    @Test func streamsAnUploadBeforeItsProducerFinishes() async throws {
        let arrived = Signal()
        let server = LocalServer { connection in
            _ = connection.readHead()
            var received = [UInt8]()
            var signalled = false
            while !received.ends(with: Array("0\r\n\r\n".utf8)) {
                let bytes = connection.read()
                if bytes.isEmpty { return }
                received += bytes
                if !signalled, String(decoding: received, as: UTF8.self).contains("hello") {
                    arrived.fire()
                    signalled = true
                }
            }
            connection.write("HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nok")
        }
        let worker = try AnonRpcWorker.direct()
        var input: InputStream?
        var output: OutputStream?
        Stream.getBoundStreams(withBufferSize: 1024, inputStream: &input, outputStream: &output)
        var request = URLRequest(url: server.url())
        request.httpMethod = "POST"
        request.httpBodyStream = input
        nonisolated(unsafe) let producer = output!
        producer.open()
        _ = producer.write(Array("hello".utf8), maxLength: 5)

        async let response = worker.data(for: request)
        // The server has the first bytes while the producer is still open.
        #expect(await Task.detached { arrived.wait() }.value)
        producer.close()
        let (data, head) = try await response
        #expect(head.statusCode == 200)
        #expect(data == Data("ok".utf8))
    }

    @Test func cancellingABlockedReadEndsTheTransfer() async throws {
        let closed = Signal()
        let server = LocalServer { connection in
            _ = connection.readHead()
            connection.write("HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n5\r\nfirst\r\n")
            connection.awaitClose()
            closed.fire()
        }
        let worker = try AnonRpcWorker.direct()
        let (body, _) = try await worker.bytes(for: URLRequest(url: server.url()))
        let read = Task {
            var chunks = body.makeAsyncIterator()
            _ = try await chunks.next()
            return try await chunks.next()
        }
        try await Task.sleep(for: .milliseconds(100))
        read.cancel()
        await #expect { try await read.value } throws: { code(of: $0) == .cancelled }
        #expect(await Task.detached { closed.wait() }.value)
    }

    @Test func releasingAnUnreadBodyEndsTheTransfer() async throws {
        let closed = Signal()
        let server = LocalServer { connection in
            _ = connection.readHead()
            connection.write("HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n5\r\nfirst\r\n")
            connection.awaitClose()
            closed.fire()
        }
        let worker = try AnonRpcWorker.direct()
        do {
            let (_, response) = try await worker.bytes(for: URLRequest(url: server.url()))
            #expect(response.statusCode == 200)
        }
        #expect(await Task.detached { closed.wait() }.value)
    }

    @Test func reportsTheFinalURLAfterARedirect() async throws {
        let server = LocalServer { connection in
            let head = connection.readHead()
            if head.hasPrefix("GET /start") {
                connection.write("HTTP/1.1 302 Found\r\nlocation: /final\r\ncontent-length: 0\r\n\r\n")
            } else {
                connection.write("HTTP/1.1 200 OK\r\ncontent-length: 4\r\n\r\ndone")
            }
        }
        let worker = try AnonRpcWorker.direct()
        let (data, response) = try await worker.data(for: URLRequest(url: server.url("/start")))
        #expect(data == Data("done".utf8))
        #expect(response.url == server.url("/final"))
    }

    @Test func keepsRepeatedHeaderFieldsApart() async throws {
        let server = LocalServer { connection in
            _ = connection.readHead()
            connection.write(
                "HTTP/1.1 200 OK\r\nset-cookie: a=1\r\nset-cookie: b=2\r\ncontent-length: 0\r\n\r\n")
        }
        let worker = try AnonRpcWorker.direct()
        let (_, response) = try await worker.data(for: URLRequest(url: server.url()))
        #expect(response.headerFieldList.filter { $0.name == "set-cookie" }.map(\.value) == ["a=1", "b=2"])
        #expect(response.value(forHTTPHeaderField: "set-cookie") == "a=1, b=2")
    }

    @Test func checksForwardedEntries() async throws {
        let server = LocalServer { connection in
            _ = connection.readHead()
            connection.write("HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nok")
        }
        let worker = try AnonRpcWorker.direct()
        let request = AnonRpcRequest(
            url: server.url(),
            fields: [
                (name: "anonOptions", value: .map([(key: "isolationKey", value: "account-1")])),
                (name: "bytes", value: .bytes(Data([1, 2]))),
            ]
        )
        #expect(try await worker.data(for: request).0 == Data("ok".utf8))

        // The crate reads `anonOptions.isolationKey` from the entries that crossed.
        let unkeyed = AnonRpcRequest(
            url: server.url(), fields: [(name: "anonOptions", value: .map([(key: "isolationKey", value: .number(7))]))]
        )
        await #expect { try await worker.data(for: unkeyed) } throws: { code(of: $0) == .unsupported }
        let modeled = AnonRpcRequest(url: server.url(), fields: [(name: "method", value: "PUT")])
        await #expect { try await worker.data(for: modeled) } throws: { code(of: $0) == .unsupported }
    }

    @Test func readsARetainedLogEntryAfterClose() async throws {
        let worker = try AnonRpcWorker.direct()
        try await worker.ready()
        #expect(try await worker.acceptLog().args == [.string("Tor is ready")])
        // A cancelled take consumes nothing.
        let cancelled = Task { try await worker.acceptLog() }
        try await Task.sleep(for: .milliseconds(100))
        cancelled.cancel()
        await #expect(throws: (any Error).self) { try await cancelled.value }
        worker.close()
        #expect(try await worker.acceptLog().args == [.string("worker closed")])
        await #expect { try await worker.acceptLog() } throws: { code(of: $0) == .closed }
    }

    /// Answers `eth_chainId` with mainnet and expects nothing else.
    struct Mainnet: RpcProvider {
        func request(method: String, params: Data) async throws -> Data {
            #expect(method == "eth_chainId")
            return Data("\"0x1\"".utf8)
        }
    }

    @Test func aMalformedExpectedWorkerHashIsUnsupported() {
        #expect { try AnonRpcWorker(address: Self.address, rpcProvider: Mainnet(), expectedWorkerHash: "0x1234") } throws: {
            code(of: $0) == .unsupported
        }
    }

    @Test func aZeroSpecifierChainIdIsUnsupported() {
        #expect { try AnonRpcWorker(address: Self.address, rpcProvider: Mainnet(), specifierChainId: 0) } throws: {
            code(of: $0) == .unsupported
        }
    }
}
