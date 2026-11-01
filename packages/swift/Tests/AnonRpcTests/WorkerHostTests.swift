import AnonRpc
import Foundation
import Testing

/// The embedded worker host through the shipped C ABI, against local
/// servers: the streaming guest forwards each call with its own `fetch`.
@Suite struct WorkerHostTests {
    static let streaming = String(decoding: try! fixture("streaming-worker.js"), as: UTF8.self)
    static let passthrough = try! fixture("passthrough-worker.js")
    static let passthroughHash = try! workerHash("passthrough-worker.js")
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
        let (body, _) = try await bundleWorker(Self.streaming).bytes(for: URLRequest(url: server.url()))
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
        let worker = try bundleWorker(Self.streaming)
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
        let worker = try bundleWorker(Self.streaming)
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
        let worker = try bundleWorker(Self.streaming)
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
        let worker = try bundleWorker(Self.streaming)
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
        let worker = try bundleWorker(Self.streaming)
        let (_, response) = try await worker.data(for: URLRequest(url: server.url()))
        #expect(response.headerFieldList.filter { $0.name == "set-cookie" }.map(\.value) == ["a=1", "b=2"])
        #expect(response.value(forHTTPHeaderField: "set-cookie") == "a=1, b=2")
    }

    @Test func deliversTypedConfig() async throws {
        let echo = """
            (async () => {
              anonRpcWorker.signalReady();
              const call = await anonRpcWorker.acceptCall();
              const c = anonRpcWorker.config;
              const out = {
                bytes: [...c.bytes], list: c.list, map: c.map,
                exact: [Object.hasOwn(c, "u") && c.u === undefined, c.inf === Infinity, Object.is(c.zero, -0), c.buffer instanceof ArrayBuffer],
              };
              call.respond({ status: 200, headers: [], body: new TextEncoder().encode(JSON.stringify(out)) });
            })();
            """
        let config: AnonRpcValue = [
            "bytes": .bytes(Data([1, 2, 255])), "list": [1.5, "two", nil, true], "map": ["$bytes": "x"],
            "u": .undefined, "inf": .number(.infinity), "zero": .number(-0.0), "buffer": .arrayBuffer(Data([7])),
        ]
        let worker = try bundleWorker(echo, config: config)
        let (data, _) = try await worker.data(for: URLRequest(url: URL(string: "http://x.invalid/")!))
        let json = try JSONSerialization.jsonObject(with: data) as! [String: Any]
        #expect(json["bytes"] as? [Int] == [1, 2, 255])
        #expect((json["list"] as? [Any])?.count == 4)
        #expect(json["map"] as? [String: String] == ["$bytes": "x"])
        #expect(json["exact"] as? [Bool] == [true, true, true, true])
    }

    @Test func deliversForwardedEntries() async throws {
        let echo = """
            (async () => {
              anonRpcWorker.signalReady();
              const call = await anonRpcWorker.acceptCall();
              const i = call.requestInit;
              const out = { key: i.anonOptions.isolationKey, bytes: [...i.bytes], method: i.method, mode: i.mode, inf: i.n === Infinity };
              call.respond({ status: 200, headers: [], body: new TextEncoder().encode(JSON.stringify(out)) });
            })();
            """
        let worker = try bundleWorker(echo)
        let request = AnonRpcRequest(
            url: URL(string: "http://x.invalid/")!,
            fields: [
                (name: "anonOptions", value: .map([(key: "isolationKey", value: "account-1")])),
                (name: "bytes", value: .bytes(Data([1, 2]))),
                (name: "mode", value: "cors"), (name: "n", value: .number(.infinity)),
            ]
        )
        let (data, _) = try await worker.data(for: request)
        let json = try JSONSerialization.jsonObject(with: data) as! [String: Any]
        #expect(json["key"] as? String == "account-1")
        #expect(json["bytes"] as? [Int] == [1, 2])
        #expect(json["method"] as? String == "GET")
        #expect(json["mode"] as? String == "cors")
        #expect(json["inf"] as? Bool == true)

        let modeled = AnonRpcRequest(
            url: URL(string: "http://x.invalid/")!, fields: [(name: "method", value: "PUT")]
        )
        await #expect { try await worker.data(for: modeled) } throws: { code(of: $0) == .unsupported }
    }

    @Test func aRejectedCallKeepsItsWorkerCode() async throws {
        let failing = """
            (async () => {
              anonRpcWorker.signalReady();
              const call = await anonRpcWorker.acceptCall();
              call.respond(Promise.reject(Object.assign(new Error("chain 7"), { code: "unsupported-chain" })));
            })();
            """
        let worker = try bundleWorker(failing)
        await #expect {
            try await worker.data(for: URLRequest(url: URL(string: "http://x.invalid/")!))
        } throws: {
            ($0 as? AnonRpcError)?.workerCode == "unsupported-chain"
        }
    }

    @Test func aRejectedCallKeepsItsDetails() async throws {
        let failing = """
            (async () => {
              anonRpcWorker.signalReady();
              const call = await anonRpcWorker.acceptCall();
              call.respond(Promise.reject(
                Object.assign(new Error("x"), { code: "network-error", torKind: "RemoteStreamError" })
              ));
            })();
            """
        let worker = try bundleWorker(failing)
        await #expect {
            try await worker.data(for: URLRequest(url: URL(string: "http://x.invalid/")!))
        } throws: {
            let error = $0 as? AnonRpcError
            return error?.code == .networkError && error?.details["torKind"] == .string("RemoteStreamError")
        }
    }

    @Test func readsARetainedLogEntryAfterClose() async throws {
        // The guest logs once a call arrives, so the first take is pending.
        let worker = try bundleWorker("""
            (async () => {
              anonRpcWorker.signalReady();
              const call = await anonRpcWorker.acceptCall();
              anonRpcWorker.log.info("retained");
              call.respond({ status: 204, headers: [], body: new Uint8Array() });
            })();
            """)
        try await worker.ready()
        // A cancelled take consumes nothing.
        let cancelled = Task { try await worker.acceptLog() }
        try await Task.sleep(for: .milliseconds(100))
        cancelled.cancel()
        await #expect(throws: (any Error).self) { try await cancelled.value }
        _ = try await worker.data(for: URLRequest(url: URL(string: "http://x.invalid/")!))
        worker.close()
        #expect(try await worker.acceptLog().args == [.string("retained")])
        #expect(try await worker.acceptLog().args == [.string("worker closed")])
        await #expect { try await worker.acceptLog() } throws: { code(of: $0) == .closed }
    }

    /// Serves `workerHash()` and `workerResolvers()` for the passthrough bundle.
    struct Specifier: RpcProvider {
        let resolver: URL

        func request(method: String, params: Data) async throws -> Data {
            let call = (try JSONSerialization.jsonObject(with: params) as! [Any])[0] as! [String: Any]
            #expect(call["to"] as? String == WorkerHostTests.address)
            let result =
                call["data"] as? String == "0x3898587d"
                ? WorkerHostTests.passthroughHash : hex(abiStrings([resolver.absoluteString]))
            return Data("\"\(result)\"".utf8)
        }
    }

    struct Failing: RpcProvider {
        func request(method: String, params: Data) async throws -> Data {
            throw AnonRpcError(code: .networkError, message: "rate limited")
        }
    }

    /// Answers `eth_chainId` with mainnet and expects nothing else.
    struct Mainnet: RpcProvider {
        func request(method: String, params: Data) async throws -> Data {
            #expect(method == "eth_chainId")
            return Data("\"0x1\"".utf8)
        }
    }

    /// Never answers.
    struct Silent: RpcProvider {
        func request(method: String, params: Data) async throws -> Data {
            try await Task.sleep(for: .seconds(3600))
            return Data()
        }
    }

    @Test func aProviderAnswersTheSpecifierRead() async throws {
        let bundle = Self.passthrough
        let resolver = LocalServer { connection in
            _ = connection.readHead()
            connection.write("HTTP/1.1 200 OK\r\ncontent-length: \(bundle.count)\r\n\r\n")
            _ = bundle.withUnsafeBytes { send(connection.socket, $0.baseAddress, $0.count, 0) }
        }
        let target = LocalServer { connection in
            _ = connection.readHead()
            connection.write("HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nok")
        }
        let worker = try AnonRpcWorker(
            address: Self.address, rpcProvider: Specifier(resolver: resolver.url("/w.js")),
            storageDirectory: temporaryStorage(), allowPrivateNetworks: true)
        try await worker.ready()
        let (data, _) = try await worker.data(for: URLRequest(url: target.url()))
        #expect(data == Data("ok".utf8))
    }

    @Test func aProviderFailureFailsReady() async throws {
        let worker = try AnonRpcWorker(
            address: Self.address, rpcProvider: Failing(), storageDirectory: temporaryStorage())
        await #expect { try await worker.ready() } throws: {
            code(of: $0) == .networkError && ($0 as? AnonRpcError)?.message == "rate limited"
        }
        #expect(throws: AnonRpcError.self) {
            try AnonRpcWorker(address: "0x1234", rpcProvider: Failing())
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

    @Test func specifierChainIdRefusesAProviderOnAnotherChain() async throws {
        let worker = try AnonRpcWorker(
            address: Self.address, rpcProvider: Mainnet(), specifierChainId: 11_155_111,
            storageDirectory: temporaryStorage())
        await #expect { try await worker.ready() } throws: {
            code(of: $0) == .protocolError
                && ($0 as? AnonRpcError)?.message
                    == "the bootstrap RPC is on chain 1, but the specifier is published on chain 11155111"
        }
    }

    @Test func closeDuringAnOutstandingProviderRequest() async throws {
        let worker = try AnonRpcWorker(
            address: Self.address, rpcProvider: Silent(), storageDirectory: temporaryStorage())
        try await Task.sleep(for: .milliseconds(100))
        worker.close()
        await #expect { try await worker.ready() } throws: { code(of: $0) == .closed }
    }
}
