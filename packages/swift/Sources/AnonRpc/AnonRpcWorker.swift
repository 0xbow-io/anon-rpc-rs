import AnonRpcC
import Foundation

/// An anon-rpc worker's `fetch` for Swift applications, backed by the Rust
/// `anon-rpc` crate: Tor-anonymized from `tor(config:)`, or sent straight
/// from the device by `direct()`, for tests.
///
/// Each Tor worker is its own isolation group: its requests never share a
/// Tor circuit or an HTTP connection with another worker's. Releasing the
/// worker closes it.
public final class AnonRpcWorker: Sendable {
    let handle: UInt64
    /// The pool of a pool's group, which the group keeps open.
    let pool: WorkerPool?

    init(handle: UInt64, pool: WorkerPool? = nil) {
        self.handle = handle
        self.pool = pool
    }

    deinit {
        anon_rpc_worker_free(handle)
    }

    /// Start a worker over a native Tor client and begin bootstrapping in the
    /// background. Returns at once; throws if the client cannot be made, as
    /// the Kotlin package does.
    public static func tor(config: TorConfig = .default) throws -> AnonRpcWorker {
        try tor(wire: Start.tor(config).wire().tor!)
    }

    /// `tor(config:)` from its wire document. Directories it leaves out are
    /// this device's.
    @_spi(AnonRpcWire) public static func tor(wire document: TorInit) throws -> AnonRpcWorker {
        requireMatchingLibrary()
        let json = try WorkerStart(tor: document).tor!.wire()
        var worker: UInt64 = 0
        var error = AnonRpcBuffer()
        let status = withBytes(of: json) { anon_rpc_worker_tor($0, $1, &worker, &error) }
        try check(status, error)
        return AnonRpcWorker(handle: worker)
    }

    /// Start a worker over a native Nym client and begin connecting in the
    /// background. Returns at once, and throws as `tor(config:)` does, or
    /// `unsupported` for a `maxClients` below 1.
    public static func nym(config: NymConfig = .default) throws -> AnonRpcWorker {
        try nym(wire: Start.nym(config).wire().nym!)
    }

    /// `nym(config:)` from its wire document. Directories it leaves out are
    /// this device's.
    @_spi(AnonRpcWire) public static func nym(wire document: NymInit) throws -> AnonRpcWorker {
        requireMatchingLibrary()
        let json = try WorkerStart(nym: document).nym!.wire()
        var worker: UInt64 = 0
        var error = AnonRpcBuffer()
        let status = withBytes(of: json) { anon_rpc_worker_nym($0, $1, &worker, &error) }
        try check(status, error)
        return AnonRpcWorker(handle: worker)
    }

    /// Start a worker over a native client of the Nox demo network, a testnet
    /// of a few nodes that one team runs. Don't rely on it for privacy. Returns
    /// and throws as `nym(config:)` does.
    public static func nox(config: NoxConfig = .default) throws -> AnonRpcWorker {
        try nox(wire: Start.nox(config).wire().nox!)
    }

    /// `nox(config:)` from its wire document. Directories it leaves out are
    /// this device's.
    @_spi(AnonRpcWire) public static func nox(wire document: NoxInit) throws -> AnonRpcWorker {
        requireMatchingLibrary()
        let json = try WorkerStart(nox: document).nox!.wire()
        var worker: UInt64 = 0
        var error = AnonRpcBuffer()
        let status = withBytes(of: json) { anon_rpc_worker_nox($0, $1, &worker, &error) }
        try check(status, error)
        return AnonRpcWorker(handle: worker)
    }

    /// Start a worker that sends every call straight from this device,
    /// without Tor, as the Rust crate's `AnonRpcWorker::direct_for_tests`
    /// does. It is for tests: run your code against local servers without
    /// bootstrapping Tor. Its fetches reach loopback and private networks,
    /// and it anonymizes nothing. Throws as `tor(config:)` does.
    public static func direct() throws -> AnonRpcWorker {
        requireMatchingLibrary()
        var worker: UInt64 = 0
        var error = AnonRpcBuffer()
        try check(anon_rpc_worker_direct(&worker, &error), error)
        return AnonRpcWorker(handle: worker)
    }

    /// Wait until the worker is ready for traffic. After a failure every caller
    /// receives the same error.
    public func ready() async throws {
        _ = try await run { try check(anon_rpc_worker_ready(handle, $0)) }
    }

    /// Send `request` over Tor and return the whole response body.
    public func data(
        for request: AnonRpcRequest,
        redirect: Redirect = .follow
    ) async throws -> (Data, HTTPResponse) {
        let (body, response) = try await bytes(for: request, redirect: redirect)
        var data = Data()
        for try await chunk in body {
            data.append(chunk)
        }
        return (data, response)
    }

    /// Send the method, URL, headers and body of `request` over Tor and return
    /// the whole response body. See `AnonRpcRequest.init(_:)` for how its
    /// header fields are sent.
    public func data(
        for request: URLRequest,
        redirect: Redirect = .follow
    ) async throws -> (Data, HTTPResponse) {
        try await data(for: AnonRpcRequest(request), redirect: redirect)
    }

    /// Send the method, URL, headers and body of `request` over Tor and
    /// return once the response headers arrive, with a body that streams the
    /// rest. See `AnonRpcRequest.init(_:)` for how its header fields are sent.
    public func bytes(
        for request: URLRequest,
        redirect: Redirect = .follow
    ) async throws -> (Body, HTTPResponse) {
        try await bytes(for: AnonRpcRequest(request), redirect: redirect)
    }

    /// Send `request` over Tor and return once the response headers arrive,
    /// with a body that streams the rest.
    ///
    /// A streamed body is read once, as it is sent. Cancelling the task
    /// cancels the transfer, and so does releasing an unread body.
    public func bytes(
        for request: AnonRpcRequest,
        redirect: Redirect = .follow
    ) async throws -> (Body, HTTPResponse) {
        let url = request.url.absoluteString
        let urlBytes = Data(url.utf8)
        let head =
            request.fields.isEmpty
            ? HeadCodec.requestHead(
                method: request.method, url: urlBytes, headers: request.headers, redirect: redirect)
            : try RequestHead(
                method: request.method, url: url, headers: request.headers, redirect: redirect,
                fields: .map(request.fields.map { (key: $0.name, value: $0.value) })
            ).wire()
        nonisolated(unsafe) var stream: InputStream?
        var bytes = Data()
        let kind: Int32
        switch request.body {
        case nil:
            kind = ANON_RPC_BODY_NONE
        case .bytes(let data):
            kind = data.isEmpty ? ANON_RPC_BODY_NONE : ANON_RPC_BODY_BYTES
            bytes = data
        case .stream(let input):
            kind = ANON_RPC_BODY_STREAM
            stream = input
        }

        var writer: UInt64 = 0
        let json = try await run { operation in
            var error = AnonRpcBuffer()
            let status = withBytes(of: head) { head, headLength in
                withBytes(of: bytes) { body, bodyLength in
                    anon_rpc_worker_fetch(
                        handle, head, headLength, UInt32(kind), body, bodyLength,
                        operation, &writer, &error)
                }
            }
            try check(status, error)
            if let stream {
                upload(stream, to: writer)
            }
        }

        let decoded: HeadCodec.Response
        if let fast = HeadCodec.responseHead(json) {
            decoded = fast
        } else {
            let head = try ResponseHead(wire: json)
            decoded = HeadCodec.Response(
                status: head.status, headers: head.headers, url: head.url, urlBytes: nil, body: head.body)
        }
        let body = Body(handle: decoded.body, worker: self)
        let responseURL =
            decoded.urlBytes == urlBytes && request.url.baseURL == nil
            ? request.url : URL(string: decoded.url) ?? request.url
        guard
            let response = HTTPResponse(
                url: responseURL,
                statusCode: Int(decoded.status),
                headerFieldList: decoded.headers
            )
        else {
            throw AnonRpcError(code: .protocolError, message: "invalid response head")
        }
        return (body, response)
    }

    /// A fetch whose request and response cross whole, as wire JSON:
    /// `request` is a `BufferedRequest`, and the result a `BufferedResponse`
    /// with its body in base64. For a host that cannot stream, such as the
    /// React Native module; the library validates and decodes the request.
    @_spi(AnonRpcWire) public func fetchBuffered(wire request: Data) async throws -> Data {
        try await run { operation in
            var error = AnonRpcBuffer()
            let status = withBytes(of: request) {
                anon_rpc_worker_fetch_buffered(handle, $0, $1, operation, &error)
            }
            try check(status, error)
        }
    }

    /// The next log entry, waiting for one if none is retained. Cancelling the
    /// task consumes no entry. After the worker fails or closes, retained
    /// entries are still delivered; then this throws.
    public func acceptLog() async throws -> LogEntry {
        let json = try await run { try check(anon_rpc_worker_accept_log(handle, $0)) }
        return try LogEntry(wire: json)
    }

    /// Close the worker: no new fetches are admitted, and in-flight fetches
    /// and unread response bodies fail with `closed`. Closing twice has no
    /// further effect.
    public func close() {
        anon_rpc_worker_close(handle)
    }
}

/// Copy `stream` into the request body `writer` on a thread of its own,
/// then free the writer. A stream error abandons the body, which fails the
/// fetch.
private func upload(_ stream: InputStream, to writer: UInt64) {
    nonisolated(unsafe) let stream = stream
    Thread {
        stream.open()
        defer {
            stream.close()
            anon_rpc_request_body_free(writer)
        }
        var buffer = [UInt8](repeating: 0, count: 64 * 1024)
        while true {
            let count = stream.read(&buffer, maxLength: buffer.count)
            if count < 0 {
                return
            }
            if count == 0 {
                anon_rpc_request_body_finish(writer)
                return
            }
            var error = AnonRpcBuffer()
            let status = anon_rpc_request_body_write(writer, buffer, count, &error)
            anon_rpc_buffer_free(error)
            if status != ANON_RPC_STATUS_OK {
                return
            }
        }
    }.start()
}

extension AnonRpcWorker {
    /// The response head of a fetch. Its `allHeaderFields` combines repeated
    /// fields into one value separated by commas, as Foundation does;
    /// `headerFieldList` keeps each field as the server sent it, in order.
    public final class HTTPResponse: HTTPURLResponse, @unchecked Sendable {
        /// The header fields in the order the server sent them, with repeated
        /// fields kept apart.
        public let headerFieldList: [(name: String, value: String)]

        init?(url: URL, statusCode: Int, headerFieldList: [(name: String, value: String)]) {
            self.headerFieldList = headerFieldList
            var fields: [String: String] = [:]
            for (name, value) in headerFieldList {
                fields[name] = fields[name].map { "\($0), \(value)" } ?? value
            }
            super.init(url: url, statusCode: statusCode, httpVersion: "HTTP/1.1", headerFields: fields)
        }

        /// A coded response carries no field list, so it does not decode.
        required init?(coder: NSCoder) {
            nil
        }
    }
}
