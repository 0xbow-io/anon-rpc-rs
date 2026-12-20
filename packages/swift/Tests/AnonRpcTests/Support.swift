import AnonRpc
import Foundation

/// A fixture of the anon-rpc crate's worker host tests.
func fixture(_ name: String) throws -> Data {
    try Data(
        contentsOf: URL(fileURLWithPath: #filePath)
            .deletingLastPathComponent()
            .appendingPathComponent("../../../../crates/anon-rpc/src/tests/fixtures/\(name)"))
}

/// One accepted connection of a `LocalServer`, with blocking reads and
/// writes.
final class Connection: @unchecked Sendable {
    let socket: Int32

    init(socket: Int32) {
        self.socket = socket
    }

    deinit {
        Darwin.close(socket)
    }

    /// The request head, through its blank line.
    func readHead() -> String {
        var head = [UInt8]()
        var byte: UInt8 = 0
        while !head.ends(with: Array("\r\n\r\n".utf8)), recv(socket, &byte, 1, 0) == 1 {
            head.append(byte)
        }
        return String(decoding: head, as: UTF8.self)
    }

    /// The request body that `head` announces with its `content-length`.
    func readBody(_ head: String) -> Data {
        let length = head.lowercased().split(separator: "\r\n")
            .first { $0.hasPrefix("content-length:") }
            .flatMap { Int($0.dropFirst("content-length:".count).trimmingCharacters(in: .whitespaces)) } ?? 0
        var body = [UInt8]()
        while body.count < length {
            let bytes = read()
            if bytes.isEmpty { break }
            body += bytes
        }
        return Data(body)
    }

    /// The next bytes, or an empty array once the peer has closed.
    func read() -> [UInt8] {
        var buffer = [UInt8](repeating: 0, count: 4096)
        let count = recv(socket, &buffer, buffer.count, 0)
        return count > 0 ? Array(buffer[..<count]) : []
    }

    func write(_ text: String) {
        let bytes = Array(text.utf8)
        _ = bytes.withUnsafeBytes { send(socket, $0.baseAddress, $0.count, 0) }
    }

    /// Block until the peer closes the connection.
    func awaitClose() {
        while !read().isEmpty {}
    }
}

/// A server on 127.0.0.1 that hands each connection to `handle` on a thread
/// of its own, so a test controls exactly when bytes reach the client.
final class LocalServer: @unchecked Sendable {
    let port: UInt16
    private let listener: Int32

    init(_ handle: @escaping @Sendable (Connection) -> Void) {
        let listener = socket(AF_INET, SOCK_STREAM, 0)
        var address = sockaddr_in()
        address.sin_family = sa_family_t(AF_INET)
        address.sin_addr.s_addr = inet_addr("127.0.0.1")
        var length = socklen_t(MemoryLayout<sockaddr_in>.size)
        withUnsafeMutablePointer(to: &address) {
            $0.withMemoryRebound(to: sockaddr.self, capacity: 1) {
                _ = bind(listener, $0, length)
                _ = getsockname(listener, $0, &length)
            }
        }
        listen(listener, 16)
        self.listener = listener
        port = UInt16(bigEndian: address.sin_port)
        Thread {
            while true {
                let socket = accept(listener, nil, nil)
                if socket < 0 { return }
                let connection = Connection(socket: socket)
                Thread { handle(connection) }.start()
            }
        }.start()
    }

    deinit {
        Darwin.close(listener)
    }

    func url(_ path: String = "/") -> URL {
        URL(string: "http://127.0.0.1:\(port)\(path)")!
    }
}

/// A one-shot signal between a test and a server thread.
final class Signal: @unchecked Sendable {
    private let semaphore = DispatchSemaphore(value: 0)

    func fire() { semaphore.signal() }

    /// Whether the signal fired within `seconds`.
    func wait(seconds: Double = 10) -> Bool {
        semaphore.wait(timeout: .now() + seconds) == .success
    }
}

/// A fresh storage directory, never the user's own.
func temporaryStorage() -> URL {
    FileManager.default.temporaryDirectory.appendingPathComponent("anon-rpc-\(UUID().uuidString)")
}

extension Array where Element == UInt8 {
    func ends(with suffix: [UInt8]) -> Bool {
        count >= suffix.count && Array(self[(count - suffix.count)...]) == suffix
    }
}
