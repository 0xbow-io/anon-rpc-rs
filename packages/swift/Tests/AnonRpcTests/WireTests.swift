@testable import AnonRpc
import Foundation
import Testing

/// The generated codecs against the wire catalog's conformance cases, and
/// header fields through a direct worker against the shared header cases.
@Suite struct WireTests {
    @Test func theCodecsPassTheConformanceCases() throws {
        let data = try Data(
            contentsOf: URL(fileURLWithPath: #filePath)
                .deletingLastPathComponent()
                .appendingPathComponent("../../../../crates/anon-rpc-wire/conformance/wire.json"))
        let document = try #require(try JSONSerialization.jsonObject(with: data) as? [String: Any])
        let types = try #require(document["types"] as? [String: [String: Any]])
        for (name, cases) in types {
            for valid in cases["valid"] as? [[String: Any]] ?? [] {
                let json = valid["json"]!
                let encoded = try Wire.roundTrip(name, json)
                #expect(same(encoded, json), "\(name): \(valid["name"]!)")
            }
            for invalid in cases["invalid"] as? [[String: Any]] ?? [] {
                #expect(throws: AnonRpcError.self, "\(name): \(invalid["name"]!)") {
                    try Wire.roundTrip(name, invalid["json"]!)
                }
            }
        }
    }

    /// Answers each request with the header fields it received, as a JSON
    /// body, and with the response fields its `x-respond` field names. The
    /// `host` field the client adds is left out.
    static func echo() -> LocalServer {
        LocalServer { connection in
            // One pass per request; the loop ends when the client closes the connection.
            while case let head = connection.readHead(), head.hasSuffix("\r\n\r\n") {
                var received = [[String]]()
                var respond = [[String]]()
                for line in head.split(separator: "\r\n").dropFirst() {
                    guard let colon = line.firstIndex(of: ":") else { continue }
                    let name = line[..<colon].lowercased()
                    let value = line[line.index(after: colon)...].trimmingCharacters(in: .whitespaces)
                    if name == "x-respond" {
                        respond = (try? JSONSerialization.jsonObject(with: Data(value.utf8)) as? [[String]]) ?? []
                    } else if name != "host" {
                        received.append([name, value])
                    }
                }
                let body = String(decoding: try! JSONSerialization.data(withJSONObject: received), as: UTF8.self)
                let fields = respond.map { "\($0[0]): \($0[1])\r\n" }.joined()
                connection.write("HTTP/1.1 200 OK\r\n\(fields)content-length: \(body.utf8.count)\r\n\r\n\(body)")
            }
        }
    }

    @Test func headerFieldsKeepTheirOrderAndRepeatsInBothDirections() async throws {
        let document = try #require(
            try JSONSerialization.jsonObject(with: fixture("header-cases.json")) as? [String: Any])
        let server = Self.echo()
        let worker = try AnonRpcWorker.direct()
        for test in try #require(document["cases"] as? [[String: Any]]) {
            let respond = try JSONSerialization.data(withJSONObject: test["response"]!)
            let request = AnonRpcRequest(
                url: server.url(),
                headers: pairs(test["request"]) + [(name: "x-respond", value: String(decoding: respond, as: UTF8.self))])
            let (body, response) = try await worker.data(for: request)
            let name = test["name"] as! String
            let fields = response.headerFieldList.filter { $0.name != "content-length" }
            // The crate keeps fields in wire order, so the ordered lane's
            // expectations hold name by name: each name's values, in order.
            #expect(byName(Wire.pairs(fields)) == byName(test["ordered"]!), "\(name)")
            #expect(byName(try JSONSerialization.jsonObject(with: body)) == byName(test["received"]!), "\(name)")
        }
    }

    @Test func theURLProviderPostsAJSONRPCRequest() async throws {
        nonisolated(unsafe) var received: Any?
        let answered = Signal()
        let server = LocalServer { connection in
            received = try? JSONSerialization.jsonObject(with: connection.readBody(connection.readHead()))
            answered.fire()
            let reply = #"{"jsonrpc":"2.0","id":1,"result":"0xabc"}"#
            connection.write("HTTP/1.1 200 OK\r\ncontent-length: \(reply.utf8.count)\r\n\r\n\(reply)")
        }
        let result = try await URLRpcProvider.url(server.url()).request(method: "eth_call", params: Data("[1]".utf8))
        #expect(result == Data(#""0xabc""#.utf8))
        #expect(answered.wait())
        let request = try #require(received as? [String: Any])
        #expect(request["method"] as? String == "eth_call")
        #expect(request["params"] as? [Int] == [1])
    }

    @Test func aJSONRPCErrorFailsTheURLProvider() async throws {
        let server = LocalServer { connection in
            _ = connection.readBody(connection.readHead())
            let reply = #"{"jsonrpc":"2.0","id":1,"error":{"code":-32000,"message":"rate limited"}}"#
            connection.write("HTTP/1.1 200 OK\r\ncontent-length: \(reply.utf8.count)\r\n\r\n\(reply)")
        }
        let error = await #expect(throws: AnonRpcError.self) {
            try await URLRpcProvider.url(server.url()).request(method: "eth_call", params: Data("[]".utf8))
        }
        #expect(error?.code == .networkError)
    }
}

/// Each field name of a JSON list of pairs, with its values in order.
private func byName(_ json: Any) -> [String: [String]] {
    var names = [String: [String]]()
    for pair in json as! [[String]] { names[pair[0], default: []].append(pair[1]) }
    return names
}

private func pairs(_ json: Any?) -> [(name: String, value: String)] {
    (json as! [[String]]).map { (name: $0[0], value: $0[1]) }
}

/// Whether two JSON trees are equal, comparing numbers by value and objects
/// without regard to field order.
private func same(_ a: Any, _ b: Any) -> Bool {
    switch (a, b) {
    case (let a as NSNumber, let b as NSNumber):
        let bool = (Wire.isBool(a), Wire.isBool(b))
        return bool == (true, true) ? a.boolValue == b.boolValue
            : bool == (false, false) && a.doubleValue == b.doubleValue
    case (let a as String, let b as String):
        return a == b
    case (is NSNull, is NSNull):
        return true
    case (let a as [Any], let b as [Any]):
        return a.count == b.count && zip(a, b).allSatisfy(same)
    case (let a as [String: Any], let b as [String: Any]):
        return a.count == b.count && a.allSatisfy { key, value in b[key].map { same(value, $0) } ?? false }
    default:
        return false
    }
}
