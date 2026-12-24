@testable @_spi(AnonRpcWire) import AnonRpc
import Foundation
import Testing

/// `HeadCodec` against the generated codecs, over seeded heads and byte
/// mutations of them: whatever the direct reader takes, `ResponseHead(wire:)`
/// reads the same, and what the direct writer writes is the JSON of
/// `RequestHead.json()`.
@Suite struct HeadCodecTests {
    static let seed: UInt64 = 0x5EED_2026_1223
    static let heads = 3000
    static let mutations = 8

    struct Generator {
        var state: UInt64
        mutating func next(_ bound: Int) -> Int {
            state = state &* 6_364_136_223_846_793_005 &+ 1_442_695_040_888_963_407
            return Int((state >> 33) % UInt64(bound))
        }
    }

    static let texts = [
        "", "content-type", "application/json", "x-q\"uote", "back\\slash", "tab\there", "line\nfeed",
        "nul\u{0}byte", "caf\u{e9}", "\u{1F600} emoji", "slash/ok", "\u{2028}",
    ]
    static let urls = [
        "http://127.0.0.1:18977/", "https://rpc.example/a?b=c#d", "http://h/caf\u{e9}", "http://h/\"q\"",
    ]

    static func text(_ random: inout Generator) -> String {
        texts[random.next(texts.count)]
    }

    /// A response head as JSON text, spelled one of several ways the reader
    /// meets or refuses.
    static func responseJSON(_ random: inout Generator) -> String {
        let headers = (0..<random.next(4)).map { _ in [text(&random), text(&random)] }
        let url = urls[random.next(urls.count)]
        let status = [0, 200, 204, 404, 65535, 65536][random.next(6)]
        let body = [0, 7, 9_007_199_254_740_991, 9_007_199_254_740_992][random.next(4)]
        let object: [String: Any] = ["status": status, "headers": headers, "url": url, "body": body]
        let rendered = String(decoding: try! JSONSerialization.data(withJSONObject: object), as: UTF8.self)
        switch random.next(8) {
        case 0:
            return rendered.replacingOccurrences(of: ",", with: " ,\n\t")
        case 1:
            return rendered.replacingOccurrences(of: "\"status\":\(status)", with: "\"status\":\(status).0")
        case 2:
            return rendered.replacingOccurrences(of: "}", with: ",\"status\":1}")
        case 3:
            return rendered.replacingOccurrences(of: "\"url\":\"", with: "\"url\":\"\\u00e9\\ud83d\\ude00\\/")
        case 4:
            return rendered.replacingOccurrences(of: "\"url\":\"", with: "\"url\":\"\\ud800")
        case 5:
            return rendered.replacingOccurrences(of: "}", with: ",\"extra\":0}")
        default:
            return rendered
        }
    }

    static func mutate(_ bytes: [UInt8], _ random: inout Generator) -> [UInt8] {
        var bytes = bytes
        guard !bytes.isEmpty else { return bytes }
        let at = random.next(bytes.count)
        switch random.next(4) {
        case 0: bytes[at] = UInt8(random.next(256))
        case 1: bytes.remove(at: at)
        case 2:
            let inserts = Array("\"\\,:[]{}0-.eu \u{7F}".utf8)
            bytes.insert(inserts[random.next(inserts.count)], at: at)
        default: bytes[at] = bytes[at] ^ 0x80
        }
        return bytes
    }

    static func check(_ data: Data, _ label: String) -> Bool {
        let slow = try? ResponseHead(wire: data)
        guard let fast = HeadCodec.responseHead(data) else { return false }
        guard let slow else {
            Issue.record("the direct reader takes a head ResponseHead refuses: \(label)")
            return true
        }
        #expect(fast.status == slow.status, "\(label)")
        #expect(fast.url == slow.url, "\(label)")
        #expect(fast.body == slow.body, "\(label)")
        #expect(fast.headers.map { [$0.name, $0.value] } == slow.headers.map { [$0.name, $0.value] }, "\(label)")
        if let bytes = fast.urlBytes {
            #expect(bytes == Data(slow.url.utf8), "\(label)")
        }
        return true
    }

    @Test func theDirectReaderReadsWhatResponseHeadReads() {
        var random = Generator(state: Self.seed)
        var taken = 0
        for index in 0..<Self.heads {
            let json = Array(Self.responseJSON(&random).utf8)
            if Self.check(Data(json), "seed \(Self.seed) head \(index)") {
                taken += 1
            }
            for mutation in 0..<Self.mutations {
                let mutated = Self.mutate(json, &random)
                _ = Self.check(Data(mutated), "seed \(Self.seed) head \(index) mutation \(mutation)")
            }
        }
        #expect(taken > Self.heads / 5, "the direct reader took \(taken) of \(Self.heads) heads")
    }

    @Test func theDirectWriterWritesRequestHeadJSON() throws {
        var random = Generator(state: Self.seed)
        for index in 0..<Self.heads {
            let method = ["GET", "POST", "patch", "M\u{e9}thode"][random.next(4)]
            let url = Self.urls[random.next(Self.urls.count)]
            let headers = (0..<random.next(4)).map { _ in (name: Self.text(&random), value: Self.text(&random)) }
            let redirect = Redirect.allCases[random.next(Redirect.allCases.count)]
            let fast = HeadCodec.requestHead(method: method, url: Data(url.utf8), headers: headers, redirect: redirect)
            let written = try JSONSerialization.jsonObject(with: fast) as? NSDictionary
            let expected = RequestHead(method: method, url: url, headers: headers, redirect: redirect).json()
            #expect(written == expected as? NSDictionary, "seed \(Self.seed) head \(index)")
        }
    }
}
