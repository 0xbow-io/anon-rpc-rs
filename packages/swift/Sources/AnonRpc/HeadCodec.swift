import Foundation

/// The request and response heads of a fetch, written and read as UTF-8
/// directly. `RequestHead.wire()` and `ResponseHead(wire:)` remain the
/// codecs; these produce the same JSON, and read what they read, for the
/// heads a fetch sends and receives. A head that this reader does not
/// take, such as one with a duplicate or unknown key, goes to
/// `ResponseHead(wire:)`, which keeps every error as it was.
enum HeadCodec {
    /// The JSON of a request head with no forwarded fields.
    static func requestHead(
        method: String, url: Data, headers: [(name: String, value: String)], redirect: Redirect
    ) -> Data {
        var out = [UInt8]()
        out.reserveCapacity(64 + url.count + headers.reduce(0) { $0 + $1.name.utf8.count + $1.value.utf8.count + 6 })
        out.append(contentsOf: #"{"method":"#.utf8)
        string(method.utf8, into: &out)
        out.append(contentsOf: #","url":"#.utf8)
        string(url, into: &out)
        out.append(contentsOf: #","headers":["#.utf8)
        for (index, header) in headers.enumerated() {
            if index > 0 {
                out.append(UInt8(ascii: ","))
            }
            out.append(UInt8(ascii: "["))
            string(header.name.utf8, into: &out)
            out.append(UInt8(ascii: ","))
            string(header.value.utf8, into: &out)
            out.append(UInt8(ascii: "]"))
        }
        out.append(contentsOf: #"],"redirect":"#.utf8)
        string(redirect.rawValue.utf8, into: &out)
        out.append(UInt8(ascii: "}"))
        return Data(out)
    }

    private static let hex = Array("0123456789abcdef".utf8)

    /// `bytes`, which are UTF-8, as a JSON string.
    private static func string<Bytes: Sequence<UInt8>>(_ bytes: Bytes, into out: inout [UInt8]) {
        out.append(UInt8(ascii: "\""))
        for byte in bytes {
            switch byte {
            case UInt8(ascii: "\""), UInt8(ascii: "\\"):
                out.append(UInt8(ascii: "\\"))
                out.append(byte)
            case 0..<0x20:
                out.append(contentsOf: #"\u00"#.utf8)
                out.append(hex[Int(byte >> 4)])
                out.append(hex[Int(byte & 0xF)])
            default:
                out.append(byte)
            }
        }
        out.append(UInt8(ascii: "\""))
    }

    /// A response head as `ResponseHead(wire:)` reads it, with its URL as
    /// the bytes of its JSON string when they need no unescaping.
    struct Response {
        var status: UInt16
        var headers: [(name: String, value: String)]
        var url: String
        var urlBytes: Data?
        var body: UInt64
    }

    /// The response head in `data`, or nil when this reader does not take
    /// it, valid or not.
    static func responseHead(_ data: Data) -> Response? {
        data.withUnsafeBytes { raw in
            var reader = Reader(bytes: raw.bindMemory(to: UInt8.self))
            return reader.responseHead()
        }
    }

    private struct Reader {
        let bytes: UnsafeBufferPointer<UInt8>
        var at = 0

        mutating func responseHead() -> Response? {
            var status: UInt16?
            var headers: [(name: String, value: String)]?
            var url: (String, Data?)?
            var body: UInt64?
            guard take(UInt8(ascii: "{")) else { return nil }
            // Bound: one pass per member, of which a head has four; a fifth fails as a duplicate.
            repeat {
                guard let key = rawString() else { return nil }
                guard take(UInt8(ascii: ":")) else { return nil }
                switch key {
                case "status" where status == nil:
                    guard let value = integer(max: UInt64(UInt16.max)) else { return nil }
                    status = UInt16(value)
                case "headers" where headers == nil:
                    guard let value = pairs() else { return nil }
                    headers = value
                case "url" where url == nil:
                    let start = at
                    guard let value = string() else { return nil }
                    let plain = !bytes[start..<at].contains(UInt8(ascii: "\\"))
                    url = (value, plain ? Data(bytes[(start + 1)..<(at - 1)]) : nil)
                case "body" where body == nil:
                    guard let value = integer(max: (1 << 53) - 1) else { return nil }
                    body = value
                default:
                    return nil
                }
            } while take(UInt8(ascii: ","))
            guard take(UInt8(ascii: "}")) else { return nil }
            skipSpace()
            guard at == bytes.count, let status, let headers, let url, let body else { return nil }
            return Response(status: status, headers: headers, url: url.0, urlBytes: url.1, body: body)
        }

        mutating func skipSpace() {
            // Bound: one pass per byte of the head.
            while at < bytes.count {
                let byte = bytes[at]
                guard byte == 0x20 || byte == 0x09 || byte == 0x0A || byte == 0x0D else { return }
                at += 1
            }
        }

        mutating func take(_ byte: UInt8) -> Bool {
            skipSpace()
            guard at < bytes.count, bytes[at] == byte else { return false }
            at += 1
            return true
        }

        /// A plain decimal integer of at most `max`, without sign, fraction or exponent.
        mutating func integer(max: UInt64) -> UInt64? {
            skipSpace()
            let start = at
            var value: UInt64 = 0
            // Bound: one pass per digit; more than 16 digits exceed every max.
            while at < bytes.count, (UInt8(ascii: "0")...UInt8(ascii: "9")).contains(bytes[at]), at - start < 17 {
                value = value * 10 + UInt64(bytes[at] - UInt8(ascii: "0"))
                at += 1
            }
            let digits = at - start
            guard digits > 0, digits < 17, value <= max, digits == 1 || bytes[start] != UInt8(ascii: "0") else {
                return nil
            }
            if at < bytes.count, bytes[at] == UInt8(ascii: ".") || bytes[at] | 0x20 == UInt8(ascii: "e") {
                return nil
            }
            return value
        }

        mutating func pairs() -> [(name: String, value: String)]? {
            guard take(UInt8(ascii: "[")) else { return nil }
            var pairs: [(name: String, value: String)] = []
            if take(UInt8(ascii: "]")) {
                return pairs
            }
            // Bound: one pass per header field of the head.
            repeat {
                guard take(UInt8(ascii: "[")), let name = string(), take(UInt8(ascii: ",")), let value = string(),
                    take(UInt8(ascii: "]"))
                else { return nil }
                pairs.append((name: name, value: value))
            } while take(UInt8(ascii: ","))
            return take(UInt8(ascii: "]")) ? pairs : nil
        }

        /// A key, which a head spells without escapes or non-ASCII bytes.
        mutating func rawString() -> String? {
            guard take(UInt8(ascii: "\"")) else { return nil }
            let start = at
            // Bound: one pass per byte of the key.
            while at < bytes.count, bytes[at] != UInt8(ascii: "\"") {
                guard bytes[at] >= 0x20, bytes[at] < 0x80, bytes[at] != UInt8(ascii: "\\") else { return nil }
                at += 1
            }
            guard at < bytes.count else { return nil }
            at += 1
            return String(decoding: bytes[start..<(at - 1)], as: UTF8.self)
        }

        /// A JSON string; nil for one with a raw control byte, invalid UTF-8
        /// or a lone surrogate.
        mutating func string() -> String? {
            guard take(UInt8(ascii: "\"")) else { return nil }
            var out = [UInt8]()
            var ascii = true
            // Bound: one pass per byte or escape of the string.
            while at < bytes.count {
                let byte = bytes[at]
                at += 1
                switch byte {
                case UInt8(ascii: "\""):
                    if ascii {
                        return String(decoding: out, as: UTF8.self)
                    }
                    return String(bytes: out, encoding: .utf8)
                case UInt8(ascii: "\\"):
                    guard escape(into: &out) else { return nil }
                case 0..<0x20:
                    return nil
                default:
                    ascii = ascii && byte < 0x80
                    out.append(byte)
                }
            }
            return nil
        }

        mutating func escape(into out: inout [UInt8]) -> Bool {
            guard at < bytes.count else { return false }
            let byte = bytes[at]
            at += 1
            switch byte {
            case UInt8(ascii: "\""), UInt8(ascii: "\\"), UInt8(ascii: "/"): out.append(byte)
            case UInt8(ascii: "b"): out.append(0x08)
            case UInt8(ascii: "f"): out.append(0x0C)
            case UInt8(ascii: "n"): out.append(0x0A)
            case UInt8(ascii: "r"): out.append(0x0D)
            case UInt8(ascii: "t"): out.append(0x09)
            case UInt8(ascii: "u"):
                guard var scalar = hex4() else { return false }
                if (0xD800..<0xDC00).contains(scalar) {
                    guard at + 1 < bytes.count, bytes[at] == UInt8(ascii: "\\"), bytes[at + 1] == UInt8(ascii: "u")
                    else { return false }
                    at += 2
                    guard let low = hex4(), (0xDC00..<0xE000).contains(low) else { return false }
                    scalar = 0x10000 + ((scalar - 0xD800) << 10) + (low - 0xDC00)
                } else if (0xDC00..<0xE000).contains(scalar) {
                    return false
                }
                guard let unicode = Unicode.Scalar(scalar) else { return false }
                out.append(contentsOf: String(Character(unicode)).utf8)
            default:
                return false
            }
            return true
        }

        mutating func hex4() -> UInt32? {
            guard at + 4 <= bytes.count else { return nil }
            var value: UInt32 = 0
            for byte in bytes[at..<(at + 4)] {
                let digit: UInt8
                switch byte {
                case UInt8(ascii: "0")...UInt8(ascii: "9"): digit = byte - UInt8(ascii: "0")
                case UInt8(ascii: "a")...UInt8(ascii: "f"): digit = byte - UInt8(ascii: "a") + 10
                case UInt8(ascii: "A")...UInt8(ascii: "F"): digit = byte - UInt8(ascii: "A") + 10
                default: return nil
                }
                value = value << 4 | UInt32(digit)
            }
            at += 4
            return value
        }
    }
}
