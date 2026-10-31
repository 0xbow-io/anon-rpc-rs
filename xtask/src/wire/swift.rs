//! `Generated/Wire.swift`: the wire's types and their codecs over the JSON
//! trees of `JSONSerialization`. The codecs are SPI, `@_spi(AnonRpcWire)`,
//! for the React Native module; applications see only the public types.

use std::{collections::HashSet, fmt::Write as _};

use anon_rpc_catalog::wire::{CATALOG, Def, Enum, Form, Presence, Record, Ty, Union, Visibility};

use super::{NOTICE, camel, comment, fallible, holds_json, union_holds_json};

const SPI: &str = "@_spi(AnonRpcWire) public";

pub fn render() -> String {
    let fallible = fallible();
    let mut out = format!("// {NOTICE}\n\nimport Foundation\n");
    for def in CATALOG {
        out.push('\n');
        match def {
            Def::Enum(enumeration) => enum_type(&mut out, enumeration),
            Def::Union(union) => union_type(&mut out, union, &fallible),
            Def::Record(record) => record_type(&mut out, record, &fallible),
        }
    }
    out.push_str(HELPERS);
    round_trip(&mut out);
    out
}

fn doc(out: &mut String, text: &str, indent: &str) {
    out.push_str(&comment(text, &format!("{indent}/// "), 100));
}

/// `public` or the SPI attribute, for a type's declaration.
fn access(visibility: Visibility) -> &'static str {
    match visibility {
        Visibility::Public => "public",
        Visibility::Binding => SPI,
    }
}

/// `try ` when `name`'s encoding can fail.
fn try_encode(fallible: &HashSet<&str>, name: &str) -> &'static str {
    if fallible.contains(name) { "try " } else { "" }
}

/// The codec members every type has: from and to the JSON's bytes.
fn codec_members(out: &mut String, name: &str) {
    let _ = write!(
        out,
        "    {SPI} init(wire data: Data) throws {{\n        \
         try self.init(json: Wire.parse(data, \"{name}\"))\n    }}\n\n    \
         {SPI} func wire() throws -> Data {{\n        \
         try Wire.render(json())\n    }}\n"
    );
}

fn enum_type(out: &mut String, enumeration: &Enum) {
    let name = enumeration.name;
    doc(out, enumeration.doc, "");
    let _ = writeln!(
        out,
        "{} enum {name}: String, CaseIterable, Sendable {{",
        access(enumeration.visibility)
    );
    for variant in enumeration.variants {
        doc(out, variant.doc, "    ");
        let case = camel(variant.name);
        if case == variant.name {
            let _ = writeln!(out, "    case {case}");
        } else {
            let _ = writeln!(out, "    case {case} = \"{}\"", variant.name);
        }
    }
    let _ = write!(
        out,
        "}}\n\nextension {name} {{\n    \
         {SPI} init(json: Any) throws {{\n        \
         guard let raw = json as? String, let value = {name}(rawValue: raw) else {{\n            \
         throw Wire.invalid(\"{name}\")\n        }}\n        self = value\n    }}\n\n    \
         {SPI} func json() -> Any {{\n        rawValue\n    }}\n\n"
    );
    codec_members(out, name);
    out.push_str("}\n");
}

/// The Swift type of a variant's payload, if it carries one.
fn payload(union: &Union, form: Form) -> Option<String> {
    let name = union.name;
    Some(match form {
        Form::Null | Form::Unit(_) => return None,
        Form::Bool => "Bool".into(),
        Form::String | Form::Text(_) => "String".into(),
        Form::Number(_) => "Double".into(),
        Form::List => format!("[{name}]"),
        Form::Bytes(_) | Form::Buffer(_) => "Data".into(),
        Form::Entries(_) => format!("[(key: String, value: {name})]"),
        Form::Json(_) => "Any".into(),
    })
}

fn union_type(out: &mut String, union: &Union, fallible: &HashSet<&str>) {
    let name = union.name;
    let json = union_holds_json(union);
    let throws = fallible.contains(name);
    doc(out, union.doc, "");
    let sendable = if json { "" } else { ": Sendable" };
    let _ = writeln!(out, "{} enum {name}{sendable} {{", access(union.visibility));
    for variant in union.variants {
        doc(out, variant.doc, "    ");
        match payload(union, variant.form) {
            Some(payload) => {
                let _ = writeln!(out, "    case {}({payload})", variant.name);
            }
            None => {
                let _ = writeln!(out, "    case {}", variant.name);
            }
        }
    }
    out.push_str("}\n\n");

    if !json {
        let _ = write!(
            out,
            "extension {name}: Equatable {{\n    \
             public static func == (lhs: {name}, rhs: {name}) -> Bool {{\n        \
             switch (lhs, rhs) {{\n"
        );
        for variant in union.variants {
            let case = variant.name;
            match variant.form {
                Form::Null | Form::Unit(_) => {
                    let _ = writeln!(out, "        case (.{case}, .{case}): return true");
                }
                Form::Entries(_) => {
                    let _ = writeln!(
                        out,
                        "        case let (.{case}(a), .{case}(b)):\n            \
                         return a.count == b.count && zip(a, b).allSatisfy {{ $0.key == $1.key && $0.value == $1.value }}"
                    );
                }
                _ => {
                    let _ = writeln!(
                        out,
                        "        case let (.{case}(a), .{case}(b)): return a == b"
                    );
                }
            }
        }
        out.push_str("        default: return false\n        }\n    }\n}\n\n");
    }

    // Decoding.
    let _ = write!(
        out,
        "extension {name} {{\n    {SPI} init(json: Any) throws {{\n"
    );
    let mut bare = Vec::new();
    let mut tagged = Vec::new();
    for variant in union.variants {
        match variant.form {
            Form::Null => bare.push(format!(
                "        if json is NSNull {{\n            self = .{}\n            return\n        }}\n",
                variant.name
            )),
            Form::Bool => bare.push(format!(
                "        if let number = json as? NSNumber, Wire.isBool(number) {{\n            \
                 self = .{}(number.boolValue)\n            return\n        }}\n",
                variant.name
            )),
            Form::Number(_) => bare.push(format!(
                "        if let number = json as? NSNumber, !Wire.isBool(number) {{\n            \
                 self = .{}(number.doubleValue)\n            return\n        }}\n",
                variant.name
            )),
            Form::String => bare.push(format!(
                "        if let string = json as? String {{\n            self = .{}(string)\n            return\n        }}\n",
                variant.name
            )),
            Form::List => bare.push(format!(
                "        if let items = json as? [Any] {{\n            \
                 self = .{}(try items.map {{ try {name}(json: $0) }})\n            return\n        }}\n",
                variant.name
            )),
            _ => {}
        }
        let case = variant.name;
        let decode = match variant.form {
            Form::Unit(tag) => Some((
                tag,
                format!(
                    "            guard let flag = content as? NSNumber, Wire.isBool(flag), flag.boolValue else {{\n                \
                     throw Wire.invalid(\"{name}\")\n            }}\n            self = .{case}\n"
                ),
            )),
            Form::Bytes(tag) | Form::Buffer(tag) => Some((
                tag,
                format!("            self = .{case}(try Wire.bytes(content, \"{name}\"))\n"),
            )),
            Form::Entries(tag) => Some((
                tag,
                format!(
                    "            self = .{case}(try Wire.entries(content, \"{name}\") {{ try {name}(json: $0) }})\n"
                ),
            )),
            Form::Text(tag) => Some((
                tag,
                format!("            self = .{case}(try Wire.string(content, \"{name}\"))\n"),
            )),
            Form::Json(tag) => Some((tag, format!("            self = .{case}(content)\n"))),
            Form::Number(tag) => Some((
                tag,
                format!("            self = .{case}(try Wire.nonFinite(content, \"{name}\"))\n"),
            )),
            _ => None,
        };
        if let Some(decode) = decode {
            tagged.push(decode);
        }
    }
    for line in bare {
        out.push_str(&line);
    }
    if tagged.is_empty() {
        let _ = writeln!(out, "        throw Wire.invalid(\"{name}\")");
    } else {
        let _ = write!(
            out,
            "        guard let object = json as? [String: Any], let (tag, content) = Wire.tag(object) else {{\n            \
             throw Wire.invalid(\"{name}\")\n        }}\n        switch tag {{\n"
        );
        for (tag, decode) in tagged {
            let _ = writeln!(out, "        case \"{tag}\":");
            out.push_str(&decode);
        }
        let _ = write!(
            out,
            "        default:\n            throw Wire.invalid(\"{name}\")\n        }}\n"
        );
    }
    out.push_str("    }\n\n");

    // Encoding.
    let (throws_kw, try_) = if throws {
        ("throws ", "try ")
    } else {
        ("", "")
    };
    let _ = write!(
        out,
        "    {SPI} func json() {throws_kw}-> Any {{\n        switch self {{\n"
    );
    for variant in union.variants {
        let case = variant.name;
        let line = match variant.form {
            Form::Null => format!("        case .{case}: return NSNull()"),
            Form::Bool | Form::String => format!("        case .{case}(let value): return value"),
            Form::Number(tag) => format!(
                "        case .{case}(let number):\n            \
                 return Wire.isPlain(number) ? number : [\"{tag}\": Wire.nonFinite(number)]"
            ),
            Form::List => format!(
                "        case .{case}(let items): return {try_}items.map {{ {try_}$0.json() }}"
            ),
            Form::Unit(tag) => format!("        case .{case}: return [\"{tag}\": true]"),
            Form::Bytes(tag) | Form::Buffer(tag) => format!(
                "        case .{case}(let data): return [\"{tag}\": data.base64EncodedString()]"
            ),
            Form::Entries(tag) => format!(
                "        case .{case}(let entries): return [\"{tag}\": {try_}entries.map {{ [$0.key, {try_}$0.value.json()] }}]"
            ),
            Form::Text(tag) | Form::Json(tag) => {
                format!("        case .{case}(let value): return [\"{tag}\": value]")
            }
        };
        out.push_str(&line);
        out.push('\n');
    }
    out.push_str("        }\n    }\n\n");
    codec_members(out, name);
    out.push_str("}\n");
}

/// The Swift type of a field.
fn field_type(ty: Ty) -> String {
    match ty {
        Ty::String => "String".into(),
        Ty::Bool => "Bool".into(),
        Ty::U16 => "UInt16".into(),
        Ty::U64 => "UInt64".into(),
        Ty::F64 => "Double".into(),
        Ty::Json => "Any".into(),
        Ty::Pairs => "[(name: String, value: String)]".into(),
        Ty::List(name) => format!("[{name}]"),
        Ty::Named(name) => name.into(),
    }
}

/// An expression decoding the JSON tree `value` as `ty`.
fn decode(ty: Ty, value: &str, what: &str) -> String {
    match ty {
        Ty::String => format!("try Wire.string({value}, \"{what}\")"),
        Ty::Bool => format!("try Wire.bool({value}, \"{what}\")"),
        Ty::U16 | Ty::U64 => format!("try Wire.integer({value}, \"{what}\")"),
        Ty::F64 => format!("try Wire.number({value}, \"{what}\")"),
        Ty::Json => value.into(),
        Ty::Pairs => format!("try Wire.pairs({value}, \"{what}\")"),
        Ty::List(name) => {
            format!("try Wire.list({value}, \"{what}\").map {{ try {name}(json: $0) }}")
        }
        Ty::Named(name) => format!("try {name}(json: {value})"),
    }
}

/// An expression encoding `value` of `ty` as a JSON tree.
fn encode(ty: Ty, value: &str, fallible: &HashSet<&str>) -> String {
    match ty {
        Ty::String | Ty::Bool | Ty::U16 | Ty::U64 | Ty::Json => value.into(),
        Ty::F64 => format!("try Wire.finite({value})"),
        Ty::Pairs => format!("Wire.pairs({value})"),
        Ty::List(name) => {
            let try_ = try_encode(fallible, name);
            format!("{try_}{value}.map {{ {try_}$0.json() }}")
        }
        Ty::Named(name) => format!("{}{value}.json()", try_encode(fallible, name)),
    }
}

fn record_type(out: &mut String, record: &Record, fallible: &HashSet<&str>) {
    let name = record.name;
    let public = record.visibility == Visibility::Public;
    let json = holds_json(record);
    let throws = fallible.contains(name);
    doc(out, record.doc, "");
    let mut conformances = Vec::new();
    if public {
        conformances.push("Equatable");
    }
    if !json {
        conformances.push("Sendable");
    }
    let conformances = if conformances.is_empty() {
        String::new()
    } else {
        format!(": {}", conformances.join(", "))
    };
    let _ = writeln!(
        out,
        "{} struct {name}{conformances} {{",
        access(record.visibility)
    );
    for field in record.fields {
        doc(out, field.doc, "    ");
        let optional = if field.presence == Presence::Required {
            ""
        } else {
            "?"
        };
        let _ = writeln!(
            out,
            "    public var {}: {}{optional}",
            camel(field.name),
            field_type(field.ty)
        );
    }
    let params: Vec<String> = record
        .fields
        .iter()
        .map(|field| {
            let default = if field.presence == Presence::Required {
                ""
            } else {
                " = nil"
            };
            let optional = if field.presence == Presence::Required {
                ""
            } else {
                "?"
            };
            format!(
                "{}: {}{optional}{default}",
                camel(field.name),
                field_type(field.ty)
            )
        })
        .collect();
    let _ = writeln!(out, "\n    public init({}) {{", params.join(", "));
    for field in record.fields {
        let field = camel(field.name);
        let _ = writeln!(out, "        self.{field} = {field}");
    }
    out.push_str("    }\n");
    if public && record.fields.iter().any(|field| field.ty == Ty::Pairs) {
        unreachable!("a public record with header pairs needs a hand-written ==");
    }
    out.push_str("}\n\n");

    // Decoding.
    let fields: Vec<String> = record
        .fields
        .iter()
        .map(|field| format!("\"{}\"", field.name))
        .collect();
    let _ = write!(
        out,
        "extension {name} {{\n    {SPI} init(json: Any) throws {{\n        \
         let object = try Wire.object(json, \"{name}\", fields: [{}])\n",
        fields.join(", ")
    );
    for field in record.fields {
        let property = camel(field.name);
        let key = field.name;
        let line = match field.presence {
            Presence::Required => {
                // A JSON value carried as it is may be `null`.
                let present = if field.ty == Ty::Json {
                    format!("object[\"{key}\"]")
                } else {
                    format!("Wire.present(object[\"{key}\"])")
                };
                format!(
                    "        guard let {property} = {present} else {{ throw Wire.invalid(\"{name}\") }}\n        \
                     self.{property} = {}\n",
                    decode(field.ty, &property, name)
                )
            }
            Presence::Optional | Presence::Nullable => format!(
                "        self.{property} = try Wire.present(object[\"{key}\"]).map {{ {} }}\n",
                decode(field.ty, "$0", name)
            ),
            Presence::Undefinable => format!(
                "        self.{property} = try object[\"{key}\"].map {{ {} }}\n",
                decode(field.ty, "$0", name)
            ),
        };
        out.push_str(&line);
    }
    out.push_str("    }\n\n");

    // Encoding.
    let throws_kw = if throws { "throws " } else { "" };
    let _ = write!(
        out,
        "    {SPI} func json() {throws_kw}-> Any {{\n        var object: [String: Any] = [:]\n"
    );
    for field in record.fields {
        let property = camel(field.name);
        let key = field.name;
        let line = match field.presence {
            Presence::Required => format!(
                "        object[\"{key}\"] = {}\n",
                encode(field.ty, &property, fallible)
            ),
            Presence::Optional | Presence::Undefinable => format!(
                "        if let {property} {{\n            object[\"{key}\"] = {}\n        }}\n",
                encode(field.ty, &property, fallible)
            ),
            Presence::Nullable => format!(
                "        object[\"{key}\"] = {property}.map {{ {} }} ?? NSNull()\n",
                encode(field.ty, "$0", fallible)
            ),
        };
        out.push_str(&line);
    }
    out.push_str("        return object\n    }\n\n");
    codec_members(out, name);
    out.push_str("}\n");
}

fn round_trip(out: &mut String) {
    out.push_str(
        "\nextension Wire {\n    \
         /// Decode `json` as the catalog type `name` and encode the result: the\n    \
         /// entry point of the conformance tests.\n    \
         static func roundTrip(_ name: String, _ json: Any) throws -> Any {\n        \
         switch name {\n",
    );
    for def in CATALOG {
        let name = def.name();
        let _ = writeln!(
            out,
            "        case \"{name}\": return try {name}(json: json).json()"
        );
    }
    out.push_str("        default: throw invalid(name)\n        }\n    }\n}\n");
}

const HELPERS: &str = r#"
/// Builds and reads the JSON trees of `JSONSerialization`.
enum Wire {
    static func parse(_ data: Data, _ what: String) throws -> Any {
        do {
            return try JSONSerialization.jsonObject(with: data, options: .fragmentsAllowed)
        } catch {
            throw invalid(what)
        }
    }

    static func render(_ json: Any) throws -> Data {
        try JSONSerialization.data(withJSONObject: json, options: .fragmentsAllowed)
    }

    static func invalid(_ what: String) -> AnonRpcError {
        AnonRpcError(code: .unsupported, message: "invalid \(what) JSON")
    }

    static func notFinite() -> AnonRpcError {
        AnonRpcError(code: .unsupported, message: "a number is not finite")
    }

    static func object(_ json: Any, _ what: String, fields: Set<String>) throws -> [String: Any] {
        guard let object = json as? [String: Any], Set(object.keys).isSubset(of: fields) else {
            throw invalid(what)
        }
        return object
    }

    /// `json` unless it is absent or `null`.
    static func present(_ json: Any?) -> Any? {
        json is NSNull ? nil : json
    }

    static func isBool(_ number: NSNumber) -> Bool {
        CFGetTypeID(number) == CFBooleanGetTypeID()
    }

    static func string(_ json: Any?, _ what: String) throws -> String {
        guard let string = json as? String else { throw invalid(what) }
        return string
    }

    static func bool(_ json: Any?, _ what: String) throws -> Bool {
        guard let number = json as? NSNumber, isBool(number) else { throw invalid(what) }
        return number.boolValue
    }

    static func integer<T: FixedWidthInteger>(_ json: Any?, _ what: String) throws -> T {
        // Below 2^53, as every lane reads an integer.
        guard let number = json as? NSNumber, !isBool(number), number.doubleValue < 0x1p53,
            let value = T(exactly: number.doubleValue)
        else { throw invalid(what) }
        return value
    }

    static func number(_ json: Any?, _ what: String) throws -> Double {
        guard let number = json as? NSNumber, !isBool(number) else { throw invalid(what) }
        return number.doubleValue
    }

    static func finite(_ number: Double) throws -> Double {
        guard number.isFinite else { throw notFinite() }
        return number
    }

    static func list(_ json: Any?, _ what: String) throws -> [Any] {
        guard let items = json as? [Any] else { throw invalid(what) }
        return items
    }

    static func pairs(_ json: Any?, _ what: String) throws -> [(name: String, value: String)] {
        try list(json, what).map { pair in
            guard let pair = pair as? [Any], pair.count == 2, let name = pair[0] as? String,
                let value = pair[1] as? String
            else { throw invalid(what) }
            return (name: name, value: value)
        }
    }

    static func pairs(_ pairs: [(name: String, value: String)]) -> [Any] {
        pairs.map { [$0.name, $0.value] }
    }

    static func entries<T>(_ json: Any, _ what: String, _ item: (Any) throws -> T) throws -> [(key: String, value: T)] {
        try list(json, what).map { pair in
            guard let pair = pair as? [Any], pair.count == 2, let key = pair[0] as? String else {
                throw invalid(what)
            }
            return (key: key, value: try item(pair[1]))
        }
    }

    /// The tag and content of a tag object: an object of one field.
    static func tag(_ object: [String: Any]) -> (String, Any)? {
        guard object.count == 1, let (tag, content) = object.first else { return nil }
        return (tag, content)
    }

    static func bytes(_ json: Any, _ what: String) throws -> Data {
        guard let encoded = json as? String, let data = Data(base64Encoded: encoded) else {
            throw invalid(what)
        }
        return data
    }

    static func nonFinite(_ json: Any, _ what: String) throws -> Double {
        switch json as? String {
        case "NaN": return .nan
        case "Infinity": return .infinity
        case "-Infinity": return -.infinity
        case "-0": return -0.0
        default: throw invalid(what)
        }
    }

    /// Whether JSON carries `number` as a number: it is finite and not -0.
    static func isPlain(_ number: Double) -> Bool {
        number.isFinite && !(number == 0 && number.sign == .minus)
    }

    static func nonFinite(_ number: Double) -> String {
        number.isNaN ? "NaN" : number == 0 ? "-0" : number > 0 ? "Infinity" : "-Infinity"
    }
}
"#;
