use std::fmt::Write as _;

use anon_rpc_catalog::wire::{CATALOG, Def, Enum, Form, Presence, Record, Ty, Union, def};

use super::{NOTICE, camel, comment, pascal, tags_only};

pub fn render() -> Result<String, String> {
    let mut out = format!(
        "// {NOTICE}\n\n\
         import 'dart:convert';\n\
         import 'dart:typed_data';\n\n\
         import 'error.dart';\n\
         import 'error_code.g.dart';\n\n\
         /// JavaScript's `undefined`: a config left out, or a logged `undefined`.\n\
         const Object absent = _Absent();\n\n\
         final class _Absent {{\n  \
         const _Absent();\n\n  \
         @override\n  \
         String toString() => 'undefined';\n\
         }}\n"
    );
    for def in CATALOG {
        out.push('\n');
        match def {
            Def::Enum(enumeration) => enum_type(&mut out, enumeration),
            Def::Union(union) if tags_only(union) => tag_union(&mut out, union)?,
            Def::Union(union) => value_union(&mut out, union)?,
            Def::Record(record) => record_type(&mut out, record),
        }
    }
    out.push_str(HELPERS);
    round_trip(&mut out);
    Ok(out)
}

fn doc(out: &mut String, text: &str, indent: &str) {
    out.push_str(&comment(text, &format!("{indent}/// "), 120));
}

fn enum_type(out: &mut String, enumeration: &Enum) {
    let name = enumeration.name;
    doc(out, enumeration.doc, "");
    let _ = writeln!(out, "enum {name} {{");
    for (i, variant) in enumeration.variants.iter().enumerate() {
        doc(out, variant.doc, "  ");
        let end = if i + 1 == enumeration.variants.len() {
            ";"
        } else {
            ","
        };
        let _ = writeln!(out, "  {}('{}'){end}", camel(variant.name), variant.name);
    }
    let _ = write!(
        out,
        "\n  const {name}(this.wire);\n\n  \
         /// The member's JSON spelling.\n  \
         final String wire;\n\n  \
         static {name} fromJson(Object? json) {{\n    \
         for (final value in values) {{\n      \
         if (value.wire == json) return value;\n    \
         }}\n    \
         throw _invalid('{name}');\n  \
         }}\n\n  \
         Object? toJson() => wire;\n\
         }}\n"
    );
}

fn value_union(out: &mut String, union: &Union) -> Result<(), String> {
    value_encoder(out, union)?;
    value_decoder(out, union)
}

fn value_encoder(out: &mut String, union: &Union) -> Result<(), String> {
    let name = union.name;
    out.push_str(&comment(
        &format!("{} Encodes the Dart value it stands for.", union.doc),
        "/// ",
        120,
    ));
    let _ = writeln!(
        out,
        "Object? encode{name}(Object? value) => switch (value) {{"
    );
    for variant in union.variants {
        let line = match variant.form {
            Form::Null => "  null => null,".to_owned(),
            Form::Unit(tag) => format!("  _Absent() => {{'{tag}': true}},"),
            Form::Bool => "  bool() => value,".to_owned(),
            Form::String => "  String() => value,".to_owned(),
            Form::Number(tag) => {
                format!("  num() => _isPlain(value) ? value : {{'{tag}': _nonFiniteName(value)}},")
            }
            Form::Bytes(tag) => format!("  Uint8List() => {{'{tag}': base64.encode(value)}},"),
            Form::Buffer(tag) => {
                format!("  ByteBuffer() => {{'{tag}': base64.encode(value.asUint8List())}},")
            }
            Form::List => format!("  List() => [for (final item in value) encode{name}(item)],"),
            Form::Entries(tag) => format!(
                "  Map<String, Object?>() => {{\n    \
                 '{tag}': [\n      \
                 for (final MapEntry(:key, :value) in value.entries) [key, encode{name}(value)],\n    \
                 ],\n  }},"
            ),
            Form::Text(_) | Form::Json(_) => {
                return Err("a tag-only form in a value union".to_owned());
            }
        };
        out.push_str(&line);
        out.push('\n');
    }
    let _ = write!(
        out,
        "  _ => throw AnonRpcException(ErrorCode.unsupported, 'an unsupported {name}: ${{value.runtimeType}}'),\n}};\n\n"
    );
    Ok(())
}

fn value_decoder(out: &mut String, union: &Union) -> Result<(), String> {
    let name = union.name;
    let _ = writeln!(
        out,
        "/// The Dart value of a JSON [{name}].\n\
         Object? decode{name}(Object? json) => switch (json) {{"
    );
    let mut tagged = Vec::new();
    for variant in union.variants {
        match variant.form {
            Form::Null => out.push_str("  null => null,\n"),
            Form::Bool => out.push_str("  bool() => json,\n"),
            Form::Number(tag) => {
                out.push_str("  num() => json.toDouble(),\n");
                tagged.push((tag, format!("_nonFinite(content, '{name}')")));
            }
            Form::String => out.push_str("  String() => json,\n"),
            Form::List => {
                let _ = writeln!(out, "  List() => [for (final item in json) decode{name}(item)],");
            }
            Form::Unit(tag) => tagged.push((tag, format!("content == true ? absent : throw _invalid('{name}')"))),
            Form::Bytes(tag) => tagged.push((tag, format!("_bytes(content, '{name}')"))),
            Form::Buffer(tag) => tagged.push((tag, format!("_bytes(content, '{name}').buffer"))),
            Form::Entries(tag) => tagged.push((
                tag,
                format!(
                    "<String, Object?>{{for (final (key, item) in _entries(content, '{name}')) key: decode{name}(item)}}"
                ),
            )),
            Form::Text(_) | Form::Json(_) => return Err("a tag-only form in a value union".to_owned()),
        }
    }
    if !tagged.is_empty() {
        let _ = writeln!(
            out,
            "  Map<String, Object?>() => switch (_tag(json, '{name}')) {{"
        );
        for (tag, decode) in tagged {
            let _ = writeln!(out, "    ('{tag}', final content) => {decode},");
        }
        let _ = writeln!(out, "    _ => throw _invalid('{name}'),\n  }},");
    }
    let _ = writeln!(out, "  _ => throw _invalid('{name}'),\n}};");
    Ok(())
}

fn alternative(union: &Union, name: &str) -> String {
    format!("{}{}", union.name, pascal(name))
}

fn tag_union(out: &mut String, union: &Union) -> Result<(), String> {
    let name = union.name;
    doc(out, union.doc, "");
    let _ = write!(
        out,
        "sealed class {name} {{\n  const {name}();\n\n  \
         static {name} fromJson(Object? json) => switch (_tag(json, '{name}')) {{\n"
    );
    for variant in union.variants {
        let class = alternative(union, variant.name);
        let line = match variant.form {
            Form::Text(tag) => {
                format!("    ('{tag}', final content) => {class}(_string(content, '{name}')),")
            }
            Form::Json(tag) => format!("    ('{tag}', final content) => {class}(content),"),
            _ => return Err(format!("a tag union with a {:?} alternative", variant.form)),
        };
        out.push_str(&line);
        out.push('\n');
    }
    let _ = writeln!(
        out,
        "    _ => throw _invalid('{name}'),\n  }};\n\n  Object? toJson();\n}}"
    );
    for variant in union.variants {
        let class = alternative(union, variant.name);
        let (tag, ty) = match variant.form {
            Form::Text(tag) => (tag, "String"),
            Form::Json(tag) => (tag, "Object?"),
            _ => return Err(format!("a tag union with a {:?} alternative", variant.form)),
        };
        out.push('\n');
        doc(out, variant.doc, "");
        let _ = writeln!(
            out,
            "final class {class} extends {name} {{\n  const {class}(this.value);\n\n  \
             final {ty} value;\n\n  @override\n  Object? toJson() => {{'{tag}': value}};\n}}"
        );
    }
    Ok(())
}

fn is_value(name: &str) -> bool {
    matches!(def(name), Some(Def::Union(union)) if !tags_only(union))
}

fn field_type(ty: Ty) -> String {
    match ty {
        Ty::String => "String".into(),
        Ty::Bool => "bool".into(),
        Ty::U16 | Ty::U64 => "int".into(),
        Ty::F64 => "double".into(),
        Ty::Json => "Object?".into(),
        Ty::Pairs => "List<(String, String)>".into(),
        Ty::List(name) if is_value(name) => "List<Object?>".into(),
        Ty::List(name) => format!("List<{name}>"),
        Ty::Named(name) if is_value(name) => "Object?".into(),
        Ty::Named(name) => name.into(),
    }
}

fn decode(ty: Ty, value: &str, what: &str) -> String {
    match ty {
        Ty::String => format!("_string({value}, '{what}')"),
        Ty::Bool => format!("_bool({value}, '{what}')"),
        Ty::U16 => format!("_integer({value}, '{what}', 0xffff)"),
        Ty::U64 => format!("_integer({value}, '{what}', _maxSafeInteger)"),
        Ty::F64 => format!("_number({value}, '{what}')"),
        Ty::Json => value.into(),
        Ty::Pairs => format!("_pairs({value}, '{what}')"),
        Ty::List(name) if is_value(name) => {
            format!("[for (final item in _list({value}, '{what}')) decode{name}(item)]")
        }
        Ty::List(name) => {
            format!("[for (final item in _list({value}, '{what}')) {name}.fromJson(item)]")
        }
        Ty::Named(name) if is_value(name) => format!("decode{name}({value})"),
        Ty::Named(name) => format!("{name}.fromJson({value})"),
    }
}

fn encode(ty: Ty, value: &str) -> String {
    match ty {
        Ty::String | Ty::Bool | Ty::U16 | Ty::U64 | Ty::Json => value.into(),
        Ty::F64 => format!("_finite({value})"),
        Ty::Pairs => format!("[for (final (name, value) in {value}) [name, value]]"),
        Ty::List(name) if is_value(name) => {
            format!("[for (final item in {value}) encode{name}(item)]")
        }
        Ty::List(_) => format!("[for (final item in {value}) item.toJson()]"),
        Ty::Named(name) if is_value(name) => format!("encode{name}({value})"),
        Ty::Named(_) => format!("{value}.toJson()"),
    }
}

fn record_type(out: &mut String, record: &Record) {
    record_declaration(out, record);
    record_decoder(out, record);
    record_encoder(out, record);
}

fn record_declaration(out: &mut String, record: &Record) {
    let name = record.name;
    doc(out, record.doc, "");
    let params: Vec<String> = record
        .fields
        .iter()
        .map(|field| {
            let property = camel(field.name);
            match field.presence {
                Presence::Required => format!("required this.{property}"),
                Presence::Undefinable => format!("this.{property} = absent"),
                Presence::Optional | Presence::Nullable => format!("this.{property}"),
            }
        })
        .collect();
    let _ = writeln!(
        out,
        "class {name} {{\n  const {name}({{{}}});",
        params.join(", ")
    );
    for field in record.fields {
        out.push('\n');
        doc(out, field.doc, "  ");
        let ty = field_type(field.ty);
        let ty = match field.presence {
            Presence::Required | Presence::Undefinable => ty,
            _ if ty.ends_with('?') => ty,
            _ => format!("{ty}?"),
        };
        let _ = writeln!(out, "  final {ty} {};", camel(field.name));
    }
}

fn record_decoder(out: &mut String, record: &Record) {
    let name = record.name;
    let fields: Vec<String> = record
        .fields
        .iter()
        .map(|field| format!("'{}'", field.name))
        .collect();
    let _ = writeln!(
        out,
        "\n  factory {name}.fromJson(Object? json) {{\n    \
         final o = _object(json, '{name}', const {{{}}});\n    \
         return {name}(",
        fields.join(", ")
    );
    for field in record.fields {
        let key = field.name;
        let value = match field.presence {
            Presence::Required if field.ty == Ty::Json => format!("_member(o, '{key}', '{name}')"),
            Presence::Required => {
                decode(field.ty, &format!("_required(o, '{key}', '{name}')"), name)
            }
            Presence::Optional | Presence::Nullable => format!(
                "o['{key}'] == null ? null : {}",
                decode(field.ty, &format!("o['{key}']"), name)
            ),
            Presence::Undefinable => format!(
                "o.containsKey('{key}') ? {} : absent",
                decode(field.ty, &format!("o['{key}']"), name)
            ),
        };
        let _ = writeln!(out, "      {}: {value},", camel(field.name));
    }
}

fn record_encoder(out: &mut String, record: &Record) {
    out.push_str("    );\n  }\n\n  Object? toJson() => {\n");
    for field in record.fields {
        let property = camel(field.name);
        let key = field.name;
        let line = match field.presence {
            Presence::Required => format!("    '{key}': {},", encode(field.ty, &property)),
            Presence::Nullable if encode(field.ty, "x") == "x" => {
                format!("    '{key}': {property},")
            }
            Presence::Nullable => format!(
                "    '{key}': {property} == null ? null : {},",
                encode(field.ty, &format!("{property}!"))
            ),
            Presence::Optional if encode(field.ty, "x") == "x" => {
                format!("    '{key}': ?{property},")
            }
            Presence::Optional => format!(
                "    if ({property} case final {property}?) '{key}': {},",
                encode(field.ty, &property)
            ),
            Presence::Undefinable => format!(
                "    if (!identical({property}, absent)) '{key}': {},",
                encode(field.ty, &property)
            ),
        };
        out.push_str(&line);
        out.push('\n');
    }
    out.push_str("  };\n}\n");
}

fn round_trip(out: &mut String) {
    out.push_str(
        "\n/// Decode [json] as the catalog type [name] and encode the result: the entry point of the conformance tests.\n\
         Object? roundTrip(String name, Object? json) => switch (name) {\n",
    );
    for def in CATALOG {
        let name = def.name();
        let line = match def {
            Def::Union(union) if !tags_only(union) => {
                format!("  '{name}' => encode{name}(decode{name}(json)),")
            }
            _ => format!("  '{name}' => {name}.fromJson(json).toJson(),"),
        };
        out.push_str(&line);
        out.push('\n');
    }
    out.push_str("  _ => throw _invalid(name),\n};\n");
}

const HELPERS: &str = r"
/// The largest integer every lane's JSON numbers hold exactly.
const _maxSafeInteger = 9007199254740991;

AnonRpcException _invalid(String what) => AnonRpcException(ErrorCode.unsupported, 'invalid $what JSON');

/// The JSON tree of the UTF-8 [bytes] of a wire document, described as [what].
Object? parseWire(List<int> bytes, String what) {
  try {
    return jsonDecode(utf8.decode(bytes));
  } on FormatException {
    throw _invalid(what);
  }
}

/// The UTF-8 bytes of the wire document [json].
Uint8List renderWire(Object? json) => utf8.encode(jsonEncode(json));

Map<String, Object?> _object(Object? json, String what, Set<String> fields) {
  if (json is! Map<String, Object?> || !json.keys.every(fields.contains)) throw _invalid(what);
  return json;
}

/// The field [key] of [o], unless it is absent or `null`.
Object _required(Map<String, Object?> o, String key, String what) => o[key] ?? (throw _invalid(what));

/// The field [key] of [o], which may be `null` but not absent.
Object? _member(Map<String, Object?> o, String key, String what) =>
    o.containsKey(key) ? o[key] : throw _invalid(what);

String _string(Object? json, String what) => json is String ? json : throw _invalid(what);

bool _bool(Object? json, String what) => json is bool ? json : throw _invalid(what);

int _integer(Object? json, String what, int max) => switch (json) {
  int() when json >= 0 && json <= max => json,
  double() when json == json.truncateToDouble() && json >= 0 && json <= max => json.toInt(),
  _ => throw _invalid(what),
};

double _number(Object? json, String what) => json is num ? json.toDouble() : throw _invalid(what);

double _finite(double number) =>
    number.isFinite ? number : throw AnonRpcException(ErrorCode.unsupported, 'a number is not finite');

List<Object?> _list(Object? json, String what) => json is List ? json.cast<Object?>() : throw _invalid(what);

List<(String, String)> _pairs(Object? json, String what) => [
  for (final pair in _list(json, what))
    switch (_list(pair, what)) {
      [final name, final value] => (_string(name, what), _string(value, what)),
      _ => throw _invalid(what),
    },
];

List<(String, Object?)> _entries(Object? json, String what) => [
  for (final pair in _list(json, what))
    switch (_list(pair, what)) {
      [final key, final value] => (_string(key, what), value),
      _ => throw _invalid(what),
    },
];

/// The tag and content of a tag object: an object of one field.
(String, Object?) _tag(Object? json, String what) {
  if (json is! Map<String, Object?> || json.length != 1) throw _invalid(what);
  final MapEntry(:key, :value) = json.entries.single;
  return (key, value);
}

Uint8List _bytes(Object? json, String what) {
  final encoded = _string(json, what);
  if (!RegExp(r'^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$').hasMatch(encoded)) {
    throw _invalid(what);
  }
  return base64.decode(encoded);
}

double _nonFinite(Object? json, String what) => switch (json) {
  'NaN' => double.nan,
  'Infinity' => double.infinity,
  '-Infinity' => double.negativeInfinity,
  '-0' => -0.0,
  _ => throw _invalid(what),
};

/// Whether JSON carries [number] as a number: it is finite and not -0.
bool _isPlain(num number) => number.isFinite && !(number == 0 && number.isNegative);

String _nonFiniteName(num number) => number.isNaN
    ? 'NaN'
    : number == 0
    ? '-0'
    : number > 0
    ? 'Infinity'
    : '-Infinity';
";
