use std::fmt::Write as _;

use anon_rpc_catalog::{
    RESERVED_DETAIL_KEYS,
    wire::{CATALOG, Def, Enum, Form, NULL_BODY_STATUSES, Presence, Record, Ty, Union},
};

use super::{NOTICE, comment, tags_only};

pub fn render() -> Result<String, String> {
    let statuses: Vec<String> = NULL_BODY_STATUSES.iter().map(u16::to_string).collect();
    let mut out = format!(
        "// {NOTICE}\n\n\
         /** A failure, whose `code` is an `ErrorCode` or the worker's own code. */\n\
         export class RpcError extends Error {{\n  \
         code?: string;\n  \
         constructor(e: {{ name: string; message: string; code?: string }}) {{\n    \
         super(e.message);\n    \
         this.name = e.name;\n    \
         this.code = e.code;\n  \
         }}\n\
         }}\n\n\
         /** The properties details never set, since the error has them (§8). */\n\
         const RESERVED_DETAIL_KEYS: ReadonlySet<string> = new Set([{reserved}]);\n\n\
         /**\n \
         * The `RpcError` of a wire failure: its worker's code when it has one,\n \
         * and its details (§8), such as `torKind`, as own properties.\n \
         */\n\
         export function failureError(failure: Failure): RpcError {{\n  \
         const error = new RpcError({{ name: \"RpcError\", message: failure.message, code: failure.worker_code ?? failure.code }});\n  \
         const {{ details }} = failure;\n  \
         if (details === null || typeof details !== \"object\" || Array.isArray(details) || details instanceof ArrayBuffer || ArrayBuffer.isView(details)) {{\n    \
         return error;\n  \
         }}\n  \
         for (const [key, value] of Object.entries(details)) {{\n    \
         if (RESERVED_DETAIL_KEYS.has(key)) continue;\n    \
         Object.defineProperty(error, key, {{ value, writable: true, enumerable: true, configurable: true }});\n  \
         }}\n  \
         return error;\n\
         }}\n\n\
         /** An `unsupported` failure. */\n\
         export function unsupported(message: string): RpcError {{\n  \
         return new RpcError({{ name: \"RpcError\", message, code: \"unsupported\" }});\n\
         }}\n\n\
         /** The Fetch standard's null body statuses: a response with one of them has no body. */\n\
         export const NULL_BODY_STATUSES: readonly number[] = [{}];\n",
        statuses.join(", "),
        reserved = RESERVED_DETAIL_KEYS
            .map(|key| format!("\"{key}\""))
            .join(", "),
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
    let single = format!("{indent}/** {text} */");
    if single.len() <= 100 {
        out.push_str(&single);
        out.push('\n');
    } else {
        let _ = writeln!(out, "{indent}/**");
        out.push_str(&comment(text, &format!("{indent} * "), 100));
        let _ = writeln!(out, "{indent} */");
    }
}

fn enum_type(out: &mut String, enumeration: &Enum) {
    let name = enumeration.name;
    doc(out, enumeration.doc, "");
    let members: Vec<String> = enumeration
        .variants
        .iter()
        .map(|variant| format!("\"{}\"", variant.name))
        .collect();
    let _ = write!(
        out,
        "export type {name} = {};\n\n\
         const {name}Members: readonly unknown[] = [{}];\n\n\
         export function decode{name}(json: unknown): {name} {{\n  \
         if (!{name}Members.includes(json)) throw invalid(\"{name}\");\n  \
         return json as {name};\n\
         }}\n\n\
         export function encode{name}(value: {name}): unknown {{\n  \
         return decode{name}(value);\n\
         }}\n",
        members.join(" | "),
        members.join(", ")
    );
}

fn value_union(out: &mut String, union: &Union) -> Result<(), String> {
    let name = union.name;
    doc(out, union.doc, "");
    let members: Vec<String> = union
        .variants
        .iter()
        .map(|variant| match variant.form {
            Form::Null => "null".into(),
            Form::Bool => "boolean".into(),
            Form::Number(_) => "number".into(),
            Form::String | Form::Text(_) => "string".into(),
            Form::List => format!("{name}[]"),
            Form::Unit(_) => "undefined".into(),
            Form::Bytes(_) => "Uint8Array".into(),
            Form::Buffer(_) => "ArrayBuffer".into(),
            Form::Entries(_) => format!("{{ [key: string]: {name} }}"),
            Form::Json(_) => "unknown".into(),
        })
        .collect();
    let _ = writeln!(
        out,
        "export type {name} =\n  | {};\n",
        members.join("\n  | ")
    );
    value_encoder(out, union)?;
    value_decoder(out, union)
}

fn value_encoder(out: &mut String, union: &Union) -> Result<(), String> {
    let name = union.name;
    let _ = writeln!(
        out,
        "export function encode{name}(value: unknown): unknown {{"
    );
    for variant in union.variants {
        let line = match variant.form {
            Form::Null => "  if (value === null) return null;".to_owned(),
            Form::Bool => "  if (typeof value === \"boolean\") return value;".to_owned(),
            Form::String => "  if (typeof value === \"string\") return value;".to_owned(),
            Form::Number(tag) => format!(
                "  if (typeof value === \"number\") {{\n    \
                 return Number.isFinite(value) && !Object.is(value, -0) ? value : {{ {tag}: nonFiniteName(value) }};\n  }}"
            ),
            Form::List => format!("  if (Array.isArray(value)) return value.map(encode{name});"),
            Form::Unit(tag) => format!("  if (value === undefined) return {{ {tag}: true }};"),
            Form::Bytes(tag) => {
                format!(
                    "  if (value instanceof Uint8Array) return {{ {tag}: encodeBase64(value) }};"
                )
            }
            Form::Buffer(tag) => format!(
                "  if (value instanceof ArrayBuffer) return {{ {tag}: encodeBase64(new Uint8Array(value)) }};"
            ),
            Form::Entries(tag) => format!(
                "  if (isPlainObject(value)) {{\n    \
                 return {{ {tag}: Object.entries(value).map(([key, item]) => [key, encode{name}(item)]) }};\n  }}"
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
        "  throw unsupported(`an unsupported {name}: ${{typeof value}}`);\n}}\n\n"
    );
    Ok(())
}

fn value_decoder(out: &mut String, union: &Union) -> Result<(), String> {
    let name = union.name;
    let _ = writeln!(
        out,
        "export function decode{name}(json: unknown): {name} {{"
    );
    let mut tagged = Vec::new();
    for variant in union.variants {
        match variant.form {
            Form::Null => out.push_str("  if (json === null) return null;\n"),
            Form::Bool => out.push_str("  if (typeof json === \"boolean\") return json;\n"),
            Form::Number(tag) => {
                out.push_str("  if (typeof json === \"number\") return json;\n");
                tagged.push((tag, format!("return nonFinite(content, \"{name}\");")));
            }
            Form::String => out.push_str("  if (typeof json === \"string\") return json;\n"),
            Form::List => {
                let _ = writeln!(
                    out,
                    "  if (Array.isArray(json)) return json.map(decode{name});"
                );
            }
            Form::Unit(tag) => tagged.push((
                tag,
                format!(
                    "if (content !== true) throw invalid(\"{name}\");\n      return undefined;"
                ),
            )),
            Form::Bytes(tag) => tagged.push((tag, format!("return bytes(content, \"{name}\");"))),
            Form::Buffer(tag) => {
                tagged.push((tag, format!("return bytes(content, \"{name}\").buffer;")));
            }
            Form::Entries(tag) => tagged.push((
                tag,
                format!("return Object.fromEntries(entries(content, \"{name}\", decode{name}));"),
            )),
            Form::Text(_) | Form::Json(_) => {
                return Err("a tag-only form in a value union".to_owned());
            }
        }
    }
    if !tagged.is_empty() {
        let _ = writeln!(
            out,
            "  const [tag, content] = tagOf(json, \"{name}\");\n  switch (tag) {{"
        );
        for (tag, decode) in tagged {
            let _ = writeln!(out, "    case \"{tag}\":\n      {decode}");
        }
        out.push_str("  }\n");
    }
    let _ = writeln!(out, "  throw invalid(\"{name}\");\n}}");
    Ok(())
}

fn tag_union(out: &mut String, union: &Union) -> Result<(), String> {
    let name = union.name;
    doc(out, union.doc, "");
    let members: Vec<String> = union
        .variants
        .iter()
        .map(|variant| {
            let (tag, ty) = match variant.form {
                Form::Unit(tag) => (tag, "true"),
                Form::Bytes(tag) | Form::Buffer(tag) | Form::Text(tag) => (tag, "string"),
                Form::Json(tag) => (tag, "unknown"),
                Form::Entries(tag) => (tag, "[string, unknown][]"),
                _ => return Err("a bare form in a tag union".to_owned()),
            };
            Ok(format!("{{ {tag}: {ty} }}"))
        })
        .collect::<Result<_, String>>()?;
    let _ = writeln!(out, "export type {name} = {};\n", members.join(" | "));
    let _ = writeln!(
        out,
        "export function decode{name}(json: unknown): {name} {{\n  \
         const [tag, content] = tagOf(json, \"{name}\");\n  switch (tag) {{"
    );
    for variant in union.variants {
        let line = match variant.form {
            Form::Text(tag) => format!(
                "    case \"{tag}\":\n      if (typeof content !== \"string\") throw invalid(\"{name}\");\n      return {{ {tag}: content }};"
            ),
            Form::Json(tag) => format!("    case \"{tag}\":\n      return {{ {tag}: content }};"),
            _ => return Err(format!("a tag union with a {:?} alternative", variant.form)),
        };
        out.push_str(&line);
        out.push('\n');
    }
    let _ = write!(
        out,
        "  }}\n  throw invalid(\"{name}\");\n}}\n\n\
         export function encode{name}(value: {name}): unknown {{\n  \
         return decode{name}(value);\n}}\n"
    );
    Ok(())
}

fn field_type(ty: Ty) -> String {
    match ty {
        Ty::String => "string".into(),
        Ty::Bool => "boolean".into(),
        Ty::U16 | Ty::U64 | Ty::F64 => "number".into(),
        Ty::Json => "unknown".into(),
        Ty::Pairs => "[string, string][]".into(),
        Ty::List(name) => format!("{name}[]"),
        Ty::Named(name) => name.into(),
    }
}

fn decode(ty: Ty, value: &str, what: &str) -> String {
    match ty {
        Ty::String => format!("string({value}, \"{what}\")"),
        Ty::Bool => format!("boolean({value}, \"{what}\")"),
        Ty::U16 => format!("integer({value}, \"{what}\", 0xffff)"),
        Ty::U64 => format!("integer({value}, \"{what}\", Number.MAX_SAFE_INTEGER)"),
        Ty::F64 => format!("finite({value}, \"{what}\")"),
        Ty::Json => value.into(),
        Ty::Pairs => format!("pairs({value}, \"{what}\")"),
        Ty::List(name) => format!("list({value}, \"{what}\").map(decode{name})"),
        Ty::Named(name) => format!("decode{name}({value})"),
    }
}

fn encode(ty: Ty, value: &str, what: &str) -> String {
    match ty {
        Ty::String | Ty::Bool | Ty::U16 | Ty::U64 | Ty::F64 | Ty::Pairs => decode(ty, value, what),
        Ty::Json => value.into(),
        Ty::List(name) => format!("{value}.map(encode{name})"),
        Ty::Named(name) => format!("encode{name}({value})"),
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
    let _ = writeln!(out, "export type {name} = {{");
    for field in record.fields {
        doc(out, field.doc, "  ");
        let ty = field_type(field.ty);
        let line = match field.presence {
            Presence::Required => format!("  {}: {ty};", field.name),
            Presence::Optional | Presence::Undefinable => format!("  {}?: {ty};", field.name),
            Presence::Nullable => format!("  {}: {ty} | null;", field.name),
        };
        out.push_str(&line);
        out.push('\n');
    }
    out.push_str("};\n\n");
}

fn record_decoder(out: &mut String, record: &Record) {
    let name = record.name;
    let fields: Vec<String> = record
        .fields
        .iter()
        .map(|field| format!("\"{}\"", field.name))
        .collect();
    let _ = writeln!(
        out,
        "export function decode{name}(json: unknown): {name} {{\n  \
         const o = object(json, \"{name}\", [{}]);\n  \
         const value: {name} = {{",
        fields.join(", ")
    );
    let mut optional = Vec::new();
    for field in record.fields {
        let key = field.name;
        match field.presence {
            Presence::Required if field.ty == Ty::Json => {
                let _ = writeln!(out, "    {key}: member(o, \"{key}\", \"{name}\"),");
            }
            Presence::Required => {
                let _ = writeln!(
                    out,
                    "    {key}: {},",
                    decode(
                        field.ty,
                        &format!("required(o, \"{key}\", \"{name}\")"),
                        name
                    )
                );
            }
            Presence::Nullable => {
                let _ = writeln!(
                    out,
                    "    {key}: o.{key} == null ? null : {},",
                    decode(field.ty, &format!("o.{key}"), name)
                );
            }
            Presence::Optional => optional.push(format!(
                "  if (o.{key} != null) value.{key} = {};",
                decode(field.ty, &format!("o.{key}"), name)
            )),
            Presence::Undefinable => optional.push(format!(
                "  if (\"{key}\" in o) value.{key} = {};",
                decode(field.ty, &format!("o.{key}"), name)
            )),
        }
    }
    out.push_str("  };\n");
    for line in optional {
        out.push_str(&line);
        out.push('\n');
    }
    out.push_str("  return value;\n}\n\n");
}

fn record_encoder(out: &mut String, record: &Record) {
    let name = record.name;
    let _ = writeln!(
        out,
        "export function encode{name}(value: {name}): unknown {{\n  \
         const o: Record<string, unknown> = {{}};"
    );
    for field in record.fields {
        let key = field.name;
        let line = match field.presence {
            Presence::Required => {
                format!(
                    "  o.{key} = {};",
                    encode(field.ty, &format!("value.{key}"), name)
                )
            }
            Presence::Optional | Presence::Undefinable => format!(
                "  if (value.{key} !== undefined) o.{key} = {};",
                encode(field.ty, &format!("value.{key}"), name)
            ),
            Presence::Nullable => format!(
                "  o.{key} = value.{key} === null ? null : {};",
                encode(field.ty, &format!("value.{key}"), name)
            ),
        };
        out.push_str(&line);
        out.push('\n');
    }
    out.push_str("  return o;\n}\n");
}

fn round_trip(out: &mut String) {
    out.push_str(
        "\n/** Decode `json` as the catalog type `name` and encode the result: the entry point of the conformance tests. */\n\
         export function roundTrip(name: string, json: unknown): unknown {\n  \
         switch (name) {\n",
    );
    for def in CATALOG {
        let name = def.name();
        let _ = writeln!(
            out,
            "    case \"{name}\":\n      return encode{name}(decode{name}(json));"
        );
    }
    out.push_str("  }\n  throw invalid(name);\n}\n");
}

const HELPERS: &str = r#"
function invalid(what: string): RpcError {
  return unsupported(`invalid ${what} JSON`);
}

function isPlainObject(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && [Object.prototype, null].includes(Object.getPrototypeOf(value));
}

function object(json: unknown, what: string, fields: string[]): Record<string, unknown> {
  if (!isPlainObject(json) || !Object.keys(json).every((key) => fields.includes(key))) {
    throw invalid(what);
  }
  return json;
}

/** The field `key` of `o`, unless it is absent or `null`. */
function required(o: Record<string, unknown>, key: string, what: string): unknown {
  if (o[key] == null) throw invalid(what);
  return o[key];
}

/** The field `key` of `o`, which may be `null` but not absent. */
function member(o: Record<string, unknown>, key: string, what: string): unknown {
  if (!(key in o)) throw invalid(what);
  return o[key];
}

function string(json: unknown, what: string): string {
  if (typeof json !== "string") throw invalid(what);
  return json;
}

function boolean(json: unknown, what: string): boolean {
  if (typeof json !== "boolean") throw invalid(what);
  return json;
}

function integer(json: unknown, what: string, max: number): number {
  if (typeof json !== "number" || !Number.isInteger(json) || json < 0 || json > max) throw invalid(what);
  return json;
}

function finite(json: unknown, what: string): number {
  if (typeof json !== "number" || !Number.isFinite(json)) throw invalid(what);
  return json;
}

function list(json: unknown, what: string): unknown[] {
  if (!Array.isArray(json)) throw invalid(what);
  return json;
}

function pairs(json: unknown, what: string): [string, string][] {
  return list(json, what).map((pair) => {
    const items = list(pair, what);
    if (items.length !== 2) throw invalid(what);
    return [string(items[0], what), string(items[1], what)];
  });
}

function entries<T>(json: unknown, what: string, item: (json: unknown) => T): [string, T][] {
  return list(json, what).map((pair) => {
    const items = list(pair, what);
    if (items.length !== 2) throw invalid(what);
    return [string(items[0], what), item(items[1])];
  });
}

/** The tag and content of a tag object: an object of one field. */
function tagOf(json: unknown, what: string): [string, unknown] {
  if (!isPlainObject(json)) throw invalid(what);
  const keys = Object.keys(json);
  if (keys.length !== 1) throw invalid(what);
  const tag = keys[0]!;
  return [tag, json[tag]];
}

function nonFinite(json: unknown, what: string): number {
  if (json === "NaN") return NaN;
  if (json === "Infinity") return Infinity;
  if (json === "-Infinity") return -Infinity;
  if (json === "-0") return -0;
  throw invalid(what);
}

/** The tag content of a number JSON cannot carry: NaN, an infinity or -0. */
function nonFiniteName(number: number): string {
  return Object.is(number, -0) ? "-0" : String(number);
}

function bytes(json: unknown, what: string): Uint8Array<ArrayBuffer> {
  const text = string(json, what);
  if (!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(text)) throw invalid(what);
  return decodeBase64(text);
}

const ALPHABET = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
const PAD = 61;
const CHUNK = 8192;
const ENCODE = new Uint8Array(64);
const DECODE = new Uint8Array(256);
for (let i = 0; i < 64; i++) {
  ENCODE[i] = ALPHABET.charCodeAt(i);
  DECODE[ENCODE[i]!] = i;
}

/** `bytes` in standard, padded base64. */
export function encodeBase64(bytes: Uint8Array): string {
  const length = bytes.length;
  const codes = new Uint8Array(Math.ceil(length / 3) * 4);
  const whole = length - (length % 3);
  let at = 0;
  for (let i = 0; i < whole; i += 3) {
    const n = (bytes[i]! << 16) | (bytes[i + 1]! << 8) | bytes[i + 2]!;
    codes[at++] = ENCODE[n >> 18]!;
    codes[at++] = ENCODE[(n >> 12) & 63]!;
    codes[at++] = ENCODE[(n >> 6) & 63]!;
    codes[at++] = ENCODE[n & 63]!;
  }
  if (whole < length) {
    const two = whole + 1 < length;
    const n = (bytes[whole]! << 16) | (two ? bytes[whole + 1]! << 8 : 0);
    codes[at++] = ENCODE[n >> 18]!;
    codes[at++] = ENCODE[(n >> 12) & 63]!;
    codes[at++] = two ? ENCODE[(n >> 6) & 63]! : PAD;
    codes[at++] = PAD;
  }
  let out = "";
  for (let i = 0; i < codes.length; i += CHUNK) {
    out += String.fromCharCode.apply(null, codes.subarray(i, i + CHUNK) as unknown as number[]);
  }
  return out;
}

/** The bytes of standard base64 `text`. */
export function decodeBase64(text: string): Uint8Array<ArrayBuffer> {
  let end = text.length;
  while (end > 0 && text.charCodeAt(end - 1) === PAD) end--;
  const out = new Uint8Array(Math.floor((end * 3) / 4));
  const whole = end - (end % 4);
  let at = 0;
  for (let i = 0; i < whole; i += 4) {
    const n =
      (DECODE[text.charCodeAt(i)]! << 18) |
      (DECODE[text.charCodeAt(i + 1)]! << 12) |
      (DECODE[text.charCodeAt(i + 2)]! << 6) |
      DECODE[text.charCodeAt(i + 3)]!;
    out[at++] = n >> 16;
    out[at++] = (n >> 8) & 255;
    out[at++] = n & 255;
  }
  if (whole < end) {
    const n = (DECODE[text.charCodeAt(whole)]! << 18) | (DECODE[text.charCodeAt(whole + 1)]! << 12);
    if (end - whole > 1) out[at++] = n >> 16;
    if (end - whole > 2) out[at++] = ((n | (DECODE[text.charCodeAt(whole + 2)]! << 6)) >> 8) & 255;
  }
  return out;
}
"#;
