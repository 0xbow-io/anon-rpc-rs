//! `anonrpc/Wire.kt`: the wire's types and their codecs over `org.json`
//! trees. The codecs are opt-in API, `@AnonRpcWireApi`, for the React
//! Native module; applications see only the public types.

use std::fmt::Write as _;

use anon_rpc_catalog::wire::{CATALOG, Def, Enum, Form, Presence, Record, Ty, Union, Visibility};

use super::{NOTICE, camel, comment, pascal};

pub fn render() -> String {
    let mut out = format!(
        "// {NOTICE}\n\n\
         @file:JvmName(\"WireCodec\")\n\
         @file:OptIn(AnonRpcWireApi::class)\n\n\
         package anonrpc\n\n\
         import anonrpc.generated.ErrorCode\n\
         import okio.ByteString.Companion.decodeBase64\n\
         import okio.ByteString.Companion.toByteString\n\
         import org.json.JSONArray\n\
         import org.json.JSONObject\n\
         import org.json.JSONTokener\n\n\
         /**\n \
         * The wire codec of the anon-rpc bindings. The React Native module opts in;\n \
         * an application must not.\n \
         */\n\
         @RequiresOptIn(\n    \
         message = \"The wire codec belongs to the anon-rpc bindings.\",\n    \
         level = RequiresOptIn.Level.ERROR,\n\
         )\n\
         @Retention(AnnotationRetention.BINARY)\n\
         @Target(AnnotationTarget.CLASS, AnnotationTarget.FUNCTION)\n\
         annotation class AnonRpcWireApi\n"
    );
    for def in CATALOG {
        out.push('\n');
        match def {
            Def::Enum(enumeration) => enum_type(&mut out, enumeration),
            Def::Union(union) => union_type(&mut out, union),
            Def::Record(record) => record_type(&mut out, record),
        }
    }
    out.push_str(HELPERS);
    round_trip(&mut out);
    out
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

fn opt_in(out: &mut String, visibility: Visibility) {
    if visibility == Visibility::Binding {
        out.push_str("@AnonRpcWireApi\n");
    }
}

/// The codec functions every type has: from and to the JSON's bytes.
fn codec_members(out: &mut String, name: &str) {
    let _ = write!(
        out,
        "\n@AnonRpcWireApi\n\
         fun {name}.Companion.fromWire(bytes: ByteArray): {name} = fromJson(Wire.parse(bytes, \"{name}\"))\n\n\
         @AnonRpcWireApi\n\
         fun {name}.toWire(): ByteArray = Wire.render(toJson())\n"
    );
}

fn enum_type(out: &mut String, enumeration: &Enum) {
    let name = enumeration.name;
    doc(out, enumeration.doc, "");
    opt_in(out, enumeration.visibility);
    let _ = writeln!(out, "enum class {name}(internal val wire: String) {{");
    for (i, variant) in enumeration.variants.iter().enumerate() {
        if i > 0 {
            out.push('\n');
        }
        doc(out, variant.doc, "    ");
        let end = if i + 1 == enumeration.variants.len() {
            ";"
        } else {
            ","
        };
        let _ = writeln!(
            out,
            "    {}(\"{}\"){end}",
            variant.name.to_uppercase(),
            variant.name
        );
    }
    let _ = write!(
        out,
        "\n    companion object\n}}\n\n\
         @AnonRpcWireApi\n\
         fun {name}.Companion.fromJson(json: Any?): {name} =\n    \
         {name}.entries.firstOrNull {{ it.wire == json }} ?: throw Wire.invalid(\"{name}\")\n\n\
         @AnonRpcWireApi\n\
         fun {name}.toJson(): Any = wire\n"
    );
    codec_members(out, name);
}

/// The Kotlin name of a union's alternative, clear of `kotlin.String`.
fn variant_name(name: &str) -> String {
    if name == "string" {
        "Text".into()
    } else {
        pascal(name)
    }
}

fn union_type(out: &mut String, union: &Union) {
    let name = union.name;
    doc(out, union.doc, "");
    opt_in(out, union.visibility);
    let _ = writeln!(out, "sealed interface {name} {{");
    for variant in union.variants {
        doc(out, variant.doc, "    ");
        let class = variant_name(variant.name);
        let line = match variant.form {
            Form::Null | Form::Unit(_) => format!("    data object {class} : {name}"),
            Form::Bool => format!("    data class {class}(val value: Boolean) : {name}"),
            Form::String | Form::Text(_) => {
                format!("    data class {class}(val value: String) : {name}")
            }
            Form::Number(_) => format!("    data class {class}(val value: Double) : {name}"),
            Form::List => format!("    data class {class}(val items: List<{name}>) : {name}"),
            Form::Entries(_) => {
                format!("    data class {class}(val entries: List<Pair<String, {name}>>) : {name}")
            }
            Form::Json(_) => format!("    data class {class}(val value: Any?) : {name}"),
            Form::Bytes(_) | Form::Buffer(_) => format!(
                "    class {class}(val value: ByteArray) : {name} {{\n        \
                 override fun equals(other: Any?) = other is {class} && value.contentEquals(other.value)\n\n        \
                 override fun hashCode() = value.contentHashCode()\n\n        \
                 override fun toString() = \"{class}(${{value.size}} bytes)\"\n    }}"
            ),
        };
        out.push_str(&line);
        out.push_str("\n\n");
    }
    out.push_str("    companion object\n}\n\n");

    // Decoding.
    let _ = write!(
        out,
        "@AnonRpcWireApi\nfun {name}.Companion.fromJson(json: Any?): {name} = when (json) {{\n"
    );
    let mut tagged = Vec::new();
    for variant in union.variants {
        let class = format!("{name}.{}", variant_name(variant.name));
        match variant.form {
            Form::Null => {
                let _ = writeln!(out, "    null, JSONObject.NULL -> {class}");
            }
            Form::Bool => {
                let _ = writeln!(out, "    is Boolean -> {class}(json)");
            }
            Form::Number(tag) => {
                let _ = writeln!(out, "    is Number -> {class}(json.toDouble())");
                tagged.push((tag, format!("{class}(Wire.nonFinite(content, \"{name}\"))")));
            }
            Form::String => {
                let _ = writeln!(out, "    is String -> {class}(json)");
            }
            Form::List => {
                let _ = writeln!(
                    out,
                    "    is JSONArray -> {class}(List(json.length()) {{ fromJson(json.get(it)) }})"
                );
            }
            Form::Unit(tag) => tagged.push((
                tag,
                format!("{class}.also {{ Wire.unit(content, \"{name}\") }}"),
            )),
            Form::Bytes(tag) | Form::Buffer(tag) => {
                tagged.push((tag, format!("{class}(Wire.bytes(content, \"{name}\"))")))
            }
            Form::Entries(tag) => tagged.push((
                tag,
                format!("{class}(Wire.entries(content, \"{name}\") {{ fromJson(it) }})"),
            )),
            Form::Text(tag) => {
                tagged.push((tag, format!("{class}(Wire.string(content, \"{name}\"))")))
            }
            Form::Json(tag) => tagged.push((tag, format!("{class}(content)"))),
        }
    }
    if !tagged.is_empty() {
        let _ = writeln!(
            out,
            "    is JSONObject -> {{\n        val (tag, content) = Wire.tag(json, \"{name}\")\n        when (tag) {{"
        );
        for (tag, decode) in tagged {
            let _ = writeln!(out, "            \"{tag}\" -> {decode}");
        }
        let _ = writeln!(
            out,
            "            else -> throw Wire.invalid(\"{name}\")\n        }}\n    }}"
        );
    }
    let _ = writeln!(out, "    else -> throw Wire.invalid(\"{name}\")\n}}\n");

    // Encoding.
    let _ = write!(
        out,
        "@AnonRpcWireApi\nfun {name}.toJson(): Any = when (this) {{\n"
    );
    for variant in union.variants {
        let class = format!("{name}.{}", variant_name(variant.name));
        let line = match variant.form {
            Form::Null => format!("    {class} -> JSONObject.NULL"),
            Form::Bool | Form::String => format!("    is {class} -> value"),
            Form::Number(tag) => format!(
                "    is {class} -> if (Wire.isPlain(value)) value else JSONObject().put(\"{tag}\", Wire.nonFinite(value))"
            ),
            Form::List => format!(
                "    is {class} -> JSONArray().also {{ array -> items.forEach {{ array.put(it.toJson()) }} }}"
            ),
            Form::Unit(tag) => format!("    {class} -> JSONObject().put(\"{tag}\", true)"),
            Form::Bytes(tag) | Form::Buffer(tag) => format!(
                "    is {class} -> JSONObject().put(\"{tag}\", value.toByteString().base64())"
            ),
            Form::Entries(tag) => format!(
                "    is {class} -> JSONObject().put(\"{tag}\", Wire.entries(entries) {{ it.toJson() }})"
            ),
            Form::Text(tag) => format!("    is {class} -> JSONObject().put(\"{tag}\", value)"),
            Form::Json(tag) => {
                format!("    is {class} -> JSONObject().put(\"{tag}\", value ?: JSONObject.NULL)")
            }
        };
        out.push_str(&line);
        out.push('\n');
    }
    out.push_str("}\n");
    codec_members(out, name);
}

/// The Kotlin type of a field.
fn field_type(ty: Ty) -> String {
    match ty {
        Ty::String => "String".into(),
        Ty::Bool => "Boolean".into(),
        Ty::U16 => "Int".into(),
        Ty::U64 => "Long".into(),
        Ty::F64 => "Double".into(),
        Ty::Json => "Any?".into(),
        Ty::Pairs => "List<Pair<String, String>>".into(),
        Ty::List(name) => format!("List<{name}>"),
        Ty::Named(name) => name.into(),
    }
}

/// An expression decoding the JSON tree `value` as `ty`.
fn decode(ty: Ty, value: &str, what: &str) -> String {
    match ty {
        Ty::String => format!("Wire.string({value}, \"{what}\")"),
        Ty::Bool => format!("Wire.bool({value}, \"{what}\")"),
        Ty::U16 => format!("Wire.integer({value}, \"{what}\", 0xFFFF).toInt()"),
        Ty::U64 => format!("Wire.integer({value}, \"{what}\", Wire.MAX_SAFE_INTEGER)"),
        Ty::F64 => format!("Wire.number({value}, \"{what}\")"),
        Ty::Json => value.into(),
        Ty::Pairs => format!("Wire.pairs({value}, \"{what}\")"),
        Ty::List(name) => format!("Wire.list({value}, \"{what}\").map {{ {name}.fromJson(it) }}"),
        Ty::Named(name) => format!("{name}.fromJson({value})"),
    }
}

/// An expression encoding `value` of `ty` as a JSON tree.
fn encode(ty: Ty, value: &str) -> String {
    match ty {
        Ty::String | Ty::Bool | Ty::U16 | Ty::U64 => value.into(),
        Ty::F64 => format!("Wire.finite({value})"),
        Ty::Json => format!("{value} ?: JSONObject.NULL"),
        Ty::Pairs => format!("Wire.pairs({value})"),
        Ty::List(_) => {
            format!("JSONArray().also {{ array -> {value}.forEach {{ array.put(it.toJson()) }} }}")
        }
        Ty::Named(_) => format!("{value}.toJson()"),
    }
}

fn record_type(out: &mut String, record: &Record) {
    let name = record.name;
    doc(out, record.doc, "");
    opt_in(out, record.visibility);
    let _ = writeln!(out, "data class {name}(");
    for field in record.fields {
        doc(out, field.doc, "    ");
        let ty = field_type(field.ty);
        let ty = match field.presence {
            Presence::Required => ty,
            _ if ty.ends_with('?') => format!("{ty} = null"),
            _ => format!("{ty}? = null"),
        };
        let _ = writeln!(out, "    val {}: {ty},", camel(field.name));
    }
    out.push_str(") {\n    companion object\n}\n\n");

    // Decoding.
    let fields: Vec<String> = record
        .fields
        .iter()
        .map(|field| format!("\"{}\"", field.name))
        .collect();
    let _ = write!(
        out,
        "@AnonRpcWireApi\nfun {name}.Companion.fromJson(json: Any?): {name} {{\n    \
         val o = Wire.obj(json, \"{name}\", setOf({}))\n    return {name}(\n",
        fields.join(", ")
    );
    for field in record.fields {
        let key = field.name;
        let value = match field.presence {
            Presence::Required if field.ty == Ty::Json => {
                format!("Wire.member(o, \"{key}\", \"{name}\")")
            }
            Presence::Required => decode(
                field.ty,
                &format!("Wire.required(o, \"{key}\", \"{name}\")"),
                name,
            ),
            Presence::Optional | Presence::Nullable => format!(
                "Wire.present(o, \"{key}\")?.let {{ {} }}",
                decode(field.ty, "it", name)
            ),
            Presence::Undefinable => format!(
                "if (o.has(\"{key}\")) {} else null",
                decode(field.ty, &format!("o.get(\"{key}\")"), name)
            ),
        };
        let _ = writeln!(out, "        {} = {value},", camel(field.name));
    }
    out.push_str("    )\n}\n\n");

    // Encoding.
    let _ = write!(
        out,
        "@AnonRpcWireApi\nfun {name}.toJson(): JSONObject = JSONObject().also {{ o ->\n"
    );
    for field in record.fields {
        let property = camel(field.name);
        let key = field.name;
        let line = match field.presence {
            Presence::Required => format!("    o.put(\"{key}\", {})", encode(field.ty, &property)),
            Presence::Optional | Presence::Undefinable => format!(
                "    {property}?.let {{ o.put(\"{key}\", {}) }}",
                encode(field.ty, "it")
            ),
            Presence::Nullable => match encode(field.ty, "it").as_str() {
                "it" => format!("    o.put(\"{key}\", {property} ?: JSONObject.NULL)"),
                encoded => format!(
                    "    o.put(\"{key}\", {property}?.let {{ {encoded} }} ?: JSONObject.NULL)"
                ),
            },
        };
        out.push_str(&line);
        out.push('\n');
    }
    out.push_str("}\n");
    codec_members(out, name);
}

fn round_trip(out: &mut String) {
    out.push_str(
        "\n/**\n * Decode [json] as the catalog type [name] and encode the result: the entry point\n \
         * of the conformance tests.\n */\n\
         internal fun Wire.roundTrip(name: String, json: Any?): Any = when (name) {\n",
    );
    for def in CATALOG {
        let name = def.name();
        let _ = writeln!(out, "    \"{name}\" -> {name}.fromJson(json).toJson()");
    }
    out.push_str("    else -> throw invalid(name)\n}\n");
}

const HELPERS: &str = r#"
/** Builds and reads `org.json` trees. */
internal object Wire {
    /** The largest integer every lane's JSON numbers hold exactly. */
    const val MAX_SAFE_INTEGER = (1L shl 53) - 1

    fun parse(bytes: ByteArray, what: String): Any? {
        val tokener = JSONTokener(bytes.decodeToString())
        val json = try {
            tokener.nextValue()
        } catch (_: Exception) {
            throw invalid(what)
        }
        if (tokener.more() && tokener.nextClean() != 0.toChar()) throw invalid(what)
        return json
    }

    fun render(json: Any?): ByteArray =
        JSONArray().put(json ?: JSONObject.NULL).toString().let { it.substring(1, it.length - 1) }.toByteArray()

    fun invalid(what: String) = AnonRpcException(ErrorCode.UNSUPPORTED, "invalid $what JSON")

    fun notFinite() = AnonRpcException(ErrorCode.UNSUPPORTED, "a number is not finite")

    fun obj(json: Any?, what: String, fields: Set<String>): JSONObject {
        if (json !is JSONObject || !json.keys().asSequence().all { it in fields }) throw invalid(what)
        return json
    }

    /** The field [key] of [o], unless it is absent or `null`. */
    fun present(o: JSONObject, key: String): Any? = o.opt(key)?.takeUnless { it == JSONObject.NULL }

    fun required(o: JSONObject, key: String, what: String): Any = present(o, key) ?: throw invalid(what)

    /** The field [key] of [o], which may be `null` but not absent. */
    fun member(o: JSONObject, key: String, what: String): Any = if (o.has(key)) o.get(key) else throw invalid(what)

    fun string(json: Any?, what: String): String = json as? String ?: throw invalid(what)

    fun bool(json: Any?, what: String): Boolean = json as? Boolean ?: throw invalid(what)

    fun integer(json: Any?, what: String, max: Long): Long {
        val number = (json as? Number)?.toDouble() ?: throw invalid(what)
        if (number < 0 || number > max || number != Math.floor(number)) throw invalid(what)
        return number.toLong()
    }

    fun number(json: Any?, what: String): Double = (json as? Number)?.toDouble() ?: throw invalid(what)

    fun finite(number: Double): Double = if (number.isFinite()) number else throw notFinite()

    fun list(json: Any?, what: String): List<Any?> {
        val array = json as? JSONArray ?: throw invalid(what)
        return List(array.length()) { array.get(it) }
    }

    fun pairs(json: Any?, what: String): List<Pair<String, String>> = list(json, what).map { pair ->
        val items = list(pair, what)
        if (items.size != 2) throw invalid(what)
        string(items[0], what) to string(items[1], what)
    }

    fun pairs(pairs: List<Pair<String, String>>): JSONArray =
        JSONArray().also { array -> pairs.forEach { array.put(JSONArray().put(it.first).put(it.second)) } }

    fun <T> entries(json: Any?, what: String, item: (Any?) -> T): List<Pair<String, T>> = list(json, what).map { pair ->
        val items = list(pair, what)
        if (items.size != 2) throw invalid(what)
        string(items[0], what) to item(items[1])
    }

    fun <T> entries(entries: List<Pair<String, T>>, item: (T) -> Any): JSONArray =
        JSONArray().also { array -> entries.forEach { array.put(JSONArray().put(it.first).put(item(it.second))) } }

    /** The tag and content of a tag object: an object of one field. */
    fun tag(o: JSONObject, what: String): Pair<String, Any?> {
        if (o.length() != 1) throw invalid(what)
        val tag = o.keys().next()
        return tag to o.get(tag)
    }

    fun unit(json: Any?, what: String) {
        if (json != true) throw invalid(what)
    }

    fun bytes(json: Any?, what: String): ByteArray {
        val encoded = string(json, what)
        return encoded.decodeBase64()?.toByteArray()?.takeIf { it.isNotEmpty() || encoded.isEmpty() }
            ?: throw invalid(what)
    }

    fun nonFinite(json: Any?, what: String): Double = when (json) {
        "NaN" -> Double.NaN
        "Infinity" -> Double.POSITIVE_INFINITY
        "-Infinity" -> Double.NEGATIVE_INFINITY
        "-0" -> -0.0
        else -> throw invalid(what)
    }

    /** Whether JSON carries [number] as a number: it is finite and not -0. */
    fun isPlain(number: Double) = number.isFinite() && !(number == 0.0 && 1.0 / number < 0)

    fun nonFinite(number: Double): String = when {
        number.isNaN() -> "NaN"
        number == 0.0 -> "-0"
        number > 0 -> "Infinity"
        else -> "-Infinity"
    }
}
"#;
