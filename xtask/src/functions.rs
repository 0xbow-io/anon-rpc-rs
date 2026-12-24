use std::fmt::Write as _;

use anon_rpc_catalog::c_abi::{CAbiExport, CallShape, c_abi_exports};

use crate::ffi::table::signature;

pub const RUST: &str = "crates/anon-rpc-c-abi/src/abi/functions.rs";
pub const DART: &str = "packages/flutter/lib/src/functions.g.dart";

const NOTICE: &str =
    "Generated from anon_rpc_catalog::c_abi::c_abi_exports by `cargo xtask generate`.";

fn entries() -> impl Iterator<Item = &'static CAbiExport> {
    c_abi_exports()
        .iter()
        .filter(|export| export.shape != CallShape::Functions)
}

fn rust_type(c: &str) -> Result<&'static str, String> {
    Ok(match c {
        "uint32_t" => "u32",
        "uint64_t" => "u64",
        "size_t" => "usize",
        "AnonRpcStatus" => "AnonRpcStatus",
        "const uint8_t *" => "*const u8",
        "uint8_t *" => "*mut u8",
        "size_t *" => "*mut usize",
        "uint32_t *" => "*mut u32",
        "uint64_t *" => "*mut u64",
        "struct AnonRpcBuffer *" => "*mut AnonRpcBuffer",
        "struct AnonRpcBuffer" => "AnonRpcBuffer",
        other => return Err(format!("no Rust type for the C type {other}")),
    })
}

fn dart_type(c: &str) -> Result<&'static str, String> {
    Ok(match c {
        "uint32_t" | "uint64_t" | "size_t" | "AnonRpcStatus" => "int",
        "void" => "void",
        "const uint8_t *" | "uint8_t *" => "ffi.Pointer<ffi.Uint8>",
        "size_t *" => "ffi.Pointer<ffi.Size>",
        "uint32_t *" => "ffi.Pointer<ffi.Uint32>",
        "uint64_t *" => "ffi.Pointer<ffi.Uint64>",
        "struct AnonRpcBuffer *" => "ffi.Pointer<b.AnonRpcBuffer>",
        "struct AnonRpcBuffer" => "b.AnonRpcBuffer",
        other => return Err(format!("no Dart type for the C type {other}")),
    })
}

fn rust_fn(shape: CallShape) -> Result<String, String> {
    let (returns, params) = signature(shape);
    let params = params
        .iter()
        .map(|param| rust_type(param))
        .collect::<Result<Vec<_>, _>>()?
        .join(", ");
    Ok(if returns == "void" {
        format!("unsafe extern \"C\" fn({params})")
    } else {
        format!(
            "unsafe extern \"C\" fn({params}) -> {}",
            rust_type(returns)?
        )
    })
}

fn dart_fn(shape: CallShape) -> Result<String, String> {
    let (returns, params) = signature(shape);
    let params = params
        .iter()
        .map(|param| dart_type(param))
        .collect::<Result<Vec<_>, _>>()?
        .join(", ");
    Ok(format!("{} Function({params})", dart_type(returns)?))
}

/// An export's field in the table: its name without the `anon_rpc_` prefix.
fn field(export: &CAbiExport) -> &'static str {
    export
        .symbol
        .strip_prefix("anon_rpc_")
        .unwrap_or(export.symbol)
}

/// The table's Rust side: the struct, its one static and `anon_rpc_functions`.
pub fn rust() -> Result<String, String> {
    let mut out = format!(
        "// {NOTICE}\n\n\
         use super::{{ANON_RPC_ABI_VERSION, AnonRpcBuffer, AnonRpcStatus}};\n\n\
         /// Every other export's address, under its name without `anon_rpc_`,\n\
         /// for a caller that binds them once rather than looking each up.\n\
         /// `size` is the table's size in bytes and `version` is\n\
         /// `ANON_RPC_ABI_VERSION`: a caller checks both before it reads an\n\
         /// entry, so that a library of another ABI fails clearly. Entries are\n\
         /// only appended, so a newer library's table is larger.\n\
         #[repr(C)]\n\
         #[rustfmt::skip]\n\
         pub struct AnonRpcFunctions {{\n    \
         pub size: u32,\n    \
         pub version: u32,\n"
    );
    for export in entries() {
        let _ = writeln!(
            out,
            "    pub {}: {},",
            field(export),
            rust_fn(export.shape)?
        );
    }
    out.push_str(
        "}\n\n\
         #[rustfmt::skip]\n\
         #[expect(clippy::cast_possible_truncation, reason = \"the table is a few hundred bytes\")]\n\
         static FUNCTIONS: AnonRpcFunctions = AnonRpcFunctions {\n    \
         size: size_of::<AnonRpcFunctions>() as u32,\n    \
         version: ANON_RPC_ABI_VERSION,\n",
    );
    for export in entries() {
        let _ = writeln!(out, "    {}: super::{},", field(export), export.symbol);
    }
    out.push_str(
        "};\n\n\
         /// The table of every other export, which lives as long as the library.\n\
         #[unsafe(no_mangle)]\n\
         pub extern \"C\" fn anon_rpc_functions() -> *const AnonRpcFunctions {\n    \
         &raw const FUNCTIONS\n\
         }\n",
    );
    Ok(out)
}

/// The table's Dart side: one binding per export, made from the table.
pub fn dart() -> Result<String, String> {
    let mut out = format!(
        "// {NOTICE}\n\
         // ignore_for_file: type=lint\n\n\
         import 'dart:ffi' as ffi;\n\n\
         import 'bindings.g.dart' as b;\n\n\
         /// The library's exports, bound once from `anon_rpc_functions`: one\n\
         /// native lookup for the package rather than one for each export.\n\
         final class Exports {{\n  \
         Exports._(b.AnonRpcFunctions table)\n      :"
    );
    let mut first = true;
    for export in entries() {
        let _ = write!(
            out,
            "{}{} = table.{}.asFunction<{}>()",
            if first { " " } else { ",\n        " },
            export.symbol,
            field(export),
            dart_fn(export.shape)?
        );
        first = false;
    }
    out.push_str(";\n\n");
    for export in entries() {
        let _ = writeln!(out, "  final {} {};", dart_fn(export.shape)?, export.symbol);
    }
    out.push_str(
        "}\n\n\
         /// The exports of the linked library. Throws a [StateError] when the\n\
         /// library has no table, or one of another ABI version or a smaller size.\n\
         Exports bindExports() {\n  \
         final ffi.Pointer<b.AnonRpcFunctions> table;\n  \
         try {\n    \
         table = b.anon_rpc_functions();\n  \
         } catch (_) {\n    \
         throw StateError(_mismatch);\n  \
         }\n  \
         if (table == ffi.nullptr ||\n      \
         table.ref.version != b.ANON_RPC_ABI_VERSION ||\n      \
         table.ref.size < ffi.sizeOf<b.AnonRpcFunctions>()) {\n    \
         throw StateError(_mismatch);\n  \
         }\n  \
         return Exports._(table.ref);\n\
         }\n\n\
         const _mismatch = 'the anon-rpc native library does not match this package; rebuild it';\n",
    );
    Ok(out)
}
