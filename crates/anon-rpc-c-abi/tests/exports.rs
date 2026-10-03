//! The export table is the single authority for the ABI's symbols: the
//! header declares exactly its symbols, and so does the library.

use std::{collections::BTreeSet, env, path::PathBuf};

use anon_rpc_c_abi::c_abi_exports;
use object::{BinaryFormat, Object as _};

/// The functions a C header declares: identifiers followed by `(` outside
/// comments.
fn declarations(header: &str) -> BTreeSet<String> {
    let mut code = String::new();
    let mut rest = header;
    while !rest.is_empty() {
        if let Some(after) = rest.strip_prefix("/*") {
            rest = after.split_once("*/").map_or("", |(_, after)| after);
        } else if let Some(after) = rest.strip_prefix("//") {
            rest = after.split_once('\n').map_or("", |(_, after)| after);
        } else {
            let mut chars = rest.chars();
            code.push(chars.next().unwrap());
            rest = chars.as_str();
        }
    }
    let mut declared = BTreeSet::new();
    // The last identifier, and whether only whitespace has followed it.
    let mut identifier = String::new();
    let mut ended = false;
    for c in code.chars() {
        if c.is_ascii_alphanumeric() || c == '_' {
            if ended {
                identifier.clear();
                ended = false;
            }
            identifier.push(c);
        } else if c.is_whitespace() {
            ended = true;
        } else {
            if c == '(' && identifier.starts_with("anon_rpc_") {
                declared.insert(identifier.clone());
            }
            identifier.clear();
        }
    }
    declared
}

/// The cdylib that `cargo test` builds beside this test's binary.
fn library() -> PathBuf {
    let test = env::current_exe().unwrap();
    test.parent().unwrap().join(format!(
        "{}anon_rpc_c_abi{}",
        env::consts::DLL_PREFIX,
        env::consts::DLL_SUFFIX
    ))
}

#[test]
fn the_table_the_header_and_the_library_export_the_same_symbols() {
    let table: BTreeSet<String> = c_abi_exports()
        .iter()
        .map(|export| export.symbol.to_owned())
        .collect();
    assert_eq!(table.len(), c_abi_exports().len(), "a symbol appears twice");
    assert!(table.iter().all(|symbol| symbol.starts_with("anon_rpc_")));

    let header =
        std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/include/anon_rpc.h"))
            .unwrap();
    assert_eq!(declarations(&header), table, "header declarations");

    let path = library();
    let bytes = std::fs::read(&path)
        .unwrap_or_else(|e| panic!("read the built library {}: {e}", path.display()));
    let file = object::File::parse(&*bytes).unwrap();
    let exported: BTreeSet<String> = file
        .exports()
        .unwrap()
        .map(|export| {
            let export = export.unwrap();
            let name = String::from_utf8_lossy(export.name().into_name().unwrap());
            match file.format() {
                // Mach-O prefixes C symbols with an underscore.
                BinaryFormat::MachO => name.strip_prefix('_').unwrap_or(&name).to_owned(),
                _ => name.into_owned(),
            }
        })
        .collect();
    assert_eq!(exported, table, "symbols exported by {}", path.display());
}
