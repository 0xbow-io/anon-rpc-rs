use std::{collections::BTreeSet, env, path::PathBuf};

use anon_rpc_c_abi::c_abi_exports;

const ELF_MAGIC: &[u8] = b"\x7fELF";
const ELF_CLASS_64: u8 = 2;
const ELF_LITTLE_ENDIAN: u8 = 1;
const ELF_SECTION_DYNSYM: u32 = 11;
const ELF_SYMBOL_LEN: usize = 24;
const ELF_BIND_LOCAL: u8 = 0;
const ELF_TYPE_NONE: u8 = 0;
const ELF_TYPE_OBJECT: u8 = 1;
const ELF_TYPE_FUNC: u8 = 2;
const MACHO_MAGIC_64: u32 = 0xfeed_facf;
const MACHO_HEADER_LEN: usize = 32;
const MACHO_COMMAND_SYMTAB: u32 = 0x2;
const MACHO_NLIST_LEN: usize = 16;
const MACHO_STAB: u8 = 0xe0;
const MACHO_PRIVATE_EXTERN: u8 = 0x10;
const MACHO_TYPE: u8 = 0x0e;
const MACHO_SECTION: u8 = 0x0e;
const MACHO_EXTERN: u8 = 0x01;

fn read<const N: usize>(bytes: &[u8], at: usize) -> [u8; N] {
    bytes[at..at + N].try_into().unwrap()
}

fn u16_at(bytes: &[u8], at: usize) -> usize {
    usize::from(u16::from_le_bytes(read(bytes, at)))
}

fn u32_at(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(read(bytes, at))
}

fn u64_at(bytes: &[u8], at: usize) -> usize {
    usize::try_from(u64::from_le_bytes(read(bytes, at))).unwrap()
}

fn c_string(bytes: &[u8], at: usize) -> String {
    let rest = &bytes[at..];
    let end = rest.iter().position(|&b| b == 0).unwrap();
    String::from_utf8(rest[..end].to_vec()).unwrap()
}

fn elf_exports(bytes: &[u8]) -> BTreeSet<String> {
    assert_eq!(bytes[4], ELF_CLASS_64, "a 64-bit ELF library");
    assert_eq!(bytes[5], ELF_LITTLE_ENDIAN, "a little-endian ELF library");
    let (sections, entry_len, count) = (
        u64_at(bytes, 0x28),
        u16_at(bytes, 0x3a),
        u16_at(bytes, 0x3c),
    );
    let header = |index: usize| sections + index * entry_len;
    let dynsym = (0..count)
        .map(header)
        .find(|&at| u32_at(bytes, at + 4) == ELF_SECTION_DYNSYM)
        .expect("a shared library has a dynamic symbol table");
    let strings = u64_at(bytes, header(u32_at(bytes, dynsym + 40) as usize) + 24);
    let (offset, size) = (u64_at(bytes, dynsym + 24), u64_at(bytes, dynsym + 32));
    (offset..offset + size)
        .step_by(ELF_SYMBOL_LEN)
        .filter(|&at| {
            let info = bytes[at + 4];
            let defined = u16_at(bytes, at + 6) != 0;
            let kind = info & 0xf;
            defined
                && info >> 4 != ELF_BIND_LOCAL
                && matches!(kind, ELF_TYPE_NONE | ELF_TYPE_OBJECT | ELF_TYPE_FUNC)
        })
        .map(|at| c_string(bytes, strings + u32_at(bytes, at) as usize))
        .collect()
}

fn macho_exports(bytes: &[u8]) -> BTreeSet<String> {
    let commands = u32_at(bytes, 16) as usize;
    let mut at = MACHO_HEADER_LEN;
    let mut symtab = None;
    for _ in 0..commands {
        if u32_at(bytes, at) == MACHO_COMMAND_SYMTAB {
            symtab = Some(at);
        }
        at += u32_at(bytes, at + 4) as usize;
    }
    let symtab = symtab.expect("a Mach-O library has a symbol table");
    let symbols = u32_at(bytes, symtab + 8) as usize;
    let count = u32_at(bytes, symtab + 12) as usize;
    let strings = u32_at(bytes, symtab + 16) as usize;
    (0..count)
        .map(|index| symbols + index * MACHO_NLIST_LEN)
        .filter(|&entry| {
            let kind = bytes[entry + 4];
            kind & MACHO_STAB == 0
                && kind & MACHO_PRIVATE_EXTERN == 0
                && kind & MACHO_EXTERN != 0
                && kind & MACHO_TYPE == MACHO_SECTION
        })
        .map(|entry| {
            let name = c_string(bytes, strings + u32_at(bytes, entry) as usize);
            name.strip_prefix('_').unwrap_or(&name).to_owned()
        })
        .collect()
}

fn exports(bytes: &[u8]) -> BTreeSet<String> {
    if bytes.starts_with(ELF_MAGIC) {
        elf_exports(bytes)
    } else if u32_at(bytes, 0) == MACHO_MAGIC_64 {
        macho_exports(bytes)
    } else {
        panic!("the built library is neither a 64-bit ELF nor a 64-bit Mach-O file")
    }
}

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
    assert_eq!(
        exports(&bytes),
        table,
        "symbols exported by {}",
        path.display()
    );
}
