#![cfg_attr(
    not(test),
    deny(
        clippy::expect_used,
        clippy::get_unwrap,
        clippy::indexing_slicing,
        clippy::panic,
        clippy::todo,
        clippy::unimplemented,
        clippy::unreachable,
        clippy::unwrap_used,
    )
)]

mod audit;
mod contract;
mod copies;
mod error_code;
mod ffi;
mod ffigen;
mod fixtures;
mod functions;
mod hygiene;
mod jni;
mod notices;
mod package;
mod roots;
mod rust;
mod toml;
mod tor_kinds;
mod version;
mod wire;

use std::{
    env,
    fmt::Write as _,
    fs,
    path::{Path, PathBuf},
    process::ExitCode,
};

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let check = match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["generate"] => false,
        ["generate", "--check"] => true,
        ["audit"] => return audit(None, None, false),
        ["audit", "--report", report, "--state", state] => {
            return audit(Some(Path::new(report)), Some(Path::new(state)), false);
        }
        [
            "audit",
            "--report",
            report,
            "--state",
            state,
            "--pinned-actions",
        ] => {
            return audit(Some(Path::new(report)), Some(Path::new(state)), true);
        }
        ["audit", "message", event, issue, state] => return message(event, issue, state),
        ["hygiene"] => return hygiene(),
        ["package"] => return package(false),
        ["package", "--allow-dirty"] => return package(true),
        _ => {
            eprintln!(
                "usage: cargo xtask generate [--check]\n       \
                 cargo xtask audit [--report <path> --state <path> [--pinned-actions]]\n       \
                 cargo xtask audit message <event> <issue-url> <state>\n       \
                 cargo xtask hygiene\n       \
                 cargo xtask package [--allow-dirty]"
            );
            return ExitCode::FAILURE;
        }
    };
    match generate(check) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("error: {error}");
            ExitCode::FAILURE
        }
    }
}

fn hygiene() -> ExitCode {
    match hygiene::run(&root()) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("error: {error}");
            ExitCode::from(2)
        }
    }
}

fn package(allow_dirty: bool) -> ExitCode {
    match package::run(&root(), allow_dirty) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("error: {error}");
            ExitCode::FAILURE
        }
    }
}

fn audit(report: Option<&Path>, state: Option<&Path>, pinned_actions: bool) -> ExitCode {
    match audit::run(&root(), report, state, pinned_actions) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("error: {error}");
            ExitCode::from(2)
        }
    }
}

fn message(event: &str, issue: &str, state: &str) -> ExitCode {
    let payload = fs::read_to_string(state)
        .map_err(|e| format!("read {state}: {e}"))
        .and_then(|text| json::from_str(&text).map_err(|e| format!("parse {state}: {e}")))
        .and_then(|current| audit::message(event, issue, &current));
    match payload {
        Ok(payload) => {
            println!("{payload}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("error: {error}");
            ExitCode::FAILURE
        }
    }
}

fn codec_outputs(root: &Path) -> Result<Vec<(&'static str, String)>, String> {
    let header = ffi::header(root)?;
    let bindings = ffigen::bindings(root, &header)?;
    let native = jni::kotlin_native(&header)?;
    let typescript_wire = wire::typescript::render()?;
    copies::check_error_codes(root)?;
    copies::check_modeled_keys(root)?;
    copies::check_reserved_keys(root)?;
    let outputs = vec![
        (functions::RUST, functions::rust()?),
        (functions::DART, functions::dart()?),
        ("crates/anon-rpc-c-abi/include/anon_rpc.h", header),
        ("packages/flutter/lib/src/bindings.g.dart", bindings),
        (
            "packages/swift/Sources/AnonRpc/Generated/ErrorCode.swift",
            error_code::swift(),
        ),
        (
            "packages/swift/Sources/AnonRpc/Generated/Wire.swift",
            wire::swift::render()?,
        ),
        (
            "packages/kotlin/anon-rpc/src/main/kotlin/anonrpc/generated/ErrorCode.kt",
            error_code::kotlin(),
        ),
        (
            "packages/kotlin/anon-rpc/src/main/kotlin/anonrpc/generated/Native.kt",
            native,
        ),
        (
            "packages/kotlin/anon-rpc/src/main/kotlin/anonrpc/Wire.kt",
            wire::kotlin::render(),
        ),
        (
            "packages/kotlin/anon-rpc/src/main/cpp/anon_rpc_jni.c",
            jni::c_adapter()?,
        ),
        (
            "packages/flutter/lib/src/error_code.g.dart",
            error_code::dart(),
        ),
        (
            "packages/flutter/lib/src/wire.g.dart",
            wire::dart::render()?,
        ),
        (
            "packages/node/src/error-code.g.ts",
            error_code::typescript(),
        ),
        ("packages/node/src/wire.g.ts", typescript_wire.clone()),
        (
            "packages/react-native/src/error-code.g.ts",
            error_code::typescript(),
        ),
        ("packages/react-native/src/wire.g.ts", typescript_wire),
    ];
    Ok(outputs)
}

fn tor_kind_outputs() -> Vec<(&'static str, String)> {
    vec![
        (
            "packages/swift/Sources/AnonRpc/Generated/TorKinds.swift",
            tor_kinds::swift(),
        ),
        (
            "packages/kotlin/anon-rpc/src/main/kotlin/anonrpc/TorKinds.kt",
            tor_kinds::kotlin(),
        ),
        (
            "packages/flutter/lib/src/tor_kinds.g.dart",
            tor_kinds::dart(),
        ),
        ("packages/node/src/tor-kinds.g.ts", tor_kinds::typescript()),
        (
            "packages/react-native/src/tor-kinds.g.ts",
            tor_kinds::typescript(),
        ),
        (
            "impl/harness-core/src/tor-kinds.g.ts",
            tor_kinds::typescript(),
        ),
    ]
}

fn outputs(root: &Path) -> Result<Vec<(&'static str, String)>, String> {
    let mut outputs = codec_outputs(root)?;
    outputs.extend(tor_kind_outputs());
    for (path, source) in copies::COPIES {
        outputs.push((path, copies::copy(root, path, source)?));
    }
    let mut built = Vec::new();
    for (path, package, bundle) in fixtures::BUILT {
        built.push((*path, fixtures::build(root, package, bundle)?));
    }
    outputs.push((fixtures::MANIFEST, fixtures::manifest(root, &built)?));
    outputs.extend(built);
    outputs.push((contract::ARTIFACT, contract::artifact(root)?));
    outputs.push((notices::PATH, notices::render(root)?));
    for (path, span) in roots::TABLES {
        outputs.push((path, roots::render(root, span)?));
    }
    let generated: Vec<&str> = outputs.iter().map(|(path, _)| *path).collect();
    outputs.push((ATTRIBUTES, attributes(root, &generated)));
    let release = version::release(root)?;
    for path in version::MANIFESTS.iter().chain(version::CARGO_FILES) {
        outputs.push((path, version::synced(root, path, &release)?));
    }
    for path in version::DOCS {
        outputs.push((path, version::doc_synced(root, path, &release)?));
    }
    let license = copies::license(root)?;
    for path in copies::LICENSES {
        outputs.push((path, license.clone()));
    }
    Ok(outputs)
}

const ATTRIBUTES: &str = ".gitattributes";
const GENERATED: &str = " linguist-generated=true";

fn attributes(root: &Path, generated: &[&str]) -> String {
    let current = fs::read_to_string(root.join(ATTRIBUTES)).unwrap_or_default();
    let mut out = String::new();
    for line in current.lines().filter(|line| !line.ends_with(GENERATED)) {
        let _ = writeln!(out, "{line}");
    }
    for path in generated {
        let _ = writeln!(out, "{path}{GENERATED}");
    }
    out
}

const GENERATE_PASSES_MAX: u32 = 4;

fn generate(check: bool) -> Result<bool, String> {
    let root = root();
    for _ in 0..GENERATE_PASSES_MAX {
        let (current, wrote) = generate_pass(&root, check)?;
        if !wrote {
            return Ok(current);
        }
    }
    Err(format!(
        "generate wrote files on each of {GENERATE_PASSES_MAX} passes; a generated file depends on itself"
    ))
}

fn generate_pass(root: &Path, check: bool) -> Result<(bool, bool), String> {
    let (mut current, mut wrote) = (true, false);
    for (path, contents) in outputs(root)? {
        let file = root.join(path);
        if fs::read(&file).ok().as_deref() == Some(contents.as_bytes()) {
            continue;
        }
        if check {
            eprintln!("stale: {path} (run `cargo xtask generate`)");
            if path == notices::PATH {
                eprintln!("  {}", notices::STALE);
            }
            current = false;
        } else {
            write(&file, &contents)?;
            println!("wrote {path}");
            wrote = true;
        }
    }
    Ok((current, wrote))
}

#[expect(
    clippy::expect_used,
    reason = "CARGO_MANIFEST_DIR is the xtask directory, which always has a parent"
)]
fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("xtask lives in the repository root")
        .to_path_buf()
}

fn write(file: &PathBuf, contents: &str) -> Result<(), String> {
    if let Some(parent) = file.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("create {}: {e}", parent.display()))?;
    }
    fs::write(file, contents).map_err(|e| format!("write {}: {e}", file.display()))
}
