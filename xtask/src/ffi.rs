//! The C header, rendered by cbindgen, and the Dart FFI bindings ffigen
//! writes from it.

use std::{fs, path::Path, process::Command};

/// The C header, rendered by cbindgen from the C ABI crate.
pub fn header(root: &Path) -> Result<String, String> {
    let crate_dir = root.join("crates/anon-rpc-c-abi");
    let config = cbindgen::Config::from_file(crate_dir.join("cbindgen.toml"))?;
    let bindings = cbindgen::Builder::new()
        .with_crate(&crate_dir)
        .with_config(config)
        .generate()
        .map_err(|e| format!("cbindgen: {e}"))?;
    let mut header = Vec::new();
    bindings.write(&mut header);
    String::from_utf8(header).map_err(|e| format!("cbindgen wrote invalid UTF-8: {e}"))
}

/// The Dart FFI bindings of `header`, as ffigen writes them with
/// `packages/flutter/ffigen.yaml`: from a copy of `header`, so that a stale
/// one on disk is never what they bind.
pub fn dart_bindings(root: &Path, header: &str) -> Result<String, String> {
    let package = root.join("packages/flutter");
    let dir = root.join("target/xtask/ffigen");
    fs::create_dir_all(&dir).map_err(|e| format!("create {}: {e}", dir.display()))?;
    let (input, output, config) = (
        dir.join("anon_rpc.h"),
        dir.join("bindings.g.dart"),
        dir.join("ffigen.yaml"),
    );
    fs::write(&input, header).map_err(|e| format!("write {}: {e}", input.display()))?;
    let yaml = fs::read_to_string(package.join("ffigen.yaml"))
        .map_err(|e| format!("read ffigen.yaml: {e}"))?;
    let yaml = yaml
        .replace(
            "output: lib/src/bindings.g.dart",
            &format!("output: {}", output.display()),
        )
        .replace(
            "../../crates/anon-rpc-c-abi/include/anon_rpc.h",
            &input.display().to_string(),
        );
    fs::write(&config, yaml).map_err(|e| format!("write {}: {e}", config.display()))?;
    let run = Command::new("flutter")
        .args(["pub", "run", "ffigen", "--config"])
        .arg(&config)
        .current_dir(&package)
        .output()
        .map_err(|e| format!("run ffigen (needs Flutter and libclang): {e}"))?;
    if !run.status.success() {
        return Err(format!(
            "ffigen failed:\n{}",
            String::from_utf8_lossy(&run.stderr)
        ));
    }
    fs::read_to_string(&output).map_err(|e| format!("read {}: {e}", output.display()))
}

/// Each integer `#define` of `header`, by name, in the header's order.
pub fn constants(header: &str) -> Vec<(String, i64)> {
    header
        .lines()
        .filter_map(|line| line.strip_prefix("#define "))
        .filter_map(|define| {
            let (name, value) = define.split_once(' ')?;
            Some((name.to_owned(), value.trim().parse().ok()?))
        })
        .collect()
}
