//! The Dart FFI bindings ffigen writes from the C header.

use std::{fs, path::Path, process::Command};

/// The Dart FFI bindings of `header`, as ffigen writes them with
/// `packages/flutter/ffigen.yaml`: from a copy of `header`, so that a stale
/// one on disk is never what they bind.
pub fn bindings(root: &Path, header: &str) -> Result<String, String> {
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
