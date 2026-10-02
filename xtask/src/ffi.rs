//! The C header, rendered by cbindgen.

use std::path::Path;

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
