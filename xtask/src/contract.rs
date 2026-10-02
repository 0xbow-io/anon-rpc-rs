//! The `WorkerSpecifier` contract's artifact, which `anon-rpc-specifier`
//! deploys and submits for source verification, compiled by `forge build`.

use std::{fs, path::Path, process::Command};

use serde_json::{Value, json};

/// The Foundry project.
const PROJECT: &str = "crates/anon-rpc-specifier/contract";
pub const ARTIFACT: &str = "crates/anon-rpc-specifier/contract/artifacts/WorkerSpecifier.json";
const CONTRACT: &str = "src/WorkerSpecifier.sol:WorkerSpecifier";

/// The artifact: the solc version, the contract identifier, the ABI, the
/// creation bytecode and the solc standard-JSON input, from a clean build.
pub fn artifact(root: &Path) -> Result<String, String> {
    let project = root.join(PROJECT);
    forge(&project, &["clean"])?;
    forge(&project, &["build", "--build-info", "--skip", "test"])?;
    let compiled = read_json(&project.join("out/WorkerSpecifier.sol/WorkerSpecifier.json"))?;
    let infos = fs::read_dir(project.join("out/build-info"))
        .map_err(|e| format!("read {PROJECT}/out/build-info: {e}"))?
        .map(|entry| entry.map(|entry| entry.path()))
        .collect::<Result<Vec<_>, _>>()
        .map_err(|e| format!("read {PROJECT}/out/build-info: {e}"))?;
    let [info] = &infos[..] else {
        return Err(format!(
            "{PROJECT}: expected one build-info file, found {}",
            infos.len()
        ));
    };
    let input = &read_json(info)?["input"];
    let artifact = json!({
        "solcVersion": compiled["metadata"]["compiler"]["version"],
        "contract": CONTRACT,
        "abi": compiled["abi"],
        "bytecode": compiled["bytecode"]["object"],
        // The keys solc reads; forge's own carry absolute paths.
        "standardJsonInput": {
            "language": input["language"],
            "sources": input["sources"],
            "settings": input["settings"],
        },
    });
    let rendered =
        serde_json::to_string_pretty(&artifact).map_err(|e| format!("render {ARTIFACT}: {e}"))?;
    Ok(rendered + "\n")
}

fn forge(project: &Path, args: &[&str]) -> Result<(), String> {
    let run = Command::new("forge")
        .args(args)
        .arg("--root")
        .arg(project)
        .output()
        .map_err(|e| format!("run forge (install Foundry): {e}"))?;
    if run.status.success() {
        Ok(())
    } else {
        Err(format!(
            "forge {} failed:\n{}{}",
            args.join(" "),
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        ))
    }
}

fn read_json(path: &Path) -> Result<Value, String> {
    let text = fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))?;
    serde_json::from_str(&text).map_err(|e| format!("parse {}: {e}", path.display()))
}
