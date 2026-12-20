use std::{fs, path::Path, process::Command};

use serde_json::{Value, json};

const PROJECT: &str = "crates/anon-rpc-specifier/contract";
pub const ARTIFACT: &str = "crates/anon-rpc-specifier/contract/artifacts/WorkerSpecifier.json";
const CONTRACT: &str = "src/WorkerSpecifier.sol:WorkerSpecifier";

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
    let info = read_json(info)?;
    let input = info.get("input").unwrap_or(&Value::Null);
    let field = |pointer: &str| compiled.pointer(pointer).unwrap_or(&Value::Null);
    let artifact = json!({
        "solcVersion": field("/metadata/compiler/version"),
        "contract": CONTRACT,
        "abi": field("/abi"),
        "bytecode": field("/bytecode/object"),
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
