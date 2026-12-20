use std::sync::LazyLock;

use serde_json::Value;

use super::{Finding, Fix};

static VECTORS: LazyLock<Value> =
    LazyLock::new(|| serde_json::from_str(include_str!("../../vectors/audit.json")).unwrap());

pub fn cases(group: &str) -> &'static [Value] {
    let cases = VECTORS[group].as_array().unwrap();
    assert!(!cases.is_empty(), "{group} has no cases");
    cases
}

pub fn text(value: &Value) -> String {
    value.as_str().unwrap().to_owned()
}

pub fn texts(value: &Value) -> Vec<String> {
    value.as_array().into_iter().flatten().map(text).collect()
}

pub fn finding(value: &Value) -> Finding {
    let fix = &value["fix"];
    let fix = if let Some(refresh) = fix.get("refresh") {
        Fix::Refresh {
            to: refresh["to"].as_str().map(str::to_owned),
            command: text(&refresh["command"]),
        }
    } else if let Some(blocked) = fix.get("blocked") {
        Fix::Blocked {
            to: text(&blocked["to"]),
            blockers: texts(&blocked["blockers"]),
        }
    } else if let Some(to) = fix.get("upgrade") {
        Fix::Upgrade { to: text(to) }
    } else {
        assert_eq!(fix, "none", "a fix is refresh, blocked, upgrade or none");
        Fix::None
    };
    Finding {
        lockfile: value["lockfile"]
            .as_str()
            .unwrap_or("Cargo.lock")
            .to_owned(),
        package: value["package"].as_str().unwrap_or("a").to_owned(),
        version: "1.0.0".to_owned(),
        id: text(&value["id"]),
        aliases: Vec::new(),
        title: value["title"].as_str().unwrap_or("t").to_owned(),
        severity: value["severity"].as_str().map(str::to_owned),
        via: Vec::new(),
        fix,
        accepted: value["accepted"].as_str().map(str::to_owned),
        lapsed: texts(&value["lapsed"]),
    }
}
