use serde_json::{Value, json};
use std::path::Path;

#[derive(Clone, Debug)]
pub(crate) struct Frontend {
    pub(crate) storage_key: String,
    pub(crate) gateway: String,
    pub(crate) filled: String,
    pub(crate) closed: String,
    pub(crate) full: String,
    pub(crate) explore_path: String,
    pub(crate) direct_hosts: Vec<String>,
    pub(crate) direct_rpc_hosts: Vec<String>,
    pub(crate) direct_rpc_methods: Vec<String>,
    pub(crate) direct_ports: Vec<String>,
    pub(crate) asp: String,
}

impl Frontend {
    pub(crate) fn built_in() -> Result<Self, String> {
        Self::parse(include_str!("../frontend.json"), Path::new("frontend.json"))
    }

    pub(crate) fn read(path: &Path) -> Result<Self, String> {
        let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
        Self::parse(&text, path)
    }

    fn parse(text: &str, path: &Path) -> Result<Self, String> {
        let value: Value = serde_json::from_str(text).map_err(|e| e.to_string())?;
        let field = |name: &str| {
            value
                .get(name)
                .and_then(Value::as_str)
                .map(str::to_owned)
                .ok_or_else(|| format!("{}: no {name}", path.display()))
        };
        Ok(Self {
            storage_key: field("storage_key")?,
            gateway: field("gateway")?,
            filled: field("filled")?,
            closed: field("closed")?,
            full: field("full")?,
            explore_path: field("explore_path")?,
            direct_hosts: strings(&value, "direct_hosts"),
            direct_rpc_hosts: strings(&value, "direct_rpc_hosts"),
            direct_rpc_methods: strings(&value, "direct_rpc_methods"),
            direct_ports: strings(&value, "direct_ports"),
            asp: field("asp")?,
        })
    }

    pub(crate) fn settings(&self, provider: &str) -> String {
        let gateway = if provider == "tor-js" {
            self.gateway.as_str()
        } else {
            ""
        };
        json!({ "enabled": true, "gatewayUrl": gateway, "provider": provider }).to_string()
    }

    pub(crate) fn direct_allowed(&self, method: &str, url: &str, body: Option<&str>) -> bool {
        let host = host_of(url);
        let mixnet_entry = method == "GET"
            && self
                .direct_ports
                .iter()
                .any(|p| port_of(url) == Some(p.as_str()));
        if mixnet_entry {
            return true;
        }
        if self.direct_hosts.iter().any(|h| h == host) {
            return matches!(method, "GET" | "HEAD" | "OPTIONS");
        }
        if !self.direct_rpc_hosts.iter().any(|h| h == host) {
            return false;
        }
        if method == "OPTIONS" {
            return true;
        }
        let Some(body) = body else {
            return method == "POST";
        };
        let methods = rpc_methods(body);
        !methods.is_empty()
            && methods
                .iter()
                .all(|m| self.direct_rpc_methods.iter().any(|allowed| allowed == m))
    }

    pub(crate) fn preload(&self, provider: &str) -> String {
        format!(
            "() => {{ try {{ if (window === window.top) localStorage.setItem({key}, {value}); }} catch {{}} }}",
            key = json!(self.storage_key),
            value = json!(self.settings(provider)),
        )
    }
}

impl Frontend {
    pub(crate) fn preload_counting_wasm(&self, provider: &str) -> String {
        format!(
            "() => {{ ({})(); {} }}",
            self.preload(provider),
            crate::js::COUNT_HOST_WASM
        )
    }

    pub(crate) fn preload_with_gateway(&self, provider: &str, gateway: &str) -> String {
        let settings =
            json!({ "enabled": true, "gatewayUrl": gateway, "provider": provider }).to_string();
        format!(
            "() => {{ try {{ if (window === window.top) localStorage.setItem({key}, {value}); }} catch {{}} }}",
            key = json!(self.storage_key),
            value = json!(settings),
        )
    }
}

fn strings(value: &Value, name: &str) -> Vec<String> {
    value
        .get(name)
        .and_then(Value::as_array)
        .map(|list| {
            list.iter()
                .filter_map(|v| v.as_str().map(str::to_owned))
                .collect()
        })
        .unwrap_or_default()
}

pub(crate) fn host_of(url: &str) -> &str {
    let rest = url.split_once("://").map_or(url, |(_, rest)| rest);
    let authority = rest.split(['/', '?', '#']).next().unwrap_or("");
    authority.split(':').next().unwrap_or("")
}

fn port_of(url: &str) -> Option<&str> {
    let rest = url.split_once("://").map_or(url, |(_, rest)| rest);
    rest.split(['/', '?', '#'])
        .next()?
        .split_once(':')
        .map(|(_, port)| port)
}

fn rpc_methods(body: &str) -> Vec<String> {
    let Ok(value) = serde_json::from_str::<Value>(body) else {
        return Vec::new();
    };
    let list = match &value {
        Value::Array(list) => list.iter().collect(),
        other => vec![other],
    };
    list.iter()
        .filter_map(|call| {
            call.get("method")
                .and_then(Value::as_str)
                .map(str::to_owned)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use serde_json::Value;
    use std::path::Path;

    use super::{Frontend, host_of};

    fn cases<'a>(vectors: &'a Value, key: &str) -> &'a [Value] {
        let cases = vectors[key].as_array().unwrap();
        assert!(!cases.is_empty(), "config.json has no {key} cases");
        cases
    }

    fn text<'a>(case: &'a Value, key: &str) -> &'a str {
        case[key].as_str().unwrap()
    }

    fn synthetic(values: &Value) -> Frontend {
        Frontend {
            storage_key: text(values, "storage_key").to_owned(),
            gateway: text(values, "gateway").to_owned(),
            filled: String::new(),
            closed: String::new(),
            full: String::new(),
            explore_path: String::new(),
            direct_hosts: Vec::new(),
            direct_rpc_hosts: Vec::new(),
            direct_rpc_methods: Vec::new(),
            direct_ports: Vec::new(),
            asp: String::new(),
        }
    }

    #[test]
    fn reads_the_app_values() {
        let vectors: Value = serde_json::from_str(include_str!("../vectors/config.json")).unwrap();
        let path = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/frontend.json"));
        let real = Frontend::read(path).unwrap();
        for case in cases(&vectors, "direct_allowed") {
            let (method, url) = (text(case, "method"), text(case, "url"));
            let allowed = real.direct_allowed(method, url, case["body"].as_str());
            assert_eq!(Some(allowed), case["allowed"].as_bool(), "{}", case["name"]);
        }
        for case in cases(&vectors, "host_of") {
            assert_eq!(
                host_of(text(case, "url")),
                text(case, "host"),
                "{}",
                case["name"]
            );
        }
        let config = synthetic(&vectors["frontend"]);
        for case in cases(&vectors, "settings") {
            let provider = text(case, "provider");
            let out = match text(case, "call") {
                "preload" => config.preload(provider),
                _ => config.settings(provider),
            };
            assert!(
                out.contains(text(case, "contains")),
                "{}: {out}",
                case["name"]
            );
        }
    }
}
