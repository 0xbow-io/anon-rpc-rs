//! The values that belong to the app under test, read from a JSON file.

use serde_json::{Value, json};
use std::path::Path;

#[derive(Clone, Debug)]
pub struct Frontend {
    pub storage_key: String,
    pub gateway: String,
    pub filled: String,
    pub closed: String,
    pub full: String,
    pub explore_path: String,
    pub direct_hosts: Vec<String>,
    pub direct_rpc_hosts: Vec<String>,
    pub direct_rpc_methods: Vec<String>,
    pub direct_ports: Vec<String>,
    pub asp: String,
}

impl Frontend {
    /// `bench/frontend.json`, built in so a run works from any directory.
    pub fn built_in() -> Result<Self, String> {
        Self::parse(include_str!("../frontend.json"), Path::new("frontend.json"))
    }

    pub fn read(path: &Path) -> Result<Self, String> {
        let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
        Self::parse(&text, path)
    }

    fn parse(text: &str, path: &Path) -> Result<Self, String> {
        let value: Value = serde_json::from_str(text).map_err(|e| e.to_string())?;
        let field = |name: &str| {
            value[name]
                .as_str()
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

    /// The settings the app reads, turning the provider on.
    pub fn settings(&self, provider: &str) -> String {
        let gateway = if provider == "tor-js" {
            self.gateway.as_str()
        } else {
            ""
        };
        json!({ "enabled": true, "gatewayUrl": gateway, "provider": provider }).to_string()
    }

    /// Whether a request a page sent itself is one the app may send directly:
    /// a specifier read, a bundle, or a host the provider has to reach to start.
    pub fn direct_allowed(&self, method: &str, url: &str, body: Option<&str>) -> bool {
        let host = host_of(url);
        // A mixnet entry: Nym's gateways take the client's WebSocket on this port.
        if method == "GET"
            && self
                .direct_ports
                .iter()
                .any(|p| port_of(url) == Some(p.as_str()))
        {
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
        // Firefox's BiDi events carry no body, so there only the host can be read.
        let Some(body) = body else {
            return method == "POST";
        };
        let methods = rpc_methods(body);
        !methods.is_empty()
            && methods
                .iter()
                .all(|m| self.direct_rpc_methods.iter().any(|allowed| allowed == m))
    }

    /// A function, run in each new document, that saves those settings.
    pub fn preload(&self, provider: &str) -> String {
        format!(
            "() => {{ try {{ if (window === window.top) localStorage.setItem({key}, {value}); }} catch {{}} }}",
            key = json!(self.storage_key),
            value = json!(self.settings(provider)),
        )
    }
}

impl Frontend {
    /// [`preload`](Self::preload), and a count of WebAssembly use in the top
    /// document.
    pub fn preload_counting_wasm(&self, provider: &str) -> String {
        format!(
            "() => {{ ({})(); {} }}",
            self.preload(provider),
            crate::js::COUNT_HOST_WASM
        )
    }

    /// [`preload`](Self::preload) with the provider's gateway replaced, for a
    /// relay in front of it.
    pub fn preload_with_gateway(&self, provider: &str, gateway: &str) -> String {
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
    value[name]
        .as_array()
        .map(|list| {
            list.iter()
                .filter_map(|v| v.as_str().map(str::to_owned))
                .collect()
        })
        .unwrap_or_default()
}

/// The host of a URL, without a port or a path.
pub fn host_of(url: &str) -> &str {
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
        .filter_map(|call| call["method"].as_str().map(str::to_owned))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn real() -> Frontend {
        Frontend::read(Path::new(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/frontend.json"
        )))
        .unwrap()
    }

    #[test]
    fn allows_only_the_direct_traffic_the_old_lane_saw() {
        let c = real();
        let call = r#"{"jsonrpc":"2.0","id":1,"method":"eth_call","params":[]}"#;
        let chain = r#"[{"method":"eth_chainId"},{"method":"eth_call"}]"#;
        let write = r#"{"method":"eth_sendRawTransaction"}"#;
        assert!(c.direct_allowed("POST", "https://ethereum-rpc.publicnode.com/", Some(call)));
        assert!(c.direct_allowed(
            "POST",
            "https://ethereum-sepolia-rpc.publicnode.com",
            Some(chain)
        ));
        assert!(!c.direct_allowed("POST", "https://ethereum-rpc.publicnode.com/", Some(write)));
        assert!(!c.direct_allowed(
            "POST",
            "https://ethereum-rpc.publicnode.com/",
            Some("not json")
        ));
        assert!(c.direct_allowed("POST", "https://ethereum-rpc.publicnode.com/", None));
        assert!(c.direct_allowed(
            "GET",
            "https://cdn.jsdelivr.net/npm/tor-js@0.4.4/dist/anon-rpc-worker.js",
            None
        ));
        assert!(c.direct_allowed(
            "GET",
            "https://raw.githubusercontent.com/hisoka-io/anon-rpc/keccak/d9/fa",
            None
        ));
        assert!(c.direct_allowed(
            "GET",
            "https://validator.nymtech.net/api/v2/unstable/nym-nodes/skimmed/entry-gateways",
            None
        ));
        assert!(c.direct_allowed("GET", "https://gateway13.petroff-staking.space:9001/", None));
        assert!(c.direct_allowed("GET", "wss://gw-sg-01.nym.aethergate.org:9001/", None));
        assert!(!c.direct_allowed(
            "POST",
            "https://gateway13.petroff-staking.space:9001/",
            None
        ));
        assert!(!c.direct_allowed("GET", "https://example.com:9002/", None));
        assert!(!c.direct_allowed("POST", "https://cdn.jsdelivr.net/x", None));
        assert!(!c.direct_allowed(
            "GET",
            "https://api-v2.0xbow.io/all/public/assets-stats",
            None
        ));
    }

    #[test]
    fn reads_hosts() {
        assert_eq!(host_of("https://a.example:8443/x?y"), "a.example");
        assert_eq!(host_of("https://a.example"), "a.example");
    }

    #[test]
    fn only_tor_js_gets_a_gateway() {
        let config = Frontend {
            storage_key: "k".into(),
            gateway: "g".into(),
            filled: String::new(),
            closed: String::new(),
            full: String::new(),
            explore_path: String::new(),
            direct_hosts: Vec::new(),
            direct_rpc_hosts: Vec::new(),
            direct_rpc_methods: Vec::new(),
            direct_ports: Vec::new(),
            asp: String::new(),
        };
        assert!(config.settings("tor-js").contains(r#""gatewayUrl":"g""#));
        assert!(config.settings("nox").contains(r#""gatewayUrl":"""#));
        assert!(config.preload("nox").contains("localStorage.setItem(\"k\""));
    }
}
