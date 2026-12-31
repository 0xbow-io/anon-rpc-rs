use super::tree::{Source, Tree};

pub(crate) const SHIPPED_CRATES: &[&str] = &[
    "crates/anon-rpc",
    "crates/anon-rpc-alloy",
    "crates/anon-rpc-c-abi",
    "crates/anon-rpc-catalog",
    "crates/anon-rpc-node",
    "crates/anon-rpc-specifier",
    "crates/anon-rpc-nox",
    "crates/anon-rpc-nox-native",
    "crates/anon-rpc-nym",
    "crates/anon-rpc-nym-native",
    "crates/anon-rpc-tor",
    "crates/anon-rpc-tor-native",
    "crates/anon-rpc-tor-wasm",
    "crates/anon-rpc-tower",
    "crates/anon-rpc-wire",
    "libs/aead/crates/aead-ciphers",
    "libs/channel/crates/channel",
    "libs/aead/crates/aes-gcm",
    "libs/aead/crates/aes-gcm-siv",
    "libs/blake/crates/blake2",
    "libs/blake/crates/blake3",
    "libs/aead/crates/chacha20-poly1305",
    "libs/ct/crates/base64",
    "libs/ct/crates/choice",
    "libs/ct/crates/hex",
    "libs/ct/crates/wipe",
    "libs/ecc/crates/curve25519",
    "libs/ecc/crates/ecdsa",
    "libs/ecc/crates/ed25519",
    "libs/ecc/crates/field",
    "libs/ecc/crates/k256",
    "libs/ecc/crates/p256",
    "libs/ecc/crates/p384",
    "libs/ecc/crates/x25519",
    "libs/host-glue/crates/node-api",
    "libs/http-url/crates/http-url",
    "libs/host-glue/crates/wasm-abi",
    "libs/http1/crates/http1",
    "libs/http2/crates/http2",
    "libs/inflate",
    "libs/json/crates/json",
    "libs/keccak/crates/keccak-kmac",
    "libs/ml-dsa/crates/ml-dsa-verify",
    "libs/os-entropy/crates/os-entropy",
    "libs/platform-dirs/crates/platform-dirs",
    "libs/poll-loop/crates/poll-loop",
    "libs/rsa/crates/rsa-verify",
    "libs/sha1/crates/sha1",
    "libs/sha2/crates/hkdf",
    "libs/sha2/crates/sha2-hmac",
    "libs/tcpip/crates/tcpip",
    "libs/tls-stream/crates/tls-stream",
    "libs/tls/crates/tls-client",
    "libs/tls/crates/tls-client-floor",
    "libs/websocket/crates/websocket",
    "libs/x509/crates/x509-verify",
    "libs/xwing-mlkem/crates/ml-kem",
    "libs/zstd-decoder",
];

pub(crate) const TOOL_CRATES: &[&str] = &["bench", "libs/x509/oracles/x509-verify-rustls", "xtask"];

pub(crate) struct Module<'a> {
    pub(crate) source: &'a Source,
    pub(crate) path: Vec<String>,
}

pub(crate) fn crates(tree: &Tree) -> Vec<Vec<Module<'_>>> {
    SHIPPED_CRATES
        .iter()
        .chain(TOOL_CRATES)
        .map(|directory| {
            let prefix = format!("{directory}/src/");
            tree.sources
                .iter()
                .filter(|source| {
                    source.path.starts_with(&prefix) && !source.test && !source.generated
                })
                .map(|source| Module {
                    source,
                    path: module_path(&source.path[prefix.len()..]),
                })
                .collect()
        })
        .collect()
}

fn module_path(relative: &str) -> Vec<String> {
    let relative = relative.strip_suffix(".rs").unwrap_or(relative);
    let mut segments = relative.split('/').map(str::to_owned).collect::<Vec<_>>();
    if segments
        .last()
        .is_some_and(|last| matches!(last.as_str(), "lib" | "main" | "mod"))
    {
        segments.pop();
    }
    segments
}
