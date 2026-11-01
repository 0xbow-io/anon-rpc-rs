//! KPS over QUIC against `@kpstreams/server`, the Node server KPS networks
//! run, whose QUIC is quiche through `@infisical/quic`, rather than quinn at
//! both ends as in `kps.rs`.
//!
//! The peers are `impl/test/kps-interop-peer.mjs`: the browser e2e's echo
//! and §4.2 bundle peers, serving QUIC. They need Node, `bun install
//! --frozen-lockfile` in `impl/`, and a native build of `@infisical/quic`,
//! which exists for Linux only, so these tests are ignored by default:
//! `cargo test -p anon-rpc --lib kps_interop -- --ignored`.

use std::{path::Path, process::Stdio, time::Duration};

use bytes::Bytes;
use tokio::{
    io::{AsyncBufReadExt, BufReader},
    process::{Child, Command},
    time::timeout,
};

use crate::{
    ErrorCode,
    kps::{self, KpsAddr},
    specifier,
};

/// The running peers; dropping this stops them, then removes their
/// certificates and keys.
struct Peers {
    _node: Child,
    _dir: tempfile::TempDir,
    echo: String,
    bundle: String,
    bundle_bytes: Vec<u8>,
}

async fn peers() -> Peers {
    let script = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../impl/test/kps-interop-peer.mjs");
    let dir = tempfile::tempdir().unwrap();
    let mut node = Command::new("node")
        .arg(script)
        .arg(dir.path())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .kill_on_drop(true)
        .spawn()
        .expect("node runs the interop peers");
    let stdout = node.stdout.take().unwrap();
    let line = timeout(
        Duration::from_secs(30),
        BufReader::new(stdout).lines().next_line(),
    )
    .await
    .expect("the peers listen within 30 s")
    .unwrap()
    .expect("the peers print their addresses");
    let peers: serde_json::Value = serde_json::from_str(&line).unwrap();
    let text = |key: &str| peers[key].as_str().unwrap().to_owned();
    Peers {
        bundle_bytes: unhex(&text("bundleHex")),
        echo: text("echo"),
        bundle: text("bundle"),
        _node: node,
        _dir: dir,
    }
}

fn unhex(hex: &str) -> Vec<u8> {
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect()
}

/// Write `bytes` on a new stream, finish it, and read the echo to EOF.
async fn echo(connection: &kps::Connection, bytes: Vec<u8>) -> Vec<u8> {
    let stream = connection.open_stream().await.unwrap();
    let send = async {
        for chunk in bytes.chunks(16 * 1024) {
            stream.write(Bytes::copy_from_slice(chunk)).await.unwrap();
        }
        stream.close_write().await.unwrap();
    };
    let receive = async {
        let mut received = Vec::new();
        while let Some(chunk) = stream.read().await.unwrap() {
            received.extend_from_slice(&chunk);
        }
        received
    };
    let ((), received) = tokio::join!(send, receive);
    received
}

#[tokio::test]
#[ignore = "needs Node, bun install in impl/, and a native @infisical/quic (Linux)"]
async fn streams_and_datagrams_cross_to_the_node_server() {
    let peers = peers().await;
    let addr = KpsAddr::parse(&peers.echo).unwrap();
    let connection = kps::dial(&addr).await.unwrap();
    assert_eq!(connection.remote_address(), addr.socket);

    // More than one flow-control window, written while the echo comes back.
    let large: Vec<u8> = (0..256 * 1024).map(|i| (i % 251) as u8).collect();
    assert_eq!(echo(&connection, large.clone()).await, large);

    // Streams side by side on one connection.
    let streams = (0u8..8).map(|i| {
        let connection = &connection;
        async move { (i, echo(connection, vec![i; 4096]).await) }
    });
    for (i, received) in futures_util::future::join_all(streams).await {
        assert_eq!(received, vec![i; 4096], "stream {i}");
    }

    // A datagram is unreliable, so a few are sent until one comes back.
    let mut echoed = None;
    for _ in 0..5 {
        connection
            .send_datagram(Bytes::from_static(b"ping"))
            .unwrap();
        if let Ok(datagram) =
            timeout(Duration::from_millis(500), connection.receive_datagram()).await
        {
            echoed = Some(datagram.unwrap());
            break;
        }
    }
    assert_eq!(echoed.as_deref(), Some(&b"ping"[..]));
}

#[tokio::test]
#[ignore = "needs Node, bun install in impl/, and a native @infisical/quic (Linux)"]
async fn a_bundle_fetch_over_quic_follows_section_4_2() {
    let peers = peers().await;
    let resolver = |path: &str| format!("kps:{}{path}", peers.bundle);
    let pinned = specifier::keccak256(&peers.bundle_bytes);

    let bytes = specifier::fetch_resolver(&resolver("/w.js")).await.unwrap();
    assert_eq!(bytes, peers.bundle_bytes);
    // Decoded from the gzip the request advertised; the peer refuses gzip
    // to a request that did not.
    let bytes = specifier::fetch_resolver(&resolver("/gzip.js"))
        .await
        .unwrap();
    assert_eq!(bytes, peers.bundle_bytes);
    // Served, but not the pinned bytes: the fetch refuses them, and falls
    // through to the next resolver.
    let pinned_at = |paths: &[&str]| specifier::Specifier {
        hash: pinned,
        resolvers: paths.iter().map(|path| resolver(path)).collect(),
    };
    let only_tampered = pinned_at(&["/tampered.js"]);
    assert!(
        specifier::fetch(&only_tampered, specifier::MAX_BUNDLE_BYTES)
            .await
            .is_err()
    );
    let then_pinned = pinned_at(&["/tampered.js", "/w.js"]);
    let bytes = specifier::fetch(&then_pinned, specifier::MAX_BUNDLE_BYTES)
        .await
        .unwrap();
    assert_eq!(bytes, peers.bundle_bytes);
    for path in [
        "/missing.js",
        "/redirect.js",
        "/chunked.js",
        "/badcoding.js",
    ] {
        assert!(
            specifier::fetch_resolver(&resolver(path)).await.is_err(),
            "{path} must fail the resolver"
        );
    }
}

#[tokio::test]
#[ignore = "needs Node, bun install in impl/, and a native @infisical/quic (Linux)"]
async fn the_node_server_is_refused_under_another_pin() {
    let peers = peers().await;
    let certified = rcgen::generate_simple_self_signed(vec!["kps".to_owned()]).unwrap();
    let (endpoint, _) = peers.echo.rsplit_once(':').unwrap();
    let wrong = KpsAddr::parse(&format!(
        "{endpoint}:{}",
        kps::certhash(certified.cert.der())
    ))
    .unwrap();
    let error = kps::dial(&wrong)
        .await
        .err()
        .expect("another pin must fail the dial");
    assert_eq!(error.code(), ErrorCode::ProtocolError);
}
