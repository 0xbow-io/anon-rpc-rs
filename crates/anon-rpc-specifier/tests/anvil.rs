//! Transactions on a local anvil chain, with local resolvers.
//! Each test skips without `anvil` on `PATH`, and fails in CI.

#![cfg(unix)]

mod support;

use serde_json::{Value, json};
use support::{ADDRESS_0, ADDRESS_1, Anvil, KEY_0, KEY_1, Sandbox, ok_json, post, resolver, serve};

const ZERO: &str = "0x0000000000000000000000000000000000000000";

fn args<'a>(command: &[&'a str], anvil: &'a Anvil) -> Vec<&'a str> {
    let mut args = vec!["--json"];
    args.extend_from_slice(command);
    args.extend_from_slice(&["--rpc-url", &anvil.url]);
    args
}

/// Publish `bundle` served by a local resolver, as account 0.
fn publish(
    sandbox: &Sandbox,
    anvil: &Anvil,
    bundle: &[u8],
    extra: &[&str],
) -> (support::Run, support::Server) {
    let server = resolver(bundle.to_vec());
    let path = sandbox.file("bundle.js", bundle);
    let resolver_url = format!("{}/bundle.js", server.url);
    let mut command = vec![
        "publish",
        "--bundle",
        path.to_str().unwrap(),
        "--resolver",
        &resolver_url,
        "--chain-id",
        "31337",
    ];
    command.extend_from_slice(extra);
    let run = sandbox.run(&args(&command, anvil), &[("PRIVATE_KEY", KEY_0)]);
    (run, server)
}

fn read(sandbox: &Sandbox, anvil: &Anvil, address: &str) -> Value {
    sandbox
        .run(&args(&["read", address], anvil), &[])
        .assert_code(0)
}

#[test]
fn publishes_and_manages_a_specifier() {
    let Some(anvil) = Anvil::start() else { return };
    let sandbox = Sandbox::new();

    let (run, server) = publish(&sandbox, &anvil, b"bundle-a-bytes", &[]);
    run.assert_no_secrets();
    let deployment = run.assert_code(0)["deployment"].clone();
    let address = deployment["address"].as_str().unwrap().to_owned();
    assert_eq!(deployment["resolverCheck"][0]["ok"], true);
    assert_eq!(deployment["owner"], ADDRESS_0);
    assert!(
        deployment["transaction"]
            .as_str()
            .unwrap()
            .starts_with("0x")
    );
    let state = read(&sandbox, &anvil, &address);
    assert_eq!(state["hash"], deployment["hash"]);
    assert_eq!(
        state["resolvers"],
        json!([format!("{}/bundle.js", server.url)])
    );
    assert_eq!(state["owner"], ADDRESS_0);

    let next = resolver(b"bundle-b-bytes".to_vec());
    let path = sandbox.file("next.js", b"bundle-b-bytes");
    let next_url = format!("{}/next.js", next.url);
    let updated = sandbox
        .run(
            &args(
                &[
                    "set-worker",
                    &address,
                    "--bundle",
                    path.to_str().unwrap(),
                    "--resolver",
                    &next_url,
                    "--chain-id",
                    "31337",
                ],
                &anvil,
            ),
            &[("PRIVATE_KEY", KEY_0)],
        )
        .assert_code(0);
    let state = read(&sandbox, &anvil, &address);
    assert_eq!(state["hash"], updated["hash"]);
    assert_ne!(state["hash"], deployment["hash"]);
    assert_eq!(state["resolvers"], json!([next_url]));

    let transferred = sandbox
        .run(
            &args(
                &[
                    "transfer-ownership",
                    &address,
                    ADDRESS_1,
                    "--chain-id",
                    "31337",
                ],
                &anvil,
            ),
            &[("PRIVATE_KEY", KEY_0)],
        )
        .assert_code(0);
    assert_eq!(transferred["owner"], ADDRESS_1);
    assert_eq!(read(&sandbox, &anvil, &address)["owner"], ADDRESS_1);

    let run = sandbox.run(
        &args(
            &[
                "renounce",
                &address,
                "--irreversible",
                "--chain-id",
                "31337",
            ],
            &anvil,
        ),
        &[("PRIVATE_KEY", KEY_1)],
    );
    run.assert_no_secrets();
    assert_eq!(run.assert_code(0)["owner"], ZERO);
    assert_eq!(read(&sandbox, &anvil, &address)["owner"], ZERO);

    // The former owner can change nothing now: estimation fails.
    let run = sandbox.run(
        &args(
            &[
                "transfer-ownership",
                &address,
                ADDRESS_0,
                "--chain-id",
                "31337",
            ],
            &anvil,
        ),
        &[("PRIVATE_KEY", KEY_1)],
    );
    assert_eq!(run.assert_code(4)["error"]["kind"], "chain");
}

#[test]
fn a_wrong_chain_id_exits_2() {
    let Some(anvil) = Anvil::start() else { return };
    let sandbox = Sandbox::new();
    let server = resolver(b"bundle".to_vec());
    let path = sandbox.file("bundle.js", b"bundle");
    let resolver_url = format!("{}/bundle.js", server.url);
    let run = sandbox.run(
        &args(
            &[
                "deploy",
                "--bundle",
                path.to_str().unwrap(),
                "--resolver",
                &resolver_url,
                "--chain-id",
                "1",
            ],
            &anvil,
        ),
        &[("PRIVATE_KEY", KEY_0)],
    );
    let error = run.assert_code(2);
    assert_eq!(error["error"]["kind"], "config");
    assert_eq!(anvil.nonce(ADDRESS_0), "0x0");
}

#[test]
fn a_dry_run_sends_nothing() {
    let Some(anvil) = Anvil::start() else { return };
    let sandbox = Sandbox::new();
    let (run, server) = publish(&sandbox, &anvil, b"bundle", &["--dry-run"]);
    let plan = run.assert_code(0);
    assert_eq!(plan["dryRun"], true);
    let deployment = &plan["deployment"];
    assert_eq!(deployment["sender"], ADDRESS_0);
    assert_eq!(deployment["resolverCheck"][0]["ok"], true);
    assert!(deployment["transaction"]["gas"].as_u64().unwrap() > 0);
    assert_eq!(plan["deferred"], json!(["read-back"]));
    assert_eq!(anvil.nonce(ADDRESS_0), "0x0");
    assert_eq!(server.received().len(), 1);

    // Without a key, --from names the sender.
    let path = sandbox.file("keyless.js", b"bundle");
    let resolver_url = format!("{}/bundle.js", server.url);
    let command = [
        "deploy",
        "--bundle",
        path.to_str().unwrap(),
        "--resolver",
        &resolver_url,
        "--chain-id",
        "31337",
        "--dry-run",
        "--from",
        ADDRESS_1,
    ];
    let plan = sandbox.run(&args(&command, &anvil), &[]).assert_code(0);
    assert_eq!(plan["sender"], ADDRESS_1);
    assert_eq!(plan["transaction"]["from"], ADDRESS_1);
    assert_eq!(anvil.nonce(ADDRESS_1), "0x0");

    // A sender that cannot pay fails the dry run.
    let empty = "0x000000000000000000000000000000000000dEaD";
    let command = [
        "deploy",
        "--bundle",
        path.to_str().unwrap(),
        "--resolver",
        &resolver_url,
        "--chain-id",
        "31337",
        "--dry-run",
        "--from",
        empty,
    ];
    let error = sandbox.run(&args(&command, &anvil), &[]).assert_code(4);
    assert!(
        error["error"]["message"]
            .as_str()
            .unwrap()
            .contains("estimated cost")
    );
}

#[test]
fn a_resolver_serving_other_bytes_exits_3() {
    let Some(anvil) = Anvil::start() else { return };
    let sandbox = Sandbox::new();
    let server = resolver(b"other bytes".to_vec());
    let path = sandbox.file("bundle.js", b"bundle");
    let resolver_url = format!("{}/bundle.js", server.url);
    let run = sandbox.run(
        &args(
            &[
                "deploy",
                "--bundle",
                path.to_str().unwrap(),
                "--resolver",
                &resolver_url,
                "--chain-id",
                "31337",
            ],
            &anvil,
        ),
        &[("PRIVATE_KEY", KEY_0)],
    );
    let error = run.assert_code(3);
    assert_eq!(error["error"]["kind"], "resolver");
    let verdict = &error["result"]["resolvers"][0];
    assert_eq!(verdict["ok"], false);
    assert_eq!(verdict["attempts"], 4);
    assert_eq!(anvil.nonce(ADDRESS_0), "0x0");
}

#[test]
fn a_read_back_mismatch_exits_4() {
    let Some(anvil) = Anvil::start() else { return };
    let sandbox = Sandbox::new();
    // A proxy in front of anvil whose workerHash() answers are wrong.
    let upstream = anvil.url.clone();
    let proxy = serve(move |request| {
        let body = request.json();
        let reply = post(&upstream, &request.body);
        let is_hash = body["method"] == "eth_call"
            && body["params"][0]["data"]
                .as_str()
                .is_some_and(|d| d.starts_with("0x3898587d"));
        if !is_hash {
            return (200, Vec::new(), reply);
        }
        ok_json(
            json!({ "jsonrpc": "2.0", "id": body["id"], "result": format!("0x{}", "ff".repeat(32)) }),
        )
    });
    let server = resolver(b"bundle".to_vec());
    let path = sandbox.file("bundle.js", b"bundle");
    let resolver_url = format!("{}/bundle.js", server.url);
    let run = sandbox.run(
        &[
            "--json",
            "deploy",
            "--bundle",
            path.to_str().unwrap(),
            "--resolver",
            &resolver_url,
            "--chain-id",
            "31337",
            "--rpc-url",
            &proxy.url,
        ],
        &[("PRIVATE_KEY", KEY_0)],
    );
    let error = run.assert_code(4);
    assert_eq!(error["error"]["kind"], "readback");
    assert!(
        error["result"]["address"]
            .as_str()
            .unwrap()
            .starts_with("0x")
    );
    assert!(
        error["result"]["transaction"]
            .as_str()
            .unwrap()
            .starts_with("0x")
    );
    assert_eq!(anvil.nonce(ADDRESS_0), "0x1");
}
