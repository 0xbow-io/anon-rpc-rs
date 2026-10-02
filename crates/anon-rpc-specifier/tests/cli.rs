//! The command line, its JSON errors and its exit codes.

#![cfg(unix)]

mod support;

use std::path::Path;

use serde_json::json;
use support::{ADDRESS_0, KEY_0, Sandbox, serve};

#[test]
fn hashes_a_bundle() {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("../anon-rpc/src/tests/fixtures");
    let manifest: serde_json::Value =
        serde_json::from_slice(&std::fs::read(fixtures.join("manifest.json")).unwrap()).unwrap();
    let bundle = fixtures.join("passthrough-worker.js");
    let result = Sandbox::new()
        .run(&["--json", "hash", bundle.to_str().unwrap()], &[])
        .assert_code(0);
    assert_eq!(result["hash"], manifest["workers"]["passthrough-worker.js"]);
    assert_eq!(result["bytes"], std::fs::metadata(&bundle).unwrap().len());
}

#[test]
fn usage_errors_are_json_and_exit_2() {
    let sandbox = Sandbox::new();
    for args in [
        &["--json", "deploy"][..],
        &["--json", "renounce", ADDRESS_0][..],
        &[
            "--json",
            "transfer-ownership",
            ADDRESS_0,
            "0x0000000000000000000000000000000000000000",
        ][..],
    ] {
        let run = sandbox.run(args, &[]);
        let error = run.assert_code(2);
        assert_eq!(error["error"]["kind"], "usage", "{args:?}");
        assert!(error["error"]["message"].is_string());
        assert!(run.stdout.trim().lines().count() == 1);
    }
}

#[test]
fn configuration_errors_exit_2() {
    let sandbox = Sandbox::new();
    let bundle = sandbox.file("bundle.js", b"x");
    let bundle = bundle.to_str().unwrap();
    let missing_chain = sandbox.run(
        &[
            "--json",
            "deploy",
            "--bundle",
            bundle,
            "--resolver",
            "https://r.example/x",
            "--rpc-url",
            "http://127.0.0.1:1",
        ],
        &[("PRIVATE_KEY", KEY_0)],
    );
    assert_eq!(missing_chain.assert_code(2)["error"]["kind"], "config");
    let missing_key = sandbox.run(
        &[
            "--json",
            "renounce",
            ADDRESS_0,
            "--irreversible",
            "--chain-id",
            "1",
            "--rpc-url",
            "http://127.0.0.1:1",
        ],
        &[],
    );
    assert_eq!(missing_key.assert_code(2)["error"]["kind"], "config");
    let missing_file = sandbox.run(&["--json", "--env-file", "nope.env", "hash", bundle], &[]);
    assert_eq!(missing_file.assert_code(2)["error"]["kind"], "config");
    missing_chain.assert_no_secrets();
}

#[test]
fn an_unreadable_bundle_exits_1() {
    let sandbox = Sandbox::new();
    let run = sandbox.run(&["--json", "hash", "missing.js"], &[]);
    assert_eq!(run.assert_code(1)["error"]["kind"], "io");
}

#[test]
fn settings_come_from_flags_then_the_environment_then_the_env_file() {
    let sandbox = Sandbox::new();
    let server = serve(|request| {
        let id = request.json()["id"].clone();
        support::ok_json(json!({ "jsonrpc": "2.0", "id": id, "result": "0x1" }))
    });
    let unreachable = "http://127.0.0.1:1";
    sandbox.file(
        ".env",
        format!("RPC_URL={unreachable}\nCHAIN_ID=5\n").as_bytes(),
    );
    let args = |extra: &[&str]| {
        let mut args = vec![
            "--json",
            "renounce",
            ADDRESS_0,
            "--irreversible",
            "--dry-run",
            "--from",
            ADDRESS_0,
        ];
        args.extend_from_slice(extra);
        args.into_iter().map(str::to_owned).collect::<Vec<_>>()
    };
    let run = |extra: &[&str], env: &[(&str, &str)]| {
        let args = args(extra);
        let args: Vec<&str> = args.iter().map(String::as_str).collect();
        sandbox.run(&args, env)
    };
    // The file's RPC_URL is unreachable: a chain error.
    assert_eq!(run(&[], &[]).assert_code(4)["error"]["kind"], "chain");
    // The environment's RPC_URL beats it; the file's CHAIN_ID 5 differs
    // from the server's 1.
    let error = run(&[], &[("RPC_URL", &server.url)]).assert_code(2);
    assert!(
        error["error"]["message"]
            .as_str()
            .unwrap()
            .contains("--chain-id 5")
    );
    // The flag beats the environment.
    let error = run(
        &["--chain-id", "7"],
        &[("RPC_URL", &server.url), ("CHAIN_ID", "6")],
    )
    .assert_code(2);
    assert!(
        error["error"]["message"]
            .as_str()
            .unwrap()
            .contains("--chain-id 7")
    );
    let error = run(&["--rpc-url", unreachable], &[("RPC_URL", &server.url)]).assert_code(4);
    assert_eq!(error["error"]["kind"], "chain");
}
