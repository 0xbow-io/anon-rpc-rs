//! Transactions on a local anvil chain, with local resolvers and verifiers.
//! Each test skips without `anvil` on `PATH`, and fails in CI.

#![cfg(unix)]

mod support;

use std::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
};

use serde_json::{Value, json};
use support::{
    ADDRESS_0, ADDRESS_1, API_KEY, Anvil, KEY_0, KEY_1, Sandbox, ok_json, post, resolver, serve,
};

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
    let run = sandbox.run(
        &args(&command, anvil),
        &[("PRIVATE_KEY", KEY_0), ("ETHERSCAN_API_KEY", API_KEY)],
    );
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
    let (run, server) = publish(
        &sandbox,
        &anvil,
        b"bundle",
        &["--dry-run", "--verify", "sourcify"],
    );
    let plan = run.assert_code(0);
    assert_eq!(plan["dryRun"], true);
    let deployment = &plan["deployment"];
    assert_eq!(deployment["sender"], ADDRESS_0);
    assert_eq!(deployment["resolverCheck"][0]["ok"], true);
    assert!(deployment["transaction"]["gas"].as_u64().unwrap() > 0);
    assert_eq!(plan["deferred"], json!(["read-back", "verification"]));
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

#[test]
fn a_failed_verification_exits_5_with_the_deployment() {
    let Some(anvil) = Anvil::start() else { return };
    let sandbox = Sandbox::new();
    let verifier = serve(|_| {
        ok_json(json!({ "status": "0", "message": "NOTOK", "result": "Invalid API Key" }))
    });
    let (run, _server) = publish(
        &sandbox,
        &anvil,
        b"bundle",
        &[
            "--verify",
            "etherscan",
            "--verifier-url",
            &format!("{}/api", verifier.url),
        ],
    );
    run.assert_no_secrets();
    let error = run.assert_code(5);
    assert_eq!(error["error"]["kind"], "verification");
    let deployment = &error["result"]["deployment"];
    let address = deployment["address"].as_str().unwrap();
    assert!(
        deployment["transaction"]
            .as_str()
            .unwrap()
            .starts_with("0x")
    );
    assert_eq!(read(&sandbox, &anvil, address)["owner"], ADDRESS_0);
    assert_eq!(
        verifier.received()[0].form("apikey").as_deref(),
        Some(API_KEY)
    );
}

/// Deploy a specifier and return its address and deploy transaction.
fn deployed(sandbox: &Sandbox, anvil: &Anvil) -> (String, String) {
    let (run, _server) = publish(sandbox, anvil, b"bundle", &[]);
    let deployment = run.assert_code(0)["deployment"].clone();
    (
        deployment["address"].as_str().unwrap().to_owned(),
        deployment["transaction"].as_str().unwrap().to_owned(),
    )
}

#[test]
fn verifies_through_sourcify_and_waits_for_the_verdict() {
    let Some(anvil) = Anvil::start() else { return };
    let sandbox = Sandbox::new();
    let (address, transaction) = deployed(&sandbox, &anvil);
    let polls = Arc::new(AtomicUsize::new(0));
    let counted = polls.clone();
    let verifier = serve(move |request| match request.method.as_str() {
        "POST" => (
            202,
            Vec::new(),
            json!({ "verificationId": "job-1" })
                .to_string()
                .into_bytes(),
        ),
        _ if counted.fetch_add(1, Ordering::SeqCst) == 0 => {
            ok_json(json!({ "isJobCompleted": false }))
        }
        _ => ok_json(json!({ "isJobCompleted": true, "contract": { "match": "exact_match" } })),
    });
    let run = sandbox.run(
        &args(
            &[
                "verify",
                &address,
                "--tx",
                &transaction,
                "--verifier",
                "sourcify",
                "--verifier-url",
                &verifier.url,
            ],
            &anvil,
        ),
        &[],
    );
    let result = run.assert_code(0);
    assert_eq!(result["status"], "verified");
    assert_eq!(result["verifier"], "sourcify");
    let requests = verifier.received();
    assert_eq!(requests[0].target, format!("/v2/verify/31337/{address}"));
    let submitted = requests[0].json();
    assert_eq!(
        submitted["contractIdentifier"],
        "src/WorkerSpecifier.sol:WorkerSpecifier"
    );
    assert_eq!(submitted["creationTransactionHash"], transaction);
    assert!(
        submitted["compilerVersion"]
            .as_str()
            .unwrap()
            .starts_with("0.8.28+commit.")
    );
    assert!(submitted["stdJsonInput"]["sources"]["src/WorkerSpecifier.sol"]["content"].is_string());
    assert_eq!(requests[1].target, "/v2/verify/job-1");
    assert_eq!(polls.load(Ordering::SeqCst), 2);
}

#[test]
fn verifies_through_etherscan_and_waits_for_the_verdict() {
    let Some(anvil) = Anvil::start() else { return };
    let sandbox = Sandbox::new();
    let (address, transaction) = deployed(&sandbox, &anvil);
    let polls = Arc::new(AtomicUsize::new(0));
    let counted = polls.clone();
    let verifier = serve(move |request| match request.form("action").as_deref() {
        Some("verifysourcecode") => {
            ok_json(json!({ "status": "1", "message": "OK", "result": "guid-1" }))
        }
        _ if counted.fetch_add(1, Ordering::SeqCst) == 0 => {
            ok_json(json!({ "status": "0", "message": "NOTOK", "result": "Pending in queue" }))
        }
        _ => ok_json(json!({ "status": "1", "message": "OK", "result": "Pass - Verified" })),
    });
    let url = format!("{}/v2/api", verifier.url);
    let run = sandbox.run(
        &args(
            &[
                "verify",
                &address,
                "--tx",
                &transaction,
                "--verifier",
                "etherscan",
                "--verifier-url",
                &url,
            ],
            &anvil,
        ),
        &[("ETHERSCAN_API_KEY", API_KEY)],
    );
    run.assert_no_secrets();
    let result = run.assert_code(0);
    assert_eq!(result["status"], "verified");
    let requests = verifier.received();
    assert_eq!(requests[0].target, "/v2/api?chainid=31337");
    let submit = &requests[0];
    assert_eq!(submit.form("apikey").as_deref(), Some(API_KEY));
    assert_eq!(
        submit.form("contractaddress").as_deref(),
        Some(address.as_str())
    );
    assert_eq!(
        submit.form("codeformat").as_deref(),
        Some("solidity-standard-json-input")
    );
    assert_eq!(
        submit.form("contractname").as_deref(),
        Some("src/WorkerSpecifier.sol:WorkerSpecifier")
    );
    assert!(
        submit
            .form("compilerversion")
            .unwrap()
            .starts_with("v0.8.28+commit.")
    );
    let source: Value = serde_json::from_str(&submit.form("sourceCode").unwrap()).unwrap();
    assert_eq!(source["language"], "Solidity");
    // The constructor arguments: bytes32 hash, then the string[] offset.
    let arguments = submit.form("constructorArguements").unwrap();
    let hash = read(&sandbox, &anvil, &address)["hash"].as_str().unwrap()[2..].to_owned();
    assert!(arguments.starts_with(&hash), "{arguments}");
    assert_eq!(
        requests[1].form("action").as_deref(),
        Some("checkverifystatus")
    );
    assert_eq!(requests[1].form("guid").as_deref(), Some("guid-1"));
    assert_eq!(polls.load(Ordering::SeqCst), 2);
}
