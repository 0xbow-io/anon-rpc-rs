//! The command line, its JSON errors and exit codes, and `upload-github`
//! against a local bare repository.

mod support;

use std::{path::Path, process::Command};

use serde_json::json;
use support::{ADDRESS_0, KEY_0, Sandbox, serve};

fn git(dir: &Path, args: &[&str]) -> String {
    let output = Command::new("git")
        .args(args)
        .current_dir(dir)
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env("HOME", dir)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "git {args:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8_lossy(&output.stdout).trim().to_owned()
}

fn keccak(bytes: &[u8]) -> String {
    let sandbox = Sandbox::new();
    let path = sandbox.file("bundle", bytes);
    let run = sandbox.run(&["--json", "hash", path.to_str().unwrap()], &[]);
    run.assert_code(0)["hash"].as_str().unwrap()[2..].to_owned()
}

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
        &["--json", "publish", "--bundle", "b", "--chain-id", "1"][..],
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

/// A working repository whose `origin` fetches from a GitHub-looking URL
/// and pushes to a local bare repository.
struct Repo {
    sandbox: Sandbox,
}

impl Repo {
    fn new() -> Self {
        let sandbox = Sandbox::new();
        let root = sandbox.path();
        git(root, &["init", "-q", "--bare", "origin.git"]);
        std::fs::create_dir(root.join("work")).unwrap();
        let work = root.join("work");
        git(&work, &["init", "-q", "-b", "main"]);
        git(&work, &["config", "user.email", "t@t.test"]);
        git(&work, &["config", "user.name", "t"]);
        git(&work, &["config", "commit.gpgsign", "false"]);
        std::fs::write(work.join("README.md"), "code history\n").unwrap();
        git(&work, &["add", "."]);
        git(&work, &["commit", "-qm", "init"]);
        git(
            &work,
            &["remote", "add", "origin", "git@github.com:acme/widgets.git"],
        );
        let push = root.join("origin.git");
        git(
            &work,
            &[
                "remote",
                "set-url",
                "--push",
                "origin",
                push.to_str().unwrap(),
            ],
        );
        Self { sandbox }
    }

    fn work(&self) -> std::path::PathBuf {
        self.sandbox.path().join("work")
    }

    fn upload(&self, bytes: &[u8], extra: &[&str]) -> support::Run {
        let bundle = self.sandbox.file("bundle", bytes);
        let mut args = vec!["--json", "upload-github", bundle.to_str().unwrap()];
        args.extend_from_slice(extra);
        self.sandbox.run_in(&self.work(), &args, &[])
    }

    fn remote(&self, args: &[&str]) -> String {
        let mut all = vec!["--git-dir=origin.git"];
        all.extend_from_slice(args);
        git(self.sandbox.path(), &all)
    }
}

#[test]
fn upload_github_stores_bundles_at_their_content_address() {
    let repo = Repo::new();
    let work = repo.work();
    let hash_a = keccak(b"bundle-a-bytes");
    let (dir_a, file_a) = hash_a.split_at(2);

    let first = repo.upload(b"bundle-a-bytes", &[]).assert_code(0);
    assert_eq!(
        first["url"],
        format!("https://raw.githubusercontent.com/acme/widgets/keccak/{dir_a}/{file_a}")
    );
    assert_eq!(first["alreadyPresent"], false);
    assert_eq!(
        git(
            &work,
            &["cat-file", "blob", &format!("keccak:{dir_a}/{file_a}")]
        ),
        "bundle-a-bytes"
    );
    assert_eq!(git(&work, &["rev-list", "--count", "keccak"]), "1");
    assert_eq!(
        repo.remote(&["rev-parse", "keccak"]),
        first["commit"].as_str().unwrap()
    );
    let merge_base = Command::new("git")
        .args(["merge-base", "keccak", "main"])
        .current_dir(&work)
        .output()
        .unwrap();
    assert!(
        !merge_base.status.success(),
        "keccak history is independent of main"
    );
    assert_eq!(git(&work, &["status", "--porcelain"]), "");
    assert_eq!(git(&work, &["branch", "--show-current"]), "main");

    let again = repo.upload(b"bundle-a-bytes", &[]).assert_code(0);
    assert_eq!(again["alreadyPresent"], true);
    assert_eq!(git(&work, &["rev-list", "--count", "keccak"]), "1");

    let hash_b = keccak(b"bundle-b-bytes");
    let (dir_b, file_b) = hash_b.split_at(2);
    repo.upload(b"bundle-b-bytes", &[]).assert_code(0);
    assert_eq!(git(&work, &["rev-list", "--count", "keccak"]), "2");
    assert_eq!(
        git(
            &work,
            &["cat-file", "blob", &format!("keccak:{dir_a}/{file_a}")]
        ),
        "bundle-a-bytes"
    );
    assert_eq!(
        git(
            &work,
            &["cat-file", "blob", &format!("keccak:{dir_b}/{file_b}")]
        ),
        "bundle-b-bytes"
    );
    assert_eq!(repo.remote(&["rev-list", "--count", "keccak"]), "2");
}

#[test]
fn upload_github_dry_run_leaves_the_remote_unchanged() {
    let repo = Repo::new();
    repo.upload(b"bundle-a-bytes", &[]).assert_code(0);
    let before = repo.remote(&["rev-parse", "keccak"]);
    let local = git(&repo.work(), &["rev-parse", "keccak"]);

    let planned = repo
        .upload(b"bundle-b-bytes", &["--dry-run"])
        .assert_code(0);
    assert_eq!(planned["alreadyPresent"], false);
    assert!(
        planned["planned"]["push"]
            .as_str()
            .unwrap()
            .contains("refs/heads/keccak")
    );
    assert!(
        planned["url"]
            .as_str()
            .unwrap()
            .starts_with("https://raw.githubusercontent.com/acme/widgets/keccak/")
    );
    assert_eq!(repo.remote(&["rev-parse", "keccak"]), before);
    assert_eq!(git(&repo.work(), &["rev-parse", "keccak"]), local);
    let hash_b = keccak(b"bundle-b-bytes");
    let blob = Command::new("git")
        .args([
            "cat-file",
            "-e",
            &format!("keccak:{}/{}", &hash_b[..2], &hash_b[2..]),
        ])
        .current_dir(repo.work())
        .output()
        .unwrap();
    assert!(!blob.status.success());
}

#[test]
fn git_failures_exit_6_without_prompting() {
    let repo = Repo::new();
    let work = repo.work();
    // A remote that demands credentials nobody can supply.
    let server = serve(|_| {
        (
            401,
            vec![("WWW-Authenticate", "Basic realm=\"x\"".to_owned())],
            Vec::new(),
        )
    });
    git(
        &work,
        &[
            "remote",
            "set-url",
            "--push",
            "origin",
            &format!("{}/acme/widgets.git", server.url),
        ],
    );
    let run = repo.upload(b"bundle-a-bytes", &[]);
    assert_eq!(run.assert_code(6)["error"]["kind"], "git");

    let run = repo.upload(b"bundle-a-bytes", &["--remote", "nowhere"]);
    assert_eq!(run.assert_code(6)["error"]["kind"], "git");
}

fn vectors(text: &str) -> Vec<serde_json::Value> {
    let vectors: serde_json::Value = serde_json::from_str(text).unwrap();
    let cases = vectors["cases"].as_array().unwrap().clone();
    assert!(!cases.is_empty());
    cases
}

#[test]
fn env_file_vectors() {
    let sandbox = Sandbox::new();
    let server = serve(|request| {
        let id = request.json()["id"].clone();
        support::ok_json(json!({ "jsonrpc": "2.0", "id": id, "result": "0x1" }))
    });
    for case in vectors(include_str!("../vectors/dotenv.json")) {
        sandbox.file(".env", case["env_file"].as_str().unwrap().as_bytes());
        let args = [
            "--json",
            "--rpc-url",
            &server.url,
            "renounce",
            ADDRESS_0,
            "--irreversible",
            "--dry-run",
            "--from",
            ADDRESS_0,
        ];
        let error = sandbox.run(&args, &[]).assert_code(2);
        let message = error["error"]["message"].as_str().unwrap();
        let expected = case["message_contains"].as_str().unwrap();
        assert!(message.contains(expected), "{}: {message}", case["name"]);
    }
}

#[test]
fn github_remote_vectors() {
    for case in vectors(include_str!("../vectors/github-remotes.json")) {
        let repo = Repo::new();
        let work = repo.work();
        let remote = case["remote"].as_str().unwrap();
        git(&work, &["remote", "set-url", "origin", remote]);
        git(&work, &["config", "http.proxy", "http://127.0.0.1:1"]);
        let run = repo.upload(b"bundle-a-bytes", &["--dry-run"]);
        match case["url_prefix"].as_str() {
            Some(prefix) => {
                let planned = run.assert_code(0);
                let url = planned["url"].as_str().unwrap();
                assert!(url.starts_with(prefix), "{}: {url}", case["name"]);
            }
            None => {
                let error = run.assert_code(6);
                assert_eq!(
                    error["error"]["kind"], case["error_kind"],
                    "{}",
                    case["name"]
                );
            }
        }
    }
}
