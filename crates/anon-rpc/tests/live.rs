#![cfg_attr(
    any(feature = "nox", feature = "nym", feature = "tor"),
    expect(
        clippy::disallowed_methods,
        reason = "the live checks time real bootstraps"
    )
)]

#[path = "support/run.rs"]
mod run;
#[cfg(any(feature = "nox", feature = "nym", feature = "tor"))]
#[path = "support/temp.rs"]
mod temp;

use std::time::Duration;
#[cfg(any(feature = "nox", feature = "nym", feature = "tor"))]
use std::time::Instant;

#[cfg(any(feature = "nox", feature = "nym", feature = "tor"))]
use anon_rpc::AnonRpcWorker;
use anon_rpc::HttpRpcProvider;
#[cfg(feature = "nox")]
use anon_rpc::NoxConfig;
#[cfg(feature = "nym")]
use anon_rpc::NymConfig;
#[cfg(feature = "tor")]
use anon_rpc::TorConfig;
#[cfg(any(feature = "nox", feature = "nym", feature = "tor"))]
use anon_rpc::{ErrorCode, Request, RequestFields, Value};
use run::run;
#[cfg(any(feature = "nox", feature = "nym", feature = "tor"))]
use temp::TempDir;

#[cfg(any(feature = "nox", feature = "nym", feature = "tor"))]
const BOOTSTRAP_LIMIT: Duration = Duration::from_secs(300);
const TEST_LIMIT: Duration = Duration::from_mins(15);
const MAINNET: &str = "https://ethereum-rpc.publicnode.com";
const PASSTHROUGH: &str = "0x4fd77be300f31c5fe6ab266d35d27750a3478d27";
#[cfg(feature = "tor")]
const ONION: &str = "http://2gzyxa5ihm7nsggfxnu52rck2vv4rvmdlkiu3zzui5du4xyclen53wid.onion/";

#[cfg(feature = "tor")]
fn config(dir: &TempDir) -> TorConfig {
    TorConfig {
        state_dir: dir.path().join("state"),
        cache_dir: dir.path().join("cache"),
    }
}
#[cfg(any(feature = "nox", feature = "nym", feature = "tor"))]
fn ready(worker: &AnonRpcWorker) {
    let outcome = run(BOOTSTRAP_LIMIT, worker.ready());
    if let Some(Ok(())) = outcome {
        return;
    }
    worker.close();
    let tail = run(BOOTSTRAP_LIMIT, async {
        let mut tail = Vec::new();
        while let Ok(entry) = worker.accept_log().await {
            tail.push(format!("{:?} {:?}", entry.level, entry.args));
        }
        tail
    })
    .unwrap_or_default();
    panic!("bootstrap failed: {outcome:?}\n{}", tail.join("\n"));
}
#[cfg(feature = "tor")]
async fn get(worker: &AnonRpcWorker, url: &str) -> (u16, String) {
    let mut attempt = 1;
    let response = loop {
        let mut request = Request::get(url);
        if attempt > 1 {
            let key = Value::String(format!("attempt-{attempt}"));
            request = request.with_fields(RequestFields(vec![(
                "anonOptions".into(),
                Value::Map(vec![("isolationKey".into(), key)]),
            )]));
        }
        match worker.fetch(request).await {
            Err(error) if attempt < 3 && error.code() == ErrorCode::NetworkError => {
                eprintln!("attempt {attempt}: {error}");
                attempt += 1;
            }
            result => break result.unwrap(),
        }
    };
    let status = response.status();
    let body = response.into_body().bytes().await.unwrap();
    (status, String::from_utf8_lossy(&body).into_owned())
}

#[cfg(feature = "tor")]
async fn assert_is_tor(worker: &AnonRpcWorker) {
    let (status, body) = get(worker, "https://check.torproject.org/api/ip").await;
    assert_eq!(status, 200);
    assert!(body.contains("\"IsTor\":true"), "{body}");
}

#[cfg(feature = "tor")]
#[test]
#[ignore = "uses the live Tor network"]
fn fetches_over_tor() {
    run(TEST_LIMIT, async {
        let dir = TempDir::new("fetches-over-tor");
        let worker = AnonRpcWorker::tor(config(&dir));
        ready(&worker);
        assert_is_tor(&worker).await;
        worker.close();
    })
    .expect("the test finishes within TEST_LIMIT");
}

#[cfg(feature = "tor")]
#[test]
#[ignore = "uses the live Tor network"]
fn two_workers_fetch_independently() {
    run(TEST_LIMIT, async {
        let dir = TempDir::new("two-workers-fetch-independently");
        let first = AnonRpcWorker::tor(config(&dir));
        let second = AnonRpcWorker::tor(config(&dir));
        ready(&first);
        ready(&second);
        assert_is_tor(&first).await;
        assert_is_tor(&second).await;

        first.close();
        assert_is_tor(&second).await;
        second.close();
    })
    .expect("the test finishes within TEST_LIMIT");
}

#[cfg(feature = "tor")]
#[test]
#[ignore = "uses the live Tor network"]
fn fetches_an_onion_service() {
    run(TEST_LIMIT, async {
        let dir = TempDir::new("fetches-an-onion-service");
        let worker = AnonRpcWorker::tor(config(&dir));
        ready(&worker);
        let (status, _) = get(&worker, ONION).await;
        assert_eq!(status, 200);
        worker.close();
    })
    .expect("the test finishes within TEST_LIMIT");
}

#[cfg(feature = "tor")]
#[test]
#[ignore = "uses the live Tor network"]
fn restarts_on_the_same_directories() {
    run(TEST_LIMIT, async {
        let dir = TempDir::new("restarts-on-the-same-directories");

        let started = Instant::now();
        let first = AnonRpcWorker::tor(config(&dir));
        ready(&first);
        let cold = started.elapsed();
        drop(first);

        let started = Instant::now();
        let second = AnonRpcWorker::tor(config(&dir));
        ready(&second);
        let warm = started.elapsed();
        assert_is_tor(&second).await;
        second.close();

        eprintln!("bootstrap: cold {cold:.1?}, warm {warm:.1?}");
    })
    .expect("the test finishes within TEST_LIMIT");
}

#[test]
#[ignore = "uses mainnet"]
fn reads_the_passthrough_specifier_on_mainnet() {
    run(TEST_LIMIT, async {
        let provider = HttpRpcProvider::new(MAINNET);
        anon_rpc::specifier::check_chain(&provider, 1)
            .await
            .unwrap();
        let pinned = anon_rpc::specifier::read(&provider, &PASSTHROUGH.parse().unwrap())
            .await
            .unwrap();
        assert_ne!(pinned.resolvers.len(), 0);
    })
    .expect("the test finishes within TEST_LIMIT");
}

#[cfg(any(feature = "nox", feature = "nym"))]
const CALLS: [(&str, &str, &str); 4] = [
    (MAINNET, r#""method":"eth_chainId","params":[]"#, "\"0x1\""),
    (
        "https://eth.drpc.org",
        r#""method":"eth_chainId","params":[]"#,
        "\"0x1\"",
    ),
    (
        MAINNET,
        r#""method":"eth_getBlockByNumber","params":["latest",false]"#,
        "\"logsBloom\"",
    ),
    (
        MAINNET,
        r#""method":"eth_getCode","params":["0xdAC17F958D2ee523a2206206994597C13D831ec7","latest"]"#,
        "0x606060",
    ),
];

#[cfg(any(feature = "nox", feature = "nym"))]
async fn call(worker: &AnonRpcWorker, key: &str, index: usize) {
    let (url, params, expected) = CALLS[index % CALLS.len()];
    let started = Instant::now();
    let mut attempt = 1;
    let body = loop {
        let request = Request::post(url)
            .header("content-type", "application/json")
            .expect("a header")
            .with_body(format!(r#"{{"jsonrpc":"2.0","id":1,{params}}}"#))
            .with_fields(RequestFields(vec![(
                "anonOptions".into(),
                Value::Map(vec![("isolationKey".into(), Value::String(key.into()))]),
            )]));
        let answered = match worker.fetch(request).await {
            Ok(response) => response.into_body().bytes().await,
            Err(error) => Err(error),
        };
        match answered {
            Err(error) if attempt < 3 && error.code() == ErrorCode::NetworkError => {
                println!("attempt {attempt}: {error} {:?}", error.details());
                attempt += 1;
            }
            answered => break answered.expect("an answer"),
        }
    };
    let body = String::from_utf8_lossy(&body);
    println!(
        "{key} {url} {} bytes in {:?}, attempt {attempt}",
        body.len(),
        started.elapsed()
    );
    assert!(body.contains(expected), "{body}");
}

#[cfg(any(feature = "nox", feature = "nym"))]
fn calls_and_restarts(name: &str, start: impl Fn(&TempDir) -> AnonRpcWorker) {
    run(TEST_LIMIT, async {
        let dir = TempDir::new(name);
        for label in ["cold", "warm"] {
            let started = Instant::now();
            let worker = start(&dir);
            ready(&worker);
            println!("{label} boot in {:?}", started.elapsed());
            for index in 0..CALLS.len() {
                call(&worker, "one", index).await;
            }
            call(&worker, "two", 0).await;
            worker.close();
        }
    })
    .expect("the test finishes within TEST_LIMIT");
}

#[cfg(feature = "nym")]
#[test]
#[ignore = "uses the live Nym network"]
fn calls_rpc_over_nym_and_restarts() {
    calls_and_restarts("calls-rpc-over-nym", |dir| {
        AnonRpcWorker::nym(NymConfig {
            state_dir: dir.path().join("state"),
            cache_dir: dir.path().join("cache"),
            ..NymConfig::default()
        })
    });
}

#[cfg(feature = "nox")]
#[test]
#[ignore = "uses the live Nox demo network"]
fn calls_rpc_over_the_nox_demo_network_and_restarts() {
    calls_and_restarts("calls-rpc-over-nox", |dir| {
        AnonRpcWorker::nox(NoxConfig {
            state_dir: dir.path().join("state"),
            cache_dir: dir.path().join("cache"),
            ..NoxConfig::default()
        })
    });
}
