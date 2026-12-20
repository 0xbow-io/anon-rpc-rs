use std::sync::Arc;

use json::{Value, json};
use poll_loop::Net;

use crate::{
    error::{Error, Kind, Result},
    exec, hex,
    http::{self, Follow, Http},
};

const BUNDLE_BYTES_MAX: usize = 64 * 1024 * 1024;
const ATTEMPTS_MAX: u32 = 4;
const RETRY_DELAY_MS: u64 = 3_000;

struct Failure {
    message: String,
    retry: bool,
}

async fn fetch(http: &Http, resolver: &str) -> std::result::Result<Vec<u8>, Failure> {
    if !(resolver.starts_with("https:") || resolver.starts_with("http:")) {
        return Err(Failure {
            message: "unrecognized resolver kind: only http and https resolvers can be checked"
                .to_owned(),
            retry: false,
        });
    }
    let failed = |message: String| Failure {
        message,
        retry: true,
    };
    let request = http::Request {
        method: "GET",
        url: resolver,
        headers: &[],
        body: &[],
        cap_bytes: BUNDLE_BYTES_MAX,
        follow: Follow::Fetch,
    };
    let answer = http.exchange(&request).await.map_err(failed)?;
    if !(200..300).contains(&answer.status) {
        return Err(failed(format!("HTTP {}", answer.status)));
    }
    Ok(answer.body)
}

async fn verdict(http: &Http, hash: [u8; 32], resolver: &str) -> (Value, Option<String>) {
    let mut attempts: u32 = 0;
    // Bound: at most ATTEMPTS_MAX attempts.
    loop {
        attempts += 1;
        let problem = match fetch(http, resolver).await {
            Ok(bytes) => {
                let got = anon_rpc_specifier::keccak256(&bytes);
                (got != hash).then(|| (format!("serves other bytes (keccak {})", hex(&got)), true))
            }
            Err(failure) => Some((failure.message, failure.retry)),
        };
        match problem {
            None => {
                return (
                    json!({ "resolver": resolver, "ok": true, "attempts": attempts }),
                    None,
                );
            }
            Some((problem, retry)) if !retry || attempts == ATTEMPTS_MAX => {
                let failed = format!("{resolver}: {problem}");
                let verdict = json!({
                    "resolver": resolver,
                    "ok": false,
                    "attempts": attempts,
                    "error": problem,
                });
                return (verdict, Some(failed));
            }
            Some(_) => exec::sleep_ms(http.net().as_ref(), RETRY_DELAY_MS).await,
        }
    }
}

pub(crate) async fn check(
    net: &Arc<dyn Net>,
    hash: [u8; 32],
    resolvers: &[String],
) -> Result<Vec<Value>> {
    let http = Http::new(net.clone());
    let mut verdicts = Vec::with_capacity(resolvers.len());
    let mut failed = Vec::new();
    for resolver in resolvers {
        let (verdict, failure) = verdict(&http, hash, resolver).await;
        verdicts.push(verdict);
        failed.extend(failure);
    }
    if failed.is_empty() {
        return Ok(verdicts);
    }
    Err(Error::new(
        Kind::Resolver,
        format!(
            "resolvers do not serve the bundle {}: {}",
            hex(&hash),
            failed.join("; ")
        ),
    )
    .with_result(json!({ "hash": hex(&hash), "resolvers": verdicts })))
}
