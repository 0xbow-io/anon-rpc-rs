use std::time::Duration;

use anon_rpc::specifier;
use serde_json::{Value, json};

use crate::{
    error::{Error, Kind, Result},
    hex, http,
};
const BUNDLE_BYTES_MAX: usize = 64 * 1024 * 1024;
struct Failure {
    message: String,
    retry: bool,
}
async fn fetch(resolver: &str) -> std::result::Result<Vec<u8>, Failure> {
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
    let (status, bytes) = http::get(resolver, BUNDLE_BYTES_MAX)
        .await
        .map_err(failed)?;
    if !(200..300).contains(&status) {
        return Err(failed(format!("HTTP {status}")));
    }
    Ok(bytes)
}
const ATTEMPTS_MAX: u32 = 4;
const RETRY_DELAY: Duration = Duration::from_secs(3);

pub async fn check(hash: [u8; 32], resolvers: &[String]) -> Result<Vec<Value>> {
    let mut verdicts = Vec::new();
    let mut failed = Vec::new();
    for resolver in resolvers {
        let mut attempts = 0;
        let verdict = loop {
            attempts += 1;
            let problem = match fetch(resolver).await {
                Ok(bytes) => {
                    let got = specifier::keccak256(&bytes);
                    (got != hash)
                        .then(|| (format!("serves other bytes (keccak {})", hex(&got)), true))
                }
                Err(failure) => Some((failure.message, failure.retry)),
            };
            match problem {
                None => break json!({ "resolver": resolver, "ok": true, "attempts": attempts }),
                Some((problem, retry)) if !retry || attempts == ATTEMPTS_MAX => {
                    failed.push(format!("{resolver}: {problem}"));
                    break json!({
                        "resolver": resolver,
                        "ok": false,
                        "attempts": attempts,
                        "error": problem,
                    });
                }
                Some(_) => tokio::time::sleep(RETRY_DELAY).await,
            }
        };
        verdicts.push(verdict);
    }
    if failed.is_empty() {
        Ok(verdicts)
    } else {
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
}
