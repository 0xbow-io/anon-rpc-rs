//! Whether resolvers serve a bundle's bytes.

use std::time::Duration;

use anon_rpc::{ErrorCode, specifier};
use serde_json::{Value, json};

use crate::{
    error::{Error, Kind, Result},
    hex,
};

/// Attempts per resolver; the retries cover a CDN that has not yet seen a
/// bundle just pushed.
const ATTEMPTS: u32 = 4;
const RETRY_DELAY: Duration = Duration::from_secs(3);

/// Check each resolver's bytes against `hash`: one verdict per resolver,
/// and a resolver error naming the failures, which carries the verdicts.
pub async fn check(hash: [u8; 32], resolvers: &[String]) -> Result<Vec<Value>> {
    let mut verdicts = Vec::new();
    let mut failed = Vec::new();
    for resolver in resolvers {
        let mut attempts = 0;
        let verdict = loop {
            attempts += 1;
            let problem = match specifier::fetch_resolver(resolver).await {
                Ok(bytes) => {
                    let got = specifier::keccak256(&bytes);
                    (got != hash)
                        .then(|| (format!("serves other bytes (keccak {})", hex(&got)), true))
                }
                Err(error) => Some((error.to_string(), error.code() != ErrorCode::Unsupported)),
            };
            match problem {
                None => break json!({ "resolver": resolver, "ok": true, "attempts": attempts }),
                Some((problem, retry)) if !retry || attempts == ATTEMPTS => {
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
