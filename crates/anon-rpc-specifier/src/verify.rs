//! Source verification on Sourcify or through Etherscan's v2 API, from the
//! committed standard-JSON input.

use std::time::Duration;

use ::http::Method;
use alloy::primitives::{Address, B256};
use clap::ValueEnum;
use serde_json::{Value, json};

use crate::{
    chain::{ARTIFACT, Chain},
    error::{Error, Kind, Result},
    http,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum Verifier {
    Sourcify,
    Etherscan,
}

impl Verifier {
    pub fn as_str(self) -> &'static str {
        match self {
            Verifier::Sourcify => "sourcify",
            Verifier::Etherscan => "etherscan",
        }
    }

    fn default_url(self) -> &'static str {
        match self {
            Verifier::Sourcify => "https://sourcify.dev/server",
            Verifier::Etherscan => "https://api.etherscan.io/v2/api",
        }
    }
}

const POLL_INTERVAL: Duration = Duration::from_secs(5);
const POLLS: u32 = 60;

fn failed(message: impl Into<String>) -> Error {
    Error::new(Kind::Verification, message)
}

fn artifact(key: &str) -> &'static str {
    ARTIFACT[key].as_str().expect("the artifact holds strings")
}

async fn exchange(
    method: Method,
    url: &str,
    content_type: &str,
    body: Vec<u8>,
) -> Result<(u16, Value)> {
    let (status, body) = http::send(method, url, content_type, body)
        .await
        .map_err(|e| failed(format!("verifier request: {e}")))?;
    let body = serde_json::from_slice(&body)
        .map_err(|_| failed(format!("the verifier answered HTTP {status} without JSON")))?;
    Ok((status, body))
}

/// Verify the contract `address` deployed by transaction `tx`, and wait for
/// the verdict.
pub async fn verify(
    chain: &Chain,
    address: Address,
    tx: B256,
    verifier: Verifier,
    url: Option<&str>,
    api_key: Option<&str>,
) -> Result<Value> {
    let base = url.unwrap_or(verifier.default_url()).trim_end_matches('/');
    let chain_id = chain.chain_id().await?;
    let (input, deployed) = chain.creation(tx).await?;
    if deployed != address {
        return Err(failed(format!("{tx} deployed {deployed}, not {address}")));
    }
    let bytecode =
        alloy::hex::decode(artifact("bytecode")).expect("the artifact holds hex bytecode");
    let arguments = input.strip_prefix(bytecode.as_slice()).ok_or_else(|| {
        failed(format!(
            "{tx} did not deploy this tool's WorkerSpecifier build"
        ))
    })?;
    let status = match verifier {
        Verifier::Sourcify => sourcify(base, chain_id, address, tx).await?,
        Verifier::Etherscan => {
            let key =
                api_key.ok_or_else(|| Error::new(Kind::Config, "ETHERSCAN_API_KEY is not set"))?;
            etherscan(base, chain_id, address, arguments, key).await?
        }
    };
    Ok(json!({
        "address": address.to_string(),
        "transaction": tx.to_string(),
        "chainId": chain_id,
        "verifier": verifier.as_str(),
        "status": status,
    }))
}

async fn sourcify(base: &str, chain_id: u64, address: Address, tx: B256) -> Result<&'static str> {
    let request = json!({
        "stdJsonInput": ARTIFACT["standardJsonInput"],
        "compilerVersion": artifact("solcVersion"),
        "contractIdentifier": artifact("contract"),
        "creationTransactionHash": tx.to_string(),
    });
    let (status, body) = exchange(
        Method::POST,
        &format!("{base}/v2/verify/{chain_id}/{address}"),
        "application/json",
        request.to_string().into_bytes(),
    )
    .await?;
    if status == 409 {
        return Ok("already-verified");
    }
    let id = body["verificationId"]
        .as_str()
        .filter(|_| status == 202)
        .ok_or_else(|| {
            failed(format!(
                "Sourcify answered HTTP {status}: {}",
                message(&body)
            ))
        })?
        .to_owned();
    for _ in 0..POLLS {
        tokio::time::sleep(POLL_INTERVAL).await;
        let (_, job) = exchange(
            Method::GET,
            &format!("{base}/v2/verify/{id}"),
            "application/json",
            Vec::new(),
        )
        .await?;
        if job["isJobCompleted"] != json!(true) {
            continue;
        }
        if !job["error"].is_null() {
            return Err(failed(format!("Sourcify: {}", message(&job["error"]))));
        }
        if job["contract"]["match"].is_string() {
            return Ok("verified");
        }
        return Err(failed("Sourcify completed without a match"));
    }
    Err(failed(format!("Sourcify job {id} did not complete")))
}

async fn etherscan(
    base: &str,
    chain_id: u64,
    address: Address,
    arguments: &[u8],
    key: &str,
) -> Result<&'static str> {
    let url = format!("{base}?chainid={chain_id}");
    let form = |pairs: &[(&str, &str)]| {
        url::form_urlencoded::Serializer::new(String::new())
            .extend_pairs(pairs)
            .finish()
            .into_bytes()
    };
    let source = ARTIFACT["standardJsonInput"].to_string();
    let compiler = format!("v{}", artifact("solcVersion"));
    let arguments = alloy::hex::encode(arguments);
    let address = address.to_string();
    let (_, body) = exchange(
        Method::POST,
        &url,
        "application/x-www-form-urlencoded",
        form(&[
            ("apikey", key),
            ("module", "contract"),
            ("action", "verifysourcecode"),
            ("contractaddress", &address),
            ("sourceCode", &source),
            ("codeformat", "solidity-standard-json-input"),
            ("contractname", artifact("contract")),
            ("compilerversion", &compiler),
            ("constructorArguements", &arguments),
        ]),
    )
    .await?;
    let result = body["result"].as_str().unwrap_or_default();
    if body["status"] != json!("1") {
        if result.to_ascii_lowercase().contains("already verified") {
            return Ok("already-verified");
        }
        return Err(failed(format!("Etherscan: {}", message(&body))));
    }
    let guid = result.to_owned();
    for _ in 0..POLLS {
        tokio::time::sleep(POLL_INTERVAL).await;
        let (_, body) = exchange(
            Method::POST,
            &url,
            "application/x-www-form-urlencoded",
            form(&[
                ("apikey", key),
                ("module", "contract"),
                ("action", "checkverifystatus"),
                ("guid", &guid),
            ]),
        )
        .await?;
        let result = body["result"].as_str().unwrap_or_default();
        if result.starts_with("Pending") {
            continue;
        }
        if result.starts_with("Pass") {
            return Ok("verified");
        }
        if result.to_ascii_lowercase().contains("already verified") {
            return Ok("already-verified");
        }
        return Err(failed(format!("Etherscan: {}", message(&body))));
    }
    Err(failed(format!(
        "Etherscan verification {guid} did not complete"
    )))
}

/// A verifier's explanation, from whichever field carries it.
fn message(body: &Value) -> String {
    ["result", "message", "error"]
        .iter()
        .find_map(|key| body[key].as_str())
        .unwrap_or("no explanation")
        .to_owned()
}
