use anon_rpc_specifier::{Address, form};
use json::{Value, json};

use crate::{
    chain::{Chain, artifact},
    error::{Error, Kind, Result},
    exec, hex,
    http::{self, Follow, Http},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Verifier {
    Sourcify,
    Etherscan,
}

impl Verifier {
    pub(crate) fn parse(text: &str) -> Option<Verifier> {
        match text {
            "sourcify" => Some(Verifier::Sourcify),
            "etherscan" => Some(Verifier::Etherscan),
            _ => None,
        }
    }

    pub(crate) fn as_str(self) -> &'static str {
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

const POLL_INTERVAL_MS: u64 = 5_000;
const POLLS: u32 = 60;

fn failed(message: impl Into<String>) -> Error {
    Error::new(Kind::Verification, message)
}

async fn exchange(
    http: &Http,
    method: &str,
    url: &str,
    content_type: &str,
    body: &[u8],
) -> Result<(u16, Value)> {
    let headers: [(&str, &[u8]); 2] = [
        ("content-type", content_type.as_bytes()),
        ("accept", b"application/json"),
    ];
    let request = http::Request {
        method,
        url,
        headers: &headers,
        body,
        cap_bytes: http::BODY_BYTES_MAX,
        follow: Follow::Never,
    };
    let answer = http
        .exchange(&request)
        .await
        .map_err(|e| failed(format!("verifier request: {e}")))?;
    let status = answer.status;
    let body = json::from_slice(&answer.body)
        .map_err(|_| failed(format!("the verifier answered HTTP {status} without JSON")))?;
    Ok((status, body))
}

pub(crate) async fn verify(
    chain: &Chain,
    address: Address,
    tx: [u8; 32],
    verifier: Verifier,
    url: Option<&str>,
    api_key: Option<&str>,
) -> Result<Value> {
    let base = url.unwrap_or(verifier.default_url()).trim_end_matches('/');
    let chain_id = chain.chain_id().await?;
    let (input, deployed) = chain.creation(&tx).await?;
    let shown = hex(&tx);
    if deployed != address {
        return Err(failed(format!(
            "{shown} deployed {deployed}, not {address}"
        )));
    }
    let arguments = input
        .strip_prefix(artifact()?.bytecode.as_slice())
        .ok_or_else(|| {
            failed(format!(
                "{shown} did not deploy this tool's WorkerSpecifier build"
            ))
        })?;
    let http = Http::new(chain.net().clone());
    let status = match verifier {
        Verifier::Sourcify => sourcify(&http, base, chain_id, address, &shown).await?,
        Verifier::Etherscan => {
            let key =
                api_key.ok_or_else(|| Error::new(Kind::Config, "ETHERSCAN_API_KEY is not set"))?;
            let at = Target {
                base,
                chain_id,
                address,
            };
            etherscan(&http, &at, arguments, key).await?
        }
    };
    Ok(json!({
        "address": address.to_string(),
        "transaction": shown,
        "chainId": chain_id,
        "verifier": verifier.as_str(),
        "status": status,
    }))
}

async fn sourcify(
    http: &Http,
    base: &str,
    chain_id: u64,
    address: Address,
    tx: &str,
) -> Result<&'static str> {
    let artifact = artifact()?;
    let request = json!({
        "stdJsonInput": artifact.standard_json_input,
        "compilerVersion": artifact.solc_version,
        "contractIdentifier": artifact.contract,
        "creationTransactionHash": tx,
    });
    let (status, body) = exchange(
        http,
        "POST",
        &format!("{base}/v2/verify/{chain_id}/{address}"),
        "application/json",
        request.to_string().as_bytes(),
    )
    .await?;
    if status == 409 {
        return Ok("already-verified");
    }
    let id = body
        .get("verificationId")
        .and_then(Value::as_str)
        .filter(|_| status == 202)
        .ok_or_else(|| {
            failed(format!(
                "Sourcify answered HTTP {status}: {}",
                message(&body)
            ))
        })?
        .to_owned();
    for _ in 0..POLLS {
        exec::sleep_ms(http.net().as_ref(), POLL_INTERVAL_MS).await;
        let (_, job) = exchange(
            http,
            "GET",
            &format!("{base}/v2/verify/{id}"),
            "application/json",
            &[],
        )
        .await?;
        if job.get("isJobCompleted") != Some(&Value::Bool(true)) {
            continue;
        }
        if let Some(error) = job.get("error").filter(|error| !error.is_null()) {
            return Err(failed(format!("Sourcify: {}", message(error))));
        }
        if job.pointer("/contract/match").is_some_and(Value::is_string) {
            return Ok("verified");
        }
        return Err(failed("Sourcify completed without a match"));
    }
    Err(failed(format!("Sourcify job {id} did not complete")))
}

struct Target<'a> {
    base: &'a str,
    chain_id: u64,
    address: Address,
}

async fn etherscan(
    http: &Http,
    at: &Target<'_>,
    arguments: &[u8],
    key: &str,
) -> Result<&'static str> {
    let url = format!("{}?chainid={}", at.base, at.chain_id);
    let artifact = artifact()?;
    let source = artifact.standard_json_input.to_string();
    let compiler = format!("v{}", artifact.solc_version);
    let mut digits = String::new();
    anon_rpc_specifier::hex::push(&mut digits, arguments);
    let arguments = digits;
    let address = at.address.to_string();
    let body = etherscan_post(
        http,
        &url,
        &[
            ("apikey", key),
            ("module", "contract"),
            ("action", "verifysourcecode"),
            ("contractaddress", &address),
            ("sourceCode", &source),
            ("codeformat", "solidity-standard-json-input"),
            ("contractname", &artifact.contract),
            ("compilerversion", &compiler),
            ("constructorArguements", &arguments),
        ],
    )
    .await?;
    let result = body
        .get("result")
        .and_then(Value::as_str)
        .unwrap_or_default();
    if body.get("status").and_then(Value::as_str) != Some("1") {
        if result.to_ascii_lowercase().contains("already verified") {
            return Ok("already-verified");
        }
        return Err(failed(format!("Etherscan: {}", message(&body))));
    }
    etherscan_poll(http, &url, key, result).await
}

async fn etherscan_poll(http: &Http, url: &str, key: &str, guid: &str) -> Result<&'static str> {
    for _ in 0..POLLS {
        exec::sleep_ms(http.net().as_ref(), POLL_INTERVAL_MS).await;
        let body = etherscan_post(
            http,
            url,
            &[
                ("apikey", key),
                ("module", "contract"),
                ("action", "checkverifystatus"),
                ("guid", guid),
            ],
        )
        .await?;
        let result = body
            .get("result")
            .and_then(Value::as_str)
            .unwrap_or_default();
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

async fn etherscan_post(http: &Http, url: &str, pairs: &[(&str, &str)]) -> Result<Value> {
    let form = form::encode(pairs);
    let (_, body) = exchange(
        http,
        "POST",
        url,
        "application/x-www-form-urlencoded",
        &form,
    )
    .await?;
    Ok(body)
}

fn message(body: &Value) -> String {
    ["result", "message", "error"]
        .iter()
        .find_map(|key| body.get(key).and_then(Value::as_str))
        .unwrap_or("no explanation")
        .to_owned()
}
