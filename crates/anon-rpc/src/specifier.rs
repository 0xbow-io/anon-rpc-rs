//! Worker identity and acquisition (§4 and §4.1): what a specifier contract
//! pins, and the bundle bytes its resolvers serve.

use http::Request;
use http_body_util::BodyExt as _;
use serde_json::json;
use sha3::{Digest as _, Keccak256};

use crate::{
    Address, AnonRpcWorker, Body, Error, ErrorCode, RpcProvider,
    host::{hex, to_hex},
};

/// `workerHash()`.
const WORKER_HASH: &str = "0x3898587d";
/// `workerResolvers()`.
const WORKER_RESOLVERS: &str = "0x1c67ff29";

/// The most bundle bytes a resolver may supply, after decoding.
pub(crate) const MAX_BUNDLE_BYTES: usize = 64 * 1024 * 1024;

/// What a specifier contract says about its worker.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Specifier {
    /// `workerHash()`: the keccak256 of the worker bundle.
    pub hash: [u8; 32],
    /// `workerResolvers()`: where the bundle may be fetched, in order.
    pub resolvers: Vec<String>,
}

/// The keccak256 hash of `bytes`, as `workerHash()` pins it.
pub fn keccak256(bytes: &[u8]) -> [u8; 32] {
    Keccak256::digest(bytes).into()
}

/// Read the specifier contract at `address` through `provider`, at the
/// latest block.
///
/// Fails with [`ErrorCode::ProtocolError`] when the contract's return data is
/// not a well-formed `bytes32` and `string[]`, and with the provider's error
/// when a call fails.
pub async fn read(provider: &dyn RpcProvider, address: &Address) -> Result<Specifier, Error> {
    let hash = eth_call(provider, address, WORKER_HASH).await?;
    let resolvers = eth_call(provider, address, WORKER_RESOLVERS).await?;
    Ok(Specifier {
        hash: decode_bytes32(&hash)?,
        resolvers: decode_string_array(&resolvers)?,
    })
}

async fn eth_call(
    provider: &dyn RpcProvider,
    address: &Address,
    data: &str,
) -> Result<Vec<u8>, Error> {
    let params = json!([{"to": address.to_string(), "data": data}, "latest"]);
    let result = provider.request("eth_call", params).await?;
    result
        .as_str()
        .and_then(|hex_data| hex_data.strip_prefix("0x"))
        .and_then(hex)
        .ok_or_else(|| abi("eth_call did not return hex data"))
}

fn abi(message: &str) -> Error {
    Error::new(
        ErrorCode::ProtocolError,
        format!("specifier ABI decode: {message}"),
    )
}

pub(crate) fn decode_bytes32(data: &[u8]) -> Result<[u8; 32], Error> {
    data.get(..32)
        .and_then(|word| word.try_into().ok())
        .ok_or_else(|| abi("short bytes32 return"))
}

/// The word at `at` as an offset or length, failing when it lies out of
/// bounds or exceeds the data's length.
fn word(data: &[u8], at: usize) -> Result<usize, Error> {
    let end = at.checked_add(32).ok_or_else(|| abi("offset overflows"))?;
    let word = data.get(at..end).ok_or_else(|| abi("word out of bounds"))?;
    if word[..24].iter().any(|&b| b != 0) {
        return Err(abi("word too large"));
    }
    let value = u64::from_be_bytes(word[24..].try_into().expect("8 bytes"));
    usize::try_from(value)
        .ok()
        .filter(|&value| value <= data.len())
        .ok_or_else(|| abi("word exceeds the return data"))
}

/// Decode an ABI-encoded `string[]` return, bounds-checking every offset and
/// length.
pub(crate) fn decode_string_array(data: &[u8]) -> Result<Vec<String>, Error> {
    let base = word(data, 0)?;
    let count = word(data, base)?;
    let heads = base + 32;
    if count
        .checked_mul(32)
        .and_then(|len| len.checked_add(heads))
        .is_none_or(|end| end > data.len())
    {
        return Err(abi("array length out of bounds"));
    }
    (0..count)
        .map(|i| {
            let at = heads + word(data, heads + i * 32)?;
            let len = word(data, at)?;
            let bytes = (at + 32)
                .checked_add(len)
                .and_then(|end| data.get(at + 32..end))
                .ok_or_else(|| abi("string out of bounds"))?;
            Ok(String::from_utf8_lossy(bytes).into_owned())
        })
        .collect()
}

/// The bytes `resolver` serves, under a cap of `cap` bytes: an `http:` or
/// `https:` URL with a GET over the plain network.
async fn fetch_capped(resolver: &str, cap: usize) -> Result<Vec<u8>, Error> {
    if resolver.starts_with("https:") || resolver.starts_with("http:") {
        fetch_http(resolver, cap).await
    } else {
        Err(Error::new(
            ErrorCode::Unsupported,
            "unrecognized resolver kind",
        ))
    }
}

/// Fetch the bundle from the first resolver whose bytes have the pinned
/// hash, trying each in order and ignoring kinds this host does not know.
pub(crate) async fn fetch(specifier: &Specifier, cap: usize) -> Result<Vec<u8>, Error> {
    let mut failures = Vec::new();
    for resolver in &specifier.resolvers {
        match fetch_capped(resolver, cap).await {
            Ok(bytes) if keccak256(&bytes) == specifier.hash => return Ok(bytes),
            Ok(bytes) => failures.push(format!(
                "{resolver}: hash mismatch (got 0x{}, want 0x{})",
                to_hex(&keccak256(&bytes)),
                to_hex(&specifier.hash)
            )),
            Err(error) => failures.push(format!("{resolver}: {error}")),
        }
    }
    Err(Error::new(
        ErrorCode::NetworkError,
        format!(
            "no resolver yielded bytes matching workerHash: {}",
            failures.join("; ")
        ),
    ))
}

async fn fetch_http(url: &str, cap: usize) -> Result<Vec<u8>, Error> {
    let request = Request::get(url)
        .body(Body::empty())
        .map_err(|_| Error::new(ErrorCode::Unsupported, "invalid resolver URL"))?;
    let network = AnonRpcWorker::plain(true);
    let response = network.fetch(request).await?;
    if !response.status().is_success() {
        return Err(Error::new(
            ErrorCode::NetworkError,
            format!("HTTP {}", response.status().as_u16()),
        ));
    }
    let mut body = response.into_body();
    let mut bytes = Vec::new();
    while let Some(frame) = body.frame().await {
        if let Ok(data) = frame?.into_data() {
            if bytes.len() + data.len() > cap {
                return Err(too_large(cap));
            }
            bytes.extend_from_slice(&data);
        }
    }
    Ok(bytes)
}

fn too_large(cap: usize) -> Error {
    Error::new(
        ErrorCode::TooLarge,
        format!("body exceeds the {cap}-byte bundle cap"),
    )
}
