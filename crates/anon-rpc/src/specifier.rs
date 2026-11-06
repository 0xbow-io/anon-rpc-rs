//! Worker identity and acquisition (§4 to §4.2): what a specifier contract
//! pins, and the bundle bytes its resolvers serve.
//!
//! [`read`] returns a specifier's `workerHash()` and `workerResolvers()`.
//! [`fetch_resolver`] fetches one resolver's bytes, which are untrusted until
//! their [`keccak256`] equals the pinned hash.
//!
//! ```no_run
//! use anon_rpc::{HttpRpcProvider, specifier};
//!
//! # async fn run() -> Result<(), anon_rpc::Error> {
//! let provider = HttpRpcProvider::new("https://ethereum-rpc.publicnode.com");
//! let address = "0x4fd77be300f31c5fe6ab266d35d27750a3478d27".parse()?;
//! let pinned = specifier::read(&provider, &address).await?;
//! for resolver in &pinned.resolvers {
//!     let bytes = specifier::fetch_resolver(resolver).await?;
//!     assert_eq!(specifier::keccak256(&bytes), pinned.hash);
//! }
//! # Ok(())
//! # }
//! ```

use std::io::Read as _;

use bytes::Bytes;
use http::Request;
use http_body_util::BodyExt as _;
use serde_json::json;
use sha3::{Digest as _, Keccak256};

use crate::{
    Address, AnonRpcWorker, Body, Error, ErrorCode, RpcProvider,
    host::{hex, to_hex},
    kps::{self, KpsAddr, Reason},
};

/// `workerHash()`.
const WORKER_HASH: &str = "0x3898587d";
/// `workerResolvers()`.
const WORKER_RESOLVERS: &str = "0x1c67ff29";

/// The most bundle bytes a resolver can supply, after decoding.
pub(crate) const MAX_BUNDLE_BYTES: usize = 64 * 1024 * 1024;

/// Room for a §4.2 response's status line and header fields beyond the cap.
const HEADER_ALLOWANCE: usize = 64 * 1024;

/// The codings a §4.2 request advertises: those this host can decode.
const CODINGS: [&str; 2] = ["gzip", "deflate"];

/// What a specifier contract says about its worker.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Specifier {
    /// `workerHash()`: the keccak256 of the worker bundle.
    pub hash: [u8; 32],
    /// `workerResolvers()`: where the bundle can be fetched, in order.
    pub resolvers: Vec<String>,
}

/// The keccak256 hash of `bytes`, as `workerHash()` pins it.
pub fn keccak256(bytes: &[u8]) -> [u8; 32] {
    Keccak256::digest(bytes).into()
}

/// Fail unless `provider` answers `eth_chainId` with `chain_id`, the chain a
/// specifier is published on.
///
/// The same address on another chain might hold no contract, or one pinning
/// different code, so a worker reads its specifier only through a provider
/// on the chain it was published on. Fails with
/// [`ErrorCode::ProtocolError`] on another chain or on an answer that is not
/// a JSON-RPC quantity, with the provider's error when the call fails, and
/// with [`ErrorCode::Unsupported`] for chain ID 0.
pub async fn check_chain(provider: &dyn RpcProvider, chain_id: u64) -> Result<(), Error> {
    if chain_id == 0 {
        return Err(Error::new(
            ErrorCode::Unsupported,
            "the specifier chain id must be a positive integer",
        ));
    }
    let result = provider.request("eth_chainId", json!([])).await?;
    let actual = result.as_str().and_then(parse_quantity).ok_or_else(|| {
        Error::new(
            ErrorCode::ProtocolError,
            format!(
                "the bootstrap RPC answered eth_chainId with {result}, which is not a chain id"
            ),
        )
    })?;
    if actual != u128::from(chain_id) {
        return Err(Error::new(
            ErrorCode::ProtocolError,
            format!(
                "the bootstrap RPC is on chain {actual}, but the specifier is published on chain {chain_id}"
            ),
        ));
    }
    Ok(())
}

/// Fail unless the specifier pins `expected`, the bundle hash the host
/// requires, with [`ErrorCode::ProtocolError`].
pub fn check_hash(pinned: &Specifier, expected: &[u8; 32]) -> Result<(), Error> {
    if &pinned.hash == expected {
        return Ok(());
    }
    Err(Error::new(
        ErrorCode::ProtocolError,
        format!(
            "the specifier pins bundle 0x{}, but this host expects 0x{}",
            to_hex(&pinned.hash),
            to_hex(expected)
        ),
    )
    .hash_refusal())
}

/// A bundle hash as text: `0x` and 64 hex digits, in either case.
pub fn parse_hash(text: &str) -> Option<[u8; 32]> {
    let digits = text.strip_prefix("0x")?;
    if digits.len() != 64 {
        return None;
    }
    hex(digits)?.try_into().ok()
}

/// A JSON-RPC quantity: `0x` and hex digits with no leading zero.
fn parse_quantity(quantity: &str) -> Option<u128> {
    let digits = quantity.strip_prefix("0x")?;
    let well_formed = !digits.is_empty()
        && digits.bytes().all(|b| b.is_ascii_hexdigit())
        && (digits.len() == 1 || !digits.starts_with('0'));
    if !well_formed {
        return None;
    }
    u128::from_str_radix(digits, 16).ok()
}

/// Read the specifier contract at `address` through `provider`, at the
/// `latest` block.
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

/// Fetch the bytes `resolver` serves: an `http:` or `https:` URL with a GET
/// over the plain network, or a `kps:` resolver with one §4.2 exchange.
///
/// The bytes are untrusted: compare their [`keccak256`] with the pinned hash
/// before using them. Fails with [`ErrorCode::TooLarge`] past 64 MiB, after
/// decoding, and with [`ErrorCode::Unsupported`] for a resolver of another
/// kind.
pub async fn fetch_resolver(resolver: &str) -> Result<Vec<u8>, Error> {
    fetch_capped(resolver, MAX_BUNDLE_BYTES).await
}

/// [`fetch_resolver`] under a cap of `cap` bytes.
async fn fetch_capped(resolver: &str, cap: usize) -> Result<Vec<u8>, Error> {
    if resolver.starts_with("https:") || resolver.starts_with("http:") {
        fetch_http(resolver, cap).await
    } else if let Some(rest) = resolver.strip_prefix("kps:") {
        fetch_kps(rest, cap).await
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

/// One §4.2 exchange: a GET on one stream, a response read to EOF.
async fn fetch_kps(resolver: &str, cap: usize) -> Result<Vec<u8>, Error> {
    let (addr, path) = resolver
        .find('/')
        .filter(|&slash| slash > 0)
        .map(|slash| resolver.split_at(slash))
        .ok_or_else(|| Error::new(ErrorCode::Unsupported, "malformed kps resolver"))?;
    let addr = KpsAddr::parse(addr)?;
    let connection = kps::dial(&addr).await?;
    let result = async {
        let stream = connection.open_stream().await?;
        let request = format!(
            "GET {path} HTTP/1.1\r\nHost: {}\r\nAccept-Encoding: {}\r\n\r\n",
            addr.certhash,
            CODINGS.join(", ")
        );
        stream.write(Bytes::from(request)).await?;
        stream.close_write().await?;
        let mut response = Vec::new();
        while let Some(chunk) = stream.read().await? {
            if response.len() + chunk.len() > cap + HEADER_ALLOWANCE {
                stream.cancel_read(Reason::default()).await;
                return Err(too_large(cap));
            }
            response.extend_from_slice(&chunk);
        }
        stream.close(Reason::default()).await;
        Ok(response)
    }
    .await;
    connection.close(Reason::default());
    let raw = result?;
    let response = parse_response(&raw)?;
    if response.status != 200 {
        return Err(Error::new(
            ErrorCode::NetworkError,
            format!("HTTP {}", response.status),
        ));
    }
    let coding = response
        .headers
        .iter()
        .find(|(name, _)| name == "content-encoding")
        .map(|(_, value)| value.to_ascii_lowercase());
    let body = response.body.to_vec();
    match coding.as_deref() {
        None | Some("identity") if body.len() > cap => Err(too_large(cap)),
        None | Some("identity") => Ok(body),
        Some(coding) if CODINGS.contains(&coding) => {
            let coding = coding.to_owned();
            tokio::task::spawn_blocking(move || decode(&coding, &body, cap))
                .await
                .map_err(|_| Error::new(ErrorCode::InternalError, "bundle decoding failed"))?
        }
        Some(coding) => Err(Error::new(
            ErrorCode::ProtocolError,
            format!("unadvertised Content-Encoding: {coding}"),
        )),
    }
}

/// Decode a `gzip` or `deflate` body, failing once it decodes past `cap`.
fn decode(coding: &str, body: &[u8], cap: usize) -> Result<Vec<u8>, Error> {
    let reader: Box<dyn std::io::Read> = if coding == "gzip" {
        Box::new(flate2::read::GzDecoder::new(body))
    } else {
        Box::new(flate2::read::ZlibDecoder::new(body))
    };
    let mut decoded = Vec::new();
    reader
        .take(cap as u64 + 1)
        .read_to_end(&mut decoded)
        .map_err(|e| Error::new(ErrorCode::ProtocolError, format!("{coding} body: {e}")))?;
    if decoded.len() > cap {
        return Err(Error::new(
            ErrorCode::TooLarge,
            format!("decoded body exceeds the {cap}-byte bundle cap"),
        ));
    }
    Ok(decoded)
}

pub(crate) struct KpsResponse<'a> {
    pub(crate) status: u16,
    pub(crate) headers: Vec<(String, String)>,
    pub(crate) body: &'a [u8],
}

/// Parse an EOF-delimited §4.2 response, abandoning it on any violation.
pub(crate) fn parse_response(bytes: &[u8]) -> Result<KpsResponse<'_>, Error> {
    let violation = |message: &str| Error::new(ErrorCode::ProtocolError, message.to_owned());
    let end = bytes
        .windows(4)
        .position(|window| window == b"\r\n\r\n")
        .ok_or_else(|| violation("no header terminator in response"))?;
    let head = String::from_utf8_lossy(&bytes[..end]);
    let mut lines = head.split("\r\n");
    let status = lines
        .next()
        .and_then(|line| line.strip_prefix("HTTP/1.1 "))
        .filter(|rest| rest.len() == 3 || rest.as_bytes().get(3) == Some(&b' '))
        .and_then(|rest| rest.get(..3))
        .filter(|code| code.bytes().all(|b| b.is_ascii_digit()))
        .and_then(|code| code.parse().ok())
        .ok_or_else(|| violation("malformed status line"))?;
    let mut headers = Vec::new();
    for line in lines.filter(|line| !line.is_empty()) {
        let (name, value) = line
            .split_once(':')
            .filter(|(name, _)| !name.is_empty())
            .ok_or_else(|| violation("malformed header line"))?;
        let name = name.trim().to_ascii_lowercase();
        if name == "transfer-encoding" {
            return Err(violation("forbidden Transfer-Encoding in response"));
        }
        headers.push((name, value.trim().to_owned()));
    }
    Ok(KpsResponse {
        status,
        headers,
        body: &bytes[end + 4..],
    })
}
