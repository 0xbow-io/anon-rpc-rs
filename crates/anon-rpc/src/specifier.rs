//! Worker identity (§4 to §4.1): what a specifier contract pins.
//!
//! [`read`] returns a specifier's `workerHash()` and `workerResolvers()`.
//! A resolver's bytes are untrusted until their [`keccak256`] equals the
//! pinned hash. This crate no longer fetches or runs a bundle: the browser
//! lanes do, and `anon-rpc-specifier` checks what each resolver serves.
//!
//! ```no_run
//! use anon_rpc::{HttpRpcProvider, specifier};
//!
//! # async fn run() -> Result<(), anon_rpc::Error> {
//! let provider = HttpRpcProvider::new("https://ethereum-rpc.publicnode.com");
//! let address = "0x4fd77be300f31c5fe6ab266d35d27750a3478d27".parse()?;
//! let pinned = specifier::read(&provider, &address).await?;
//! assert!(!pinned.resolvers.is_empty());
//! # Ok(())
//! # }
//! ```

use serde_json::json;
use sha3::{Digest as _, Keccak256};

use crate::{Address, Error, ErrorCode, RpcProvider};

/// `workerHash()`.
const WORKER_HASH: &str = "0x3898587d";
/// `workerResolvers()`.
const WORKER_RESOLVERS: &str = "0x1c67ff29";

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
    ))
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

pub(crate) fn to_hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

pub(crate) fn hex(digits: &str) -> Option<Vec<u8>> {
    if !digits.len().is_multiple_of(2) || !digits.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    (0..digits.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(digits.get(i..i + 2)?, 16).ok())
        .collect()
}
