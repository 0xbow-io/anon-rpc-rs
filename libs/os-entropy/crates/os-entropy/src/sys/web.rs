#![cfg_attr(
    all(target_arch = "wasm32", target_os = "unknown"),
    expect(
        clippy::disallowed_types,
        reason = "the host's source is installed once for the process, and the first one stays"
    )
)]

#[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
use std::sync::OnceLock;

use crate::EntropyError;
use crate::policy::{GET_RANDOM_VALUES_MAX, chunked};

#[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
static HOST_FILL: OnceLock<fn(&mut [u8]) -> bool> = OnceLock::new();

#[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
pub(crate) fn install(fill: fn(&mut [u8]) -> bool) {
    let _ = HOST_FILL.set(fill);
}

#[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
pub(crate) fn fill(bytes: &mut [u8]) -> Result<(), EntropyError> {
    from_host(HOST_FILL.get().copied(), bytes)
}

pub(crate) fn from_host(
    host: Option<fn(&mut [u8]) -> bool>,
    bytes: &mut [u8],
) -> Result<(), EntropyError> {
    let fill = host.ok_or(EntropyError::Unsupported)?;
    chunked(bytes, GET_RANDOM_VALUES_MAX, &mut |chunk: &mut [u8]| {
        if fill(chunk) { Ok(()) } else { Err(0) }
    })
}
