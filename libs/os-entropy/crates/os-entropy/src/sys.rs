#[cfg(all(target_vendor = "apple", not(target_os = "macos")))]
pub(super) use apple::fill;
#[cfg(all(any(target_os = "linux", target_os = "android"), not(kani)))]
pub(super) use linux::fill;
#[cfg(any(target_os = "macos", kani))]
pub(super) use macos::fill;
#[cfg(not(any(
    target_vendor = "apple",
    target_os = "linux",
    target_os = "android",
    windows,
    all(target_arch = "wasm32", target_os = "unknown")
)))]
pub(super) use unsupported::fill;
#[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
pub(super) use web::{fill, install};
#[cfg(windows)]
pub(super) use windows::fill;

#[cfg(any(all(target_vendor = "apple", not(target_os = "macos")), kani))]
pub(crate) mod apple;
#[cfg(any(target_os = "linux", target_os = "android", kani))]
pub(crate) mod linux;
#[cfg(any(target_os = "macos", kani))]
pub(crate) mod macos;
#[cfg(not(any(
    target_vendor = "apple",
    target_os = "linux",
    target_os = "android",
    windows,
    all(target_arch = "wasm32", target_os = "unknown")
)))]
mod unsupported;
#[cfg(any(all(target_arch = "wasm32", target_os = "unknown"), kani))]
pub(crate) mod web;
#[cfg(any(windows, kani))]
pub(crate) mod windows;
