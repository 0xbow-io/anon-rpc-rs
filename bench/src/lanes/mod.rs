//! The questions the bench answers.

pub mod app_drop;
#[cfg(feature = "arti")]
pub mod arti;
pub mod compare;
pub mod e2e;
pub mod explore;
pub mod feed;
pub mod load;
pub mod native;
pub mod pass;
pub mod target;
pub mod transport;
pub mod two_tab;

use std::time::Duration;

/// The longest a load gets before it counts as a failure to fill, per provider.
/// These bound a sample, and they are not targets.
pub fn load_deadline(provider: &str) -> Duration {
    Duration::from_secs(match provider {
        "nox" => 60,
        "tor-js" => 120,
        _ => 180,
    })
}

/// The most samples of a provider to run at once without changing what they
/// measure. Calibrated on 2026-11-05: tor-js and Nym held their load times at 4, and
/// Nox's KPS anchors fail topology fetches under load, with 22 of 64 loads filling at
/// 16 at once. A Nox target needs 1 at once, because 2 of 16 failed at 2.
pub fn provider_cap(provider: &str) -> usize {
    match provider {
        "nox" => 2,
        _ => 4,
    }
}

/// The middle of a sorted list.
pub fn median(sorted: &[f64]) -> Option<f64> {
    sorted.get(sorted.len() / 2).copied()
}
