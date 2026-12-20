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

use serde_json::Value;
use std::sync::{Mutex, MutexGuard, PoisonError};
use std::time::Duration;

const LOAD_DEADLINE_NOX_S: u64 = 60;
const LOAD_DEADLINE_TOR_JS_S: u64 = 120;
const LOAD_DEADLINE_OTHER_S: u64 = 180;
const PROVIDER_CAP_NOX: usize = 2;
const PROVIDER_CAP_OTHER: usize = 4;

pub fn load_deadline(provider: &str) -> Duration {
    Duration::from_secs(match provider {
        "nox" => LOAD_DEADLINE_NOX_S,
        "tor-js" => LOAD_DEADLINE_TOR_JS_S,
        _ => LOAD_DEADLINE_OTHER_S,
    })
}

pub fn provider_cap(provider: &str) -> usize {
    match provider {
        "nox" => PROVIDER_CAP_NOX,
        _ => PROVIDER_CAP_OTHER,
    }
}

pub fn median(sorted: &[f64]) -> Option<f64> {
    sorted.get(sorted.len() / 2).copied()
}

pub(crate) fn share(part: u32, whole: u32) -> f64 {
    f64::from(part) / f64::from(whole)
}

pub(crate) fn locked<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

pub(crate) fn taken<T>(mutex: Mutex<T>) -> T {
    mutex.into_inner().unwrap_or_else(PoisonError::into_inner)
}

pub(crate) fn insert(line: &mut Value, key: &str, value: Value) {
    if let Some(fields) = line.as_object_mut() {
        fields.insert(key.to_owned(), value);
    }
}
