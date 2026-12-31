#[cfg(feature = "sim")]
macro_rules! dir_canary {
    ($name:literal) => {
        $crate::dir::sim::armed($name)
    };
}

#[cfg(not(feature = "sim"))]
macro_rules! dir_canary {
    ($name:literal) => {
        false
    };
}

#[cfg(feature = "sim")]
pub mod sim;

pub mod abci;
pub mod cache;
pub mod config;
pub mod directory;
pub mod epoch;
pub mod error;
mod hash;
pub mod ics23;
mod json;
pub mod lthash;
pub mod payload;
pub mod perf;
pub mod proto;
pub mod quorum;
pub mod records;
pub mod refresh;
pub mod roles;
pub mod snapshot;
mod text;
