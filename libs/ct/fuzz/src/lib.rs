#[cfg(feature = "oracle")]
macro_rules! oracle_or {
    ($oracle:expr, $ours:expr $(,)?) => {
        $oracle
    };
}

#[cfg(not(feature = "oracle"))]
macro_rules! oracle_or {
    ($oracle:expr, $ours:expr $(,)?) => {
        $ours
    };
}

mod base64;
mod canaries;
mod checks;
mod harness;
mod hex;
mod input;

pub use harness::{CANARIES, CHECKS, Counts, check};
pub use input::{HEADER, Input, MAX_REST};
