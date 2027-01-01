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

mod canaries;
mod checks;
mod harness;
mod input;
pub mod siv;

pub use harness::{CANARIES, CHECKS, Counts, check};
pub use input::{
    AAD_LENGTH_AT, AAD_MAX, HEADER, Input, MAX_REST, RECORD_OCTETS, SHORT_MESSAGE_MAX,
};
