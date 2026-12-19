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
mod encode;
mod harness;
mod input;
mod keys;
mod oracles;

pub use harness::{CANARIES, CHECKS, CLASSES, Counts, VERDICTS, check};
pub use input::{HEADER, Input, MAX_REST};
