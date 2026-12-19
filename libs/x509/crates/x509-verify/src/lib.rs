#![no_std]
#![cfg_attr(
    not(test),
    deny(
        clippy::expect_used,
        clippy::get_unwrap,
        clippy::indexing_slicing,
        clippy::multiple_unsafe_ops_per_block,
        clippy::panic,
        clippy::todo,
        clippy::undocumented_unsafe_blocks,
        clippy::unimplemented,
        clippy::unreachable,
        clippy::unwrap_used,
    )
)]
#![forbid(unsafe_code)]

pub mod cert;
pub mod der;
pub mod error;
pub mod extensions;
pub mod generic;
pub mod mtc;
pub mod names;
pub mod path;
pub mod reader;
pub mod scan;
pub mod signature;

pub use der::DateTime;
pub use error::Error;
