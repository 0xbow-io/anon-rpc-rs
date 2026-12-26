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

extern crate alloc;

pub mod cache;
pub mod checks;
mod client;
pub mod codec;
mod connection;
pub mod error;
pub mod group;
mod handshake;
mod inbox;
pub mod link;
pub mod machine;
pub mod messages;
pub mod prf;
pub mod provider;
pub mod record;
pub mod roots;
pub mod schedule;
pub mod suite;
mod tls12;
pub mod transcript;
pub mod verify;
mod versions;

pub use client::{Config, MAX_ALPN_PROTOCOLS, ServerName, Status};
pub use connection::{
    KEY_UPDATE_AFTER, MAX_CHANGE_CIPHER_SPEC, MAX_EMPTY_RECORDS, MAX_KEY_UPDATES,
    MAX_POST_HANDSHAKE_PER_RECORD,
};
pub use error::{AlertDescription, Error, Reason};
pub use group::NamedGroup;
pub use link::{LinkClient, LinkConfig, LinkVerifier};
pub use provider::Provider;
pub use suite::CipherSuite;
pub use versions::Client;
