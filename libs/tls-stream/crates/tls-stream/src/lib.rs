#![cfg_attr(doc, doc = include_str!("../../../README.md"))]
#![cfg_attr(
    not(test),
    deny(
        clippy::expect_used,
        clippy::get_unwrap,
        clippy::indexing_slicing,
        clippy::panic,
        clippy::todo,
        clippy::unimplemented,
        clippy::unreachable,
        clippy::unwrap_used
    )
)]

macro_rules! sim_canary {
    ($config:expr, $name:literal) => {{
        #[cfg(feature = "sim")]
        let armed = $config.armed == Some($name);
        #[cfg(not(feature = "sim"))]
        let armed = false;
        armed
    }};
}

mod bounds;
mod config;
mod error;
mod incoming;
mod known;
mod name;
mod prepared;
mod seam;
mod session;
#[cfg(feature = "sim")]
pub mod sim;
mod stream;

pub use bounds::{
    HANDSHAKE_BYTES_MAX, INCOMING_BYTES, INCOMING_BYTES_MAX, PARTITION_BYTES_MAX,
    PLAINTEXT_CHUNK_BYTES, ROOTS_MAX, STEPS_PER_POLL_MAX,
};
pub use config::TlsConfig;
pub use error::TlsError;
pub use stream::{Negotiated, Protocol, TlsStream, connect, connect_known, connect_negotiated};
pub use tls_client_floor::known::{ChainDigest, ChainMemo, KnownChain, NoMemo};
