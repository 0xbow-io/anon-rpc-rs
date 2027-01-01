#![cfg_attr(not(feature = "std"), no_std)]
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
        clippy::unwrap_used
    )
)]

extern crate alloc;

#[cfg(feature = "sim")]
macro_rules! sim_canary {
    ($name:literal) => {
        $crate::sim::armed($name)
    };
}

#[cfg(not(feature = "sim"))]
macro_rules! sim_canary {
    ($name:literal) => {
        false
    };
}

pub mod checksum;
mod config;
mod echo;
pub mod icmp;
pub mod ip;
mod ranges;
mod ring;
pub mod rng;
pub mod seq;
#[cfg(feature = "sim")]
pub mod sim;
mod stack;
pub mod tcp;
pub mod udp;

pub use config::{
    Addresses, Config, ConfigError, KEEPALIVE_IDLE_MS_DEFAULT, MTU_MAX, MTU_MIN,
    PORT_COUNT_DEFAULT, PORT_FIRST_DEFAULT, RECV_WINDOW_BYTES_DEFAULT, RECV_WINDOW_BYTES_MAX,
    RECV_WINDOW_BYTES_MIN, SEND_BUFFER_BYTES_DEFAULT, SEND_BUFFER_BYTES_MAX, SEND_BUFFER_BYTES_MIN,
    STREAMS_DEFAULT, STREAMS_MAX,
};
pub use echo::{ECHO_TIMEOUT_MS, ECHOS_MAX, EchoId, EchoOutcome, PingError};
pub use icmp::{ErrorKind, Unreachable};
pub use ip::Refused;
pub use rng::SEED_BYTES;
pub use stack::{
    Accepted, CONTROL_MAX, ConnectError, NANOS_PER_MS, RESETS_PER_SECOND, Stack, Stats,
    StreamError, StreamId, StreamState, TIME_WAIT_MAX,
};
pub use tcp::wire::is_bare_ack;
pub use tcp::{CloseReason, State};
pub use udp::{UDP_QUEUE_DATAGRAMS_MAX, UDP_SOCKETS_MAX, UdpError, UdpId};
