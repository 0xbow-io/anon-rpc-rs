#![doc = include_str!("../README.md")]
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
        clippy::unwrap_used,
    )
)]

macro_rules! sim_canary {
    ($armed:expr, $name:literal) => {{
        #[cfg(feature = "sim")]
        let armed = $armed == Some($name);
        #[cfg(not(feature = "sim"))]
        let armed = {
            let _ = &$armed;
            false
        };
        armed
    }};
}

mod bounds;
mod config;
mod driver;
mod event;
mod failure;
mod handle;
mod provider;
#[cfg(feature = "sim")]
pub mod sim;
mod storage;
mod stream;

pub use bounds::{
    BOOT_WAITERS_MAX, CONN_OUT_BYTES_MAX, CONNECT_MS_MAX, CONNS_MAX, EVENTS_QUEUE_MAX,
    FLUSH_MS_MAX, MAILBOX_MAX, OPENS_MAX, READ_BYTES, SAVED_NAMES_MAX, STORAGE_JOBS_MAX,
    STORED_BYTES_MAX, STREAM_BACKLOG_BYTES_MAX, STREAM_CHUNKS_MAX, STREAMS_MAX, SUBSCRIBERS_MAX,
    WRITE_BYTES_MAX,
};
pub use config::{Config, Dirs};
pub use event::{Event, SpanRecord};
pub use failure::Failure;
pub use handle::{Events, Tor};
pub use storage::{Area, Disk, DiskError, FileDisk, Storage};
pub use stream::TorStream;
