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
        clippy::unwrap_used
    )
)]

extern crate alloc;

mod bounds;
mod conn;
mod fields;
mod frame;
pub mod hpack;
mod message;
mod sent;

pub use bounds::{
    ANSWERS_UNSENT_MAX, CONNECTION_WINDOW_BYTES, CONTINUATIONS_MAX, HEADER_BLOCK_BYTES_MAX,
    HEADER_LIST_BYTES_MAX, IDLE_FRAMES_MAX, IDLE_REFILL_MS, INTERIM_HEADS_MAX,
    PEER_STREAMS_ASSUMED, PINGS_UNANSWERED_MAX, PROGRESS_BYTES_MIN, REQUEST_FIELDS_MAX,
    SPARE_FIELDS_BYTES_MAX, STREAM_WINDOW_BYTES, STREAM_WINDOW_BYTES_MAX, STREAMS_MAX,
};
pub use conn::{
    BodySent, Connection, Event, Failed, OpenError, Opened, RequestBody, StreamError, StreamId,
    Violation,
};
pub use fields::Fields;
pub use frame::{
    ErrorCode, FRAME_BYTES_DEFAULT, FRAME_BYTES_LIMIT, FRAME_HEADER_BYTES, PREFACE,
    STREAM_ID_LIMIT, WINDOW_DEFAULT, WINDOW_LIMIT,
};
pub use message::{CONTENT_LENGTH_MAX, Request, RequestError, STATUS_MAX, STATUS_MIN};
pub use sent::{Loss, Sent};
