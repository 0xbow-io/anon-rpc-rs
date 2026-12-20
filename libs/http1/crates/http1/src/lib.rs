//! A sans-I/O HTTP/1.1 client codec: it writes request heads and chunked request bodies, and
//! reads responses as hyper's client does, through typed states: `AwaitingHead` reads heads and
//! skips interim ones, and the `BodyReader` it gives reads the body up to its last byte. The
//! caller owns the connection and its buffers.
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

mod chunked;
mod framing;
mod head;
mod request;
mod response;

pub use chunked::{CHUNK_LINE_BYTES_MAX, ChunkedDecoder, ChunkedError, TRAILER_BYTES_MAX};
pub use framing::{BodyFraming, CONTENT_LENGTH_MAX, framing};
pub use head::{HEAD_BYTES_MAX, HEADERS_MAX, HeadError, ResponseHead, parse_head};
pub use request::{
    REQUEST_HEADERS_MAX, RequestError, write_chunk, write_last_chunk, write_request_head,
};
pub use response::{AwaitingHead, Body, BodyEnd, BodyError, BodyReader, HeadRead};
