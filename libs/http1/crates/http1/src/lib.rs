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
mod coding;
mod framing;
mod head;
mod request;
mod response;
#[cfg(feature = "sim")]
pub mod sim;

pub use chunked::{
    CHUNK_LINE_BYTES_MAX, ChunkedDecoder, ChunkedError, EXTENSION_BYTES_MAX, TRAILER_BYTES_MAX,
    TRAILER_FIELDS_MAX,
};
pub use coding::{
    ACCEPT_ENCODING, CodingError, DECODE_PASSES_MAX, DECODED_BYTES_FREE, DECODED_PER_WIRE_MAX,
    DECODED_STEP_BYTES_MAX, GZIP, Gunzip, is_gzip, offers_gzip,
};
pub use framing::{BodyFraming, CONTENT_LENGTH_MAX, framing};
pub use head::{HEAD_BYTES_MAX, HEADERS_MAX, HeadError, ResponseHead, parse_head};
pub use request::{
    REQUEST_HEADERS_MAX, RequestError, SET_BY_CLIENT, set_by_client, write_chunk, write_last_chunk,
    write_request_head,
};
pub use response::{AwaitingHead, Body, BodyEnd, BodyError, BodyReader, HeadRead};
