use tls_client::record::{MAX_PLAINTEXT, MAX_RECORD};

pub const ROOTS_MAX: u32 = 256;
pub const HANDSHAKE_BYTES_MAX: u32 = 1 << 18;
pub const PLAINTEXT_CHUNK_BYTES: usize = MAX_PLAINTEXT;
pub const INCOMING_BYTES: usize = 4096;
pub const INCOMING_BYTES_MAX: usize = 2 * MAX_RECORD;
pub const STEPS_PER_POLL_MAX: u32 = 256;
pub const PARTITION_BYTES_MAX: usize = 1 << 10;
pub(crate) const READ_BYTES_FIRST: usize = 4096;
pub(crate) const SMALL_READ_BYTES: usize = 4096;
pub(crate) const ANSWERING_KINDS: usize = 3;
pub(crate) const REQUESTS_MAX: usize = ANSWERING_KINDS + 2;
pub(crate) const ANSWERS_MAX: usize = ANSWERING_KINDS + 1;

const _: () = assert!(PLAINTEXT_CHUNK_BYTES <= MAX_PLAINTEXT);
const _: () = assert!(INCOMING_BYTES < INCOMING_BYTES_MAX);
const _: () = assert!(READ_BYTES_FIRST < PLAINTEXT_CHUNK_BYTES);
const _: () = assert!(SMALL_READ_BYTES < INCOMING_BYTES_MAX);
const _: () = assert!(HANDSHAKE_BYTES_MAX as usize >= 4 * MAX_RECORD);
const _: () = assert!(PARTITION_BYTES_MAX <= u32::MAX as usize);
