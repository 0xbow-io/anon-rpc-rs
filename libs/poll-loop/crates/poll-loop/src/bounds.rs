pub const TASKS_MAX: u32 = 2048;
pub const HOST_TASKS_MAX: u32 = 1024;
pub const TIMERS_MAX: u32 = 1024;
pub const SOCKETS_MAX: u32 = 256;
pub const HELPERS_MAX: u32 = 16;
pub const HELPER_WAITERS_MAX: u32 = TASKS_MAX;
pub const ADDRESSES_MAX: u32 = 16;
pub const STORED_BYTES_MAX: u64 = 64 << 20;
pub const KEY_BYTES_MAX: u32 = 128;
pub const CONNECT_TIMEOUT_MS: u64 = 15_000;
pub const HEAVY_STEPS_PER_TURN_MAX: u32 = 1;

const _: () = assert!(TASKS_MAX > 0 && TIMERS_MAX > 0);
const _: () = assert!(HEAVY_STEPS_PER_TURN_MAX > 0);
const _: () = assert!(HOST_TASKS_MAX > 0 && HOST_TASKS_MAX < TASKS_MAX);
const _: () = assert!(SOCKETS_MAX > 0 && HELPERS_MAX > 0);
const _: () = assert!(SOCKETS_MAX < u32::MAX);
const _: () = assert!(STORED_BYTES_MAX < usize::MAX as u64);
