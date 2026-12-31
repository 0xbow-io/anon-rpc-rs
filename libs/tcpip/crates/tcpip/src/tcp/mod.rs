pub mod conn;
pub mod emit;
pub mod recv;
pub mod rtt;
pub mod send;
pub mod syn;
pub mod wire;

use core::net::IpAddr;

use crate::icmp::{ErrorKind, Unreachable};

pub const RTO_INITIAL_MS: u64 = 4_000;
pub const RTO_MIN_MS: u64 = 1_000;
pub const RTO_MAX_MS: u64 = 60_000;
pub const RTO_GRANULARITY_MS: u64 = 10;
pub const SYN_RETRIES_MAX: u8 = 4;
pub const DATA_RETRIES_MAX: u8 = 8;
pub const ACK_DELAY_MS: u64 = 200;
pub const ACK_EVERY_SEGMENTS: u32 = 4;
pub const SENT_SEGMENTS_MAX: usize = 512;
pub const TIME_WAIT_MS: u64 = 60_000;
pub const PERSIST_PROBES_MAX: u8 = 10;
pub const KEEPALIVE_INTERVAL_MS: u64 = 10_000;
pub const KEEPALIVE_PROBES_MAX: u8 = 5;
pub const UNACCEPTABLE_ACKS_PER_SECOND: u8 = 5;
pub const INITIAL_WINDOW_SEGMENTS: u32 = 10;
pub const REORDER_STEPS_MAX: u32 = 4;
pub const REORDER_RESET_RECOVERIES: u32 = 16;
pub const MSS_IPV4_DEFAULT: u16 = 536;
pub const MSS_IPV6_DEFAULT: u16 = 1220;
pub const MSS_MIN: u16 = 216;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Tuple {
    pub local: IpAddr,
    pub local_port: u16,
    pub remote: IpAddr,
    pub remote_port: u16,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CloseReason {
    Finished,
    Reset,
    Refused,
    TimedOut { soft_error: Option<ErrorKind> },
    Unreachable(Unreachable),
    AddressChanged,
    Aborted,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum State {
    SynSent,
    Established,
    FinWait1,
    FinWait2,
    Closing,
    TimeWait,
    CloseWait,
    LastAck,
    Closed,
}

#[derive(Debug, Clone, Copy, Default)]
pub struct Limiter {
    second: u64,
    used: u8,
}

impl Limiter {
    pub fn allow(&mut self, now_ms: u64, per_second: u8) -> bool {
        let second = now_ms / 1000;
        if second != self.second {
            self.second = second;
            self.used = 0;
        }
        if self.used >= per_second {
            return false;
        }
        self.used += 1;
        true
    }
}

pub fn earliest(first: Option<u64>, second: Option<u64>) -> Option<u64> {
    match (first, second) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (a, None) => a,
        (None, b) => b,
    }
}

pub fn segment_bytes_max(mtu: u16, remote: IpAddr) -> u16 {
    let headers = crate::ip::header_bytes(remote) + wire::TCP_HEADER_BYTES;
    mtu.saturating_sub(u16::try_from(headers).unwrap_or(u16::MAX))
}

pub fn window_shift_for(window_bytes: u32) -> u8 {
    let mut shift = 0u8;
    // Bound: `shift` counts up to `WINDOW_SHIFT_MAX`.
    while shift < wire::WINDOW_SHIFT_MAX && (window_bytes >> shift) > 0xffff {
        shift += 1;
    }
    shift
}
