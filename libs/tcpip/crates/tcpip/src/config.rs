use core::net::{Ipv4Addr, Ipv6Addr};

pub const MTU_MIN: u16 = 1280;
pub const MTU_MAX: u16 = 4096;
const _: () = assert!(MTU_MAX as usize <= crate::ring::PAGE_BYTES);
pub const STREAMS_MAX: usize = 64;
pub const RECV_WINDOW_BYTES_MAX: u32 = 1 << 20;
pub const RECV_WINDOW_BYTES_MIN: u32 = 4096;
pub const SEND_BUFFER_BYTES_MAX: u32 = 1 << 20;
pub const SEND_BUFFER_BYTES_MIN: u32 = 4096;
pub const RECV_WINDOW_BYTES_DEFAULT: u32 = 512 * 1024;
pub const SEND_BUFFER_BYTES_DEFAULT: u32 = 64 * 1024;
pub const STREAMS_DEFAULT: usize = 16;
pub const PORT_FIRST_DEFAULT: u16 = 49_152;
pub const PORT_COUNT_DEFAULT: u16 = 16_384;
pub const KEEPALIVE_IDLE_MS_DEFAULT: u64 = 30_000;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Addresses {
    pub ipv4: Ipv4Addr,
    pub ipv6: Ipv6Addr,
    pub mtu: u16,
}

impl Addresses {
    pub fn check(&self) -> Result<(), ConfigError> {
        if (MTU_MIN..=MTU_MAX).contains(&self.mtu) {
            Ok(())
        } else {
            Err(ConfigError::Mtu)
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Config {
    pub streams_max: usize,
    pub recv_window_bytes: u32,
    pub send_buffer_bytes: u32,
    pub port_first: u16,
    pub port_count: u16,
    pub keepalive_idle_ms: Option<u64>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConfigError {
    Mtu,
    Streams,
    RecvWindow,
    SendBuffer,
    Ports,
}

impl Default for Config {
    fn default() -> Config {
        Config::new()
    }
}

impl Config {
    pub fn new() -> Config {
        Config {
            streams_max: STREAMS_DEFAULT,
            recv_window_bytes: RECV_WINDOW_BYTES_DEFAULT,
            send_buffer_bytes: SEND_BUFFER_BYTES_DEFAULT,
            port_first: PORT_FIRST_DEFAULT,
            port_count: PORT_COUNT_DEFAULT,
            keepalive_idle_ms: Some(KEEPALIVE_IDLE_MS_DEFAULT),
        }
    }

    pub fn check(&self) -> Result<(), ConfigError> {
        if self.streams_max == 0 || self.streams_max > STREAMS_MAX {
            return Err(ConfigError::Streams);
        }
        if !(RECV_WINDOW_BYTES_MIN..=RECV_WINDOW_BYTES_MAX).contains(&self.recv_window_bytes) {
            return Err(ConfigError::RecvWindow);
        }
        if !(SEND_BUFFER_BYTES_MIN..=SEND_BUFFER_BYTES_MAX).contains(&self.send_buffer_bytes) {
            return Err(ConfigError::SendBuffer);
        }
        let last = u32::from(self.port_first) + u32::from(self.port_count);
        if self.port_first == 0 || self.port_count == 0 || last > 0x1_0000 {
            return Err(ConfigError::Ports);
        }
        Ok(())
    }
}
