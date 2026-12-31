pub mod link;
pub mod ours;
pub mod run;
pub mod smol;
pub mod wire;

pub use link::{Link, LinkConfig};
pub use run::{Client, Event, Outcome, Server, Task, as_client, in_client, replay, run};

pub const CLIENT_V4: [u8; 4] = [100, 64, 0, 2];
pub const SERVER_V4: [u8; 4] = [198, 51, 100, 7];
pub const SERVER_PORT: u16 = 80;

pub trait Endpoint {
    fn receive(&mut self, packet: &[u8], now_ms: u64);
    fn transmit(&mut self, now_ms: u64, out: &mut Vec<Vec<u8>>);
    fn next_ms(&mut self, now_ms: u64) -> Option<u64>;
}

pub fn content(seed: u64, index: usize) -> u8 {
    let mixed = link::mix(seed ^ (index as u64 / 8));
    mixed.to_le_bytes()[index % 8]
}

pub fn body(seed: u64, bytes: usize) -> Vec<u8> {
    (0..bytes).map(|index| content(seed, index)).collect()
}
