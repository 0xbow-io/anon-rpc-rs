use std::cmp::Reverse;
use std::collections::BinaryHeap;

pub const IN_FLIGHT_MAX: usize = 100_000;

pub fn mix(value: u64) -> u64 {
    let mut z = value.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

#[derive(Debug, Clone, Copy)]
pub struct LinkConfig {
    pub rtt_ms: u64,
    pub jitter_ms: u64,
    pub loss_per_mille: u64,
    pub pace_ms: u64,
    pub seed: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Side {
    Client,
    Server,
}

type Queued = (u64, u64, Side, Vec<u8>);

#[derive(Debug)]
pub struct Link {
    config: LinkConfig,
    state: u64,
    order: u64,
    queue: BinaryHeap<Reverse<Queued>>,
    departures: [u64; 2],
    pub sent: [u64; 2],
    pub lost: [u64; 2],
}

impl Link {
    pub fn new(config: LinkConfig) -> Link {
        Link {
            config,
            state: mix(config.seed),
            order: 0,
            queue: BinaryHeap::new(),
            departures: [0, 0],
            sent: [0, 0],
            lost: [0, 0],
        }
    }

    fn draw(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        mix(self.state)
    }

    pub fn send(&mut self, from: Side, packet: Vec<u8>, now_ms: u64) {
        let index = usize::from(from == Side::Server);
        self.sent[index] += 1;
        if self.draw() % 1000 < self.config.loss_per_mille {
            self.lost[index] += 1;
            return;
        }
        let departed = now_ms.max(self.departures[index] + self.config.pace_ms);
        self.departures[index] = departed;
        let jitter = if self.config.jitter_ms == 0 {
            0
        } else {
            self.draw() % (self.config.jitter_ms + 1)
        };
        let at = departed + self.config.rtt_ms / 2 + jitter;
        let to = if from == Side::Client {
            Side::Server
        } else {
            Side::Client
        };
        assert!(
            self.queue.len() < IN_FLIGHT_MAX,
            "the link holds a bounded flight"
        );
        self.order += 1;
        self.queue.push(Reverse((at, self.order, to, packet)));
    }

    pub fn next_ms(&self) -> Option<u64> {
        self.queue.peek().map(|Reverse((at, ..))| *at)
    }

    pub fn pop_due(&mut self, now_ms: u64) -> Option<(Side, Vec<u8>)> {
        if self.next_ms()? > now_ms {
            return None;
        }
        self.queue
            .pop()
            .map(|Reverse((_, _, to, packet))| (to, packet))
    }
}
