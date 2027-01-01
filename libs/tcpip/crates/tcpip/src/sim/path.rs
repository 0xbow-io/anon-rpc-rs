use core::cmp::Reverse;
use std::collections::BinaryHeap;
use std::vec::Vec;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Side {
    Client,
    Peer,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Tag {
    Genuine,
    Corrupted,
    Injected,
}

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Flight {
    pub at_ms: u64,
    pub order: u64,
    pub to: Side,
    pub tag: Tag,
    pub bytes: Vec<u8>,
}

#[derive(Debug, Default)]
pub struct Path {
    queue: BinaryHeap<Reverse<Flight>>,
    order: u64,
    pub in_flight_max: usize,
}

pub const IN_FLIGHT_MAX: usize = 100_000;

impl Path {
    pub fn push(&mut self, at_ms: u64, to: Side, tag: Tag, bytes: Vec<u8>) {
        assert!(
            self.queue.len() < IN_FLIGHT_MAX,
            "the simulated path holds a bounded number of packets"
        );
        self.order += 1;
        self.queue.push(Reverse(Flight {
            at_ms,
            order: self.order,
            to,
            tag,
            bytes,
        }));
        self.in_flight_max = self.in_flight_max.max(self.queue.len());
    }

    pub fn next_at(&self) -> Option<u64> {
        self.queue.peek().map(|Reverse(flight)| flight.at_ms)
    }

    pub fn pop_due(&mut self, now_ms: u64) -> Option<Flight> {
        if self.next_at()? > now_ms {
            return None;
        }
        self.queue.pop().map(|Reverse(flight)| flight)
    }
}
