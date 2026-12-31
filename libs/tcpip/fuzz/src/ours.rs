use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};

use tcpip::{Addresses, Config, Stack, StreamId, StreamState};

use crate::run::Task;
use crate::{CLIENT_V4, Endpoint, SERVER_PORT, SERVER_V4};

const NANOS: u64 = 1_000_000;

pub struct Ours {
    pub stack: Stack,
    pub id: StreamId,
    request: Vec<u8>,
    written: usize,
    finished: bool,
    pub received: Vec<u8>,
    buffer: Vec<u8>,
    pub peak_memory: usize,
}

impl Ours {
    pub fn new(task: &Task, config: Config, mtu: u16, seed: u64) -> Ours {
        let addresses = Addresses {
            ipv4: Ipv4Addr::from(CLIENT_V4),
            ipv6: Ipv6Addr::new(0xfd00, 0, 0, 0, 0, 0, 0, 2),
            mtu,
        };
        let mut key = [0u8; 32];
        for (index, chunk) in key.chunks_mut(8).enumerate() {
            chunk.copy_from_slice(&crate::link::mix(seed ^ index as u64).to_le_bytes());
        }
        let mut stack = Stack::new(config, addresses, &key, 0).expect("config");
        let remote = SocketAddr::new(IpAddr::V4(Ipv4Addr::from(SERVER_V4)), SERVER_PORT);
        let id = stack.connect(remote, 0).expect("connect");
        Ours {
            stack,
            id,
            request: task.request(),
            written: 0,
            finished: false,
            received: Vec::new(),
            buffer: vec![0; usize::from(mtu)],
            peak_memory: 0,
        }
    }

    pub fn state(&self) -> StreamState {
        self.stack
            .stream_state(self.id)
            .unwrap_or(StreamState::Closed)
    }

    pub fn closed(&self) -> bool {
        !matches!(
            self.state(),
            StreamState::Connecting | StreamState::Open | StreamState::PeerClosed
        )
    }

    fn app(&mut self) {
        let id = self.id;
        if self.written < self.request.len() {
            self.written += self
                .stack
                .send(id, &self.request[self.written..])
                .unwrap_or(0);
        }
        // Bound: each pass consumes what `recv` lends, at most the receive window.
        loop {
            let data = self.stack.recv(id).unwrap_or(&[]);
            if data.is_empty() {
                break;
            }
            let count = data.len();
            crate::run::outside_client(|| self.received.extend_from_slice(data));
            let _ = self.stack.consume(id, count);
        }
        let peer_closed = self.state() == StreamState::PeerClosed;
        if self.written == self.request.len()
            && !self.finished
            && (!self.request.is_empty() || peer_closed)
        {
            self.finished = self.stack.finish(id).is_ok();
        }
        self.peak_memory = self
            .peak_memory
            .max(self.stack.memory_bytes(id).unwrap_or(0));
    }
}

impl Endpoint for Ours {
    fn receive(&mut self, packet: &[u8], now_ms: u64) {
        let _ = self.stack.receive(packet, now_ms * NANOS);
        self.app();
    }

    fn transmit(&mut self, now_ms: u64, out: &mut Vec<Vec<u8>>) {
        self.app();
        // Bound: each pass takes one packet; the stack's burst per call is bounded.
        for _ in 0..4096 {
            let Some(length) = self.stack.poll_transmit(&mut self.buffer, now_ms * NANOS) else {
                break;
            };
            let packet = &self.buffer[..length];
            crate::run::outside_client(|| out.push(packet.to_vec()));
        }
        self.app();
    }

    fn next_ms(&mut self, _now_ms: u64) -> Option<u64> {
        let at = self.stack.next_deadline();
        (at != u64::MAX).then(|| at.div_ceil(NANOS))
    }
}
