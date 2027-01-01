use std::time::{Duration, Instant};

use crate::link::{Link, Side};
use crate::ours::Ours;
use crate::smol::{fork, vanilla};
use crate::{Endpoint, body};

pub const WORLD_MS_MAX: u64 = 30 * 60 * 1000;
pub const STEPS_MAX: u64 = 5_000_000;

#[derive(Debug, Clone, Copy)]
pub enum Task {
    Download { bytes: usize, seed: u64 },
    Echo { bytes: usize, seed: u64 },
}

impl Task {
    pub fn request(&self) -> Vec<u8> {
        match *self {
            Task::Download { .. } => Vec::new(),
            Task::Echo { bytes, seed } => body(seed, bytes),
        }
    }

    pub fn response(&self) -> Vec<u8> {
        match *self {
            Task::Download { bytes, seed } => body(seed, bytes),
            Task::Echo { .. } => Vec::new(),
        }
    }

    pub fn expected(&self) -> Vec<u8> {
        match *self {
            Task::Download { bytes, seed } | Task::Echo { bytes, seed } => body(seed, bytes),
        }
    }
}

pub enum Client {
    Ours(Box<Ours>),
    Vanilla(Box<vanilla::Host>),
    Fork(Box<fork::Host>),
}

pub enum Server {
    Vanilla(Box<vanilla::Host>),
    Fork(Box<fork::Host>),
}

impl Client {
    fn endpoint(&mut self) -> &mut dyn Endpoint {
        match self {
            Client::Ours(client) => client.as_mut(),
            Client::Vanilla(client) => client.as_mut(),
            Client::Fork(client) => client.as_mut(),
        }
    }

    pub fn received(&self) -> &[u8] {
        match self {
            Client::Ours(client) => &client.received,
            Client::Vanilla(client) => &client.received,
            Client::Fork(client) => &client.received,
        }
    }

    pub fn closed(&self) -> bool {
        match self {
            Client::Ours(client) => client.closed(),
            Client::Vanilla(client) => client.closed(),
            Client::Fork(client) => client.closed(),
        }
    }
}

impl Server {
    fn endpoint(&mut self) -> &mut dyn Endpoint {
        match self {
            Server::Vanilla(server) => server.as_mut(),
            Server::Fork(server) => server.as_mut(),
        }
    }

    pub fn received(&self) -> &[u8] {
        match self {
            Server::Vanilla(server) => &server.received,
            Server::Fork(server) => &server.received,
        }
    }
}

#[derive(Debug, Clone)]
pub enum Event {
    Receive(u64, Vec<u8>),
    Transmit(u64),
    Next(u64),
}

#[derive(Debug, Clone, Default)]
pub struct Outcome {
    pub events: Vec<Event>,
    pub done_ms: Option<u64>,
    pub client_packets: u64,
    pub server_packets: u64,
    pub client_lost: u64,
    pub received: usize,
    pub exact: bool,
    pub client_time: Duration,
    pub failure: Option<String>,
}

thread_local! {
    static IN_CLIENT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

pub fn in_client() -> bool {
    IN_CLIENT.with(std::cell::Cell::get)
}

pub fn outside_client<T>(work: impl FnOnce() -> T) -> T {
    let was = in_client();
    IN_CLIENT.with(|flag| flag.set(false));
    let result = work();
    IN_CLIENT.with(|flag| flag.set(was));
    result
}

pub fn as_client<T>(work: impl FnOnce() -> T) -> T {
    IN_CLIENT.with(|flag| flag.set(true));
    let result = work();
    IN_CLIENT.with(|flag| flag.set(false));
    result
}

fn timed<T>(spent: &mut Duration, work: impl FnOnce() -> T) -> T {
    let start = Instant::now();
    let result = as_client(work);
    *spent += start.elapsed();
    result
}

fn send_all(link: &mut Link, from: Side, out: &mut Vec<Vec<u8>>, now: u64, trace: bool) {
    for packet in out.drain(..) {
        if trace {
            #[cfg(feature = "trace")]
            println!("{now} {from:?}> {}", tcpip::sim::inject::describe(&packet));
        }
        link.send(from, packet, now);
    }
}

pub fn run(task: Task, client: &mut Client, server: &mut Server, link: &mut Link) -> Outcome {
    let expected = task.expected();
    let mut outcome = Outcome::default();
    let mut now = 0u64;
    let mut out = Vec::new();
    let mut steps = 0u64;
    let trace = std::env::var_os("TCPIP_TRACE").is_some();
    let record = std::env::var_os("TCPIP_RECORD").is_some();
    let mut checked = 0usize;
    // Bound: `steps` counts up to `STEPS_MAX` and time up to `WORLD_MS_MAX`.
    while now < WORLD_MS_MAX && steps < STEPS_MAX {
        steps += 1;
        // Bound: each pass removes one packet from the bounded link.
        while let Some((to, packet)) = link.pop_due(now) {
            match to {
                Side::Client => {
                    timed(&mut outcome.client_time, || {
                        client.endpoint().receive(&packet, now);
                    });
                    if record {
                        outcome.events.push(Event::Receive(now, packet));
                    }
                }
                Side::Server => server.endpoint().receive(&packet, now),
            }
        }
        timed(&mut outcome.client_time, || {
            client.endpoint().transmit(now, &mut out);
        });
        if record {
            outcome.events.push(Event::Transmit(now));
        }
        send_all(link, Side::Client, &mut out, now, trace);
        server.endpoint().transmit(now, &mut out);
        send_all(link, Side::Server, &mut out, now, trace);
        let got = client.received();
        if got.len() > expected.len() || expected[checked..got.len()] != got[checked..] {
            outcome.failure = Some(format!(
                "the client read {} bytes that differ from what the server sent",
                got.len()
            ));
            break;
        }
        checked = got.len();
        if client.closed() && outcome.done_ms.is_none() {
            outcome.done_ms = Some(now);
            break;
        }
        let client_next = timed(&mut outcome.client_time, || client.endpoint().next_ms(now));
        if record {
            outcome.events.push(Event::Next(now));
        }
        let next = [link.next_ms(), client_next, server.endpoint().next_ms(now)]
            .into_iter()
            .flatten()
            .min();
        let Some(next) = next else { break };
        now = next.max(now + 1);
    }
    outcome.received = client.received().len();
    outcome.exact = client.received() == expected.as_slice();
    if let Task::Echo { .. } = task
        && server.received() != task.request().as_slice()
    {
        outcome.exact = false;
    }
    outcome.client_packets = link.sent[0];
    outcome.server_packets = link.sent[1];
    outcome.client_lost = link.lost[0];
    outcome
}

pub fn replay(events: &[Event], client: &mut Client) -> Duration {
    let mut out = Vec::with_capacity(64);
    let start = Instant::now();
    for event in events {
        match event {
            Event::Receive(now, packet) => client.endpoint().receive(packet, *now),
            Event::Transmit(now) => {
                client.endpoint().transmit(*now, &mut out);
                out.clear();
            }
            Event::Next(now) => {
                std::hint::black_box(client.endpoint().next_ms(*now));
            }
        }
    }
    start.elapsed()
}
