use alloc::collections::VecDeque;
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::net::SocketAddr;

use ecc_field::dit;

use crate::exit::{self, Addresses, Connect, FrameKind, Incoming, Version};
use crate::gateway::{Identity, Pushed};
use crate::kind::Kind;
use crate::link::{Address, Link};
use crate::mix::{Counters, Cover, Delivered, Mix, Sends, Setup};
use crate::rng::Drbg;
use crate::route::{ExitNode, Topology};

const SECOND: u64 = 1_000_000_000;
pub const LINK_WAIT: u64 = 6 * SECOND;
pub const LINK_SILENT_FULL: u64 = 6 * SECOND;
pub const LINK_SILENT_REDUCED: u64 = 30 * SECOND;
pub const EXIT_WAIT: u64 = 6 * SECOND;
pub const EXIT_SILENT: u64 = 3 * SECOND / 2;
pub const EXIT_ACKS: u64 = 8;
const PROBE_RETRY: u64 = 5 * SECOND;
pub const QUIET_MAX: u64 = 40 * SECOND;
const OPEN_BLOCKS: usize = 10;
const DATA_BLOCKS: usize = 2;
const PACKETS_PER_PUMP_MAX: u32 = 64;
const QUEUE_LOW: usize = 4;
pub const EVENTS_MAX: usize = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Now {
    pub nanos: u64,
    pub unix_seconds: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    LinkOpen,
    LinkLost(Kind),
    Connected(Addresses),
    ExitLost(Kind),
    PolicyRefused(SocketAddr),
}

enum Exit {
    Idle,
    Connecting(Connecting),
    Connected,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Connecting {
    request: u64,
    since: u64,
    acks: u64,
    deadline: u64,
}

pub struct Config {
    pub topology: Arc<Topology>,
    pub aged: bool,
    pub gateway: [u8; 32],
    pub cover: Cover,
    pub seed: [u8; 32],
}

pub struct Tunnel {
    rng: Drbg,
    identity: Identity,
    link: Option<Link>,
    link_deadline: u64,
    link_open: bool,
    link_silent: u64,
    aged: bool,
    mix: Mix,
    exit: Exit,
    stream: u64,
    sequence: u32,
    data_at: u64,
    probe_at: u64,
    events: VecDeque<Event>,
}

impl Tunnel {
    pub fn new(config: Config, now: Now) -> Self {
        let _dit = dit::Guard::set();
        let mut rng = Drbg::new(&config.seed);
        let identity = Identity::new(&mut rng);
        let setup = Setup {
            topology: config.topology,
            identity: identity.public,
            gateway: config.gateway,
            cover: config.cover,
            now: now.nanos,
        };
        Self {
            mix: Mix::new(Drbg::new(&rng.array()), setup),
            rng,
            identity,
            link: None,
            link_deadline: u64::MAX,
            link_open: false,
            aged: config.aged && !sim_canary!("aged-directory-mixes"),
            link_silent: match config.cover {
                Cover::Full => LINK_SILENT_FULL,
                Cover::Reduced => LINK_SILENT_REDUCED,
            },
            exit: Exit::Idle,
            stream: 0,
            sequence: 1,
            data_at: now.nanos,
            probe_at: now.nanos,
            events: VecDeque::new(),
        }
    }

    pub fn unacknowledged(&self) -> usize {
        self.mix.unacknowledged()
    }

    pub fn counters(&self) -> Counters {
        self.mix.counters()
    }

    pub fn poll_event(&mut self) -> Option<Event> {
        self.events.pop_front()
    }

    fn emit(&mut self, event: Event) {
        if self.events.len() < EVENTS_MAX {
            self.events.push_back(event);
        }
    }

    pub fn open_link(&mut self, address: &Address<'_>, now: Now) -> Result<(), Kind> {
        let _dit = dit::Guard::set();
        self.link = Some(Link::new(address, &mut self.rng)?);
        self.link_open = false;
        self.link_deadline = now.nanos.saturating_add(LINK_WAIT);
        Ok(())
    }

    pub fn drop_link(&mut self, kind: Kind) {
        let _dit = dit::Guard::set();
        if self.link.take().is_some() {
            self.link_open = false;
            self.link_deadline = u64::MAX;
            self.mix.lose_link();
            self.emit(Event::LinkLost(kind));
        }
    }

    pub fn output(&self) -> &[u8] {
        self.link.as_ref().map_or(&[], Link::output)
    }

    pub fn wrote(&mut self, len: usize) {
        if let Some(link) = &mut self.link {
            link.wrote(len);
        }
    }

    pub fn set_topology(&mut self, topology: Arc<Topology>) {
        self.mix.set_topology(topology);
        self.aged = false;
    }

    fn link_waits(&self) -> bool {
        !self.link_open && self.link.as_ref().is_some_and(Link::is_open)
    }

    fn check_link(&mut self, now: Now) {
        if !self.link_waits() {
            return;
        }
        if self.aged {
            self.link_deadline = u64::MAX;
            return;
        }
        self.link_open = true;
        self.link_deadline = now.nanos.saturating_add(self.link_silent);
        self.emit(Event::LinkOpen);
    }

    pub fn is_connected(&self) -> bool {
        matches!(self.exit, Exit::Connected)
    }

    pub fn connect_exit(&mut self, node: &ExitNode, now: Now) -> Result<(), Kind> {
        let _dit = dit::Guard::set();
        self.mix.set_exit(node.recipient);
        self.stream = self.rng.u64();
        self.sequence = 1;
        let request = self.rng.u64();
        let stream = self.stream;
        let opened = self
            .mix
            .send(OPEN_BLOCKS, Sends::Twice, exit::HEADER_LEN, |writer| {
                exit::put_header(writer, stream, FrameKind::Open, 0);
            });
        let version = if node.reports_mtu {
            Version::V10
        } else {
            Version::V9
        };
        let connect = Connect {
            stream,
            request,
            version,
            unix_seconds: now.unix_seconds,
            nanos: 0,
        };
        let len = exit::connect_len(&connect);
        let sent = self.mix.send(DATA_BLOCKS, Sends::Twice, len, |writer| {
            exit::put_connect(writer, &connect);
        });
        if opened.is_err() || sent.is_err() {
            return Err(Kind::Internal);
        }
        self.exit = Exit::Connecting(Connecting {
            request,
            since: now.nanos,
            acks: self.counters().cover_acks,
            deadline: now.nanos.saturating_add(EXIT_SILENT),
        });
        Ok(())
    }

    pub fn receive(
        &mut self,
        bytes: &[u8],
        now: Now,
        mut packet: impl FnMut(&[u8]),
    ) -> Result<(), Kind> {
        let _dit = dit::Guard::set();
        let Some(link) = &mut self.link else {
            return Ok(());
        };
        let mix = &mut self.mix;
        let mut replies = Vec::new();
        let received = link.receive(
            bytes,
            &self.identity,
            &mut self.rng,
            |pushed| match pushed {
                Pushed::Ack(ack) => mix.on_ack(ack, now.nanos),
                Pushed::Message(message) => {
                    if let Ok(Delivered::Reply(reply)) = mix.on_message(message, now.nanos) {
                        replies.push(reply);
                    }
                }
            },
        );
        for reply in replies {
            self.on_reply(&reply, now, &mut packet);
        }
        if self.link_open {
            self.link_deadline = now.nanos.saturating_add(self.link_silent);
        }
        if let Err(error) = received {
            self.drop_link(error.into());
            return Err(error.into());
        }
        self.check_link(now);
        Ok(())
    }

    fn on_reply(&mut self, reply: &[u8], now: Now, packet: &mut impl FnMut(&[u8])) {
        let Ok(incoming) = exit::parse(reply, self.stream) else {
            return;
        };
        match incoming {
            Incoming::Packets(bundle) if self.is_connected() => {
                exit::packets(bundle).for_each(packet);
            }
            Incoming::Connected { request, addresses } if self.awaits(request) => {
                self.exit = Exit::Connected;
                self.data_at = now.nanos;
                self.mix.establish();
                self.emit(Event::Connected(addresses));
            }
            Incoming::Refused { request } if self.awaits(request) => {
                self.lose_exit(Kind::ExitUnavailable);
            }
            Incoming::Disconnected => self.lose_exit(Kind::ExitUnavailable),
            Incoming::PolicyRefused(remote) => {
                if let Ok(remote) = remote.parse() {
                    self.emit(Event::PolicyRefused(remote));
                }
            }
            _ => {}
        }
    }

    fn awaits(&self, answered: u64) -> bool {
        match self.exit {
            Exit::Connecting(Connecting { request, .. }) => {
                request == answered || sim_canary!("exit-any-connect-reply")
            }
            Exit::Idle | Exit::Connected => false,
        }
    }

    fn lose_exit(&mut self, kind: Kind) {
        if !matches!(self.exit, Exit::Idle) {
            self.exit = Exit::Idle;
            self.emit(Event::ExitLost(kind));
        }
    }

    pub fn wants_packet(&self) -> bool {
        self.is_connected() && self.mix.queued() < QUEUE_LOW && self.mix.has_room(2)
    }

    pub fn send_packet(&mut self, packet: &[u8], sends: Sends, now: Now) -> bool {
        let _dit = dit::Guard::set();
        let (stream, sequence) = (self.stream, self.sequence);
        let len = exit::data_len(packet.len());
        let sent = self.mix.send(DATA_BLOCKS, sends, len, |writer| {
            exit::put_data(writer, stream, sequence, packet);
        });
        if sent.is_ok() {
            self.sequence = self.sequence.wrapping_add(1);
            self.data_at = now.nanos;
        }
        sent.is_ok()
    }

    fn probe_due(&self) -> u64 {
        self.data_at.saturating_add(QUIET_MAX).max(self.probe_at)
    }

    pub fn take_probe(&mut self, now: Now) -> bool {
        let due = self.is_connected() && self.probe_due() <= now.nanos;
        if due {
            self.probe_at = now.nanos.saturating_add(PROBE_RETRY);
        }
        due && !sim_canary!("exit-left-quiet")
    }

    pub fn next_deadline(&self) -> u64 {
        if self.link_waits() && !self.aged {
            return 0;
        }
        let exit = match self.exit {
            Exit::Idle => u64::MAX,
            Exit::Connecting(Connecting { deadline, .. }) => deadline,
            Exit::Connected => self.probe_due(),
        };
        let room = self.link.as_ref().is_some_and(Link::has_room);
        let mix = if self.link_open && (room || sim_canary!("link-full-stays-due")) {
            self.mix.next_deadline()
        } else {
            u64::MAX
        };
        exit.min(mix).min(self.link_deadline)
    }

    pub fn tick(&mut self, now: Now) {
        let _dit = dit::Guard::set();
        self.check_link(now);
        if self.link_deadline <= now.nanos && !sim_canary!("link-silence-ignored") {
            self.drop_link(Kind::GatewayUnavailable);
        }
        self.check_connecting(now);
        self.mix.expire(now.nanos);
        self.pump(now);
    }

    pub fn round_trip(&self) -> u64 {
        self.mix.round_trip()
    }

    fn check_connecting(&mut self, now: Now) {
        let acks = self.counters().cover_acks;
        let patience = self.round_trip().clamp(EXIT_SILENT, EXIT_WAIT);
        let Exit::Connecting(exit) = &mut self.exit else {
            return;
        };
        let waited = now.nanos.saturating_sub(exit.since);
        let works = acks.saturating_sub(exit.acks) >= EXIT_ACKS
            && !sim_canary!("silent-exit-waits-in-full");
        let hasty = sim_canary!("slow-mixnet-blames-the-exit");
        if waited >= EXIT_WAIT || (waited >= patience && works) || (waited >= EXIT_SILENT && hasty)
        {
            self.lose_exit(Kind::ExitUnavailable);
        } else if waited >= EXIT_SILENT {
            exit.deadline = exit.since.saturating_add(EXIT_WAIT);
        }
    }

    fn pump(&mut self, now: Now) {
        let Some(link) = &mut self.link else {
            return;
        };
        self.mix.settle(now.nanos);
        for _ in 0..PACKETS_PER_PUMP_MAX {
            if !self.link_open || !link.has_room() {
                return;
            }
            let mix = &mut self.mix;
            let sent = link.send_packet(&mut self.rng, |out| mix.poll_packet(now.nanos, out));
            match sent {
                Ok(Some(Ok(true))) => {}
                Ok(None | Some(Ok(false))) => return,
                Ok(Some(Err(_))) => return self.drop_link(Kind::GatewayUnavailable),
                Err(error) => return self.drop_link(error.into()),
            }
        }
    }
}
