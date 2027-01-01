use std::future::Future;
use std::net::SocketAddr;
use std::pin::Pin;
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll};

use anon_rpc_nym::rng::Drbg;
use anon_rpc_nym_sim::gateway::{Gateway, Heard};
use anon_rpc_nym_sim::mixnet::{GATEWAYS, MS, Mixnet, gateway_host};
use poll_loop::sim::{SimListener, World};
use poll_loop::{BoxFuture, ByteStream, Net, NetError};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Gate {
    Works,
    Loses,
    HangsUp,
}

pub struct Session {
    pub gateway: usize,
    gate: Gate,
    pub model: Gateway,
    pub open: bool,
    pub began_ms: u64,
    pub mixed_ms: Option<u64>,
    stream: Option<Box<dyn ByteStream>>,
    out: Vec<u8>,
}

pub struct Host {
    pub mixnet: Mixnet,
    pub sessions: Vec<Session>,
    pub gates: [Gate; GATEWAYS],
    listeners: Vec<(usize, SimListener)>,
    rng: Drbg,
    net: Arc<dyn Net>,
    timer: Option<(u64, BoxFuture<Result<(), NetError>>)>,
}

pub fn gateway_address(index: usize) -> SocketAddr {
    let host = u8::try_from(index + 1).expect("a few gateways");
    SocketAddr::from(([203, 0, 113, host], 9000))
}

impl Host {
    pub fn start(
        world: &World,
        mixnet: Mixnet,
        rng: &mut Drbg,
        down: &[usize],
    ) -> Arc<Mutex<Host>> {
        let mut listeners = Vec::new();
        for index in 0..GATEWAYS {
            let address = gateway_address(index);
            world
                .name(&gateway_host(index), &[address.ip()])
                .expect("a free name");
            if !down.contains(&index) {
                listeners.push((index, world.listen(address).expect("a free address")));
            }
        }
        let host = Arc::new(Mutex::new(Host {
            mixnet,
            sessions: Vec::new(),
            gates: [Gate::Works; GATEWAYS],
            listeners,
            rng: Drbg::new(&rng.array()),
            net: world.net(),
            timer: None,
        }));
        let task = Turning(Arc::clone(&host));
        world.net().spawn_host(Box::pin(task)).expect("a host task");
        host
    }

    pub fn open_sessions(&self) -> usize {
        self.sessions.iter().filter(|session| session.open).count()
    }

    fn turn(&mut self, cx: &mut Context<'_>) -> bool {
        let now = self.net.now_ms() * MS;
        let mut progressed = false;
        for (gateway, listener) in &self.listeners {
            while let Poll::Ready(Ok(stream)) = listener.poll_accept(cx) {
                progressed = true;
                let seed = self.mixnet.gateway_seeds[*gateway];
                self.sessions.push(Session {
                    gateway: *gateway,
                    gate: self.gates[*gateway],
                    model: Gateway::new(&seed, &mut self.rng),
                    open: true,
                    began_ms: now / MS,
                    mixed_ms: None,
                    stream: Some(stream),
                    out: Vec::new(),
                });
            }
        }
        for session in self.sessions.iter_mut().filter(|session| session.open) {
            progressed |= session.read(&mut self.mixnet, now, cx);
        }
        for delivery in self.mixnet.advance(now) {
            let mut sessions = self.sessions.iter_mut();
            let home = sessions.find(|session| {
                session.open
                    && session.gateway == delivery.gateway
                    && session.model.client == Some(delivery.client)
            });
            if let Some(session) = home {
                session.model.push(&delivery.payload);
            }
        }
        for session in self.sessions.iter_mut().filter(|session| session.open) {
            progressed |= session.write(cx);
        }
        progressed
    }

    fn poll_timer(&mut self, cx: &mut Context<'_>) -> bool {
        let next = self.mixnet.next_at();
        if next == u64::MAX {
            return false;
        }
        let due = next.div_ceil(MS).max(self.net.now_ms() + 1);
        if self.timer.as_ref().is_none_or(|(at, _)| *at != due) {
            self.timer = Some((due, self.net.sleep_until_ms(due)));
        }
        let Some((_, timer)) = &mut self.timer else {
            return false;
        };
        let fired = timer.as_mut().poll(cx).is_ready();
        if fired {
            self.timer = None;
        }
        fired
    }
}

impl Session {
    fn read(&mut self, mixnet: &mut Mixnet, now: u64, cx: &mut Context<'_>) -> bool {
        let mut buf = [0u8; 16 * 1024];
        let mut progressed = false;
        while let Some(stream) = &mut self.stream {
            let Poll::Ready(read) = stream.poll_read(cx, &mut buf) else {
                break;
            };
            progressed = true;
            let read = read.unwrap_or(0);
            if read == 0 {
                self.open = false;
                break;
            }
            for Heard::Packet(packet) in self.model.receive(&buf[..read]) {
                self.mixed_ms.get_or_insert(now / MS);
                match self.gate {
                    Gate::Works => mixnet.accept(&packet, now),
                    Gate::Loses => {}
                    Gate::HangsUp => self.open = false,
                }
            }
            if !self.open {
                self.stream = None;
            }
        }
        progressed
    }

    fn write(&mut self, cx: &mut Context<'_>) -> bool {
        self.out.append(&mut self.model.output);
        let mut progressed = false;
        while !self.out.is_empty() {
            let Some(stream) = &mut self.stream else {
                break;
            };
            let Poll::Ready(wrote) = stream.poll_write(cx, &self.out) else {
                break;
            };
            let Ok(wrote) = wrote else {
                self.open = false;
                break;
            };
            progressed = true;
            self.out.drain(..wrote);
        }
        progressed
    }
}

struct Turning(Arc<Mutex<Host>>);

impl Future for Turning {
    type Output = ();

    fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<()> {
        let mut host = self.0.lock().expect("one task turns the host");
        while host.turn(cx) || host.poll_timer(cx) {}
        Poll::Pending
    }
}
