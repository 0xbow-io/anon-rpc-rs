use std::sync::Arc;
use std::task::{Context, Poll};

use anon_rpc_tor_sim::dirauth::Docs;
use anon_rpc_tor_sim::relay::{Link, Network};
use anon_rpc_tor_sim::world::NOW_S;
use poll_loop::sim::SimListener;
use poll_loop::{ByteStream, Net};

const PASSES_MAX: u32 = 256;
const READ_BYTES: usize = 16 * 1024;
const READS_PER_LINK_MAX: u32 = 64;

struct Served {
    stream: Box<dyn ByteStream>,
    link: Link,
    out_at: usize,
    open: bool,
    muted: Option<usize>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MutedLink {
    pub accepted_ms: u64,
    pub closed_ms: Option<u64>,
}

const POLLED_PAD_SLACK_MS: u64 = 500;

pub struct Relays {
    pub net: Network,
    pub muted_links: Vec<MutedLink>,
    clock: Arc<dyn Net>,
    muted: Option<usize>,
    listeners: Vec<(usize, SimListener)>,
    links: Vec<Served>,
    buf: Vec<u8>,
    refreshed: Option<(u64, Docs)>,
}

impl Relays {
    pub fn new(
        net: Network,
        listeners: Vec<(usize, SimListener)>,
        clock: Arc<dyn Net>,
        muted: Option<usize>,
    ) -> Relays {
        let mut net = net;
        net.pad_slack_ms = POLLED_PAD_SLACK_MS;
        Relays {
            net,
            muted_links: Vec::new(),
            clock,
            muted,
            listeners,
            links: Vec::new(),
            buf: vec![0; READ_BYTES],
            refreshed: None,
        }
    }

    pub fn refresh_at(&mut self, at_s: u64, docs: Docs) {
        self.refreshed = Some((at_s, docs));
    }

    pub fn poll(&mut self, cx: &mut Context<'_>) {
        self.net.now_ms = self.clock.now_ms();
        self.net.now_s = NOW_S + self.net.now_ms / 1_000;
        let due = self
            .refreshed
            .as_ref()
            .is_some_and(|(at_s, _)| self.net.now_s >= *at_s);
        if due && let Some((_, docs)) = self.refreshed.take() {
            self.net.dir.docs = docs;
        }
        for _ in 0..PASSES_MAX {
            let mut moved = self.accept(cx);
            moved |= self.read(cx);
            moved |= self.serve();
            moved |= self.write(cx);
            self.links.retain(|served| served.open);
            if !moved {
                return;
            }
        }
        cx.waker().wake_by_ref();
    }

    pub fn judge_silence(&mut self) {
        self.net.now_ms = self.clock.now_ms();
        for served in &self.links {
            self.net.judge_silence(&served.link);
        }
    }

    pub fn cut_all(&mut self) {
        self.links.clear();
    }

    fn accept(&mut self, cx: &mut Context<'_>) -> bool {
        let mut moved = false;
        for (relay, listener) in &self.listeners {
            // Bound: each accept takes one connection the driver dialed, and it dials at most CONNS_MAX.
            while let Poll::Ready(Ok(stream)) = listener.poll_accept(cx) {
                let muted = (Some(*relay) == self.muted).then(|| {
                    self.muted_links.push(MutedLink {
                        accepted_ms: self.clock.now_ms(),
                        closed_ms: None,
                    });
                    self.muted_links.len() - 1
                });
                self.links.push(Served {
                    stream,
                    link: Link::new(*relay),
                    out_at: 0,
                    open: true,
                    muted,
                });
                moved = true;
            }
        }
        moved
    }

    fn read(&mut self, cx: &mut Context<'_>) -> bool {
        let mut moved = false;
        for served in &mut self.links {
            for _ in 0..READS_PER_LINK_MAX {
                match served.stream.poll_read(cx, &mut self.buf) {
                    Poll::Ready(Ok(0) | Err(_)) => {
                        served.open = false;
                        if let Some(at) = served.muted {
                            self.muted_links[at].closed_ms = Some(self.clock.now_ms());
                        }
                        break;
                    }
                    Poll::Ready(Ok(_)) if served.muted.is_some() => {}
                    Poll::Ready(Ok(read)) => {
                        served.link.from_client.extend_from_slice(&self.buf[..read]);
                        moved = true;
                    }
                    Poll::Pending => break,
                }
            }
        }
        moved
    }

    fn serve(&mut self) -> bool {
        let mut moved = false;
        for _ in 0..PASSES_MAX {
            let mut changed = false;
            for served in self.links.iter_mut().filter(|served| served.open) {
                let before = (served.link.from_client.len(), served.link.to_client.len());
                self.net.serve(&mut served.link);
                changed |= before != (served.link.from_client.len(), served.link.to_client.len());
            }
            if !changed {
                break;
            }
            moved = true;
        }
        moved
    }

    fn write(&mut self, cx: &mut Context<'_>) -> bool {
        let mut moved = false;
        for served in self.links.iter_mut().filter(|served| served.open) {
            // Bound: each turn writes at least one byte of a finite buffer or stops.
            while served.out_at < served.link.to_client.len() {
                match served
                    .stream
                    .poll_write(cx, &served.link.to_client[served.out_at..])
                {
                    Poll::Ready(Ok(written)) if written > 0 => {
                        served.out_at += written;
                        moved = true;
                    }
                    Poll::Pending => break,
                    Poll::Ready(_) => {
                        served.open = false;
                        break;
                    }
                }
            }
            served.link.to_client.drain(..served.out_at);
            served.out_at = 0;
        }
        moved
    }
}
