use std::task::{Context, Poll};

use anon_rpc_tor_sim::relay::{Link, Network};
use poll_loop::ByteStream;
use poll_loop::sim::SimListener;

const PASSES_MAX: u32 = 256;
const READ_BYTES: usize = 16 * 1024;
const READS_PER_LINK_MAX: u32 = 64;

struct Served {
    stream: Box<dyn ByteStream>,
    link: Link,
    out_at: usize,
    open: bool,
}

pub struct Relays {
    pub net: Network,
    listeners: Vec<(usize, SimListener)>,
    links: Vec<Served>,
    buf: Vec<u8>,
}

impl Relays {
    pub fn new(net: Network, listeners: Vec<(usize, SimListener)>) -> Relays {
        Relays {
            net,
            listeners,
            links: Vec::new(),
            buf: vec![0; READ_BYTES],
        }
    }

    pub fn poll(&mut self, cx: &mut Context<'_>) {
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

    fn accept(&mut self, cx: &mut Context<'_>) -> bool {
        let mut moved = false;
        for (relay, listener) in &self.listeners {
            // Bound: each accept takes one connection the driver dialed, and it dials at most CONNS_MAX.
            while let Poll::Ready(Ok(stream)) = listener.poll_accept(cx) {
                self.links.push(Served {
                    stream,
                    link: Link::new(*relay),
                    out_at: 0,
                    open: true,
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
                        break;
                    }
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
