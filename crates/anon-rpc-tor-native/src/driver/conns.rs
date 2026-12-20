use std::net::SocketAddr;
use std::task::{Context, Poll};

use anon_rpc_tor::client::{ConnId, Input, Transport};
use poll_loop::{BoxFuture, ByteStream, NetError};

use super::{Deferred, Driver};
use crate::bounds::{CONN_OUT_BYTES_MAX, CONNECT_MS_MAX, CONNS_MAX, READS_PER_CONN_MAX};

const WRITES_PER_CONN_MAX: u32 = 64;

type Deadline = Option<BoxFuture<Result<(), NetError>>>;

pub(super) struct Conn {
    stream: Box<dyn ByteStream>,
    out: Vec<u8>,
    out_at: usize,
    started_ms: u64,
    deadline: Deadline,
}

struct Dial {
    conn: ConnId,
    started_ms: u64,
    future: BoxFuture<Result<Box<dyn ByteStream>, NetError>>,
    deadline: Deadline,
}

fn expired(deadline: &mut Deadline, cx: &mut Context<'_>) -> Poll<Result<(), NetError>> {
    match deadline.as_mut() {
        Some(sleep) => sleep.as_mut().poll(cx),
        None => Poll::Pending,
    }
}

impl Dial {
    fn poll(&mut self, cx: &mut Context<'_>) -> Poll<Result<Box<dyn ByteStream>, NetError>> {
        if let Poll::Ready(dialed) = self.future.as_mut().poll(cx) {
            return Poll::Ready(dialed);
        }
        match expired(&mut self.deadline, cx) {
            Poll::Pending => Poll::Pending,
            Poll::Ready(Ok(())) => Poll::Ready(Err(NetError::Timeout)),
            Poll::Ready(Err(error)) => Poll::Ready(Err(error)),
        }
    }
}

#[derive(Default)]
struct Live {
    ids: Vec<ConnId>,
    conns: Vec<Conn>,
}

impl Live {
    fn len(&self) -> usize {
        assert_eq!(self.ids.len(), self.conns.len());
        self.ids.len()
    }

    fn at(&self, id: ConnId) -> Option<usize> {
        self.ids.iter().position(|kept| *kept == id)
    }

    fn get_mut(&mut self, id: ConnId) -> Option<&mut Conn> {
        let at = self.at(id)?;
        self.conns.get_mut(at)
    }

    fn insert(&mut self, id: ConnId, conn: Conn) {
        assert!(self.at(id).is_none(), "a socket id is fresh");
        let at = self.ids.partition_point(|kept| *kept < id);
        self.ids.insert(at, id);
        self.conns.insert(at, conn);
    }

    fn remove(&mut self, id: ConnId) {
        if let Some(at) = self.at(id) {
            self.ids.remove(at);
            drop(self.conns.remove(at));
        }
    }

    fn first(&self) -> Option<ConnId> {
        self.ids.first().copied()
    }

    fn next_after(&self, id: ConnId) -> Option<ConnId> {
        self.ids.iter().copied().find(|kept| *kept > id)
    }
}

#[derive(Default)]
pub(super) struct Conns {
    live: Live,
    dialing: Vec<Dial>,
}

impl Conns {
    fn count(&self) -> usize {
        self.live.len() + self.dialing.len()
    }
}

enum Flushed {
    Idle,
    Wrote,
    Lost(String),
}

impl Conn {
    fn flush(&mut self, cx: &mut Context<'_>) -> Flushed {
        let mut flushed = Flushed::Idle;
        for _ in 0..WRITES_PER_CONN_MAX {
            let Some(rest) = self.out.get(self.out_at..).filter(|rest| !rest.is_empty()) else {
                break;
            };
            match self.stream.poll_write(cx, rest) {
                Poll::Ready(Ok(0)) => return Flushed::Lost(String::from("write refused")),
                Poll::Ready(Err(error)) => return Flushed::Lost(error.to_string()),
                Poll::Ready(Ok(written)) => {
                    assert!(written <= rest.len());
                    self.out_at += written;
                    flushed = Flushed::Wrote;
                }
                Poll::Pending => break,
            }
        }
        if self.out_at == self.out.len() {
            self.out.clear();
            self.out_at = 0;
        } else if self.out_at > self.out.len() / 2 {
            self.out.drain(..self.out_at);
            self.out_at = 0;
        }
        flushed
    }

    fn queued(&self) -> usize {
        assert!(self.out_at <= self.out.len());
        self.out.len() - self.out_at
    }
}

impl<T: Transport> Driver<T> {
    pub(super) fn dial(&mut self, conn: ConnId, address: SocketAddr) {
        if self.conns.count() >= CONNS_MAX {
            self.defer(Deferred::ConnectFailed(conn));
            return;
        }
        let started_ms = self.net.now_ms();
        let future = self.net.connect(address);
        let deadline = (!sim_canary!(self.armed, "ignore-connect-deadline"))
            .then(|| self.net.sleep_until_ms(started_ms + CONNECT_MS_MAX));
        self.conns.dialing.push(Dial {
            conn,
            started_ms,
            future,
            deadline,
        });
        assert!(self.conns.count() <= CONNS_MAX);
    }

    pub(super) fn send(&mut self, conn: ConnId, bytes: Vec<u8>) {
        let Some(live) = self.conns.live.get_mut(conn) else {
            return;
        };
        if live.queued() + bytes.len() > CONN_OUT_BYTES_MAX {
            self.conns.live.remove(conn);
            let now_ms = self.net.now_ms();
            self.span("net", "closed", now_ms, "send queue full");
            self.defer(Deferred::ConnLost(conn));
            return;
        }
        if live.out.is_empty() {
            live.out = bytes;
        } else {
            live.out.extend_from_slice(&bytes);
        }
    }

    pub(super) fn linked(&mut self, conn: ConnId) {
        if let Some(live) = self.conns.live.get_mut(conn) {
            live.deadline = None;
        }
    }

    pub(super) fn close(&mut self, conn: ConnId) {
        self.conns.live.remove(conn);
        self.conns.dialing.retain(|dial| dial.conn != conn);
    }

    pub(super) fn poll_dialing(&mut self, cx: &mut Context<'_>) -> bool {
        let mut progressed = false;
        let mut index = 0;
        for _ in 0..=CONNS_MAX {
            let Some(dial) = self.conns.dialing.get_mut(index) else {
                break;
            };
            let Poll::Ready(dialed) = dial.poll(cx) else {
                index += 1;
                continue;
            };
            let dial = self.conns.dialing.remove(index);
            progressed = true;
            self.dialed(dial, dialed);
        }
        progressed
    }

    fn dialed(&mut self, dial: Dial, dialed: Result<Box<dyn ByteStream>, NetError>) {
        let Dial {
            conn,
            started_ms,
            deadline,
            ..
        } = dial;
        match dialed {
            Ok(stream) => {
                self.span("net", "connect", started_ms, "");
                let live = Conn {
                    stream,
                    out: Vec::new(),
                    out_at: 0,
                    started_ms,
                    deadline: deadline
                        .filter(|_| !sim_canary!(self.armed, "ignore-handshake-deadline")),
                };
                self.conns.live.insert(conn, live);
                self.feed(Input::Connected { conn });
            }
            Err(error) => {
                self.span("net", "connect-failed", started_ms, &error.to_string());
                self.feed(Input::ConnectFailed { conn });
            }
        }
    }

    pub(super) fn poll_conns(&mut self, cx: &mut Context<'_>) -> bool {
        let mut progressed = false;
        let mut cursor = self.conns.live.first();
        for _ in 0..CONNS_MAX {
            let Some(id) = cursor else {
                break;
            };
            progressed |= self.poll_conn(cx, id);
            cursor = self.conns.live.next_after(id);
        }
        progressed
    }

    fn poll_conn(&mut self, cx: &mut Context<'_>, id: ConnId) -> bool {
        let Some(live) = self.conns.live.get_mut(id) else {
            return false;
        };
        if expired(&mut live.deadline, cx).is_ready() {
            let started_ms = live.started_ms;
            self.conns.live.remove(id);
            self.span("net", "handshake-timeout", started_ms, "");
            self.feed(Input::Closed { conn: id });
            return true;
        }
        let mut progressed = match live.flush(cx) {
            Flushed::Idle => false,
            Flushed::Wrote => true,
            Flushed::Lost(why) => return self.lost(id, &why),
        };
        for _ in 0..READS_PER_CONN_MAX {
            let Some(live) = self.conns.live.get_mut(id) else {
                return progressed;
            };
            match live.stream.poll_read(cx, &mut self.read_buf) {
                Poll::Pending => return progressed,
                Poll::Ready(Ok(0)) => return self.lost(id, "end of stream"),
                Poll::Ready(Err(error)) => return self.lost(id, &error.to_string()),
                Poll::Ready(Ok(read)) => {
                    let buf = std::mem::take(&mut self.read_buf);
                    let bytes = buf.get(..read).unwrap_or_default();
                    self.feed(Input::Received { conn: id, bytes });
                    self.read_buf = buf;
                    progressed = true;
                }
            }
        }
        progressed
    }

    fn lost(&mut self, id: ConnId, why: &str) -> bool {
        self.conns.live.remove(id);
        let now_ms = self.net.now_ms();
        self.span("net", "closed", now_ms, why);
        self.feed(Input::Closed { conn: id });
        true
    }
}
