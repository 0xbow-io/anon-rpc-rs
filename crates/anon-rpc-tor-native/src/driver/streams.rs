use std::collections::{BTreeMap, VecDeque};
use std::future::Future;
use std::ops::Bound;
use std::pin::Pin;
use std::task::{Context, Poll};

use anon_rpc_tor::client::{RequestId, StreamId, Transport};
use anon_rpc_tor::kind::Kind;
use channel::{mpsc, oneshot};

use super::{Deferred, Driver};
use crate::bounds::{STREAM_BACKLOG_BYTES_MAX, STREAM_CHUNKS_MAX, STREAMS_MAX};
use crate::failure::Failure;
use crate::stream::{Chunk, TorStream};

struct Entry {
    inbound: mpsc::Sender<Chunk>,
    backlog: VecDeque<Chunk>,
    backlog_bytes: usize,
    alive: oneshot::Receiver<()>,
    overflowed: bool,
}

#[derive(Default)]
pub(super) struct Streams {
    map: BTreeMap<StreamId, Entry>,
}

enum Sent {
    Delivered,
    Full(Chunk),
    Gone,
}

fn send(inbound: &mpsc::Sender<Chunk>, chunk: Chunk, cx: &mut Context<'_>) -> Sent {
    let mut slot = Some(chunk);
    match inbound.poll_send(&mut slot, cx) {
        Poll::Ready(Ok(())) => Sent::Delivered,
        Poll::Ready(Err(_)) => Sent::Gone,
        Poll::Pending => slot.map_or(Sent::Delivered, Sent::Full),
    }
}

impl Entry {
    fn deliver(&mut self, chunk: Chunk, cx: &mut Context<'_>, armed: Option<&'static str>) -> bool {
        if self.overflowed {
            return true;
        }
        if self.backlog.is_empty() {
            match send(&self.inbound, chunk, cx) {
                Sent::Delivered => return true,
                Sent::Gone => return false,
                Sent::Full(_) if sim_canary!(armed, "stream-full-drops-data") => return true,
                Sent::Full(chunk) => return self.keep(chunk),
            }
        }
        self.keep(chunk)
    }

    fn keep(&mut self, chunk: Chunk) -> bool {
        let bytes = chunk.len();
        if self.backlog_bytes + bytes > STREAM_BACKLOG_BYTES_MAX {
            self.overflowed = true;
            self.backlog.push_back(Chunk::End(Some(Kind::Internal)));
            return false;
        }
        self.backlog_bytes += bytes;
        self.backlog.push_back(chunk);
        true
    }

    fn flush(&mut self, cx: &mut Context<'_>) -> Option<bool> {
        let mut progressed = false;
        for _ in 0..=STREAM_CHUNKS_MAX {
            let Some(chunk) = self.backlog.pop_front() else {
                break;
            };
            let bytes = chunk.len();
            match send(&self.inbound, chunk, cx) {
                Sent::Delivered => {
                    assert!(self.backlog_bytes >= bytes);
                    self.backlog_bytes -= bytes;
                    progressed = true;
                }
                Sent::Full(chunk) => {
                    self.backlog.push_front(chunk);
                    break;
                }
                Sent::Gone => return None,
            }
        }
        Some(progressed)
    }
}

impl Streams {
    fn next_after(&self, id: StreamId) -> Option<StreamId> {
        self.map
            .range((Bound::Excluded(id), Bound::Unbounded))
            .next()
            .map(|(next, _)| *next)
    }
}

impl<T: Transport> Driver<T> {
    pub(super) fn opened(&mut self, request: RequestId, stream: StreamId) {
        let Some(open) = self.opens.remove(&request) else {
            self.defer(Deferred::Release(stream));
            return;
        };
        if self.streams.map.len() >= STREAMS_MAX {
            drop(open.reply.send(Err(Failure::Full("streams"))));
            self.defer(Deferred::Release(stream));
            return;
        }
        let (inbound, chunks) = mpsc::channel(STREAM_CHUNKS_MAX);
        let (alive_tx, alive) = oneshot::channel();
        let entry = Entry {
            inbound,
            backlog: VecDeque::new(),
            backlog_bytes: 0,
            alive,
            overflowed: false,
        };
        assert!(self.streams.map.insert(stream, entry).is_none());
        let handle = TorStream::new(stream, open.mailbox, chunks, alive_tx);
        if open.reply.send(Ok(handle)).is_err() {
            self.streams.map.remove(&stream);
            self.defer(Deferred::Release(stream));
        }
    }

    pub(super) fn deliver(&mut self, cx: &mut Context<'_>, stream: StreamId, chunk: Chunk) {
        let armed = self.armed;
        let Some(entry) = self.streams.map.get_mut(&stream) else {
            return;
        };
        if !entry.deliver(chunk, cx, armed) {
            if !entry.overflowed {
                self.streams.map.remove(&stream);
            }
            self.defer(Deferred::Release(stream));
        }
    }

    pub(super) fn poll_streams(&mut self, cx: &mut Context<'_>) -> bool {
        let mut progressed = false;
        let mut cursor = self.streams.map.keys().next().copied();
        for _ in 0..STREAMS_MAX {
            let Some(id) = cursor else {
                break;
            };
            cursor = self.streams.next_after(id);
            let Some(entry) = self.streams.map.get_mut(&id) else {
                continue;
            };
            let dropped = Pin::new(&mut entry.alive).poll(cx).is_ready();
            match entry.flush(cx) {
                Some(flushed) if !dropped => progressed |= flushed,
                _ => {
                    self.streams.map.remove(&id);
                    self.defer(Deferred::Release(id));
                    progressed = true;
                }
            }
        }
        progressed
    }
}
