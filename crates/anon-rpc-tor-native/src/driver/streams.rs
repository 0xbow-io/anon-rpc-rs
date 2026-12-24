use std::collections::{BTreeMap, VecDeque};
use std::future::Future;
use std::ops::Bound;
use std::pin::Pin;
use std::task::{Context, Poll};

use anon_rpc_tor::client::{Client, RequestId, StreamId, Transport};
use anon_rpc_tor::kind::Kind;
use channel::{mpsc, oneshot};

use super::{Deferred, Driver};
use crate::bounds::{
    CHUNK_BYTES_MAX, CREDITS_QUEUED_MAX, STREAM_BACKLOG_BYTES_MAX, STREAM_CHUNKS_MAX, STREAMS_MAX,
    WRITE_BYTES_MAX,
};
use crate::failure::Failure;
use crate::stream::{Chunk, TorStream};

struct Entry {
    inbound: mpsc::Sender<Chunk>,
    credits: Option<mpsc::Sender<usize>>,
    granted: usize,
    owed: usize,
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

fn send(inbound: &mut mpsc::Sender<Chunk>, chunk: Chunk, cx: &mut Context<'_>) -> Sent {
    let mut slot = Some(chunk);
    match inbound.poll_send(&mut slot, cx) {
        Poll::Ready(Ok(())) => Sent::Delivered,
        Poll::Ready(Err(_)) => Sent::Gone,
        Poll::Pending => slot.map_or(Sent::Delivered, Sent::Full),
    }
}

impl Entry {
    fn keep(&mut self, chunk: Chunk) -> bool {
        if self.overflowed {
            return true;
        }
        let bytes = chunk.len();
        if self.backlog_bytes + bytes > STREAM_BACKLOG_BYTES_MAX {
            self.overflowed = true;
            self.backlog.push_back(Chunk::End(Some(Kind::Internal)));
            return false;
        }
        self.backlog_bytes += bytes;
        match (self.backlog.back_mut(), chunk) {
            (Some(Chunk::Data(last)), Chunk::Data(more))
                if last.len() + more.len() <= CHUNK_BYTES_MAX =>
            {
                last.extend_from_slice(&more);
            }
            (_, chunk) => self.backlog.push_back(chunk),
        }
        true
    }

    fn may_grant(&self, outbox_len_max: usize) -> bool {
        let promised = self.granted.saturating_add(self.owed);
        self.credits.is_some()
            && (self.owed > 0
                || promised == 0
                || promised.saturating_add(WRITE_BYTES_MAX) <= outbox_len_max)
    }

    fn grant(&mut self, room: usize, cx: &mut Context<'_>) -> bool {
        let Some(credits) = &mut self.credits else {
            return false;
        };
        let promised = self.granted.saturating_add(self.owed);
        let more = room.saturating_sub(promised);
        if more >= WRITE_BYTES_MAX || (promised == 0 && more > 0) {
            self.owed += more;
        }
        if self.owed == 0 {
            return false;
        }
        let mut slot = Some(self.owed);
        match credits.poll_send(&mut slot, cx) {
            Poll::Ready(Ok(())) => {
                self.granted += self.owed;
                self.owed = 0;
                true
            }
            Poll::Ready(Err(_)) => {
                self.credits = None;
                false
            }
            Poll::Pending => false,
        }
    }

    fn flush(&mut self, cx: &mut Context<'_>, armed: Option<&'static str>) -> Option<bool> {
        let mut progressed = false;
        for _ in 0..=STREAM_CHUNKS_MAX {
            let Some(chunk) = self.backlog.pop_front() else {
                break;
            };
            let bytes = chunk.len();
            match send(&mut self.inbound, chunk, cx) {
                Sent::Delivered => {
                    assert!(self.backlog_bytes >= bytes);
                    self.backlog_bytes -= bytes;
                    progressed = true;
                }
                Sent::Full(_) if sim_canary!(armed, "stream-full-drops-data") => {
                    self.backlog_bytes -= bytes;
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
        let (credits, credit_rx) = mpsc::channel(CREDITS_QUEUED_MAX);
        let (alive_tx, alive) = oneshot::channel();
        let entry = Entry {
            inbound,
            credits: Some(credits),
            granted: self.outbox_len_max(),
            owed: 0,
            backlog: VecDeque::new(),
            backlog_bytes: 0,
            alive,
            overflowed: false,
        };
        assert!(self.streams.map.insert(stream, entry).is_none());
        let credit = self.outbox_len_max();
        let keeps_writer = sim_canary!(self.armed, "stream-keeps-the-writer");
        let handle = TorStream::new(
            stream,
            open.mailbox,
            chunks,
            credit_rx,
            credit,
            alive_tx,
            keeps_writer,
        );
        if open.reply.send(Ok(handle)).is_err() {
            self.streams.map.remove(&stream);
            self.defer(Deferred::Release(stream));
        }
    }

    fn outbox_len_max(&self) -> usize {
        self.client.as_ref().map_or(0, Client::outbox_len_max)
    }

    fn room(&self, id: StreamId) -> usize {
        if sim_canary!(self.armed, "write-ignores-room") {
            return STREAM_BACKLOG_BYTES_MAX;
        }
        let room = self
            .client
            .as_ref()
            .ok()
            .and_then(|client| client.outbox_room(id));
        room.unwrap_or(0)
    }

    pub(super) fn wrote(&mut self, stream: StreamId, len: usize) {
        if let Some(entry) = self.streams.map.get_mut(&stream) {
            entry.granted = entry.granted.saturating_sub(len);
        }
    }

    pub(super) fn deliver(&mut self, stream: StreamId, chunk: Chunk) {
        let Some(entry) = self.streams.map.get_mut(&stream) else {
            return;
        };
        if matches!(chunk, Chunk::End(_)) {
            entry.credits = None;
        }
        if !entry.keep(chunk) {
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
            let outbox_len_max = self.outbox_len_max();
            let wanted = self
                .streams
                .map
                .get(&id)
                .is_some_and(|entry| entry.may_grant(outbox_len_max));
            let room = if wanted { self.room(id) } else { 0 };
            let Some(entry) = self.streams.map.get_mut(&id) else {
                continue;
            };
            progressed |= entry.grant(room, cx);
            let dropped = Pin::new(&mut entry.alive).poll(cx).is_ready();
            match entry.flush(cx, self.armed) {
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
