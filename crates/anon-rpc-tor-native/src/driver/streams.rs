use std::collections::{BTreeMap, VecDeque};
use std::future::Future;
use std::ops::Bound;
use std::pin::Pin;
use std::task::{Context, Poll};

use anon_rpc_tor::client::{Client, Input, RequestId, StreamId, Transport};
use anon_rpc_tor::kind::Kind;
use channel::{mpsc, oneshot};

use super::{Deferred, Driver};
use crate::bounds::{
    BACKLOG_BYTES_MAX, CHUNK_BYTES_MAX, CREDITS_QUEUED_MAX, STREAM_CHUNKS_MAX, STREAMS_MAX,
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
    held_since: u64,
    alive: oneshot::Receiver<()>,
    paced: bool,
    overflowed: bool,
}

#[derive(Default)]
pub(super) struct Streams {
    map: BTreeMap<StreamId, Entry>,
    backlog_bytes: usize,
    arrivals: u64,
    #[cfg(feature = "sim")]
    ended: Vec<StreamId>,
}

#[derive(Default)]
struct Flushed {
    progressed: bool,
    bytes: usize,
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
    fn keep(&mut self, chunk: Chunk, arrival: u64) -> usize {
        if self.overflowed {
            return 0;
        }
        let bytes = chunk.len();
        if self.backlog_bytes == 0 && bytes > 0 {
            self.held_since = arrival;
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
        bytes
    }

    fn overflow(&mut self) -> usize {
        let dropped = self.backlog_bytes;
        self.backlog.clear();
        self.backlog_bytes = 0;
        self.overflowed = true;
        self.backlog.push_back(Chunk::End(Some(Kind::Internal)));
        dropped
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

    fn flush(&mut self, cx: &mut Context<'_>, armed: Option<&'static str>) -> Option<Flushed> {
        let mut flushed = Flushed::default();
        for _ in 0..=STREAM_CHUNKS_MAX {
            let Some(chunk) = self.backlog.pop_front() else {
                break;
            };
            let bytes = chunk.len();
            match send(&mut self.inbound, chunk, cx) {
                Sent::Delivered => {
                    assert!(self.backlog_bytes >= bytes);
                    self.backlog_bytes -= bytes;
                    flushed.progressed = true;
                    flushed.bytes += bytes;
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
        Some(flushed)
    }
}

impl Streams {
    fn next_after(&self, id: StreamId) -> Option<StreamId> {
        self.map
            .range((Bound::Excluded(id), Bound::Unbounded))
            .next()
            .map(|(next, _)| *next)
    }

    fn remove(&mut self, id: StreamId) {
        if let Some(entry) = self.map.remove(&id) {
            assert!(self.backlog_bytes >= entry.backlog_bytes);
            self.backlog_bytes -= entry.backlog_bytes;
        }
    }

    fn oldest_held(&self) -> Option<StreamId> {
        self.map
            .iter()
            .filter(|(_, entry)| entry.backlog_bytes > 0)
            .min_by_key(|(_, entry)| entry.held_since)
            .map(|(id, _)| *id)
    }

    fn overflow(&mut self, id: StreamId) {
        #[cfg(feature = "sim")]
        if self.ended.len() < STREAMS_MAX {
            self.ended.push(id);
        }
        if let Some(entry) = self.map.get_mut(&id) {
            let dropped = entry.overflow();
            assert!(self.backlog_bytes >= dropped);
            self.backlog_bytes -= dropped;
        }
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
            held_since: 0,
            alive,
            paced: sim_canary!(self.armed, "driver-never-paces"),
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
            self.streams.remove(stream);
            self.defer(Deferred::Release(stream));
        }
    }

    #[cfg(feature = "sim")]
    pub(super) fn backlog(&self) -> (usize, Vec<u32>) {
        let ended = self.streams.ended.iter().map(|id| id.0).collect();
        (self.streams.backlog_bytes, ended)
    }

    fn outbox_len_max(&self) -> usize {
        self.client.as_ref().map_or(0, Client::outbox_len_max)
    }

    fn room(&self, id: StreamId) -> usize {
        if sim_canary!(self.armed, "write-ignores-room") {
            return BACKLOG_BYTES_MAX;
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
        let Some(entry) = self.streams.map.get(&stream) else {
            return;
        };
        if entry.overflowed {
            return;
        }
        if !self.make_room(stream, chunk.len()) {
            self.streams.overflow(stream);
            self.defer(Deferred::Release(stream));
            return;
        }
        self.streams.arrivals += 1;
        let arrival = self.streams.arrivals;
        let Some(entry) = self.streams.map.get_mut(&stream) else {
            return;
        };
        self.streams.backlog_bytes += entry.keep(chunk, arrival);
    }

    fn make_room(&mut self, stream: StreamId, bytes: usize) -> bool {
        if sim_canary!(self.armed, "backlog-ends-newest") {
            return self.streams.backlog_bytes + bytes <= self.backlog_bytes_max;
        }
        // Bound: each pass ends one other stream that holds bytes, and at most STREAMS_MAX exist.
        for _ in 0..STREAMS_MAX {
            if self.streams.backlog_bytes + bytes <= self.backlog_bytes_max {
                return true;
            }
            match self.streams.oldest_held() {
                Some(oldest) if oldest != stream => {
                    self.streams.overflow(oldest);
                    self.defer(Deferred::Release(oldest));
                }
                _ => return false,
            }
        }
        self.streams.backlog_bytes + bytes <= self.backlog_bytes_max
    }

    pub(super) fn poll_streams(&mut self, cx: &mut Context<'_>) -> bool {
        let mut progressed = false;
        let mut cursor = self.streams.map.keys().next().copied();
        for _ in 0..STREAMS_MAX {
            let Some(id) = cursor else {
                break;
            };
            cursor = self.streams.next_after(id);
            progressed |= self.poll_stream(id, cx);
        }
        progressed
    }

    fn poll_stream(&mut self, id: StreamId, cx: &mut Context<'_>) -> bool {
        let outbox_len_max = self.outbox_len_max();
        let wanted = self
            .streams
            .map
            .get(&id)
            .is_some_and(|entry| entry.may_grant(outbox_len_max));
        let room = if wanted { self.room(id) } else { 0 };
        let armed = self.armed;
        let Some(entry) = self.streams.map.get_mut(&id) else {
            return false;
        };
        let ending = matches!(entry.backlog.back(), Some(Chunk::End(_)));
        let progressed = !ending && entry.grant(room, cx);
        let pace = !entry.paced;
        entry.paced = true;
        let dropped = Pin::new(&mut entry.alive).poll(cx).is_ready();
        let held_before = entry.backlog_bytes;
        let flushed = entry.flush(cx, armed);
        if ending {
            entry.credits = None;
        }
        let held_after = entry.backlog_bytes;
        assert!(self.streams.backlog_bytes + held_after >= held_before);
        self.streams.backlog_bytes = self.streams.backlog_bytes + held_after - held_before;
        if pace {
            self.feed(Input::Pace { stream: id });
        }
        match flushed {
            Some(flushed) if !dropped => {
                if flushed.bytes > 0 {
                    let bytes = u64::try_from(flushed.bytes).unwrap_or(u64::MAX);
                    self.feed(Input::Read { stream: id, bytes });
                }
                progressed | flushed.progressed
            }
            _ => {
                self.streams.remove(id);
                self.defer(Deferred::Release(id));
                true
            }
        }
    }
}
