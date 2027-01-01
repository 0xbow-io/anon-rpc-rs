use std::collections::BTreeMap;
use std::net::SocketAddr;
use std::pin::Pin;
use std::task::{Context, Poll};

use anon_rpc_nym::kind::Kind;
use channel::{mpsc, oneshot};
use tcpip::{Stack, StreamId, StreamState};

use super::{Actor, now};
use crate::bounds::{
    CHUNK_BYTES_MAX, CHUNKS_PER_PASS_MAX, COMMANDS_PER_PASS_MAX, CREDITS_QUEUED_MAX,
    STREAM_CHUNKS_MAX, STREAMS_MAX, WRITE_BYTES_MAX,
};
use crate::failure::Failure;
use crate::stream::{Chunk, Ends, FromStream, NymStream, StreamKey};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Stage {
    Dialing,
    Open,
    Ended,
}

struct Stream {
    id: StreamId,
    remote: SocketAddr,
    inbound: mpsc::Sender<Chunk>,
    credits: mpsc::Sender<usize>,
    alive: oneshot::Receiver<()>,
    parked: Option<Chunk>,
    unsent: Vec<u8>,
    unsent_at: usize,
    owed: usize,
    stage: Stage,
    finishing: bool,
    refused: Option<Kind>,
    rested_ms: Option<u64>,
}

#[derive(Default)]
pub(super) struct Streams {
    open: BTreeMap<StreamKey, Stream>,
    next: u64,
}

fn failed(state: StreamState) -> Option<Kind> {
    match state {
        StreamState::Connecting
        | StreamState::Open
        | StreamState::PeerClosed
        | StreamState::Closed => None,
        StreamState::Refused => Some(Kind::RemoteConnectionRefused),
        StreamState::Reset => Some(Kind::RemoteStreamReset),
        StreamState::Unreachable(_) => Some(Kind::RemoteHostNotFound),
        StreamState::TimedOut { .. } => Some(Kind::StreamTimeout),
        StreamState::AddressChanged => Some(Kind::ExitUnavailable),
    }
}

impl Stream {
    fn release(&self, kind: Option<Kind>) {
        let idle = self.rested_ms.is_some() && !sim_canary!("released-stream-reads-as-ended");
        let last = if idle {
            Chunk::Released
        } else {
            Chunk::End(kind)
        };
        let _ = self.inbound.try_send(&mut Some(last));
    }

    fn push(&mut self, stack: &mut Stack) -> bool {
        let rest = self.unsent.get(self.unsent_at..).unwrap_or_default();
        let sent = if rest.is_empty() {
            0
        } else {
            stack.send(self.id, rest).unwrap_or(0)
        };
        self.unsent_at += sent;
        self.owed += sent;
        if self.unsent_at == self.unsent.len() {
            self.unsent.clear();
            self.unsent_at = 0;
            if self.finishing {
                self.finishing = stack.finish(self.id).is_err();
            }
        }
        if self.owed > 0 && self.credits.try_send(&mut Some(self.owed)).is_ready() {
            self.owed = 0;
        }
        sent > 0
    }

    fn next_chunk(&mut self, stack: &mut Stack) -> Option<Chunk> {
        let state = stack.stream_state(self.id).unwrap_or(StreamState::Reset);
        if let Some(kind) = self.refused {
            self.stage = Stage::Ended;
            return Some(Chunk::End(Some(kind)));
        }
        if state == StreamState::Connecting {
            return None;
        }
        if self.stage == Stage::Dialing && failed(state).is_none() {
            self.stage = Stage::Open;
            return Some(Chunk::Connected);
        }
        let bytes = self.take(stack);
        if !bytes.is_empty() {
            return Some(Chunk::Data(bytes));
        }
        if state == StreamState::Open {
            return None;
        }
        self.stage = Stage::Ended;
        Some(Chunk::End(failed(state)))
    }

    fn take(&self, stack: &mut Stack) -> Vec<u8> {
        let mut bytes = Vec::new();
        // Bound: each pass takes at least one byte of at most CHUNK_BYTES_MAX.
        while bytes.len() < CHUNK_BYTES_MAX {
            let held = stack.recv(self.id).unwrap_or_default();
            let room = held.len().min(CHUNK_BYTES_MAX - bytes.len());
            let Some(held) = held.get(..room).filter(|held| !held.is_empty()) else {
                break;
            };
            bytes.extend_from_slice(held);
            let _ = stack.consume(self.id, room);
        }
        bytes
    }

    fn poll_inbound(&mut self, stack: &mut Stack, cx: &mut Context<'_>) -> bool {
        let mut progressed = false;
        for _ in 0..CHUNKS_PER_PASS_MAX {
            if self.parked.is_none() && self.stage != Stage::Ended {
                self.parked = self.next_chunk(stack);
            }
            if self.parked.is_none() || self.inbound.poll_send(&mut self.parked, cx).is_pending() {
                break;
            }
            self.parked = None;
            progressed = true;
        }
        progressed
    }

    fn poll_dropped(&mut self, cx: &mut Context<'_>) -> bool {
        Pin::new(&mut self.alive).poll(cx).is_ready()
    }
}

impl Streams {
    pub(super) fn is_serving(&self) -> bool {
        self.open.values().any(|stream| stream.rested_ms.is_none())
    }

    fn end_longest_resting(&mut self, stack: &mut Stack) {
        let resting = self.open.iter();
        let resting = resting.filter_map(|(key, stream)| Some((stream.rested_ms?, *key)));
        if let Some((_, key)) = resting.min()
            && let Some(stream) = self.open.remove(&key)
        {
            stream.release(None);
            let _ = stack.reset(stream.id);
        }
    }

    pub(super) fn end_all(&mut self, kind: Option<Kind>) {
        for (_, stream) in std::mem::take(&mut self.open) {
            if stream.stage != Stage::Ended {
                stream.release(kind);
            }
        }
    }

    pub(super) fn refuse(&mut self, remote: SocketAddr) {
        for stream in self.open.values_mut() {
            if stream.remote == remote && stream.stage == Stage::Dialing {
                stream.refused = Some(Kind::ExitRefused);
            }
        }
    }
}

impl Actor {
    pub(super) fn open_stream(&mut self, remote: SocketAddr) -> Result<NymStream, Failure> {
        let Some(stack) = &mut self.stack else {
            let detail = "the exit was lost and another is being opened";
            return Err(Failure::nym(Kind::ExitUnavailable, detail));
        };
        if self.streams.open.len() >= STREAMS_MAX {
            self.streams.end_longest_resting(stack);
        }
        if self.streams.open.len() >= STREAMS_MAX {
            return Err(Failure::Full("open streams"));
        }
        let id = stack.connect(remote, now(&*self.net).nanos).map_err(|_| {
            Failure::nym(Kind::InvalidStreamTarget, format!("cannot dial {remote}"))
        })?;
        let key = StreamKey(self.streams.next);
        self.streams.next = self.streams.next.wrapping_add(1);
        let (inbound, inbound_out) = mpsc::channel(STREAM_CHUNKS_MAX);
        let (credits, credits_out) = mpsc::channel(CREDITS_QUEUED_MAX);
        let (alive_in, alive) = oneshot::channel();
        let stream = Stream {
            id,
            remote,
            inbound,
            credits,
            alive,
            parked: None,
            unsent: Vec::new(),
            unsent_at: 0,
            owed: 0,
            stage: Stage::Dialing,
            finishing: false,
            refused: None,
            rested_ms: None,
        };
        self.streams.open.insert(key, stream);
        let ends = Ends {
            mailbox: self.to_self.clone(),
            inbound: inbound_out,
            credits: credits_out,
            credit: WRITE_BYTES_MAX,
            _alive: alive_in,
        };
        Ok(NymStream::new(key, ends))
    }

    pub(super) fn poll_streams(&mut self, cx: &mut Context<'_>) -> bool {
        let mut progressed = false;
        for _ in 0..COMMANDS_PER_PASS_MAX {
            let Poll::Ready(Some(command)) = self.from_streams.poll_recv(cx) else {
                break;
            };
            progressed = true;
            match command {
                FromStream::Write { stream, bytes } => {
                    if let Some(stream) = self.streams.open.get_mut(&stream) {
                        stream.unsent.extend_from_slice(&bytes);
                        stream.rested_ms = None;
                    }
                }
                FromStream::Rest { stream } => {
                    if let Some(stream) = self.streams.open.get_mut(&stream)
                        && !sim_canary!("resting-stream-stays-busy")
                    {
                        stream.rested_ms = Some(self.net.now_ms());
                    }
                }
                FromStream::Shutdown { stream } => {
                    if let Some(stream) = self.streams.open.get_mut(&stream) {
                        stream.finishing = true;
                    }
                }
            }
        }
        let Some(stack) = &mut self.stack else {
            return progressed;
        };
        self.streams.open.retain(|_, stream| {
            progressed |= stream.push(stack);
            progressed |= stream.poll_inbound(stack, cx);
            let dropped = stream.poll_dropped(cx);
            if dropped {
                let clean = stream.stage == Stage::Ended && stream.unsent.is_empty();
                let _ = if clean {
                    stack.close(stream.id)
                } else {
                    stack.reset(stream.id)
                };
            }
            !dropped
        });
        progressed
    }
}
