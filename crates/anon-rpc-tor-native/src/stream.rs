use std::task::{Context, Poll, Waker};

use anon_rpc_tor::client::StreamId;
use anon_rpc_tor::kind::Kind;
use channel::{mpsc, oneshot};
use poll_loop::{ByteStream, NetError};

use crate::bounds::{CREDITS_QUEUED_MAX, STREAM_CHUNKS_MAX, WRITE_BYTES_MAX};
use crate::handle::Command;

pub(crate) enum Chunk {
    Connected,
    Data(Vec<u8>),
    End(Option<Kind>),
}

impl Chunk {
    pub(crate) fn len(&self) -> usize {
        match self {
            Chunk::Data(bytes) => bytes.len(),
            Chunk::Connected | Chunk::End(_) => 0,
        }
    }
}

fn failed(kind: Option<Kind>) -> NetError {
    kind.map_or(NetError::Reset, |kind| NetError::Failed(kind.name()))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Read {
    Open,
    Ended,
    Failed(Option<Kind>),
}

pub struct TorStream {
    id: StreamId,
    mailbox: mpsc::Sender<Command>,
    inbound: mpsc::Receiver<Chunk>,
    credits: mpsc::Receiver<usize>,
    credit: usize,
    _alive: oneshot::Sender<()>,
    held: Vec<u8>,
    held_at: usize,
    read: Read,
    connected: bool,
    pending: Option<Command>,
    pending_len: usize,
    keeps_writer: bool,
}

impl TorStream {
    pub(crate) fn new(
        id: StreamId,
        mailbox: mpsc::Sender<Command>,
        inbound: mpsc::Receiver<Chunk>,
        credits: mpsc::Receiver<usize>,
        credit: usize,
        alive: oneshot::Sender<()>,
        keeps_writer: bool,
    ) -> TorStream {
        TorStream {
            id,
            mailbox,
            inbound,
            credits,
            credit,
            _alive: alive,
            held: Vec::new(),
            held_at: 0,
            read: Read::Open,
            connected: false,
            pending: None,
            pending_len: 0,
            keeps_writer,
        }
    }

    #[cfg(feature = "sim")]
    pub fn stream_id(&self) -> u32 {
        self.id.0
    }

    pub fn is_connected(&self) -> bool {
        self.connected
    }

    pub fn end_kind(&self) -> Option<Kind> {
        match self.read {
            Read::Failed(kind) => kind,
            Read::Open | Read::Ended => None,
        }
    }

    fn take_held(&mut self, buf: &mut [u8]) -> usize {
        let rest = self.held.get(self.held_at..).unwrap_or_default();
        let count = rest.len().min(buf.len());
        for (to, from) in buf.iter_mut().zip(rest) {
            *to = *from;
        }
        self.held_at += count;
        if self.held_at == self.held.len() {
            self.held.clear();
            self.held_at = 0;
        }
        count
    }

    fn poll_credit(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), NetError>> {
        let mut quiet = Context::from_waker(Waker::noop());
        // Bound: the credit queue holds at most CREDITS_QUEUED_MAX grants.
        for _ in 0..=CREDITS_QUEUED_MAX {
            let polled = if self.keeps_writer {
                self.credits.poll_recv(cx)
            } else {
                self.credits.poll_recv(&mut quiet)
            };
            match polled {
                Poll::Ready(Some(more)) => self.credit = self.credit.saturating_add(more),
                Poll::Ready(None) | Poll::Pending => break,
            }
        }
        if self.credit > 0 {
            return Poll::Ready(Ok(()));
        }
        match self.credits.poll_recv(cx) {
            Poll::Ready(Some(more)) => {
                self.credit = self.credit.saturating_add(more);
                Poll::Ready(Ok(()))
            }
            Poll::Ready(None) => Poll::Ready(Err(self.ended())),
            Poll::Pending => Poll::Pending,
        }
    }

    fn ended(&mut self) -> NetError {
        let mut quiet = Context::from_waker(Waker::noop());
        // Bound: the driver queues at most STREAM_CHUNKS_MAX chunks.
        for _ in 0..STREAM_CHUNKS_MAX {
            match self.inbound.poll_recv(&mut quiet) {
                Poll::Ready(Some(Chunk::Connected)) => self.connected = true,
                Poll::Ready(Some(Chunk::Data(bytes))) => self.held.extend_from_slice(&bytes),
                Poll::Ready(Some(Chunk::End(None))) => self.read = Read::Ended,
                Poll::Ready(Some(Chunk::End(kind))) => {
                    self.read = Read::Failed(kind);
                    return failed(kind);
                }
                Poll::Ready(None) | Poll::Pending => break,
            }
        }
        NetError::Reset
    }

    fn poll_command(
        &mut self,
        cx: &mut Context<'_>,
        command: impl FnOnce() -> (Command, usize),
    ) -> Poll<Result<usize, NetError>> {
        if self.pending.is_none() {
            let (made, len) = command();
            self.pending = Some(made);
            self.pending_len = len;
        }
        self.poll_pending(cx)
    }

    fn poll_pending(&mut self, cx: &mut Context<'_>) -> Poll<Result<usize, NetError>> {
        match self.mailbox.poll_send(&mut self.pending, cx) {
            Poll::Pending => Poll::Pending,
            Poll::Ready(Ok(())) => Poll::Ready(Ok(self.pending_len)),
            Poll::Ready(Err(_)) => {
                self.pending = None;
                Poll::Ready(Err(NetError::Shutdown))
            }
        }
    }
}

impl ByteStream for TorStream {
    fn poll_read(&mut self, cx: &mut Context<'_>, buf: &mut [u8]) -> Poll<Result<usize, NetError>> {
        if buf.is_empty() || self.held_at < self.held.len() {
            return Poll::Ready(Ok(self.take_held(buf)));
        }
        match self.read {
            Read::Ended => return Poll::Ready(Ok(0)),
            Read::Failed(kind) => return Poll::Ready(Err(failed(kind))),
            Read::Open => {}
        }
        // Bound: the client sends a stream one Connected chunk, so the loop turns at most twice.
        loop {
            return match self.inbound.poll_recv(cx) {
                Poll::Pending => Poll::Pending,
                Poll::Ready(None) => {
                    self.read = Read::Failed(None);
                    Poll::Ready(Err(NetError::Shutdown))
                }
                Poll::Ready(Some(Chunk::Connected)) => {
                    self.connected = true;
                    continue;
                }
                Poll::Ready(Some(Chunk::End(None))) => {
                    self.read = Read::Ended;
                    Poll::Ready(Ok(0))
                }
                Poll::Ready(Some(Chunk::End(kind))) => {
                    self.read = Read::Failed(kind);
                    Poll::Ready(Err(failed(kind)))
                }
                Poll::Ready(Some(Chunk::Data(bytes))) => {
                    self.held = bytes;
                    self.held_at = 0;
                    Poll::Ready(Ok(self.take_held(buf)))
                }
            };
        }
    }

    fn poll_write(&mut self, cx: &mut Context<'_>, buf: &[u8]) -> Poll<Result<usize, NetError>> {
        if let Read::Failed(kind) = self.read {
            return Poll::Ready(Err(failed(kind)));
        }
        if buf.is_empty() && self.pending.is_none() {
            return Poll::Ready(Ok(0));
        }
        if self.pending.is_none() {
            match self.poll_credit(cx) {
                Poll::Ready(Ok(())) => {}
                Poll::Ready(Err(error)) => return Poll::Ready(Err(error)),
                Poll::Pending => return Poll::Pending,
            }
            let len = buf.len().min(WRITE_BYTES_MAX).min(self.credit);
            self.credit -= len;
            let bytes = buf.get(..len).unwrap_or_default().to_vec();
            self.pending = Some(Command::Write {
                stream: self.id,
                bytes,
            });
            self.pending_len = len;
        }
        self.poll_pending(cx)
    }

    fn poll_close(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), NetError>> {
        let id = self.id;
        self.poll_command(cx, || (Command::Shutdown { stream: id }, 0))
            .map_ok(drop)
    }

    fn answered(&self) -> Option<bool> {
        Some(self.connected)
    }
}
