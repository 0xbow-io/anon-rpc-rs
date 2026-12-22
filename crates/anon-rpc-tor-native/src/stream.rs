use std::task::{Context, Poll};

use anon_rpc_tor::client::StreamId;
use anon_rpc_tor::kind::Kind;
use channel::{mpsc, oneshot};
use poll_loop::{ByteStream, NetError};

use crate::bounds::WRITE_BYTES_MAX;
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

fn failed(kind: Option<Kind>, connected: bool) -> NetError {
    match kind {
        Some(kind) if !connected => NetError::Failed(kind.name()),
        _ => NetError::Reset,
    }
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
    _alive: oneshot::Sender<()>,
    held: Vec<u8>,
    held_at: usize,
    read: Read,
    connected: bool,
    pending: Option<Command>,
    pending_len: usize,
}

impl TorStream {
    pub(crate) fn new(
        id: StreamId,
        mailbox: mpsc::Sender<Command>,
        inbound: mpsc::Receiver<Chunk>,
        alive: oneshot::Sender<()>,
    ) -> TorStream {
        TorStream {
            id,
            mailbox,
            inbound,
            _alive: alive,
            held: Vec::new(),
            held_at: 0,
            read: Read::Open,
            connected: false,
            pending: None,
            pending_len: 0,
        }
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
            Read::Failed(kind) => return Poll::Ready(Err(failed(kind, self.connected))),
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
                    Poll::Ready(Err(failed(kind, self.connected)))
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
            return Poll::Ready(Err(failed(kind, self.connected)));
        }
        if buf.is_empty() && self.pending.is_none() {
            return Poll::Ready(Ok(0));
        }
        let id = self.id;
        self.poll_command(cx, || {
            let len = buf.len().min(WRITE_BYTES_MAX);
            let bytes = buf.get(..len).unwrap_or_default().to_vec();
            (Command::Write { stream: id, bytes }, len)
        })
    }

    fn poll_close(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), NetError>> {
        let id = self.id;
        self.poll_command(cx, || (Command::Shutdown { stream: id }, 0))
            .map_ok(drop)
    }
}
