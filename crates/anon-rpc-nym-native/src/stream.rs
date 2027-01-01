use std::task::{Context, Poll, Waker};

use anon_rpc_nym::kind::Kind;
use channel::{mpsc, oneshot};
use poll_loop::{ByteStream, NetError};

use crate::bounds::{CREDITS_QUEUED_MAX, WRITE_BYTES_MAX};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct StreamKey(pub(crate) u64);

pub(crate) enum Chunk {
    Connected,
    Data(Vec<u8>),
    End(Option<Kind>),
    Released,
}

pub(crate) enum FromStream {
    Write { stream: StreamKey, bytes: Vec<u8> },
    Shutdown { stream: StreamKey },
    Rest { stream: StreamKey },
}

pub(crate) struct Ends {
    pub(crate) mailbox: mpsc::Sender<FromStream>,
    pub(crate) inbound: mpsc::Receiver<Chunk>,
    pub(crate) credits: mpsc::Receiver<usize>,
    pub(crate) credit: usize,
    pub(crate) _alive: oneshot::Sender<()>,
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
    Released,
}

pub struct NymStream {
    key: StreamKey,
    ends: Ends,
    held: Vec<u8>,
    held_at: usize,
    read: Read,
    connected: bool,
    pending: Option<FromStream>,
    pending_len: usize,
}

impl NymStream {
    pub(crate) fn new(key: StreamKey, ends: Ends) -> NymStream {
        NymStream {
            key,
            ends,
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
            Read::Open | Read::Ended | Read::Released => None,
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
        for _ in 0..CREDITS_QUEUED_MAX {
            match self.ends.credits.poll_recv(&mut quiet) {
                Poll::Ready(Some(more)) => {
                    self.ends.credit = self.ends.credit.saturating_add(more);
                }
                Poll::Ready(None) | Poll::Pending => break,
            }
        }
        if self.ends.credit > 0 {
            return Poll::Ready(Ok(()));
        }
        match self.ends.credits.poll_recv(cx) {
            Poll::Ready(Some(more)) => {
                self.ends.credit = self.ends.credit.saturating_add(more);
                Poll::Ready(Ok(()))
            }
            Poll::Ready(None) => Poll::Ready(Err(self.lost())),
            Poll::Pending => Poll::Pending,
        }
    }

    fn poll_receive(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), NetError>> {
        // Bound: the tunnel sends a stream one Connected chunk, so the loop turns at most twice.
        while self.read == Read::Open {
            match self.ends.inbound.poll_recv(cx) {
                Poll::Pending => return Poll::Pending,
                Poll::Ready(Some(Chunk::Connected)) => self.connected = true,
                Poll::Ready(Some(Chunk::Data(bytes))) => {
                    self.held = bytes;
                    self.held_at = 0;
                    return Poll::Ready(Ok(()));
                }
                Poll::Ready(Some(Chunk::End(None))) => self.read = Read::Ended,
                Poll::Ready(Some(Chunk::End(kind))) => self.read = Read::Failed(kind),
                Poll::Ready(Some(Chunk::Released)) => self.read = Read::Released,
                Poll::Ready(None) => self.read = Read::Failed(None),
            }
        }
        Poll::Ready(self.ended())
    }

    fn ended(&self) -> Result<(), NetError> {
        match self.read {
            Read::Open | Read::Ended => Ok(()),
            Read::Failed(kind) => Err(failed(kind, self.connected)),
            Read::Released => Err(NetError::Unsent),
        }
    }

    fn lost(&mut self) -> NetError {
        let mut quiet = Context::from_waker(Waker::noop());
        if self.held_at < self.held.len() {
            return NetError::Reset;
        }
        match self.poll_receive(&mut quiet) {
            Poll::Ready(Err(error)) => error,
            _ => NetError::Reset,
        }
    }

    fn poll_pending(&mut self, cx: &mut Context<'_>) -> Poll<Result<usize, NetError>> {
        match self.ends.mailbox.poll_send(&mut self.pending, cx) {
            Poll::Pending => Poll::Pending,
            Poll::Ready(Ok(())) => Poll::Ready(Ok(self.pending_len)),
            Poll::Ready(Err(_)) => {
                self.pending = None;
                Poll::Ready(Err(self.lost()))
            }
        }
    }
}

impl ByteStream for NymStream {
    fn poll_read(&mut self, cx: &mut Context<'_>, buf: &mut [u8]) -> Poll<Result<usize, NetError>> {
        if buf.is_empty() || self.held_at < self.held.len() {
            return Poll::Ready(Ok(self.take_held(buf)));
        }
        match self.poll_receive(cx) {
            Poll::Pending => Poll::Pending,
            Poll::Ready(Ok(())) => Poll::Ready(Ok(self.take_held(buf))),
            Poll::Ready(Err(error)) => Poll::Ready(Err(error)),
        }
    }

    fn poll_write(&mut self, cx: &mut Context<'_>, buf: &[u8]) -> Poll<Result<usize, NetError>> {
        if let Err(error) = self.ended() {
            return Poll::Ready(Err(error));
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
            let len = buf.len().min(WRITE_BYTES_MAX).min(self.ends.credit);
            self.ends.credit -= len;
            self.pending = Some(FromStream::Write {
                stream: self.key,
                bytes: buf.get(..len).unwrap_or_default().to_vec(),
            });
            self.pending_len = len;
        }
        self.poll_pending(cx)
    }

    fn poll_close(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), NetError>> {
        if self.pending.is_none() {
            self.pending = Some(FromStream::Shutdown { stream: self.key });
            self.pending_len = 0;
        }
        self.poll_pending(cx).map_ok(drop)
    }

    fn answered(&self) -> Option<bool> {
        Some(self.connected)
    }

    fn rest(&mut self) -> bool {
        let mut rest = Some(FromStream::Rest { stream: self.key });
        self.pending.is_none()
            && matches!(self.ends.mailbox.try_send(&mut rest), Poll::Ready(Ok(())))
            && rest.is_none()
    }
}
