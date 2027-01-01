use std::task::{Context, Poll, Waker};

use anon_rpc_nox::kind::Kind;
use channel::{mpsc, oneshot};
use poll_loop::{ByteStream, NetError};

use crate::bounds::{CREDITS_QUEUED_MAX, WRITE_BYTES_MAX};
use crate::handle::Command;

pub(crate) enum Chunk {
    Data(Vec<u8>),
    End(Option<Kind>),
    Released,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Read {
    Open,
    Ended,
    Failed(Option<Kind>),
    Released,
}

fn failed(kind: Option<Kind>) -> NetError {
    match kind {
        Some(kind) => NetError::Failed(kind.name()),
        None => NetError::Reset,
    }
}

pub struct NoxStream {
    id: u64,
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
}

pub(crate) struct Parts {
    pub id: u64,
    pub mailbox: mpsc::Sender<Command>,
    pub inbound: mpsc::Receiver<Chunk>,
    pub credits: mpsc::Receiver<usize>,
    pub credit: usize,
    pub alive: oneshot::Sender<()>,
}

impl NoxStream {
    pub(crate) fn new(parts: Parts) -> NoxStream {
        NoxStream {
            id: parts.id,
            mailbox: parts.mailbox,
            inbound: parts.inbound,
            credits: parts.credits,
            credit: parts.credit,
            _alive: parts.alive,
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
        // Bound: the credit queue holds at most CREDITS_QUEUED_MAX grants.
        for _ in 0..=CREDITS_QUEUED_MAX {
            match self.credits.poll_recv(cx) {
                Poll::Ready(Some(more)) => self.credit = self.credit.saturating_add(more),
                Poll::Ready(None) => return Poll::Ready(Err(self.lost())),
                Poll::Pending => break,
            }
        }
        if self.credit > 0 {
            Poll::Ready(Ok(()))
        } else {
            Poll::Pending
        }
    }

    fn poll_receive(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), NetError>> {
        if self.read == Read::Open {
            match self.inbound.poll_recv(cx) {
                Poll::Pending => return Poll::Pending,
                Poll::Ready(Some(Chunk::Data(bytes))) => {
                    self.connected = true;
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
            Read::Failed(kind) => Err(failed(kind)),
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
        match self.mailbox.poll_send(&mut self.pending, cx) {
            Poll::Pending => Poll::Pending,
            Poll::Ready(Ok(())) => Poll::Ready(Ok(self.pending_len)),
            Poll::Ready(Err(_)) => {
                self.pending = None;
                Poll::Ready(Err(self.lost()))
            }
        }
    }
}

impl ByteStream for NoxStream {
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
        if self.pending.is_none() {
            self.pending = Some(Command::Shutdown { stream: self.id });
            self.pending_len = 0;
        }
        self.poll_pending(cx).map_ok(drop)
    }

    fn answered(&self) -> Option<bool> {
        Some(self.connected)
    }

    fn rest(&mut self) -> bool {
        let mut rest = Some(Command::Rest { stream: self.id });
        self.pending.is_none()
            && matches!(self.mailbox.try_send(&mut rest), Poll::Ready(Ok(())))
            && rest.is_none()
    }
}
