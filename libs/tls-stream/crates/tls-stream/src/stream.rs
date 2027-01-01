use core::future::Future;
use core::marker::PhantomData;
use core::pin::Pin;
use core::task::{Context, Poll, Waker};
use std::future::poll_fn;
use std::io::ErrorKind;
use std::sync::Arc;
use std::sync::mpsc::{Receiver, SyncSender, sync_channel};

use poll_loop::{ByteStream, Net, NetError};

use crate::bounds::{ANSWERS_MAX, PLAINTEXT_CHUNK_BYTES, READ_BYTES_FIRST, REQUESTS_MAX};
use crate::config::TlsConfig;
use crate::error::TlsError;
use crate::name::Name;
use crate::session::{self, Answer, Buffers, Mailbox, Offer, Request};
use tls_client_floor::known::{ChainMemo, NoMemo};

type Driver = Pin<Box<dyn Future<Output = ()> + Send>>;

enum Life {
    Handshaking,
    Open,
    Closing,
    Closed,
    Failed(TlsError),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Reading {
    Idle,
    Waiting,
    Ended,
}

struct Returned {
    buffer: Vec<u8>,
    start: usize,
    count: usize,
}

struct Received {
    buffer: Vec<u8>,
    at: usize,
    end: usize,
}

impl Received {
    fn holding(buffer: Vec<u8>, count: usize) -> Option<Self> {
        assert!(count <= buffer.len(), "a read fills at most its buffer");
        (count > 0).then_some(Self {
            buffer,
            at: 0,
            end: count,
        })
    }
}

pub struct TlsStream<S> {
    driver: Option<Driver>,
    requests: SyncSender<Request>,
    answers: Receiver<Answer>,
    #[cfg(feature = "sim")]
    config: Arc<TlsConfig>,
    life: Life,
    reading: Reading,
    writing: bool,
    received: Option<Received>,
    lent: Option<u32>,
    returned: Option<Returned>,
    read_bytes: usize,
    buffers: Buffers,
    told: Buffers,
    unsendable: Option<TlsError>,
    #[cfg(feature = "sim")]
    kept: crate::sim::Rest,
    handshake_ms: u64,
    protocol: Protocol,
    stream: PhantomData<fn() -> S>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Protocol {
    Http1,
    Http2,
}

pub enum Negotiated<S> {
    Http1(TlsStream<S>),
    Http2(TlsStream<S>),
}

pub async fn connect<S: ByteStream>(
    config: &Arc<TlsConfig>,
    server_name: &str,
    stream: S,
    net: &Arc<dyn Net>,
) -> Result<TlsStream<S>, TlsError> {
    connect_known(config, server_name, stream, net, Box::new(NoMemo)).await
}

pub async fn connect_known<S: ByteStream>(
    config: &Arc<TlsConfig>,
    server_name: &str,
    stream: S,
    net: &Arc<dyn Net>,
    memo: Box<dyn ChainMemo + Send>,
) -> Result<TlsStream<S>, TlsError> {
    let offer = if sim_canary!(config, "http1-offers-h2") {
        Offer::Http1AndH2Flushed
    } else {
        Offer::Http1
    };
    open(config, server_name, stream, net, memo, offer).await
}

pub async fn connect_negotiated<S: ByteStream>(
    config: &Arc<TlsConfig>,
    server_name: &str,
    stream: S,
    net: &Arc<dyn Net>,
    memo: Box<dyn ChainMemo + Send>,
) -> Result<Negotiated<S>, TlsError> {
    let tls = open(config, server_name, stream, net, memo, Offer::Http1AndH2).await?;
    Ok(match tls.protocol {
        Protocol::Http1 => Negotiated::Http1(tls),
        Protocol::Http2 => Negotiated::Http2(tls),
    })
}

async fn open<S: ByteStream>(
    config: &Arc<TlsConfig>,
    server_name: &str,
    stream: S,
    net: &Arc<dyn Net>,
    memo: Box<dyn ChainMemo + Send>,
    offer: Offer,
) -> Result<TlsStream<S>, TlsError> {
    let name = Name::parse(server_name)?;
    let started_ms = net.now_ms();
    let (requests, requests_in) = sync_channel(REQUESTS_MAX);
    let (answers_out, answers) = sync_channel(ANSWERS_MAX);
    #[cfg(feature = "sim")]
    let kept = crate::sim::Rest::default();
    let mailbox = Mailbox {
        requests: requests_in,
        answers: answers_out,
        #[cfg(feature = "sim")]
        kept: Arc::clone(&kept),
    };
    let driver = session::run(
        Arc::clone(config),
        name,
        stream,
        Arc::clone(net),
        mailbox,
        memo,
        offer,
    );
    let mut tls = TlsStream {
        driver: Some(Box::pin(driver)),
        requests,
        answers,
        #[cfg(feature = "sim")]
        config: Arc::clone(config),
        life: Life::Handshaking,
        reading: Reading::Idle,
        writing: false,
        received: None,
        lent: None,
        returned: None,
        read_bytes: READ_BYTES_FIRST,
        buffers: Buffers::Release,
        told: Buffers::Release,
        unsendable: None,
        #[cfg(feature = "sim")]
        kept,
        handshake_ms: 0,
        protocol: Protocol::Http1,
        stream: PhantomData,
    };
    poll_fn(|cx| tls.poll_connected(cx)).await?;
    tls.handshake_ms = net.now_ms().saturating_sub(started_ms);
    Ok(tls)
}

impl<S> TlsStream<S> {
    pub fn keep_buffers(&mut self, keep: bool) {
        self.buffers = if keep {
            Buffers::Keep
        } else {
            Buffers::Release
        };
        let release = self.buffers == Buffers::Release
            && self.told == Buffers::Keep
            && self.reading == Reading::Waiting;
        if release && !sim_canary!(self.config, "release-waits-for-the-next-read") {
            self.told = Buffers::Release;
            self.send(Request::Release);
        }
    }

    #[cfg(feature = "sim")]
    pub fn rests_with_buffers(&self) -> bool {
        crate::sim::rested_with_buffers(&self.kept)
    }

    pub fn handshake_ms(&self) -> u64 {
        self.handshake_ms
    }

    pub fn protocol(&self) -> Protocol {
        self.protocol
    }

    fn poll_connected(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), TlsError>> {
        self.drive(cx);
        match &self.life {
            Life::Handshaking => Poll::Pending,
            Life::Failed(error) => Poll::Ready(Err(error.clone())),
            Life::Open | Life::Closing | Life::Closed => Poll::Ready(Ok(())),
        }
    }

    fn drive(&mut self, cx: &mut Context<'_>) {
        if let Some(driver) = self.driver.as_mut()
            && driver.as_mut().poll(cx).is_ready()
        {
            self.driver = None;
        }
        for taken in 0..=ANSWERS_MAX {
            let Ok(answer) = self.answers.try_recv() else {
                break;
            };
            assert!(
                taken < ANSWERS_MAX,
                "the session queues at most ANSWERS_MAX answers"
            );
            self.take(answer);
        }
        assert!(
            self.driver.is_some() || matches!(self.life, Life::Closed | Life::Failed(_)),
            "a session ends only after it answers how it ended"
        );
    }

    fn take(&mut self, answer: Answer) {
        match answer {
            Answer::Connected(protocol) => {
                assert!(
                    matches!(self.life, Life::Handshaking),
                    "a session connects once"
                );
                self.life = Life::Open;
                self.protocol = protocol;
            }
            Answer::Read(buffer, count) => self.take_read(buffer, count),
            Answer::ReadEnd(buffer) => {
                assert!(
                    self.reading == Reading::Waiting,
                    "an end answers a read request"
                );
                self.reading = Reading::Ended;
                self.keep(buffer, 0);
            }
            Answer::Wrote(data) => {
                assert!(self.writing, "a write's answer follows its request");
                self.writing = false;
                drop(data);
            }
            Answer::WriteFailed(error) => {
                assert!(self.writing, "a write's answer follows its request");
                self.writing = false;
                self.unsendable = Some(error);
            }
            Answer::Closed => {
                assert!(
                    matches!(self.life, Life::Closing),
                    "a close answers a close request"
                );
                self.life = Life::Closed;
            }
            Answer::Failed(error) => {
                self.reading = Reading::Idle;
                self.lent = None;
                self.writing = false;
                self.life = Life::Failed(error);
            }
        }
    }

    fn take_read(&mut self, buffer: Vec<u8>, count: usize) {
        assert!(
            self.reading == Reading::Waiting,
            "a read answers a read request"
        );
        assert!(
            count > 0 && count <= buffer.len(),
            "a read fills part of its buffer"
        );
        self.reading = Reading::Idle;
        if self.lent.is_none() && count == buffer.len() {
            self.read_bytes = PLAINTEXT_CHUNK_BYTES;
        }
        let mut count = count;
        if sim_canary!(self.config, "read-drops-a-byte") && count > 1 {
            count -= 1;
        }
        self.keep(buffer, count);
    }

    fn keep(&mut self, buffer: Vec<u8>, count: usize) {
        if let Some(start) = self.lent.take() {
            assert!(self.returned.is_none(), "one lent buffer is out at a time");
            let start = usize::try_from(start).unwrap_or(usize::MAX);
            self.returned = Some(Returned {
                buffer,
                start,
                count,
            });
            return;
        }
        self.received = Received::holding(buffer, count);
    }

    fn reclaim(&mut self) {
        let Some(Returned {
            buffer,
            start,
            count,
        }) = self.returned.take()
        else {
            return;
        };
        let start = if sim_canary!(self.config, "a-reclaimed-lend-reads-from-zero") {
            0
        } else {
            start
        };
        let end = start.saturating_add(count);
        assert!(end <= buffer.len(), "a lent read fills at most its buffer");
        self.received = (count > 0).then_some(Received {
            buffer,
            at: start,
            end,
        });
    }

    fn send(&self, request: Request) {
        let sent = self.requests.try_send(request);
        assert!(
            sent.is_ok(),
            "the request queue holds one request of each kind"
        );
    }

    fn take_received(&mut self, out: &mut [u8]) -> Option<usize> {
        let received = self.received.as_mut()?;
        let held = received.buffer.get(received.at..received.end)?;
        assert!(!held.is_empty(), "a held read keeps unread octets");
        let count = held.len().min(out.len());
        out.get_mut(..count)?.copy_from_slice(held.get(..count)?);
        received.at += count;
        if received.at == received.end {
            self.received = None;
        }
        Some(count)
    }

    fn request_read(&mut self, wanted: usize) {
        if self.reading != Reading::Idle || !matches!(self.life, Life::Open | Life::Closing) {
            return;
        }
        let size = wanted.min(self.read_bytes);
        let buffer = vec![0; size];
        self.reading = Reading::Waiting;
        self.told = self.buffers;
        self.send(Request::Read(buffer, 0, self.buffers));
    }

    fn lend(&mut self, chunk: &mut Vec<u8>, at: usize) {
        if self.reading != Reading::Idle || !matches!(self.life, Life::Open | Life::Closing) {
            return;
        }
        self.reading = Reading::Waiting;
        let start = u32::try_from(at).unwrap_or(u32::MAX);
        self.lent = Some(start);
        self.told = self.buffers;
        self.send(Request::Read(std::mem::take(chunk), start, self.buffers));
    }

    fn give_back(&mut self, chunk: &mut Vec<u8>) -> Option<usize> {
        let Returned { buffer, count, .. } = self.returned.take()?;
        *chunk = buffer;
        Some(count)
    }

    pub fn poll_read_into(
        &mut self,
        cx: &mut Context<'_>,
        chunk: &mut Vec<u8>,
    ) -> Poll<Result<usize, NetError>> {
        self.poll_read_into_at(cx, chunk, 0)
    }

    pub fn poll_read_into_at(
        &mut self,
        cx: &mut Context<'_>,
        chunk: &mut Vec<u8>,
        at: usize,
    ) -> Poll<Result<usize, NetError>> {
        if let Some(count) = self.give_back(chunk) {
            return Poll::Ready(Ok(count));
        }
        if let Some(count) = self.copy_or_lend(chunk, at) {
            return Poll::Ready(Ok(count));
        }
        self.drive(cx);
        if let Some(count) = self.give_back(chunk) {
            return Poll::Ready(Ok(count));
        }
        if self.lent.is_none() {
            if let Some(count) = self.copy_or_lend(chunk, at) {
                return Poll::Ready(Ok(count));
            }
            if self.lent.is_some() {
                self.drive(cx);
            }
            if let Some(count) = self.give_back(chunk) {
                return Poll::Ready(Ok(count));
            }
        }
        self.end_of_read()
    }

    fn copy_or_lend(&mut self, chunk: &mut Vec<u8>, at: usize) -> Option<usize> {
        if self.lent.is_some() || matches!(self.life, Life::Failed(_)) {
            return None;
        }
        assert!(at < chunk.len(), "a read has room");
        if let Some(count) = self.take_received(chunk.get_mut(at..).unwrap_or_default()) {
            return Some(count);
        }
        self.lend(chunk, at);
        None
    }

    fn end_of_read(&self) -> Poll<Result<usize, NetError>> {
        if let Some(error) = self.failure() {
            return Poll::Ready(Err(error));
        }
        if self.reading == Reading::Ended || matches!(self.life, Life::Closed) {
            return Poll::Ready(Ok(0));
        }
        Poll::Pending
    }

    fn failure(&self) -> Option<NetError> {
        match &self.life {
            Life::Failed(error) => Some(error.clone().into()),
            Life::Handshaking | Life::Open | Life::Closing | Life::Closed => None,
        }
    }
}

impl<S: ByteStream> ByteStream for TlsStream<S> {
    fn poll_read(&mut self, cx: &mut Context<'_>, buf: &mut [u8]) -> Poll<Result<usize, NetError>> {
        if buf.is_empty() {
            return Poll::Ready(Ok(0));
        }
        self.reclaim();
        if let Some(count) = self.take_received(buf) {
            return Poll::Ready(Ok(count));
        }
        self.request_read(buf.len());
        self.drive(cx);
        self.reclaim();
        if let Some(count) = self.take_received(buf) {
            return Poll::Ready(Ok(count));
        }
        self.end_of_read()
    }

    fn poll_write(&mut self, cx: &mut Context<'_>, buf: &[u8]) -> Poll<Result<usize, NetError>> {
        if buf.is_empty() {
            return Poll::Ready(Ok(0));
        }
        self.drive(cx);
        match self.life {
            Life::Open => {}
            Life::Failed(ref error) => return Poll::Ready(Err(error.clone().into())),
            Life::Handshaking | Life::Closing | Life::Closed => {
                return Poll::Ready(Err(NetError::Io(ErrorKind::BrokenPipe)));
            }
        }
        if let Some(error) = &self.unsendable {
            return Poll::Ready(Err(error.clone().into()));
        }
        if self.writing {
            return Poll::Pending;
        }
        let count = buf.len().min(PLAINTEXT_CHUNK_BYTES);
        let data = buf.get(..count).unwrap_or_default().to_vec();
        self.writing = true;
        self.send(Request::Write(data));
        self.drive(cx);
        if let Some(error) = self.failure() {
            return Poll::Ready(Err(error));
        }
        Poll::Ready(Ok(count))
    }

    fn poll_close(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), NetError>> {
        self.drive(cx);
        if matches!(self.life, Life::Open) {
            if self.writing {
                return Poll::Pending;
            }
            self.life = Life::Closing;
            self.send(Request::Close);
            self.drive(cx);
        }
        match &self.life {
            Life::Failed(error) => Poll::Ready(Err(error.clone().into())),
            Life::Closed => Poll::Ready(Ok(())),
            Life::Handshaking | Life::Open | Life::Closing => Poll::Pending,
        }
    }

    fn rest(&mut self) -> bool {
        if !matches!(self.life, Life::Open) || self.writing {
            return false;
        }
        self.send(Request::Rest);
        self.drive(&mut Context::from_waker(Waker::noop()));
        matches!(self.life, Life::Open)
    }
}
