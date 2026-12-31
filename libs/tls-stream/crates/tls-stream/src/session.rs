use std::future::poll_fn;
use std::io::ErrorKind;
use std::sync::Arc;
use std::sync::mpsc::{Receiver, SyncSender};
use std::task::{Context, Poll};

use poll_loop::{ByteStream, Net, NetError};
use tls_client::{Client, Config};
use tls_client_floor::Floor;
use tls_client_floor::known::ChainMemo;

use crate::bounds::{
    HANDSHAKE_BYTES_MAX, INCOMING_BYTES_MAX, REQUESTS_MAX, SMALL_READ_BYTES, STEPS_PER_POLL_MAX,
};
use crate::config::{ALPN_H2, ALPN_HTTP1, ALPN_HTTP2, GROUPS, KEY_SHARES, SUITES, TlsConfig};
use crate::error::TlsError;
use crate::incoming::{Incoming, Scratch};
use crate::known::Trust;
use crate::name::Name;
use crate::seam::{SeamEntropy, date_time};
use crate::stream::Protocol;

const OUTPUT_WRITES_MAX: u32 = 1 << 15;
const UNIX_S_YEAR_10000: u64 = 253_402_300_800;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Finished {
    Flush,
    WithFirstWrite,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Buffers {
    Release,
    Keep,
}

#[derive(Clone, Copy)]
pub(crate) enum Offer {
    Http1,
    Http1AndH2,
    Http1AndH2Flushed,
}

impl Offer {
    fn alpn(self) -> &'static [&'static [u8]] {
        match self {
            Self::Http1 => &ALPN_HTTP1,
            Self::Http1AndH2 | Self::Http1AndH2Flushed => &ALPN_HTTP2,
        }
    }

    fn finished(self) -> Finished {
        match self {
            Self::Http1AndH2 => Finished::WithFirstWrite,
            Self::Http1 | Self::Http1AndH2Flushed => Finished::Flush,
        }
    }
}

pub(crate) const RELEASED_READ_BYTES: usize = 512;

pub(crate) enum Request {
    Read(Vec<u8>, u32, Buffers),
    Release,
    Rest,
    Write(Vec<u8>),
    Close,
}

pub(crate) enum Answer {
    Connected(Protocol),
    Read(Vec<u8>, usize),
    ReadEnd(Vec<u8>),
    Wrote(Vec<u8>),
    WriteFailed(TlsError),
    Closed,
    Failed(TlsError),
}

pub(crate) struct Mailbox {
    pub(crate) requests: Receiver<Request>,
    pub(crate) answers: SyncSender<Answer>,
    #[cfg(feature = "sim")]
    pub(crate) kept: crate::sim::Rest,
}

impl Mailbox {
    fn answer(&self, answer: Answer) {
        let sent = self.answers.try_send(answer);
        assert!(
            sent.is_ok(),
            "the answer queue holds an answer to each request and the outcome"
        );
    }
}

struct Reading {
    buffer: Vec<u8>,
    start: u32,
    count: u32,
}

impl Reading {
    fn answer(self) -> Answer {
        if self.count == self.start {
            return self.end();
        }
        Answer::Read(self.buffer, at(self.count - self.start))
    }

    fn end(self) -> Answer {
        Answer::ReadEnd(self.buffer)
    }
}

type TlsClient<'c> = Client<'c, Floor<SeamEntropy>, Trust>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Phase {
    Handshaking,
    Connected,
    Closing,
    Over,
}

enum Step {
    Progress,
    Wait,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Width {
    Small,
    Full,
}

struct Session<'c, S> {
    client: TlsClient<'c>,
    stream: S,
    mailbox: Mailbox,
    #[cfg(feature = "sim")]
    config: Arc<TlsConfig>,
    incoming: Incoming,
    handshake_bytes: u32,
    phase: Phase,
    announced: bool,
    finished: Finished,
    holding: bool,
    buffers: Buffers,
    width: Width,
    read: Option<Reading>,
    write: Option<(Vec<u8>, usize)>,
    sealed: Option<Vec<u8>>,
    unsendable: Option<TlsError>,
    close: bool,
}

pub(crate) async fn run<S: ByteStream>(
    config: Arc<TlsConfig>,
    name: Name,
    stream: S,
    net: Arc<dyn Net>,
    mailbox: Mailbox,
    memo: Box<dyn ChainMemo + Send>,
    offer: Offer,
) {
    let unix_time_s = net.unix_time_s();
    let time = date_time(unix_time_s);
    if unix_time_s < UNIX_S_YEAR_10000 {
        assert_eq!(
            time.seconds() - date_time(0).seconds(),
            unix_time_s,
            "the certificate time names the seam's second"
        );
    }
    let provider = Floor::new(SeamEntropy(net));
    let trust = Trust::new(Arc::clone(&config), memo);
    let client_config = Config {
        cipher_suites: &SUITES,
        groups: &GROUPS,
        key_shares: &KEY_SHARES,
        alpn: offer.alpn(),
        verifier: trust,
        time,
    };
    match Client::with_tls12(&provider, client_config, name.server_name(), None) {
        Ok(client) => {
            let mut session = Session::new(client, stream, mailbox, config);
            session.finished = offer.finished();
            poll_fn(|cx| session.poll(cx)).await;
        }
        Err(error) => mailbox.answer(Answer::Failed(TlsError::from_client(error))),
    }
}

impl<'c, S: ByteStream> Session<'c, S> {
    fn new(client: TlsClient<'c>, stream: S, mailbox: Mailbox, config: Arc<TlsConfig>) -> Self {
        #[cfg(not(feature = "sim"))]
        drop(config);
        Self {
            client,
            stream,
            mailbox,
            #[cfg(feature = "sim")]
            config,
            incoming: Incoming::Released,
            handshake_bytes: 0,
            phase: Phase::Handshaking,
            announced: false,
            finished: Finished::Flush,
            holding: false,
            buffers: Buffers::Release,
            width: Width::Small,
            read: None,
            write: None,
            sealed: None,
            unsendable: None,
            close: false,
        }
    }

    fn poll(&mut self, cx: &mut Context<'_>) -> Poll<()> {
        let _dit = ecc_field::dit::Guard::set();
        for _ in 0..STEPS_PER_POLL_MAX {
            if self.phase == Phase::Over {
                return Poll::Ready(());
            }
            self.take_requests();
            match self.step(cx) {
                Ok(Step::Progress) => {}
                Ok(Step::Wait) => {
                    self.rest();
                    return Poll::Pending;
                }
                Err(error) => {
                    self.fail(cx, error);
                    return Poll::Ready(());
                }
            }
        }
        cx.waker().wake_by_ref();
        Poll::Pending
    }

    fn rest(&mut self) {
        #[cfg(feature = "sim")]
        crate::sim::record_rest(
            &self.mailbox.kept,
            self.buffers == Buffers::Keep
                || self
                    .read
                    .as_ref()
                    .is_some_and(|read| read.buffer.len() > RELEASED_READ_BYTES),
        );
        if self.buffers == Buffers::Keep {
            return;
        }
        self.client.release_buffers();
    }

    fn shrink_read(&mut self) {
        if let Some(read) = self.read.as_mut()
            && read.start == 0
            && read.count == 0
            && read.buffer.len() > RELEASED_READ_BYTES
        {
            read.buffer = vec![0; RELEASED_READ_BYTES];
        }
    }

    fn take_requests(&mut self) {
        for _ in 0..REQUESTS_MAX {
            let Ok(request) = self.mailbox.requests.try_recv() else {
                return;
            };
            match request {
                Request::Read(buffer, start, buffers) => {
                    self.buffers = buffers;
                    assert!(self.read.is_none(), "one read waits at a time");
                    assert!(at(start) < buffer.len(), "a read has room");
                    assert!(
                        u32::try_from(buffer.len()).is_ok(),
                        "a read buffer is shorter than 4 GiB"
                    );
                    let start = if sim_canary!(self.config, "a-lent-read-overwrites-what-it-holds")
                    {
                        0
                    } else {
                        start
                    };
                    self.read = Some(Reading {
                        buffer,
                        start,
                        count: start,
                    });
                }
                Request::Write(data) => {
                    assert!(self.write.is_none(), "one write waits at a time");
                    assert!(
                        self.sealed.is_none(),
                        "a write waits for the last one's answer"
                    );
                    assert!(!self.close, "no write follows the close");
                    self.write = Some((data, 0));
                }
                Request::Release => {
                    self.buffers = Buffers::Release;
                    if !sim_canary!(self.config, "a-released-read-keeps-its-lent-buffer") {
                        self.shrink_read();
                    }
                }
                Request::Rest => self.close |= !self.stream.rest(),
                Request::Close => self.close = true,
            }
        }
    }

    fn step(&mut self, cx: &mut Context<'_>) -> Result<Step, TlsError> {
        if self.phase == Phase::Handshaking && self.client.is_connected() {
            self.phase = Phase::Connected;
        }
        if (self.holding || !self.announced)
            && let Some(step) = self.hold_finished()?
        {
            return Ok(step);
        }
        if self.send_or_drop(cx)?
            && let Some(step) = self.after_flush(cx)?
        {
            return Ok(step);
        }
        let wants_input = match self.phase {
            Phase::Handshaking => true,
            Phase::Connected => self.read.is_some(),
            Phase::Closing | Phase::Over => false,
        };
        if wants_input {
            return self.receive(cx);
        }
        Ok(Step::Wait)
    }

    fn hold_finished(&mut self) -> Result<Option<Step>, TlsError> {
        if self.holding {
            if self.write.is_some() {
                self.holding = false;
                return self.seal();
            }
            if self.read.is_none() && !self.close {
                return Ok(Some(Step::Wait));
            }
            self.holding = false;
            return Ok(None);
        }
        let first = self.phase == Phase::Connected && !self.announced;
        if !first || self.finished == Finished::Flush || self.client.output().is_empty() {
            return Ok(None);
        }
        self.announce();
        self.holding = true;
        Ok(Some(Step::Wait))
    }

    #[cold]
    fn announce(&mut self) {
        self.announced = true;
        let chose_h2 = self.client.alpn_protocol() == Some(ALPN_H2);
        let protocol = if chose_h2 && !sim_canary!(self.config, "h2-reads-as-http1") {
            Protocol::Http2
        } else {
            Protocol::Http1
        };
        self.mailbox.answer(Answer::Connected(protocol));
    }

    fn poll_send(&mut self, cx: &mut Context<'_>) -> Result<bool, TlsError> {
        for _ in 0..OUTPUT_WRITES_MAX {
            let pending = self.client.output();
            if pending.is_empty() {
                return Ok(true);
            }
            match self.stream.poll_write(cx, pending) {
                Poll::Pending => return Ok(false),
                Poll::Ready(Err(error)) => return Err(TlsError::Net(error)),
                Poll::Ready(Ok(0)) => {
                    return Err(TlsError::Net(NetError::Io(ErrorKind::WriteZero)));
                }
                Poll::Ready(Ok(written)) => {
                    assert!(written <= pending.len(), "a write takes at most its input");
                    self.client.consume_output(written);
                }
            }
        }
        cx.waker().wake_by_ref();
        Ok(false)
    }

    fn send_or_drop(&mut self, cx: &mut Context<'_>) -> Result<bool, TlsError> {
        if self.unsendable.is_none() {
            match self.poll_send(cx) {
                Ok(sent) => return Ok(sent),
                Err(error)
                    if self.phase == Phase::Connected
                        && self.announced
                        && !sim_canary!(self.config, "a-failed-write-ends-reads") =>
                {
                    self.unsendable = Some(error);
                }
                Err(error) => return Err(error),
            }
        }
        let held = self.client.output().len();
        self.client.consume_output(held);
        if let Some(error) = self.unsendable.as_ref()
            && (self.write.take().is_some() || self.sealed.take().is_some())
        {
            self.mailbox.answer(Answer::WriteFailed(error.clone()));
        }
        Ok(true)
    }

    fn after_flush(&mut self, cx: &mut Context<'_>) -> Result<Option<Step>, TlsError> {
        if self.phase == Phase::Connected && !self.announced {
            self.announce();
            return Ok(Some(Step::Progress));
        }
        if let Some(data) = self.sealed.take() {
            self.mailbox.answer(Answer::Wrote(data));
            return Ok(Some(Step::Progress));
        }
        match self.phase {
            Phase::Connected => Ok(self.seal()?.or_else(|| self.start_close())),
            Phase::Closing => self.poll_close(cx).map(Some),
            Phase::Handshaking | Phase::Over => Ok(None),
        }
    }

    fn seal(&mut self) -> Result<Option<Step>, TlsError> {
        let Some((data, at)) = self.write.take() else {
            return Ok(None);
        };
        let rest = data.get(at..).unwrap_or_default();
        let written = self.client.write(rest).map_err(TlsError::from_client)?;
        assert!(
            written > 0 && written <= rest.len(),
            "a write seals some of its input"
        );
        if at + written == data.len() {
            self.sealed = Some(data);
        } else {
            self.write = Some((data, at + written));
        }
        Ok(Some(Step::Progress))
    }

    fn start_close(&mut self) -> Option<Step> {
        if !self.close {
            return None;
        }
        if !sim_canary!(self.config, "close-skips-close-notify") {
            self.client.close();
        }
        self.phase = Phase::Closing;
        Some(Step::Progress)
    }

    fn poll_close(&mut self, cx: &mut Context<'_>) -> Result<Step, TlsError> {
        match self.stream.poll_close(cx) {
            Poll::Pending => Ok(Step::Wait),
            Poll::Ready(closed) => {
                closed.map_err(TlsError::Net)?;
                self.mailbox.answer(Answer::Closed);
                if let Some(read) = self.read.take() {
                    self.mailbox.answer(read.end());
                }
                self.phase = Phase::Over;
                Ok(Step::Progress)
            }
        }
    }

    fn receive(&mut self, cx: &mut Context<'_>) -> Result<Step, TlsError> {
        if self.deliver()? {
            return Ok(Step::Progress);
        }
        let held = self.incoming.unread();
        if !held.is_empty() {
            let used = input(&mut self.client, held)?;
            self.incoming.consume(used);
            return Ok(Step::Progress);
        }
        if self.width == Width::Small {
            let mut scratch = [0; SMALL_READ_BYTES];
            return self.take_input(cx, &mut scratch);
        }
        #[expect(
            clippy::large_stack_arrays,
            reason = "one scratch buffer on the loop thread's stack serves every session in turn"
        )]
        let mut scratch: Scratch = [0; INCOMING_BYTES_MAX];
        self.take_input(cx, &mut scratch)
    }

    fn take_input(&mut self, cx: &mut Context<'_>, scratch: &mut [u8]) -> Result<Step, TlsError> {
        let read = self.stream.poll_read(cx, scratch);
        if let Poll::Ready(Ok(count)) = read {
            self.width = if count >= SMALL_READ_BYTES {
                Width::Full
            } else {
                Width::Small
            };
        }
        if !matches!(read, Poll::Ready(Ok(1..))) && self.answer_partial() {
            return Ok(Step::Progress);
        }
        match read {
            Poll::Pending => Ok(Step::Wait),
            Poll::Ready(Err(error)) => Err(TlsError::Net(error)),
            Poll::Ready(Ok(0)) => self.end_of_stream(),
            Poll::Ready(Ok(read)) => {
                assert!(read <= scratch.len(), "a read fills at most its buffer");
                self.count_handshake(read)?;
                let fresh = scratch.get(..read).unwrap_or_default();
                let mut used = input(&mut self.client, fresh)?;
                if sim_canary!(self.config, "a-kept-remainder-loses-an-octet") && used < read {
                    used += 1;
                }
                self.incoming.keep(fresh.get(used..).unwrap_or_default());
                Ok(Step::Progress)
            }
        }
    }

    fn deliver(&mut self) -> Result<bool, TlsError> {
        let Some(mut read) = self.read.take() else {
            return Ok(false);
        };
        let room = read.buffer.get_mut(at(read.count)..).unwrap_or_default();
        let count = self.client.read(room).map_err(TlsError::from_client)?;
        let filled = at(read.count) + count;
        assert!(filled <= read.buffer.len(), "a read fills at most its room");
        read.count = u32::try_from(filled).unwrap_or(u32::MAX);
        if filled == read.buffer.len() || (count == 0 && self.client.peer_closed()) {
            self.mailbox.answer(read.answer());
            return Ok(true);
        }
        self.read = Some(read);
        Ok(count > 0)
    }

    fn answer_partial(&mut self) -> bool {
        let empty_answers = sim_canary!(self.config, "an-empty-read-answers-as-end");
        let Some(read) = self
            .read
            .take_if(|read| read.count > read.start || empty_answers)
        else {
            return false;
        };
        self.mailbox.answer(read.answer());
        true
    }

    fn end_of_stream(&mut self) -> Result<Step, TlsError> {
        if self.phase == Phase::Connected
            && sim_canary!(self.config, "eof-reads-as-end")
            && let Some(read) = self.read.take()
        {
            self.mailbox.answer(read.end());
            return Ok(Step::Wait);
        }
        Err(TlsError::truncated())
    }

    fn count_handshake(&mut self, read: usize) -> Result<(), TlsError> {
        if self.phase != Phase::Handshaking {
            return Ok(());
        }
        let read = u32::try_from(read).map_err(|_| TlsError::HandshakeBytes)?;
        self.handshake_bytes = self.handshake_bytes.saturating_add(read);
        if self.handshake_bytes > HANDSHAKE_BYTES_MAX {
            return Err(TlsError::HandshakeBytes);
        }
        Ok(())
    }

    fn fail(&mut self, cx: &mut Context<'_>, error: TlsError) {
        self.poll_send(cx).ok();
        self.mailbox.answer(Answer::Failed(error));
        self.phase = Phase::Over;
    }
}

fn at(offset: u32) -> usize {
    usize::try_from(offset).unwrap_or(usize::MAX)
}

fn input(client: &mut TlsClient<'_>, data: &[u8]) -> Result<usize, TlsError> {
    let used = client.input(data).map_err(TlsError::from_client)?;
    assert!(
        used > 0 || client.has_plaintext(),
        "input takes an octet unless plaintext waits"
    );
    assert!(used <= data.len(), "input takes held octets");
    Ok(used)
}
