use alloc::vec::Vec;

use tls_client::error::Error as TlsError;
use tls_client::link::{LinkClient, LinkVerifier};
use tls_client::prf::PrfProvider;

use crate::channel::{ChannelError, Clock, Handshake, Opened, Progress, Target};
use crate::kind::Kind;
use crate::mux::{Mux, MuxError, Note};
use crate::rng::{Drbg, RetriesExhausted};

pub const READ_CHUNK_LEN: usize = 4_096;
pub const CIPHER_INBOX_MAX: usize = 1 << 20;
pub const PLAIN_OUTBOX_MAX: usize = 1 << 20;
pub const RECORD_PLAIN_LEN_MAX: usize = tls_client::record::MAX_PLAINTEXT;
pub const FLUSH_RECORDS_MAX: usize = PLAIN_OUTBOX_MAX.div_ceil(RECORD_PLAIN_LEN_MAX) + 1;
pub const HANDSHAKE_INPUT_MAX: usize = 1 << 17;
pub const PUMP_ROUNDS_MAX: u32 = 1_024;
pub const HOSTNAME_LEN_MIN: u64 = 16;
pub const HOSTNAME_LEN_MAX: u64 = 32;
const HOSTNAME_PREFIX: &[u8] = b"www.";
const HOSTNAME_SUFFIXES: [&[u8]; 3] = [b".com", b".net", b".org"];
const HOSTNAME_CHARSET: &[u8] = b"abcdefghijklmnopqrstuvwxyz0123456789";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TlsFailure;

pub trait Tls {
    fn output(&self) -> &[u8];
    fn consume_output(&mut self, len: usize);
    fn input(&mut self, bytes: &[u8]) -> Result<usize, TlsFailure>;
    fn read(&mut self, out: &mut [u8]) -> Result<usize, TlsFailure>;
    fn write(&mut self, data: &[u8]) -> Result<usize, TlsFailure>;
    fn is_connected(&self) -> bool;
    fn peer_closed(&self) -> bool;
    fn leaf_sha256(&self) -> Option<[u8; 32]>;
}

impl<P: PrfProvider> Tls for LinkClient<'_, P, LinkVerifier> {
    fn output(&self) -> &[u8] {
        LinkClient::output(self)
    }

    fn consume_output(&mut self, len: usize) {
        LinkClient::consume_output(self, len);
    }

    fn input(&mut self, bytes: &[u8]) -> Result<usize, TlsFailure> {
        LinkClient::input(self, bytes).map_err(|_| TlsFailure)
    }

    fn read(&mut self, out: &mut [u8]) -> Result<usize, TlsFailure> {
        LinkClient::read(self, out).map_err(|_| TlsFailure)
    }

    fn write(&mut self, data: &[u8]) -> Result<usize, TlsFailure> {
        match LinkClient::write(self, data) {
            Ok(written) => Ok(written),
            Err(TlsError::BufferFull) => Ok(0),
            Err(_) => Err(TlsFailure),
        }
    }

    fn is_connected(&self) -> bool {
        LinkClient::is_connected(self)
    }

    fn peer_closed(&self) -> bool {
        LinkClient::peer_closed(self)
    }

    fn leaf_sha256(&self) -> Option<[u8; 32]> {
        self.verifier().leaf_sha256()
    }
}

pub fn random_hostname(rng: &mut Drbg) -> Result<Vec<u8>, RetriesExhausted> {
    let suffix_index = usize::try_from(rng.below(HOSTNAME_SUFFIXES.len() as u64)?).unwrap_or(0);
    let suffix = HOSTNAME_SUFFIXES
        .get(suffix_index)
        .copied()
        .unwrap_or(b".com");
    let len = HOSTNAME_LEN_MIN + rng.below(HOSTNAME_LEN_MAX - HOSTNAME_LEN_MIN + 1)?;
    let center = len - (HOSTNAME_PREFIX.len() + suffix.len()) as u64;
    let mut name = HOSTNAME_PREFIX.to_vec();
    for _ in 0..center {
        let index = usize::try_from(rng.below(HOSTNAME_CHARSET.len() as u64)?).unwrap_or(0);
        name.push(HOSTNAME_CHARSET.get(index).copied().unwrap_or(b'a'));
    }
    name.extend_from_slice(suffix);
    Ok(name)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConnError {
    Tls,
    Closed,
    InboxFull,
    OutboxFull,
    NoLeafCertificate,
    Stalled,
    Channel(ChannelError),
    Mux(MuxError),
}

impl ConnError {
    pub fn kind(self) -> Kind {
        match self {
            Self::Channel(error) => error.kind(),
            Self::Mux(error) => error.kind(),
            Self::Tls
            | Self::Closed
            | Self::InboxFull
            | Self::OutboxFull
            | Self::NoLeafCertificate
            | Self::Stalled => Kind::TorAccessFailed,
        }
    }
}

enum State {
    Tls(Target),
    Handshake(Handshake),
    Open(Opened),
    Failed(ConnError),
}

pub struct Conn<T: Tls> {
    tls: T,
    state: State,
    inbox: Vec<u8>,
    plain_in: Vec<u8>,
    plain_out: Vec<u8>,
    mux: Mux,
    clock: Option<Clock>,
    held: bool,
}

impl<T: Tls> Conn<T> {
    pub fn new(tls: T, target: Target) -> Self {
        Self {
            tls,
            state: State::Tls(target),
            inbox: Vec::new(),
            plain_in: Vec::new(),
            plain_out: Vec::new(),
            mux: Mux::new(),
            clock: None,
            held: false,
        }
    }

    pub fn output(&self) -> &[u8] {
        self.tls.output()
    }

    pub fn consume_output(&mut self, len: usize) {
        self.tls.consume_output(len);
    }

    pub fn opened(&self) -> Option<&Opened> {
        match &self.state {
            State::Open(opened) => Some(opened),
            _ => None,
        }
    }

    pub fn failed(&self) -> Option<ConnError> {
        match self.state {
            State::Failed(error) => Some(error),
            _ => None,
        }
    }

    pub fn mux(&mut self) -> Option<&mut Mux> {
        match self.state {
            State::Open(_) => Some(&mut self.mux),
            _ => None,
        }
    }

    pub fn receive(&mut self, bytes: &[u8], now: Clock) -> Result<(), ConnError> {
        self.check()?;
        if self.inbox.len() + bytes.len() > CIPHER_INBOX_MAX {
            return self.fail(ConnError::InboxFull);
        }
        self.clock = Some(now);
        let result = self.stash(bytes).and_then(|()| self.pump(now));
        self.settle(result)
    }

    fn stash(&mut self, bytes: &[u8]) -> Result<(), ConnError> {
        let rest = if self.inbox.is_empty() {
            let used = self.tls.input(bytes).map_err(|TlsFailure| ConnError::Tls)?;
            bytes.get(used..).unwrap_or_default()
        } else {
            bytes
        };
        self.inbox.extend_from_slice(rest);
        Ok(())
    }

    pub fn closed_by_peer(&mut self) -> ConnError {
        let error = self.failed().unwrap_or(ConnError::Closed);
        self.state = State::Failed(error);
        error
    }

    pub fn next_note(&mut self) -> Result<Option<Note>, ConnError> {
        self.check()?;
        if !matches!(self.state, State::Open(_)) {
            return Ok(None);
        }
        if self.held
            && self.mux.buffered() < READ_CHUNK_LEN
            && let Some(now) = self.clock
        {
            let refilled = self.pump(now);
            self.settle(refilled)?;
        }
        let result = self
            .mux
            .next(&mut self.plain_out)
            .map_err(ConnError::Mux)
            .and_then(|note| self.write_plain().map(|()| note));
        self.settle(result)
    }

    pub fn flush(&mut self, sealed: &mut Vec<u8>) -> Result<(), ConnError> {
        self.check()?;
        for _ in 0..FLUSH_RECORDS_MAX {
            let result = self.write_plain();
            self.settle(result)?;
            let output = self.tls.output();
            if output.is_empty() {
                return Ok(());
            }
            sealed.extend_from_slice(output);
            let len = output.len();
            self.tls.consume_output(len);
        }
        Ok(())
    }

    fn write_plain(&mut self) -> Result<(), ConnError> {
        if self.plain_out.len() > PLAIN_OUTBOX_MAX {
            return Err(ConnError::OutboxFull);
        }
        if !self.tls.is_connected() || self.plain_out.is_empty() {
            return Ok(());
        }
        let written = self
            .tls
            .write(&self.plain_out)
            .map_err(|TlsFailure| ConnError::Tls)?;
        self.plain_out.drain(..written);
        crate::wire::release(&mut self.plain_out);
        Ok(())
    }

    pub fn split(&mut self) -> Option<(&mut Mux, &mut Vec<u8>)> {
        match self.state {
            State::Open(_) => Some((&mut self.mux, &mut self.plain_out)),
            _ => None,
        }
    }

    fn check(&self) -> Result<(), ConnError> {
        match self.state {
            State::Failed(error) => Err(error),
            _ => Ok(()),
        }
    }

    fn fail<V>(&mut self, error: ConnError) -> Result<V, ConnError> {
        self.state = State::Failed(error);
        Err(error)
    }

    fn settle<V>(&mut self, result: Result<V, ConnError>) -> Result<V, ConnError> {
        match result {
            Ok(value) => Ok(value),
            Err(error) => self.fail(error),
        }
    }

    fn pump(&mut self, now: Clock) -> Result<(), ConnError> {
        for _ in 0..PUMP_ROUNDS_MAX {
            let used = self
                .tls
                .input(&self.inbox)
                .map_err(|TlsFailure| ConnError::Tls)?;
            self.inbox.drain(..used);
            crate::wire::release(&mut self.inbox);
            let read = self.read_plain()?;
            self.advance(now)?;
            self.write_plain()?;
            if used == 0 && read == 0 {
                return Ok(());
            }
        }
        Err(ConnError::Stalled)
    }

    fn read_plain(&mut self) -> Result<usize, ConnError> {
        let mut chunk = [0u8; READ_CHUNK_LEN];
        let room = match self.state {
            State::Open(_) => crate::mux::INPUT_MAX.saturating_sub(self.mux.buffered()),
            _ => READ_CHUNK_LEN,
        };
        self.held = room < READ_CHUNK_LEN;
        let Some(window) = chunk.get_mut(..room.min(READ_CHUNK_LEN)) else {
            return Ok(0);
        };
        let read = self.tls.read(window).map_err(|TlsFailure| ConnError::Tls)?;
        let bytes = chunk.get(..read).unwrap_or_default();
        match self.state {
            State::Open(_) => self.mux.receive(bytes).map_err(ConnError::Mux)?,
            _ if self.plain_in.len() + read > HANDSHAKE_INPUT_MAX => {
                return Err(ConnError::InboxFull);
            }
            _ => self.plain_in.extend_from_slice(bytes),
        }
        Ok(read)
    }

    fn advance(&mut self, now: Clock) -> Result<(), ConnError> {
        let state = core::mem::replace(&mut self.state, State::Failed(ConnError::Closed));
        self.state = match state {
            State::Tls(target) if self.tls.is_connected() => {
                State::Handshake(Handshake::start(target, now, &mut self.plain_out))
            }
            State::Handshake(handshake) => {
                let digest = self.tls.leaf_sha256().ok_or(ConnError::NoLeafCertificate)?;
                let progress = handshake
                    .consume(&mut self.plain_in, &digest, now, &mut self.plain_out)
                    .map_err(ConnError::Channel)?;
                match progress {
                    Progress::Pending(next) => State::Handshake(next),
                    Progress::Open(opened) => {
                        let rest = core::mem::take(&mut self.plain_in);
                        self.mux.receive(&rest).map_err(ConnError::Mux)?;
                        State::Open(opened)
                    }
                }
            }
            other => other,
        };
        Ok(())
    }
}
