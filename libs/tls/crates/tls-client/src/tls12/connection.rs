use alloc::vec::Vec;

use super::handshake::{self as hs12, Connected12, Flight, Offer12, State12};
use super::messages::{HANDSHAKE_HEADER_LEN, handshake_type as ht12};
use super::record::Protection12;
use crate::client::Status;
use crate::connection::{MAX_EMPTY_RECORDS, MAX_POST_HANDSHAKE_PER_RECORD, OnPiece, drop_front};
use crate::error::{AlertDescription, Bound, Error, Reason};
use crate::handshake::Env;
use crate::messages::{MAX_HANDSHAKE_MESSAGE, TLS12, handshake_type as ht};
use crate::prf::PrfProvider;
use crate::provider::Provider;
use crate::record::{ContentType, HEADER_LEN, Header, MAX_CIPHERTEXT, MAX_PLAINTEXT, MAX_RECORD};
use crate::verify::Authenticator;

pub const OUT_CAPACITY: usize = MAX_RECORD + 256;
pub const NO_RENEGOTIATION: u8 = 100;
const WARNING: u8 = 1;
const FATAL: u8 = 2;

trait OnMessage12<C> {
    fn message(&self, c: &mut C, msg: &[u8]) -> Result<(), Error>;
}

impl<P: PrfProvider, V: Authenticator<P>> OnPiece<Connection12<P>> for Env<'_, '_, P, V> {
    fn piece(&self, c: &mut Connection12<P>, data: &[u8]) -> Result<usize, Error> {
        c.take(self, data)
    }
}

impl<P: PrfProvider, V: Authenticator<P>> OnMessage12<Connection12<P>> for Env<'_, '_, P, V> {
    fn message(&self, c: &mut Connection12<P>, msg: &[u8]) -> Result<(), Error> {
        c.message(self, msg)
    }
}

#[expect(
    clippy::large_enum_variant,
    reason = "one per connection, held in place; boxing the state would allocate at every transition"
)]
enum Phase12<P: Provider> {
    Live(State12<P>),
    Closed,
    Failed(Error),
}

pub(crate) struct Connection12<P: Provider> {
    phase: Phase12<P>,
    offer: Offer12,
    out: Vec<u8>,
    read: Option<Protection12<P::RecordKey>>,
    write: Option<Protection12<P::RecordKey>>,
    pending_read: Option<Protection12<P::RecordKey>>,
    rx: Vec<u8>,
    plain_at: usize,
    plain_end: usize,
    hs: Vec<u8>,
    empty_records: usize,
    peer_closed: bool,
}

fn unexpected_record() -> Error {
    Error::Local(
        AlertDescription::UnexpectedMessage,
        Reason::UnexpectedRecord,
    )
}

fn header_wanted(rx: &[u8]) -> usize {
    if rx.len() < HEADER_LEN {
        HEADER_LEN - rx.len()
    } else {
        HEADER_LEN + usize::from(Header::read(rx).len) - rx.len()
    }
}

pub(crate) fn message_len(hs: &[u8]) -> Result<Option<usize>, Error> {
    let (Some(a), Some(b), Some(c)) = (hs.get(1), hs.get(2), hs.get(3)) else {
        return Ok(None);
    };
    let body = (usize::from(*a) << 16) | (usize::from(*b) << 8) | usize::from(*c);
    if body > MAX_HANDSHAKE_MESSAGE {
        return Err(Error::Bound(
            AlertDescription::UnexpectedMessage,
            Bound::HandshakeMessage,
        ));
    }
    Ok(if hs.len() < HANDSHAKE_HEADER_LEN + body {
        None
    } else {
        Some(HANDSHAKE_HEADER_LEN + body)
    })
}

impl<P: Provider> Connection12<P> {
    pub(crate) fn new(out: Vec<u8>, client_hello: Vec<u8>, offer: Offer12) -> Self {
        assert!(out.len() <= OUT_CAPACITY, "the hello fits the output");
        Self {
            phase: Phase12::Live(State12::WaitServerHello(client_hello)),
            offer,
            out,
            read: None,
            write: None,
            pending_read: None,
            rx: Vec::new(),
            plain_at: 0,
            plain_end: 0,
            hs: Vec::new(),
            empty_records: 0,
            peer_closed: false,
        }
    }

    pub(crate) fn output(&self) -> &[u8] {
        &self.out
    }

    pub(crate) fn consume_output(&mut self, n: usize) {
        assert!(n <= self.out.len(), "consumes only what was output");
        drop_front(&mut self.out, n);
    }

    pub(crate) fn status(&self) -> Status {
        match &self.phase {
            Phase12::Live(State12::Connected(_)) => Status::Connected,
            Phase12::Live(_) => Status::Handshaking,
            Phase12::Closed => Status::Closed,
            Phase12::Failed(_) => Status::Failed,
        }
    }

    pub(crate) fn connected(&self) -> Option<Connected12> {
        match &self.phase {
            Phase12::Live(State12::Connected(c)) => Some(*c),
            _ => None,
        }
    }

    pub(crate) fn peer_closed(&self) -> bool {
        self.peer_closed
    }

    pub(crate) fn has_plaintext(&self) -> bool {
        self.plain_at < self.plain_end
    }

    pub(crate) fn error(&self) -> Option<Error> {
        match &self.phase {
            Phase12::Failed(e) => Some(*e),
            _ => None,
        }
    }

    fn room(&self) -> usize {
        OUT_CAPACITY.saturating_sub(self.out.len())
    }

    fn plaintext_record(&mut self, t: ContentType, fragment: &[u8]) -> Result<(), Error> {
        assert!(fragment.len() <= MAX_PLAINTEXT, "one fragment");
        if self.room() < HEADER_LEN + fragment.len() {
            return Err(Error::BufferFull);
        }
        let Ok(len) = u16::try_from(fragment.len()) else {
            return Err(Error::BufferFull);
        };
        let h = Header {
            content_type: t.code(),
            version: TLS12,
            len,
        };
        self.out.extend_from_slice(&h.bytes());
        self.out.extend_from_slice(fragment);
        Ok(())
    }

    fn seal(&mut self, t: ContentType, content: &[u8]) -> Result<(), Error> {
        assert!(ecc_field::dit::holds());
        let Some(w) = &mut self.write else {
            return Err(Error::Closed);
        };
        let total = HEADER_LEN + w.overhead() + content.len();
        if OUT_CAPACITY.saturating_sub(self.out.len()) < total {
            return Err(Error::BufferFull);
        }
        let at = self.out.len();
        let ex = w.explicit_len();
        self.out.reserve_exact(total);
        self.out.resize(at + HEADER_LEN + ex, 0);
        self.out.extend_from_slice(content);
        self.out.resize(at + total, 0);
        let (_, record) = self.out.split_at_mut(at);
        match w.seal(t, record, content.len()) {
            Ok(n) => {
                assert!(n == total, "the record has the length sized for it");
                Ok(())
            }
            Err(e) => {
                self.out.truncate(at);
                Err(e)
            }
        }
    }

    fn send_alert(&mut self, level: u8, a: AlertDescription) {
        let alert = [level, a.code()];
        let _ = if self.write.is_some() {
            self.seal(ContentType::Alert, &alert)
        } else {
            self.plaintext_record(ContentType::Alert, &alert)
        };
    }

    fn fail(&mut self, e: Error) -> Error {
        if let Some(a) = e.alert() {
            self.send_alert(FATAL, a);
        }
        self.phase = Phase12::Failed(e);
        e
    }

    fn live(&self) -> Result<(), Error> {
        match &self.phase {
            Phase12::Live(_) => Ok(()),
            Phase12::Closed => Err(Error::Closed),
            Phase12::Failed(e) => Err(*e),
        }
    }

    pub(crate) fn read(&mut self, out: &mut [u8]) -> Result<usize, Error> {
        if self.plain_at == self.plain_end {
            return match &self.phase {
                Phase12::Failed(e) => Err(*e),
                _ => Ok(0),
            };
        }
        let n = out.len().min(self.plain_end - self.plain_at);
        let src = self
            .rx
            .get(self.plain_at..self.plain_at + n)
            .unwrap_or_default();
        let (dst, _) = out.split_at_mut(n);
        dst.copy_from_slice(src);
        self.plain_at += n;
        if self.plain_at == self.plain_end {
            self.rx.clear();
            self.plain_at = 0;
            self.plain_end = 0;
        }
        Ok(n)
    }

    pub(crate) fn write(&mut self, data: &[u8]) -> Result<usize, Error> {
        self.live()?;
        let Some(w) = &self.write else {
            return Err(Error::Closed);
        };
        if self.connected().is_none() {
            return Err(Error::Closed);
        }
        let room = self.room().saturating_sub(HEADER_LEN + w.overhead());
        let n = data.len().min(MAX_PLAINTEXT).min(room);
        if n == 0 && !data.is_empty() {
            return Err(Error::BufferFull);
        }
        match self.seal(
            ContentType::ApplicationData,
            data.get(..n).unwrap_or_default(),
        ) {
            Ok(()) => Ok(n),
            Err(Error::BufferFull) => Err(Error::BufferFull),
            Err(e) => Err(self.fail(e)),
        }
    }

    pub(crate) fn release_buffers(&mut self) {
        if self.rx.is_empty() {
            self.rx = Vec::new();
        }
        if self.hs.is_empty() {
            self.hs = Vec::new();
        }
        if self.out.is_empty() {
            self.out = Vec::new();
        }
    }

    pub(crate) fn close(&mut self) {
        if matches!(self.phase, Phase12::Live(_)) {
            self.send_alert(WARNING, AlertDescription::CloseNotify);
            self.phase = Phase12::Closed;
        }
    }
}

impl<P: PrfProvider> Connection12<P> {
    pub(crate) fn input<V: Authenticator<P>>(
        &mut self,
        env: &Env<'_, '_, P, V>,
        data: &[u8],
    ) -> Result<usize, Error> {
        self.live()?;
        match self.pieces(env, data) {
            Ok(used) => Ok(used),
            Err(e) => Err(self.fail(e)),
        }
    }

    fn pieces<E: OnPiece<Self>>(&mut self, on: &E, data: &[u8]) -> Result<usize, Error> {
        let mut used = 0;
        let mut failed = None;
        // Bound: each pass takes at least one octet of `data`.
        while failed.is_none() && used < data.len() && self.plain_at == self.plain_end {
            let rest = data.get(used..).unwrap_or_default();
            match on.piece(self, rest) {
                Ok(n) => used += n,
                Err(e) => failed = Some(e),
            }
        }
        match failed {
            Some(e) => Err(e),
            None => Ok(used),
        }
    }

    fn take<V: Authenticator<P>>(
        &mut self,
        env: &Env<'_, '_, P, V>,
        data: &[u8],
    ) -> Result<usize, Error> {
        if self.peer_closed {
            return Ok(data.len());
        }
        let want = header_wanted(&self.rx);
        assert!(want > 0, "a whole record was processed when it completed");
        let n = want.min(data.len());
        self.rx.reserve_exact(want);
        self.rx.extend_from_slice(data.get(..n).unwrap_or_default());
        if self.rx.len() >= HEADER_LEN {
            let h = Header::read(&self.rx);
            if ContentType::from_code(h.content_type).is_none() {
                return Err(unexpected_record());
            }
            let len = usize::from(h.len);
            let limit = if self.read.is_some() {
                MAX_CIPHERTEXT
            } else {
                MAX_PLAINTEXT
            };
            if len > limit {
                return Err(Error::Local(
                    AlertDescription::RecordOverflow,
                    Reason::RecordOverflow,
                ));
            }
            if self.rx.len() == HEADER_LEN + len {
                self.record(env)?;
            }
        }
        Ok(n)
    }

    fn record<V: Authenticator<P>>(&mut self, env: &Env<'_, '_, P, V>) -> Result<(), Error> {
        let (t, start, len) = self.open()?;
        if len == 0 && t != ContentType::ApplicationData {
            return Err(Error::Local(
                AlertDescription::UnexpectedMessage,
                Reason::EmptyRecord,
            ));
        }
        match t {
            ContentType::ChangeCipherSpec => self.change_cipher_spec(start, len),
            ContentType::Handshake => self.handshake_record(env, start, len),
            ContentType::Alert => self.alert_record(start, len),
            ContentType::ApplicationData => self.application_record(start, len),
        }
    }

    fn open(&mut self) -> Result<(ContentType, usize, usize), Error> {
        assert!(ecc_field::dit::holds());
        let h = Header::read(&self.rx);
        match &mut self.read {
            Some(r) => r.open(&mut self.rx),
            None => match ContentType::from_code(h.content_type) {
                Some(t) => Ok((t, HEADER_LEN, usize::from(h.len))),
                None => Err(unexpected_record()),
            },
        }
    }

    fn change_cipher_spec(&mut self, start: usize, len: usize) -> Result<(), Error> {
        let value = self.rx.get(start).copied();
        let waiting = matches!(self.phase, Phase12::Live(State12::WaitChangeCipherSpec(_)));
        if !waiting || len != 1 || value != Some(1) || !self.hs.is_empty() {
            return Err(Error::Local(
                AlertDescription::UnexpectedMessage,
                Reason::ChangeCipherSpec,
            ));
        }
        self.rx.clear();
        self.read = self.pending_read.take();
        assert!(
            self.read.is_some(),
            "the client's flight derived the read key"
        );
        match core::mem::replace(&mut self.phase, Phase12::Closed) {
            Phase12::Live(State12::WaitChangeCipherSpec(s)) => {
                self.phase = Phase12::Live(hs12::change_cipher_spec(s));
                Ok(())
            }
            other => {
                self.phase = other;
                Err(Error::unexpected())
            }
        }
    }

    fn alert_record(&mut self, start: usize, len: usize) -> Result<(), Error> {
        if !self.hs.is_empty() {
            return Err(unexpected_record());
        }
        if len != 2 {
            return Err(Error::decode());
        }
        let level = self.rx.get(start).copied().unwrap_or_default();
        let d = AlertDescription::from_code(self.rx.get(start + 1).copied().unwrap_or_default());
        self.rx.clear();
        let connected = matches!(self.phase, Phase12::Live(State12::Connected(_)));
        if d == AlertDescription::CloseNotify && connected {
            self.peer_closed = true;
            return Ok(());
        }
        if level == WARNING && d != AlertDescription::CloseNotify {
            return Ok(());
        }
        let e = Error::Peer(d);
        self.phase = Phase12::Failed(e);
        Err(e)
    }

    fn application_record(&mut self, start: usize, len: usize) -> Result<(), Error> {
        let connected = matches!(self.phase, Phase12::Live(State12::Connected(_)));
        if !connected || !self.hs.is_empty() {
            return Err(unexpected_record());
        }
        if len == 0 {
            self.rx.clear();
            self.empty_records += 1;
            if self.empty_records > MAX_EMPTY_RECORDS {
                return Err(Error::Bound(
                    AlertDescription::UnexpectedMessage,
                    Bound::EmptyRecords,
                ));
            }
            return Ok(());
        }
        self.empty_records = 0;
        self.plain_at = start;
        self.plain_end = start + len;
        Ok(())
    }

    fn handshake_record<V: Authenticator<P>>(
        &mut self,
        env: &Env<'_, '_, P, V>,
        start: usize,
        len: usize,
    ) -> Result<(), Error> {
        if matches!(self.phase, Phase12::Live(State12::WaitChangeCipherSpec(_))) {
            return Err(unexpected_record());
        }
        if self.hs.len() + len > MAX_HANDSHAKE_MESSAGE + HANDSHAKE_HEADER_LEN + MAX_PLAINTEXT {
            return Err(Error::Bound(
                AlertDescription::UnexpectedMessage,
                Bound::HandshakeMessage,
            ));
        }
        let fragment = self.rx.get(start..start + len).unwrap_or_default();
        self.hs.extend_from_slice(fragment);
        self.rx.clear();
        let mut hs = core::mem::take(&mut self.hs);
        let result = self.messages(env, &hs);
        if let Ok(done) = result {
            drop_front(&mut hs, done);
        }
        self.hs = hs;
        match result {
            Ok(_) => Ok(()),
            Err(e) => Err(e),
        }
    }

    fn messages<E: OnMessage12<Self>>(&mut self, on: &E, hs: &[u8]) -> Result<usize, Error> {
        let mut done = 0;
        let mut count = 0;
        let mut more = true;
        let mut failed = None;
        // Bound: each pass but the last takes a message of at least four octets, at most
        // MAX_POST_HANDSHAKE_PER_RECORD of them.
        while failed.is_none() && more {
            let rest = hs.get(done..).unwrap_or_default();
            match message_len(rest) {
                Ok(None) => more = false,
                Ok(Some(n)) => {
                    count += 1;
                    match self.counted(on, count, rest.get(..n).unwrap_or_default()) {
                        Ok(()) => done += n,
                        Err(e) => failed = Some(e),
                    }
                }
                Err(e) => failed = Some(e),
            }
        }
        match failed {
            Some(e) => Err(e),
            None => Ok(done),
        }
    }

    fn counted<E: OnMessage12<Self>>(&mut self, on: &E, n: usize, msg: &[u8]) -> Result<(), Error> {
        if n > MAX_POST_HANDSHAKE_PER_RECORD {
            return Err(Error::Bound(
                AlertDescription::UnexpectedMessage,
                Bound::PostHandshakeMessages,
            ));
        }
        on.message(self, msg)
    }

    fn message<V: Authenticator<P>>(
        &mut self,
        env: &Env<'_, '_, P, V>,
        msg: &[u8],
    ) -> Result<(), Error> {
        let state = match core::mem::replace(&mut self.phase, Phase12::Closed) {
            Phase12::Live(s) => s,
            Phase12::Closed => return Err(Error::Closed),
            Phase12::Failed(e) => return Err(e),
        };
        let next = self.dispatch(env, state, msg)?;
        self.phase = Phase12::Live(next);
        Ok(())
    }

    fn dispatch<V: Authenticator<P>>(
        &mut self,
        env: &Env<'_, '_, P, V>,
        state: State12<P>,
        msg: &[u8],
    ) -> Result<State12<P>, Error> {
        assert!(ecc_field::dit::holds());
        let t = msg.first().copied().unwrap_or_default();
        let p = env.p;
        match (state, t) {
            (State12::WaitServerHello(ch), ht::SERVER_HELLO) => {
                hs12::server_hello(p, &self.offer, env.config.alpn, &ch, msg)
            }
            (State12::WaitCertificate(b), ht::CERTIFICATE) => hs12::certificate(b, msg),
            (State12::WaitKeyExchange(s), ht12::CERTIFICATE_STATUS) => {
                hs12::certificate_status(s, msg)
            }
            (State12::WaitKeyExchange(s), ht12::SERVER_KEY_EXCHANGE) => {
                hs12::server_key_exchange(s, env, &self.offer, msg)
            }
            (State12::WaitDoneOrRequest(s), ht::CERTIFICATE_REQUEST) => {
                hs12::certificate_request(s, msg)
            }
            (State12::WaitDoneOrRequest(s) | State12::WaitDone(s), ht12::SERVER_HELLO_DONE) => {
                let (next, flight) = hs12::server_hello_done(p, s, msg)?;
                self.send_flight(p, &flight)?;
                Ok(next)
            }
            (State12::WaitFinished(s), ht::FINISHED) => hs12::finished(p, s, msg),
            (State12::Connected(c), ht12::HELLO_REQUEST) => {
                if msg.len() != HANDSHAKE_HEADER_LEN {
                    return Err(Error::decode());
                }
                self.send_alert(WARNING, AlertDescription::Unknown(NO_RENEGOTIATION));
                Ok(State12::Connected(c))
            }
            _ => Err(Error::unexpected()),
        }
    }

    fn send_flight(&mut self, p: &P, f: &Flight) -> Result<(), Error> {
        let suite = f.keys.suite;
        self.plaintext_record(ContentType::Handshake, &f.before_ccs)?;
        self.plaintext_record(ContentType::ChangeCipherSpec, &[1])?;
        self.write = Some(Protection12::new(
            p,
            suite,
            f.keys.client_key(),
            f.keys.client_iv(),
            f.keys.explicit_nonce_base(),
        )?);
        self.seal(ContentType::Handshake, &f.finished)?;
        self.pending_read = Some(Protection12::new(
            p,
            suite,
            f.keys.server_key(),
            f.keys.server_iv(),
            &[],
        )?);
        Ok(())
    }
}
