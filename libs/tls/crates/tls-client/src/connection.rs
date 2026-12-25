use alloc::vec::Vec;

use crate::client::Status;
use crate::error::{AlertDescription, Bound, Error, Reason};
use crate::group::NamedGroup;
use crate::handshake::{Connected, Env, State, protection};
use crate::machine;
use crate::messages::{self, MAX_HANDSHAKE_MESSAGE, handshake_type as ht};
use crate::provider::Provider;
use crate::record::{self, ContentType, HEADER_LEN, Header, MAX_PLAINTEXT, MAX_RECORD, Protection};
use crate::schedule::{self, Secret};
use crate::suite::{CipherSuite, TAG_LEN};
use crate::verify::Authenticator;

pub const MAX_CHANGE_CIPHER_SPEC: usize = 2;
pub const MAX_EMPTY_RECORDS: usize = 32;
pub const MAX_POST_HANDSHAKE_PER_RECORD: usize = 64;
pub const KEY_UPDATE_AFTER: u64 = 1 << 24;
pub const MAX_KEY_UPDATES: u64 = (1 << 48) - 1;
const OUT_CAPACITY: usize = MAX_RECORD + 256;

pub(crate) struct Io<P: Provider> {
    out: Vec<u8>,
    read: Option<Protection<P::RecordKey>>,
    write: Option<Protection<P::RecordKey>>,
    ccs_sent: bool,
}

impl<P: Provider> Io<P> {
    pub(crate) fn install_read(&mut self, p: Protection<P::RecordKey>) {
        self.read = Some(p);
    }

    pub(crate) fn install_write(&mut self, p: Protection<P::RecordKey>) {
        self.write = Some(p);
    }

    fn room(&self) -> usize {
        OUT_CAPACITY - self.out.len()
    }

    fn plaintext_record(
        &mut self,
        t: ContentType,
        version: u16,
        fragment: &[u8],
    ) -> Result<(), Error> {
        assert!(fragment.len() <= MAX_PLAINTEXT, "one fragment");
        let Ok(len) = u16::try_from(fragment.len()) else {
            return Err(Error::Local(
                AlertDescription::RecordOverflow,
                Reason::RecordOverflow,
            ));
        };
        if self.room() < HEADER_LEN + fragment.len() {
            return Err(Error::BufferFull);
        }
        let h = Header {
            content_type: t.code(),
            version,
            len,
        };
        self.out.extend_from_slice(&h.bytes());
        self.out.extend_from_slice(fragment);
        Ok(())
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `send_plaintext_spec` proves every index in range"
    )]
    pub(crate) fn send_plaintext_handshake(
        &mut self,
        msg: &[u8],
        version: u16,
    ) -> Result<(), Error> {
        let mut at = 0;
        let mut res = Ok(());
        // Bound: each pass sends at least one octet of the message.
        while res.is_ok() && at < msg.len() {
            let end = fragment_end(at, msg.len());
            res = self.plaintext_record(ContentType::Handshake, version, &msg[at..end]);
            at = end;
        }
        res
    }

    pub(crate) fn send_change_cipher_spec(&mut self) -> Result<(), Error> {
        if self.ccs_sent {
            return Ok(());
        }
        self.ccs_sent = true;
        self.plaintext_record(ContentType::ChangeCipherSpec, messages::TLS12, &[1])
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `seal_io_spec` proves every index in range"
    )]
    fn seal(&mut self, t: ContentType, content: &[u8]) -> Result<(), Error> {
        let total = HEADER_LEN + content.len() + 1 + TAG_LEN;
        if self.room() < total {
            return Err(Error::BufferFull);
        }
        let Some(w) = &mut self.write else {
            return Err(Error::Closed);
        };
        let at = self.out.len();
        self.out.resize(at + total, 0);
        self.out[at + HEADER_LEN..at + HEADER_LEN + content.len()].copy_from_slice(content);
        match w.seal(t, &mut self.out[at..], content.len(), 0) {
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

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `send_handshake_spec` proves every index in range"
    )]
    pub(crate) fn send_handshake(&mut self, msg: &[u8]) -> Result<(), Error> {
        let mut at = 0;
        let mut res = Ok(());
        // Bound: each pass sends at least one octet of the message.
        while res.is_ok() && at < msg.len() {
            let end = fragment_end(at, msg.len());
            res = self.seal(ContentType::Handshake, &msg[at..end]);
            at = end;
        }
        res
    }

    fn send_alert(&mut self, a: AlertDescription) {
        let level = match a {
            AlertDescription::CloseNotify | AlertDescription::UserCanceled => 1,
            _ => 2,
        };
        let alert = [level, a.code()];
        let _ = if self.write.is_some() {
            self.seal(ContentType::Alert, &alert)
        } else {
            self.plaintext_record(ContentType::Alert, messages::TLS12, &alert)
        };
    }
}

fn fragment_end(at: usize, len: usize) -> usize {
    if len - at > MAX_PLAINTEXT {
        at + MAX_PLAINTEXT
    } else {
        len
    }
}

pub(crate) fn drop_front(v: &mut Vec<u8>, n: usize) {
    v.drain(..n);
}

const KEY_UPDATE_MESSAGE: [u8; 5] = [ht::KEY_UPDATE, 0, 0, 1, 0];

const KEY_UPDATE_RECORD: usize = HEADER_LEN + KEY_UPDATE_MESSAGE.len() + 1 + TAG_LEN;

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `message_len_spec` proves every index in range"
)]
fn message_len(hs: &[u8]) -> Result<Option<usize>, Error> {
    if hs.len() < 4 {
        return Ok(None);
    }
    let body = (usize::from(hs[1]) << 16) | (usize::from(hs[2]) << 8) | usize::from(hs[3]);
    if body > MAX_HANDSHAKE_MESSAGE {
        return Err(Error::Bound(
            AlertDescription::UnexpectedMessage,
            Bound::HandshakeMessage,
        ));
    }
    if hs.len() < 4 + body {
        return Ok(None);
    }
    Ok(Some(4 + body))
}

fn splits_key_change(t: u8, last: bool) -> bool {
    !last && (t == ht::SERVER_HELLO || t == ht::FINISHED || t == ht::KEY_UPDATE)
}

fn wanted(rx: &[u8]) -> usize {
    if rx.len() < HEADER_LEN {
        HEADER_LEN - rx.len()
    } else {
        HEADER_LEN + usize::from(Header::read(rx).len) - rx.len()
    }
}

fn is_whole(rx: &[u8]) -> Result<bool, Error> {
    if rx.len() < HEADER_LEN {
        return Ok(false);
    }
    let len = usize::from(Header::read(rx).len);
    if len > record::MAX_CIPHERTEXT {
        return Err(Error::Local(
            AlertDescription::RecordOverflow,
            Reason::RecordOverflow,
        ));
    }
    Ok(rx.len() == HEADER_LEN + len)
}

fn is_stuck(n: usize, data: &[u8]) -> bool {
    n == 0 && !data.is_empty()
}

fn shorter(a: usize, b: usize) -> usize {
    if a < b { a } else { b }
}

#[expect(
    clippy::large_enum_variant,
    reason = "one per connection, held in place; boxing the state would allocate at every transition"
)]
enum Phase<P: Provider> {
    Live(State<P>),
    Closed,
    Failed(Error),
}

pub(crate) struct Connection<P: Provider> {
    phase: Phase<P>,
    io: Io<P>,
    rx: Vec<u8>,
    plain_at: usize,
    plain_end: usize,
    hs: Vec<u8>,
    ccs_received: usize,
    empty_records: usize,
    peer_closed: bool,
}

pub(crate) trait OnPiece<C> {
    fn piece(&self, c: &mut C, data: &[u8]) -> Result<usize, Error>;
}

trait OnMessage<C> {
    fn message(&self, c: &mut C, msg: &[u8], last: bool) -> Result<(), Error>;
}

impl<P: Provider, V: Authenticator<P>> OnPiece<Connection<P>> for Env<'_, '_, P, V> {
    fn piece(&self, c: &mut Connection<P>, data: &[u8]) -> Result<usize, Error> {
        c.take(self, data)
    }
}

impl<P: Provider, V: Authenticator<P>> OnMessage<Connection<P>> for Env<'_, '_, P, V> {
    fn message(&self, c: &mut Connection<P>, msg: &[u8], last: bool) -> Result<(), Error> {
        c.message(self, msg, last)
    }
}

impl<P: Provider> Connection<P> {
    pub(crate) fn start<V: Authenticator<P>>(
        env: &Env<'_, '_, P, V>,
        cached: Option<NamedGroup>,
    ) -> Result<Self, Error> {
        let mut io = Io {
            out: Vec::new(),
            read: None,
            write: None,
            ccs_sent: false,
        };
        let state = State::start(env, &mut io, cached)?;
        Ok(Self {
            phase: Phase::Live(state),
            io,
            rx: Vec::new(),
            plain_at: 0,
            plain_end: 0,
            hs: Vec::new(),
            ccs_received: 0,
            empty_records: 0,
            peer_closed: false,
        })
    }

    pub(crate) fn output(&self) -> &[u8] {
        &self.io.out
    }

    pub(crate) fn consume_output(&mut self, n: usize) {
        assert!(n <= self.io.out.len(), "consumes only what was output");
        drop_front(&mut self.io.out, n);
    }

    pub(crate) fn status(&self) -> Status {
        match &self.phase {
            Phase::Live(State::Connected(_)) => Status::Connected,
            Phase::Live(_) => Status::Handshaking,
            Phase::Closed => Status::Closed,
            Phase::Failed(_) => Status::Failed,
        }
    }

    pub(crate) fn is_connected(&self) -> bool {
        self.status() == Status::Connected
    }

    pub(crate) fn peer_closed(&self) -> bool {
        self.peer_closed
    }

    pub(crate) fn has_plaintext(&self) -> bool {
        self.plain_at < self.plain_end
    }

    pub(crate) fn error(&self) -> Option<Error> {
        match &self.phase {
            Phase::Failed(e) => Some(*e),
            _ => None,
        }
    }

    pub(crate) fn connected(&self) -> Option<&Connected> {
        match &self.phase {
            Phase::Live(State::Connected(c)) => Some(c),
            _ => None,
        }
    }

    fn fail(&mut self, e: Error) -> Error {
        if let Some(a) = e.alert() {
            self.io.send_alert(a);
        }
        self.phase = Phase::Failed(e);
        e
    }

    fn live(&self) -> Result<(), Error> {
        match &self.phase {
            Phase::Live(_) => Ok(()),
            Phase::Closed => Err(Error::Closed),
            Phase::Failed(e) => Err(*e),
        }
    }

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

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `pieces_spec` proves every index in range"
    )]
    fn pieces<E: OnPiece<Self>>(&mut self, on: &E, data: &[u8]) -> Result<usize, Error> {
        let mut used = 0;
        let mut failed = None;
        // Bound: each pass takes at least one octet of `data`.
        while failed.is_none() && used < data.len() && self.plain_at == self.plain_end {
            match on.piece(self, &data[used..]) {
                Ok(n) => used += n,
                Err(e) => failed = Some(e),
            }
        }
        match failed {
            Some(e) => Err(e),
            None => Ok(used),
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `take_spec` proves every index in range"
    )]
    fn take<V: Authenticator<P>>(
        &mut self,
        env: &Env<'_, '_, P, V>,
        data: &[u8],
    ) -> Result<usize, Error> {
        if self.peer_closed {
            return Ok(data.len());
        }
        let want = wanted(&self.rx);
        assert!(want > 0, "a whole record was processed when it completed");
        let n = shorter(want, data.len());
        self.rx.reserve_exact(want);
        self.rx.extend_from_slice(&data[..n]);
        if is_whole(&self.rx)? {
            self.record(env)?;
        }
        Ok(n)
    }

    fn record<V: Authenticator<P>>(&mut self, env: &Env<'_, '_, P, V>) -> Result<(), Error> {
        let h = Header::read(&self.rx);
        if h.content_type == ContentType::ChangeCipherSpec.code() {
            return self.change_cipher_spec(h);
        }
        let (t, len) = self.open(h)?;
        self.count_empty(len)?;
        match t {
            ContentType::Handshake => self.handshake_record(env, len),
            ContentType::Alert => self.alert_record(len),
            ContentType::ApplicationData => self.application_record(len),
            ContentType::ChangeCipherSpec => Err(Error::Local(
                AlertDescription::UnexpectedMessage,
                Reason::ChangeCipherSpec,
            )),
        }
    }

    fn open(&mut self, h: Header) -> Result<(ContentType, usize), Error> {
        match &mut self.io.read {
            None => match record::check_plaintext_record(&h) {
                Ok(t) => Ok((t, usize::from(h.len))),
                Err(e) => Err(e),
            },
            Some(r) => r.open(&mut self.rx),
        }
    }

    fn count_empty(&mut self, len: usize) -> Result<(), Error> {
        if len > 0 {
            self.empty_records = 0;
            return Ok(());
        }
        self.empty_records += 1;
        if self.empty_records > MAX_EMPTY_RECORDS {
            return Err(Error::Bound(
                AlertDescription::UnexpectedMessage,
                Bound::EmptyRecords,
            ));
        }
        Ok(())
    }

    fn machine_phase(&self) -> Option<machine::Phase> {
        match &self.phase {
            Phase::Live(s) => Some(s.phase()),
            _ => None,
        }
    }

    fn application_record(&mut self, len: usize) -> Result<(), Error> {
        let admitted = match self.machine_phase() {
            Some(p) => machine::next(p, machine::Received::ApplicationData).is_ok(),
            None => false,
        };
        if !admitted || !self.hs.is_empty() {
            return Err(Error::Local(
                AlertDescription::UnexpectedMessage,
                Reason::UnexpectedRecord,
            ));
        }
        if len == 0 {
            self.rx.clear();
        } else {
            self.plain_at = HEADER_LEN;
            self.plain_end = HEADER_LEN + len;
        }
        Ok(())
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `change_cipher_spec_spec` proves every index in range"
    )]
    fn change_cipher_spec(&mut self, h: Header) -> Result<(), Error> {
        if !self.hs.is_empty() {
            return Err(Error::Local(
                AlertDescription::UnexpectedMessage,
                Reason::ChangeCipherSpec,
            ));
        }
        let before = match &self.phase {
            Phase::Live(State::Connected(_)) | Phase::Closed | Phase::Failed(_) => false,
            Phase::Live(_) => true,
        };
        if !before || h.len != 1 || self.rx[HEADER_LEN] != 1 {
            return Err(Error::Local(
                AlertDescription::UnexpectedMessage,
                Reason::ChangeCipherSpec,
            ));
        }
        self.ccs_received += 1;
        if self.ccs_received > MAX_CHANGE_CIPHER_SPEC {
            return Err(Error::Bound(
                AlertDescription::UnexpectedMessage,
                Bound::ChangeCipherSpec,
            ));
        }
        self.rx.clear();
        Ok(())
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `alert_record_spec` proves every index in range"
    )]
    fn alert_record(&mut self, len: usize) -> Result<(), Error> {
        if !self.hs.is_empty() {
            return Err(Error::Local(
                AlertDescription::UnexpectedMessage,
                Reason::UnexpectedRecord,
            ));
        }
        if len != 2 {
            return Err(Error::decode());
        }
        let d = AlertDescription::from_code(self.rx[HEADER_LEN + 1]);
        self.rx.clear();
        if d == AlertDescription::CloseNotify && self.is_connected() {
            self.peer_closed = true;
            return Ok(());
        }
        if d == AlertDescription::UserCanceled {
            return Ok(());
        }
        let e = Error::Peer(d);
        self.phase = Phase::Failed(e);
        Err(e)
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `handshake_record_spec` proves every index in range"
    )]
    fn handshake_record<V: Authenticator<P>>(
        &mut self,
        env: &Env<'_, '_, P, V>,
        len: usize,
    ) -> Result<(), Error> {
        if self.hs.len() + len > MAX_HANDSHAKE_MESSAGE + 4 + MAX_PLAINTEXT {
            return Err(Error::Bound(
                AlertDescription::UnexpectedMessage,
                Bound::HandshakeMessage,
            ));
        }
        self.hs
            .extend_from_slice(&self.rx[HEADER_LEN..HEADER_LEN + len]);
        self.rx.clear();
        let mut hs = Vec::new();
        core::mem::swap(&mut hs, &mut self.hs);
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

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `messages_spec` proves every index in range"
    )]
    fn messages<E: OnMessage<Self>>(&mut self, on: &E, hs: &[u8]) -> Result<usize, Error> {
        let mut done = 0;
        let mut count = 0;
        let mut more = true;
        let mut failed = None;
        // Bound: each pass but the last takes a message of at least four octets.
        while failed.is_none() && more {
            match message_len(&hs[done..]) {
                Ok(None) => more = false,
                Ok(Some(n)) => {
                    count += 1;
                    match self.counted(on, count, &hs[done..done + n], done + n == hs.len()) {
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

    fn counted<E: OnMessage<Self>>(
        &mut self,
        on: &E,
        n: usize,
        msg: &[u8],
        last: bool,
    ) -> Result<(), Error> {
        if n > MAX_POST_HANDSHAKE_PER_RECORD {
            return Err(Error::Bound(
                AlertDescription::UnexpectedMessage,
                Bound::PostHandshakeMessages,
            ));
        }
        on.message(self, msg, last)
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `message_spec` proves every index in range"
    )]
    fn message<V: Authenticator<P>>(
        &mut self,
        env: &Env<'_, '_, P, V>,
        msg: &[u8],
        last: bool,
    ) -> Result<(), Error> {
        if splits_key_change(msg[0], last) {
            return Err(Error::Local(
                AlertDescription::UnexpectedMessage,
                Reason::SplitAcrossKeyChange,
            ));
        }
        match core::mem::replace(&mut self.phase, Phase::Closed) {
            Phase::Live(State::Connected(c)) => {
                let c = self.post_handshake(env.p, c, msg)?;
                self.phase = Phase::Live(State::Connected(c));
            }
            Phase::Live(state) => {
                let next = state.handle(env, &mut self.io, msg)?;
                self.phase = Phase::Live(next);
            }
            Phase::Closed => return Err(Error::Closed),
            Phase::Failed(e) => return Err(e),
        }
        Ok(())
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `post_handshake_spec` proves every index in range"
    )]
    fn post_handshake(&mut self, p: &P, mut c: Connected, msg: &[u8]) -> Result<Connected, Error> {
        machine::next(machine::Phase::Connected, machine::received(msg))?;
        if msg[0] == ht::NEW_SESSION_TICKET {
            return Ok(c);
        }
        let requested = messages::decode_key_update(&msg[4..])?;
        c.server_app = schedule::next_application_traffic_secret(p, c.suite.hash(), &c.server_app);
        let read = protection(p, c.suite, &c.server_app)?;
        self.io.install_read(read);
        if requested && c.key_updates_sent < MAX_KEY_UPDATES {
            c.client_app = self.update_write_key(p, c.suite, &c.client_app)?;
            c.key_updates_sent += 1;
        }
        Ok(c)
    }

    fn update_write_key(
        &mut self,
        p: &P,
        cipher_suite: CipherSuite,
        current: &Secret,
    ) -> Result<Secret, Error> {
        self.io.send_handshake(&KEY_UPDATE_MESSAGE)?;
        let next = schedule::next_application_traffic_secret(p, cipher_suite.hash(), current);
        let write = protection(p, cipher_suite, &next)?;
        self.io.install_write(write);
        Ok(next)
    }

    fn refresh_write_key(&mut self, p: &P) -> Result<(), Error> {
        let due = match &self.io.write {
            Some(w) => w.sequence() >= KEY_UPDATE_AFTER,
            None => false,
        };
        if !due {
            return Ok(());
        }
        if self.io.room() < KEY_UPDATE_RECORD {
            return Err(Error::BufferFull);
        }
        match core::mem::replace(&mut self.phase, Phase::Closed) {
            Phase::Live(State::Connected(mut c)) => {
                if c.key_updates_sent >= MAX_KEY_UPDATES {
                    self.phase = Phase::Live(State::Connected(c));
                    return Err(Error::Bound(
                        AlertDescription::InternalError,
                        Bound::KeyUpdates,
                    ));
                }
                c.client_app = self.update_write_key(p, c.suite, &c.client_app)?;
                c.key_updates_sent += 1;
                self.phase = Phase::Live(State::Connected(c));
                Ok(())
            }
            other => {
                self.phase = other;
                Err(Error::Closed)
            }
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `read_spec` proves every index in range"
    )]
    pub(crate) fn read(&mut self, out: &mut [u8]) -> Result<usize, Error> {
        if self.plain_at == self.plain_end {
            return match &self.phase {
                Phase::Failed(e) => Err(*e),
                _ => Ok(0),
            };
        }
        let n = out.len().min(self.plain_end - self.plain_at);
        out[..n].copy_from_slice(&self.rx[self.plain_at..self.plain_at + n]);
        self.plain_at += n;
        if self.plain_at == self.plain_end {
            self.rx.clear();
            self.plain_at = 0;
            self.plain_end = 0;
        }
        Ok(n)
    }

    pub(crate) fn write(&mut self, p: &P, data: &[u8]) -> Result<usize, Error> {
        self.live()?;
        if !self.is_connected() {
            return Err(Error::Closed);
        }
        match self.send(p, data) {
            Ok(n) => Ok(n),
            Err(Error::BufferFull) => Err(Error::BufferFull),
            Err(e) => Err(self.fail(e)),
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `send_spec` proves every index in range"
    )]
    fn send(&mut self, p: &P, data: &[u8]) -> Result<usize, Error> {
        self.refresh_write_key(p)?;
        let overhead = HEADER_LEN + 1 + TAG_LEN;
        let room = self.io.room();
        let room = room.saturating_sub(overhead);
        let n = data.len().min(MAX_PLAINTEXT).min(room);
        if is_stuck(n, data) {
            return Err(Error::BufferFull);
        }
        self.io.seal(ContentType::ApplicationData, &data[..n])?;
        Ok(n)
    }

    pub(crate) fn release_buffers(&mut self) {
        if self.rx.is_empty() {
            self.rx = Vec::new();
        }
        if self.hs.is_empty() {
            self.hs = Vec::new();
        }
        if self.io.out.is_empty() {
            self.io.out = Vec::new();
        }
    }

    pub(crate) fn close(&mut self) {
        if matches!(self.phase, Phase::Live(_)) {
            self.io.send_alert(AlertDescription::CloseNotify);
            self.phase = Phase::Closed;
        }
    }
}

pub(crate) mod resume;
