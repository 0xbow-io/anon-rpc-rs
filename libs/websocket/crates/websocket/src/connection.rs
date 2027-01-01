use alloc::vec::Vec;
use core::cell::Cell;
use core::ops::Range;

use crate::error::{ReceiveError, SendError};
use crate::header::{FrameHeader, HEADER_BYTES_MAX, HeaderRead, decode_header, header_len};
#[cfg(feature = "sim")]
use crate::sim::Canary;

pub const FRAME_BYTES_MAX: usize = 1 << 20;

pub const MESSAGE_BYTES_MAX: usize = 1 << 20;

pub const MESSAGE_BYTES_KEPT: usize = 64 * 1024;

pub const MESSAGE_BYTES_FIRST: usize = 4096;

pub const CONTROL_BYTES_MAX: usize = 125;

pub const CLOSE_REASON_BYTES_MAX: usize = CONTROL_BYTES_MAX - 2;

const _: () = assert!(FRAME_BYTES_MAX as u64 <= i64::MAX as u64);
const _: () = assert!(MESSAGE_BYTES_KEPT <= MESSAGE_BYTES_MAX);
const _: () = assert!(MESSAGE_BYTES_FIRST <= MESSAGE_BYTES_KEPT);

pub(crate) const CONTINUATION: u8 = 0;
pub(crate) const TEXT: u8 = 1;
pub(crate) const BINARY: u8 = 2;
pub(crate) const CLOSE: u8 = 8;
pub(crate) const PING: u8 = 9;
pub(crate) const PONG: u8 = 10;

const PROTOCOL_ERROR: u16 = 1002;
const PROTOCOL_REASON: &str = "Protocol violation";

pub const fn close_code_is_valid(code: u16) -> bool {
    matches!(code, 1000..=1003 | 1007..=1013 | 3000..=4999)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Close<'a> {
    pub code: u16,
    pub reason: &'a str,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Event<'a> {
    Text(&'a str),
    Binary(&'a [u8]),
    Ping(&'a [u8]),
    Pong(&'a [u8]),
    Close(Option<Close<'a>>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Received<'a> {
    pub consumed: usize,
    pub event: Option<Event<'a>>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum State {
    Open,
    CloseSent,
    CloseReceived,
    Closed,
    Failed,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    Text,
    Binary,
}

#[derive(Debug, Clone, Copy)]
struct Frame {
    opcode: u8,
    fin: bool,
    len: usize,
    got: usize,
}

#[derive(Debug, Clone, Copy)]
enum Source {
    Input(usize, usize),
    Message,
}

#[derive(Debug, Clone, Copy)]
enum Found {
    Data(Kind, Source),
    Ping(usize),
    Pong(usize),
    Close(Option<(u16, usize)>),
    ProtocolClose,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Owed {
    Nothing,
    Pong(usize),
    Close(usize),
}

#[derive(Debug)]
pub struct Connection {
    state: Cell<State>,
    head: [u8; HEADER_BYTES_MAX],
    head_len: usize,
    frame: Option<Frame>,
    kind: Option<Kind>,
    message: Vec<u8>,
    text_valid: usize,
    ready: bool,
    control: [u8; CONTROL_BYTES_MAX],
    owed: Owed,
    owed_payload: [u8; CONTROL_BYTES_MAX],
    #[cfg(feature = "sim")]
    pub(crate) armed: Option<Canary>,
}

impl Default for Connection {
    fn default() -> Self {
        Self::new()
    }
}

impl Connection {
    pub const fn new() -> Self {
        Self {
            state: Cell::new(State::Open),
            head: [0; HEADER_BYTES_MAX],
            head_len: 0,
            frame: None,
            kind: None,
            message: Vec::new(),
            text_valid: 0,
            ready: false,
            control: [0; CONTROL_BYTES_MAX],
            owed: Owed::Nothing,
            owed_payload: [0; CONTROL_BYTES_MAX],
            #[cfg(feature = "sim")]
            armed: None,
        }
    }

    pub fn state(&self) -> State {
        self.state.get()
    }

    pub const fn owes_control(&self) -> bool {
        !matches!(self.owed, Owed::Nothing)
    }

    #[cfg(feature = "sim")]
    pub(crate) fn armed(&self, canary: Canary) -> bool {
        self.armed == Some(canary)
    }

    #[cfg(not(feature = "sim"))]
    #[expect(clippy::unused_self, reason = "the sim build reads the armed canary")]
    #[inline]
    pub(crate) const fn armed(&self, _: crate::Unarmed) -> bool {
        false
    }

    pub fn receive<'a>(&'a mut self, input: &'a [u8]) -> Result<Received<'a>, ReceiveError> {
        let step = self.step(input);
        if step.is_err() {
            self.state.set(State::Failed);
        }
        let (consumed, found) = step?;
        let this: &'a Self = self;
        let event = match found {
            None => None,
            Some(found) => Some(this.event(input, found)?),
        };
        Ok(Received { consumed, event })
    }

    fn event<'a>(&'a self, input: &'a [u8], found: Found) -> Result<Event<'a>, ReceiveError> {
        Ok(match found {
            Found::Data(kind, source) => {
                let bytes = match source {
                    Source::Input(start, end) => input.get(start..end).unwrap_or_default(),
                    Source::Message => &self.message,
                };
                match kind {
                    Kind::Binary => Event::Binary(bytes),
                    Kind::Text => Event::Text(self.text(bytes)?),
                }
            }
            Found::Ping(len) => Event::Ping(self.control.get(..len).unwrap_or_default()),
            Found::Pong(len) => Event::Pong(self.control.get(..len).unwrap_or_default()),
            Found::Close(None) => Event::Close(None),
            Found::Close(Some((code, len))) => {
                let reason = self.control.get(2..len).unwrap_or_default();
                Event::Close(Some(Close {
                    code,
                    reason: core::str::from_utf8(reason).unwrap_or_default(),
                }))
            }
            Found::ProtocolClose => Event::Close(Some(Close {
                code: PROTOCOL_ERROR,
                reason: PROTOCOL_REASON,
            })),
        })
    }

    fn text<'a>(&self, bytes: &'a [u8]) -> Result<&'a str, ReceiveError> {
        if self.armed(crate::canary!(TextUnchecked)) {
            return Ok(core::str::from_utf8(bytes).unwrap_or("\u{fffd}"));
        }
        core::str::from_utf8(bytes).map_err(|_| {
            self.state.set(State::Failed);
            ReceiveError::InvalidUtf8
        })
    }

    fn step(&mut self, input: &[u8]) -> Result<(usize, Option<Found>), ReceiveError> {
        if self.ready {
            self.ready = false;
            self.release_message();
        }
        if input.is_empty() {
            return Ok((0, None));
        }
        match self.state.get() {
            State::Failed => return Err(ReceiveError::Failed),
            State::CloseReceived | State::Closed => return Err(ReceiveError::AfterClose),
            State::Open | State::CloseSent => {}
        }
        let mut consumed = 0;
        if self.frame.is_none() {
            consumed = self.read_header(input)?;
            if self.frame.is_none() {
                return Ok((consumed, None));
            }
        }
        let rest = input.get(consumed..).unwrap_or_default();
        self.read_payload(rest, consumed)
    }

    fn release_message(&mut self) {
        self.message.clear();
        self.text_valid = 0;
        if self.message.capacity() > MESSAGE_BYTES_KEPT {
            self.message.shrink_to(MESSAGE_BYTES_KEPT);
        }
    }

    fn fill_head(&mut self, input: &[u8], taken: usize, need: usize) -> usize {
        let take = need
            .saturating_sub(self.head_len)
            .min(input.len().saturating_sub(taken));
        let from = input.get(taken..taken + take).unwrap_or_default();
        if let Some(to) = self.head.get_mut(self.head_len..self.head_len + take) {
            to.copy_from_slice(from);
        }
        self.head_len += take;
        if self.armed(crate::canary!(SplitHeaderSkipsByte)) && take > 0 && self.head_len < need {
            self.head_len += 1;
        }
        taken + take
    }

    fn read_header(&mut self, input: &[u8]) -> Result<usize, ReceiveError> {
        let mut taken = self.fill_head(input, 0, 2);
        if self.head_len < 2 {
            return Ok(taken);
        }
        taken = self.fill_head(input, taken, header_len(self.head[1]));
        match decode_header(&self.head, self.head_len) {
            HeaderRead::Partial => Ok(taken),
            HeaderRead::Done { header, header_len } => {
                assert!(
                    header_len == self.head_len,
                    "a header is read to its last byte"
                );
                self.head_len = 0;
                self.frame = Some(self.check(&header)?);
                Ok(taken)
            }
        }
    }

    fn check(&mut self, header: &FrameHeader) -> Result<Frame, ReceiveError> {
        if header.rsv != 0 {
            return Err(ReceiveError::ReservedBits);
        }
        if header.mask.is_some() && !self.armed(crate::canary!(MaskedServerFrameAccepted)) {
            return Err(ReceiveError::MaskedFrame);
        }
        let len = usize::try_from(header.payload_len).unwrap_or(usize::MAX);
        let opcode = header.opcode;
        if opcode >= CLOSE {
            if !matches!(opcode, CLOSE | PING | PONG) {
                return Err(ReceiveError::ReservedOpcode);
            }
            if !header.fin {
                return Err(ReceiveError::FragmentedControl);
            }
            if len > CONTROL_BYTES_MAX {
                return Err(ReceiveError::ControlTooLarge);
            }
        } else {
            self.check_data(opcode, len)?;
        }
        Ok(Frame {
            opcode,
            fin: header.fin,
            len,
            got: 0,
        })
    }

    fn check_data(&mut self, opcode: u8, len: usize) -> Result<(), ReceiveError> {
        if len > FRAME_BYTES_MAX && !self.armed(crate::canary!(OversizeAccepted)) {
            return Err(ReceiveError::FrameTooLarge);
        }
        match (opcode, self.kind) {
            (CONTINUATION, None) => return Err(ReceiveError::UnexpectedContinuation),
            (CONTINUATION, Some(_)) => {}
            (TEXT | BINARY, Some(_)) => return Err(ReceiveError::ExpectedContinuation),
            (TEXT, None) => self.kind = Some(Kind::Text),
            (BINARY, None) => self.kind = Some(Kind::Binary),
            _ => return Err(ReceiveError::ReservedOpcode),
        }
        if self.message.len().saturating_add(len) > MESSAGE_BYTES_MAX
            && !self.armed(crate::canary!(OversizeAccepted))
        {
            return Err(ReceiveError::MessageTooLarge);
        }
        Ok(())
    }

    fn read_payload(
        &mut self,
        rest: &[u8],
        consumed: usize,
    ) -> Result<(usize, Option<Found>), ReceiveError> {
        let Some(mut frame) = self.frame else {
            return Ok((consumed, None));
        };
        if frame.opcode < CLOSE
            && frame.got == 0
            && frame.fin
            && frame.opcode != CONTINUATION
            && rest.len() >= frame.len
        {
            self.frame = None;
            let kind = self.kind.take().unwrap_or(Kind::Binary);
            let end = consumed + frame.len;
            return Ok((end, Some(Found::Data(kind, Source::Input(consumed, end)))));
        }
        let take = (frame.len - frame.got).min(rest.len());
        let chunk = rest.get(..take).unwrap_or_default();
        if frame.opcode < CLOSE {
            self.collect(chunk, frame.opcode == CONTINUATION && frame.got == 0)?;
        } else if let Some(to) = self.control.get_mut(frame.got..frame.got + take) {
            to.copy_from_slice(chunk);
        }
        frame.got += take;
        let consumed = consumed + take;
        if frame.got < frame.len {
            self.frame = Some(frame);
            return Ok((consumed, None));
        }
        self.frame = None;
        if frame.opcode >= CLOSE {
            return Ok((consumed, self.control_done(frame)?));
        }
        if !frame.fin {
            return Ok((consumed, None));
        }
        self.ready = true;
        let kind = self.kind.take().unwrap_or(Kind::Binary);
        Ok((consumed, Some(Found::Data(kind, Source::Message))))
    }

    fn collect(&mut self, chunk: &[u8], first_of_continuation: bool) -> Result<(), ReceiveError> {
        if self.armed(crate::canary!(ContinuationDropsFirstByte)) && first_of_continuation {
            let tail = chunk.get(1..).unwrap_or_default();
            return self.append(tail);
        }
        self.append(chunk)
    }

    fn append(&mut self, chunk: &[u8]) -> Result<(), ReceiveError> {
        if self.message.capacity() == 0 {
            self.message
                .try_reserve(MESSAGE_BYTES_FIRST)
                .map_err(|_| ReceiveError::OutOfMemory)?;
        }
        self.message
            .try_reserve(chunk.len())
            .map_err(|_| ReceiveError::OutOfMemory)?;
        self.message.extend_from_slice(chunk);
        if self.kind == Some(Kind::Text) && !self.armed(crate::canary!(TextUnchecked)) {
            self.check_text()?;
        }
        Ok(())
    }

    fn check_text(&mut self) -> Result<(), ReceiveError> {
        let unchecked = self.message.get(self.text_valid..).unwrap_or_default();
        match core::str::from_utf8(unchecked) {
            Ok(_) => self.text_valid = self.message.len(),
            Err(error) if error.error_len().is_none() => self.text_valid += error.valid_up_to(),
            Err(_) => return Err(ReceiveError::InvalidUtf8),
        }
        Ok(())
    }

    fn control_done(&mut self, frame: Frame) -> Result<Option<Found>, ReceiveError> {
        let len = frame.len;
        match frame.opcode {
            PING => {
                if self.state.get() == State::Open && !self.armed(crate::canary!(PingUnanswered)) {
                    self.owe(Owed::Pong(len), len);
                }
                Ok(Some(Found::Ping(len)))
            }
            PONG => Ok(Some(Found::Pong(len))),
            _ => self.close_received(len),
        }
    }

    fn owe(&mut self, owed: Owed, len: usize) {
        if matches!(self.owed, Owed::Close(_)) {
            return;
        }
        if let (Some(to), Some(from)) = (self.owed_payload.get_mut(..len), self.control.get(..len))
        {
            to.copy_from_slice(from);
        }
        self.owed = owed;
    }

    fn close_received(&mut self, len: usize) -> Result<Option<Found>, ReceiveError> {
        let found = match len {
            0 => Found::Close(None),
            1 => return Err(ReceiveError::CloseLength),
            _ => {
                let code = u16::from_be_bytes([self.control[0], self.control[1]]);
                let reason = self.control.get(2..len).unwrap_or_default();
                if core::str::from_utf8(reason).is_err() {
                    return Err(ReceiveError::InvalidUtf8);
                }
                if close_code_is_valid(code) {
                    Found::Close(Some((code, len)))
                } else {
                    Found::ProtocolClose
                }
            }
        };
        if self.state.get() == State::CloseSent {
            self.state.set(State::Closed);
            return Ok(Some(found));
        }
        self.state.set(State::CloseReceived);
        if self.armed(crate::canary!(CloseNotEchoed)) {
            self.owed = Owed::Nothing;
            return Ok(Some(found));
        }
        if matches!(found, Found::ProtocolClose) {
            self.write_protocol_reply();
        } else {
            self.owed = Owed::Nothing;
            self.owe(Owed::Close(len), len);
        }
        Ok(Some(found))
    }

    fn write_protocol_reply(&mut self) {
        let reason = PROTOCOL_REASON.as_bytes();
        let len = 2 + reason.len();
        if let Some(to) = self.owed_payload.get_mut(..len) {
            let (code, text) = to.split_at_mut(2);
            code.copy_from_slice(&PROTOCOL_ERROR.to_be_bytes());
            text.copy_from_slice(reason);
        }
        self.owed = Owed::Close(len);
    }

    pub fn poll_transmit(
        &mut self,
        mask: [u8; 4],
        out: &mut [u8],
    ) -> Result<Option<usize>, SendError> {
        match self.owed {
            Owed::Nothing => Ok(None),
            Owed::Pong(len) => {
                let payload = self.owed_payload.get(..len).unwrap_or_default();
                let written = crate::encode::encode_frame(PONG, payload, mask, out)?;
                self.owed = Owed::Nothing;
                Ok(Some(written))
            }
            Owed::Close(len) => {
                let payload = self.owed_payload.get(..len).unwrap_or_default();
                let written = crate::encode::encode_frame(CLOSE, payload, mask, out)?;
                self.owed = Owed::Nothing;
                self.state.set(State::Closed);
                Ok(Some(written))
            }
        }
    }

    fn sending(&self) -> Result<(), SendError> {
        if self.state.get() == State::Open {
            Ok(())
        } else {
            Err(SendError::Closed)
        }
    }

    pub fn send_binary(
        &mut self,
        payload: &[u8],
        mask: [u8; 4],
        out: &mut [u8],
    ) -> Result<usize, SendError> {
        self.sending()?;
        self.encode(BINARY, payload, mask, out)
    }

    pub fn send_text(
        &mut self,
        text: &str,
        mask: [u8; 4],
        out: &mut [u8],
    ) -> Result<usize, SendError> {
        self.sending()?;
        self.encode(TEXT, text.as_bytes(), mask, out)
    }

    fn encode(
        &self,
        opcode: u8,
        payload: &[u8],
        mask: [u8; 4],
        out: &mut [u8],
    ) -> Result<usize, SendError> {
        let written = crate::encode::encode_frame(opcode, payload, mask, out)?;
        if self.armed(crate::canary!(MaskSkipsLastByte)) && !payload.is_empty() {
            let key = mask
                .get((payload.len() - 1) % 4)
                .copied()
                .unwrap_or_default();
            if let Some(byte) = out.get_mut(written - 1) {
                *byte ^= key;
            }
        }
        Ok(written)
    }

    pub fn send_binary_in_place(
        &mut self,
        buf: &mut [u8],
        payload_len: usize,
        mask: [u8; 4],
    ) -> Result<Range<usize>, SendError> {
        self.sending()?;
        crate::encode::encode_in_place(BINARY, buf, payload_len, mask)
    }

    pub fn ping(
        &mut self,
        payload: &[u8],
        mask: [u8; 4],
        out: &mut [u8],
    ) -> Result<usize, SendError> {
        self.sending()?;
        if payload.len() > CONTROL_BYTES_MAX {
            return Err(SendError::ControlTooLarge);
        }
        crate::encode::encode_frame(PING, payload, mask, out)
    }

    pub fn close(
        &mut self,
        close: Option<Close<'_>>,
        mask: [u8; 4],
        out: &mut [u8],
    ) -> Result<usize, SendError> {
        self.sending()?;
        let mut payload = [0; CONTROL_BYTES_MAX];
        let len = match close {
            None => 0,
            Some(Close { code, reason }) => {
                if !close_code_is_valid(code) {
                    return Err(SendError::CloseCode);
                }
                let reason = reason.as_bytes();
                let Some(to) = payload.get_mut(2..2 + reason.len()) else {
                    return Err(SendError::ControlTooLarge);
                };
                to.copy_from_slice(reason);
                payload[..2].copy_from_slice(&code.to_be_bytes());
                2 + reason.len()
            }
        };
        let written =
            crate::encode::encode_frame(CLOSE, payload.get(..len).unwrap_or_default(), mask, out)?;
        self.state.set(State::CloseSent);
        self.owed = Owed::Nothing;
        Ok(written)
    }
}
