use alloc::boxed::Box;
use alloc::string::String;
use alloc::vec::Vec;

use websocket::{Connection, Event, Opening, Scheme, Target, Upgrade};

use crate::crypt::KEY_LEN;
use crate::gateway::{
    Accepted, Claiming, FRAME_LEN_MAX, GatewayError, Greeted, Identity, Offered, PACKET_AT, Proved,
    Pushed, SUPPORTED_PROTOCOL, Session,
};
use crate::packet::FORWARD_LEN_MAX;
use crate::rng::Drbg;

const HEAD_LEN_MAX: usize = 8 * 1024;
pub const INPUT_LEN_MAX: usize = 128 * 1024;
pub const OUTPUT_LEN_MAX: usize = 256 * 1024;
const CONGESTED_LEN: usize = 32 * 1024;
const TEXT_ROOM: usize = 4096;
const FRAME_AT: usize = websocket::HEADER_BYTES_MAX;
const FRAME_ROOM: usize = FRAME_AT + FRAME_LEN_MAX;
const REQUEST_LEN_MAX: usize = 2048;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LinkError {
    Upgrade,
    WebSocket,
    Closed,
    Overflow,
    Gateway(GatewayError),
}

impl From<GatewayError> for LinkError {
    fn from(error: GatewayError) -> Self {
        Self::Gateway(error)
    }
}

enum Phase {
    Upgrading(Opening),
    Greeted(Greeted),
    Offered(Offered),
    Proved(Proved),
    Accepted(Accepted),
    Claiming(Claiming),
    Open(Session),
    Failed,
}

pub struct Link {
    phase: Phase,
    socket: Connection,
    gateway: [u8; KEY_LEN],
    input: Vec<u8>,
    output: Vec<u8>,
    sent: usize,
    frame: Box<[u8; FRAME_ROOM]>,
    message: Vec<u8>,
}

pub struct Address<'a> {
    pub host: &'a str,
    pub port: u16,
    pub tls: bool,
    pub identity: [u8; KEY_LEN],
}

impl Link {
    pub fn new(address: &Address<'_>, rng: &mut Drbg) -> Result<Self, LinkError> {
        let scheme = if address.tls { Scheme::Wss } else { Scheme::Ws };
        let target = Target {
            scheme,
            host: address.host,
            port: address.port,
            path: "/",
        };
        let mut output = alloc::vec![0u8; REQUEST_LEN_MAX];
        let nonce = rng.array();
        let (opening, len) =
            websocket::open(&target, &nonce, &mut output).map_err(|_| LinkError::Upgrade)?;
        output.truncate(len);
        Ok(Self {
            phase: Phase::Upgrading(opening),
            socket: Connection::new(),
            gateway: address.identity,
            input: Vec::new(),
            output,
            sent: 0,
            frame: Box::new([0; FRAME_ROOM]),
            message: Vec::new(),
        })
    }

    pub fn is_open(&self) -> bool {
        matches!(self.phase, Phase::Open(_))
    }

    pub fn congested(&self) -> bool {
        self.output.len() - self.sent > CONGESTED_LEN
    }

    pub fn output(&self) -> &[u8] {
        let (_, unsent) = self.output.split_at(self.sent);
        unsent
    }

    pub fn wrote(&mut self, len: usize) {
        self.sent += len;
        assert!(self.sent <= self.output.len());
        if self.sent == self.output.len() {
            self.output.clear();
            self.sent = 0;
        } else if self.sent >= OUTPUT_LEN_MAX / 2 {
            self.output.drain(..self.sent);
            self.sent = 0;
        }
    }

    pub fn receive(
        &mut self,
        bytes: &[u8],
        identity: &Identity,
        rng: &mut Drbg,
        mut pushed: impl FnMut(Pushed<'_>),
    ) -> Result<(), LinkError> {
        if self.input.len() + bytes.len() > INPUT_LEN_MAX {
            return Err(LinkError::Overflow);
        }
        self.input.extend_from_slice(bytes);
        let result = self.advance(identity, rng, &mut pushed);
        if result.is_err() {
            self.phase = Phase::Failed;
        }
        result
    }

    fn advance(
        &mut self,
        identity: &Identity,
        rng: &mut Drbg,
        pushed: &mut impl FnMut(Pushed<'_>),
    ) -> Result<(), LinkError> {
        if matches!(self.phase, Phase::Upgrading(_)) {
            self.upgrade(rng)?;
        }
        if matches!(self.phase, Phase::Upgrading(_)) {
            return Ok(());
        }
        let input = core::mem::take(&mut self.input);
        let mut rest = input.as_slice();
        // Bound: each pass consumes at least one of at most INPUT_LEN_MAX bytes or ends.
        while !rest.is_empty() {
            let consumed = self.step(rest, identity, rng, pushed)?;
            if consumed == 0 {
                break;
            }
            let (_, after) = rest.split_at(consumed.min(rest.len()));
            rest = after;
        }
        let consumed = input.len() - rest.len();
        self.input = input;
        self.input.drain(..consumed);
        self.answer_controls(rng)
    }

    fn upgrade(&mut self, rng: &mut Drbg) -> Result<(), LinkError> {
        let Phase::Upgrading(opening) = core::mem::replace(&mut self.phase, Phase::Failed) else {
            return Err(LinkError::Upgrade);
        };
        let upgrade = opening.read_response(&self.input);
        match upgrade.map_err(|_| LinkError::Upgrade)? {
            Upgrade::Partial(opening) => {
                if self.input.len() > HEAD_LEN_MAX {
                    return Err(LinkError::Upgrade);
                }
                self.phase = Phase::Upgrading(opening);
            }
            Upgrade::Open {
                connection,
                head_len,
            } => {
                self.socket = connection;
                self.input.drain(..head_len);
                self.phase = Phase::Greeted(Greeted::new(self.gateway));
                self.send_text(SUPPORTED_PROTOCOL, rng)?;
            }
        }
        Ok(())
    }

    fn step(
        &mut self,
        input: &[u8],
        identity: &Identity,
        rng: &mut Drbg,
        pushed: &mut impl FnMut(Pushed<'_>),
    ) -> Result<usize, LinkError> {
        let received = self.socket.receive(input);
        let received = received.map_err(|_| LinkError::WebSocket)?;
        let consumed = received.consumed;
        match received.event {
            Some(Event::Text(text)) => {
                let text = String::from(text);
                self.on_text(&text, identity, rng)?;
            }
            Some(Event::Binary(frame)) => {
                self.message.clear();
                self.message.extend_from_slice(frame);
                let Phase::Open(session) = &self.phase else {
                    return Err(LinkError::Gateway(GatewayError::Unexpected));
                };
                match session.open(&mut self.message) {
                    Ok(message) => pushed(message),
                    Err(GatewayError::Sealed) => {}
                    Err(error) => return Err(error.into()),
                }
            }
            Some(Event::Close(_)) => return Err(LinkError::Closed),
            Some(Event::Ping(_) | Event::Pong(_)) | None => {}
        }
        Ok(consumed)
    }

    fn on_text(
        &mut self,
        text: &str,
        identity: &Identity,
        rng: &mut Drbg,
    ) -> Result<(), LinkError> {
        let phase = core::mem::replace(&mut self.phase, Phase::Failed);
        self.phase = match phase {
            Phase::Greeted(greeted) => {
                let (offered, answer) = greeted.read(text, identity, rng)?;
                self.send_text(&answer, rng)?;
                Phase::Offered(offered)
            }
            Phase::Offered(offered) => {
                let (proved, answer) = offered.read(text, identity, rng)?;
                self.send_text(&answer, rng)?;
                Phase::Proved(proved)
            }
            Phase::Proved(proved) => Phase::Accepted(proved.read(text)?),
            Phase::Accepted(accepted) => {
                let (claiming, answer) = accepted.read(text)?;
                self.send_text(answer, rng)?;
                Phase::Claiming(claiming)
            }
            Phase::Claiming(claiming) => Phase::Open(claiming.read(text)?),
            Phase::Open(mut session) => {
                session.on_text(text)?;
                Phase::Open(session)
            }
            Phase::Upgrading(_) | Phase::Failed => return Err(LinkError::WebSocket),
        };
        Ok(())
    }

    fn send_text(&mut self, text: &str, rng: &mut Drbg) -> Result<(), LinkError> {
        let at = self.output.len();
        let room = text.len() + websocket::HEADER_BYTES_MAX;
        if room > TEXT_ROOM || at + room > OUTPUT_LEN_MAX {
            return Err(LinkError::Overflow);
        }
        self.output.resize(at + room, 0);
        let (_, slot) = self.output.split_at_mut(at);
        let written = self.socket.send_text(text, rng.array(), slot);
        self.output
            .truncate(at + written.map_err(|_| LinkError::WebSocket)?);
        Ok(())
    }

    fn answer_controls(&mut self, rng: &mut Drbg) -> Result<(), LinkError> {
        if !self.socket.owes_control() {
            return Ok(());
        }
        let mut slot = [0u8; websocket::HEADER_BYTES_MAX + websocket::CONTROL_BYTES_MAX];
        let written = self.socket.poll_transmit(rng.array(), &mut slot);
        if let Some(len) = written.map_err(|_| LinkError::WebSocket)? {
            let (frame, _) = slot.split_at(len);
            self.push(frame)?;
        }
        Ok(())
    }

    fn push(&mut self, frame: &[u8]) -> Result<(), LinkError> {
        if self.output.len() + frame.len() > OUTPUT_LEN_MAX {
            return Err(LinkError::Overflow);
        }
        self.output.extend_from_slice(frame);
        Ok(())
    }

    pub fn has_room(&self) -> bool {
        self.output.len() + FRAME_ROOM <= OUTPUT_LEN_MAX
    }

    pub fn send_packet<E>(
        &mut self,
        rng: &mut Drbg,
        write: impl FnOnce(&mut [u8; FORWARD_LEN_MAX]) -> Result<Option<usize>, E>,
    ) -> Result<Option<Result<bool, E>>, LinkError> {
        let Phase::Open(session) = &self.phase else {
            return Ok(None);
        };
        let (_, frame) = self.frame.split_at_mut(FRAME_AT);
        let Ok(frame): Result<&mut [u8; FRAME_LEN_MAX], _> = frame.try_into() else {
            return Err(LinkError::Overflow);
        };
        let (_, packet) = frame.split_at_mut(PACKET_AT);
        let Some(packet) = packet.first_chunk_mut::<FORWARD_LEN_MAX>() else {
            return Err(LinkError::Overflow);
        };
        let len = match write(packet) {
            Ok(Some(len)) => len,
            Ok(None) => return Ok(Some(Ok(false))),
            Err(error) => return Ok(Some(Err(error))),
        };
        let sealed_len = session.seal(rng, frame, len)?.len();
        let range = self
            .socket
            .send_binary_in_place(self.frame.as_mut_slice(), sealed_len, rng.array())
            .map_err(|_| LinkError::WebSocket)?;
        let framed = self.frame.get(range).ok_or(LinkError::Overflow)?;
        if self.output.len() + framed.len() > OUTPUT_LEN_MAX {
            return Err(LinkError::Overflow);
        }
        self.output.extend_from_slice(framed);
        Ok(Some(Ok(true)))
    }
}
