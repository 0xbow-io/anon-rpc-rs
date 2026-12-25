use alloc::vec::Vec;

use crate::cell::{self, CELL_BODY_LEN, Command, RawCell};
use crate::cgo::{CGO_MATERIAL_LEN, CgoLayer};
use crate::congestion::negotiate::EXT_CC_REQUEST;
use crate::crypt::{
    Body, ClientCrypt, CryptError, HOPS_MAX, SendmeTag, TOR1_MATERIAL_LEN, Tor1Layer,
};
use crate::handshake::{
    CREATE2_HEADER_LEN, FAST_KEY_LEN, FastClient, HandshakeError, KEY_LEN,
    NTOR3_CIRCUIT_VERIFICATION, Ntor3Client, Ntor3Key, NtorClient, NtorKey,
};
use crate::relay::{
    self, HANDSHAKE_NTOR, HANDSHAKE_NTOR_V3, LinkSpecifier, RelayCommand, RelayError, RelayFormat,
};
use crate::rng::Drbg;
use crate::wire::Reader;

pub const RELAY_EARLY_MAX: u8 = 8;
pub const CIRC_ID_INITIATOR_BIT: u32 = 0x8000_0000;
pub const DESTROY_REASON_NONE: u8 = 0;
pub const DESTROY_REASON_PROTOCOL: u8 = 1;
pub const DESTROY_REASON_FINISHED: u8 = 9;

pub const PROTOCOL_RELAY: u8 = 2;
pub const RELAY_NTOR: u8 = 2;
pub const RELAY_EXTEND_IPV6: u8 = 3;
pub const RELAY_NTOR_V3: u8 = 4;
pub const RELAY_NEGOTIATE_SUBPROTO: u8 = 5;
pub const RELAY_CRYPT_CGO: u8 = 6;
pub const RELAY_PROTOCOLS: u64 = (1 << RELAY_NTOR)
    | (1 << RELAY_EXTEND_IPV6)
    | (1 << RELAY_NTOR_V3)
    | (1 << RELAY_NEGOTIATE_SUBPROTO)
    | (1 << RELAY_CRYPT_CGO);
pub const EXT_SUBPROTOCOL_REQUEST: u8 = 3;
const SUBPROTOCOL_PAIR_LEN: usize = 2;

const _: () = assert!(RELAY_PROTOCOLS == 0b111_1100);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ntor3Request {
    Plain,
    CongestionControl,
    Cgo,
}

impl Ntor3Request {
    pub fn message(self) -> &'static [u8] {
        match self {
            Self::Plain => &[0],
            Self::CongestionControl => &[1, EXT_CC_REQUEST, 0],
            Self::Cgo => &[
                2,
                EXT_CC_REQUEST,
                0,
                EXT_SUBPROTOCOL_REQUEST,
                2,
                PROTOCOL_RELAY,
                RELAY_CRYPT_CGO,
            ],
        }
    }

    pub fn of(message: &[u8]) -> Option<Self> {
        let mut reader = Reader::new(message);
        let count = reader.u8().ok()?;
        let (mut cc, mut cgo, mut framed) = (false, false, true);
        // Bound: `count` is one octet, so at most 255 extensions.
        for _ in 0..count {
            let Some((kind, body)) = extension(&mut reader) else {
                framed = false;
                break;
            };
            let wants_cgo = if kind == EXT_SUBPROTOCOL_REQUEST {
                requests_cgo(body)
            } else {
                Some(false)
            };
            let Some(wants_cgo) = wants_cgo else {
                framed = false;
                break;
            };
            cc |= kind == EXT_CC_REQUEST;
            cgo |= wants_cgo;
        }
        if !framed {
            return None;
        }
        match (reader.is_empty(), cc, cgo) {
            (false, _, _) | (true, false, true) => None,
            (true, false, false) => Some(Self::Plain),
            (true, true, false) => Some(Self::CongestionControl),
            (true, true, true) => Some(Self::Cgo),
        }
    }

    pub fn congestion_control(self) -> bool {
        self != Self::Plain
    }
}

pub fn relay_supports_cgo(relay_mask: u64) -> bool {
    let wanted = (1 << RELAY_NEGOTIATE_SUBPROTO) | (1 << RELAY_CRYPT_CGO);
    relay_mask & wanted == wanted
}

pub fn hop_format(key: &HopKey, message: &[u8]) -> RelayFormat {
    match (key, Ntor3Request::of(message)) {
        (HopKey::Ntor3(_), Some(Ntor3Request::Cgo)) => RelayFormat::V1,
        _ => RelayFormat::V0,
    }
}

fn requests_cgo(body: &[u8]) -> Option<bool> {
    let (pairs, rest) = body.as_chunks::<SUBPROTOCOL_PAIR_LEN>();
    if !rest.is_empty() {
        return None;
    }
    Some(pairs.contains(&[PROTOCOL_RELAY, RELAY_CRYPT_CGO]))
}

fn extension<'a>(reader: &mut Reader<'a>) -> Option<(u8, &'a [u8])> {
    let Ok(kind) = reader.u8() else {
        return None;
    };
    let Ok(len) = reader.u8() else {
        return None;
    };
    match reader.take(usize::from(len)) {
        Ok(body) => Some((kind, body)),
        Err(_) => None,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CircuitError {
    Handshake(HandshakeError),
    Relay(RelayError),
    Crypt(CryptError),
    UnexpectedCell(u8),
    UnexpectedRelay(u8),
    Unrecognized,
    NotOpen,
    Busy,
    RelayEarlyExhausted,
    Destroyed(u8),
    Truncated(u8),
    BadExtensions,
    BadRequestExtensions,
}

impl From<HandshakeError> for CircuitError {
    fn from(error: HandshakeError) -> Self {
        Self::Handshake(error)
    }
}

impl From<RelayError> for CircuitError {
    fn from(error: RelayError) -> Self {
        Self::Relay(error)
    }
}

impl From<CryptError> for CircuitError {
    fn from(error: CryptError) -> Self {
        Self::Crypt(error)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum HopKey {
    Fast,
    Ntor(NtorKey),
    Ntor3(Ntor3Key),
}

enum Pending {
    Fast(FastClient),
    Ntor(NtorClient),
    Ntor3(Ntor3Client, Ntor3Request),
}

#[derive(Debug, PartialEq, Eq)]
pub enum Event<'a> {
    Extended {
        hop: usize,
        server_message: Vec<u8>,
    },
    Relay {
        hop: usize,
        tag: SendmeTag,
        cell: relay::RelayCell<'a>,
    },
    Destroyed {
        reason: u8,
    },
}

pub struct Circuit {
    id: u32,
    crypt: ClientCrypt,
    pending: Option<Pending>,
    relay_early_sent: u8,
    closed: Option<u8>,
    body: Body,
}

pub fn initiator_circ_id(rng: &mut Drbg) -> u32 {
    u32::from_be_bytes(rng.array()) | CIRC_ID_INITIATOR_BIT
}

impl Circuit {
    pub fn create(
        id: u32,
        key: HopKey,
        message: &[u8],
        rng: &mut Drbg,
        out: &mut Vec<u8>,
    ) -> Result<Self, CircuitError> {
        assert!(id & CIRC_ID_INITIATOR_BIT != 0);
        let mut circuit = Self {
            id,
            crypt: ClientCrypt::new(),
            pending: None,
            relay_early_sent: 0,
            closed: None,
            body: [0; CELL_BODY_LEN],
        };
        let mut onionskin = Vec::new();
        let (pending, handshake_type) = start(key, message, rng, &mut onionskin)?;
        circuit.pending = Some(pending);
        match handshake_type {
            None => cell::encode_fixed(id, Command::CreateFast, &onionskin, out),
            Some(handshake_type) => create2_cell(id, handshake_type, &onionskin, out)?,
        }
        Ok(circuit)
    }

    pub fn id(&self) -> u32 {
        self.id
    }

    pub fn hops(&self) -> usize {
        self.crypt.hops()
    }

    pub fn format(&self, hop: usize) -> Option<RelayFormat> {
        self.crypt.format(hop)
    }

    pub fn is_open(&self) -> bool {
        self.pending.is_none() && self.closed.is_none() && self.crypt.hops() > 0
    }

    pub fn closed(&self) -> Option<u8> {
        self.closed
    }

    pub fn extend(
        &mut self,
        specifiers: &[LinkSpecifier],
        key: HopKey,
        message: &[u8],
        rng: &mut Drbg,
        out: &mut Vec<u8>,
    ) -> Result<(), CircuitError> {
        if !self.is_open() {
            return Err(CircuitError::NotOpen);
        }
        if self.crypt.hops() >= HOPS_MAX {
            return Err(CircuitError::Crypt(CryptError::TooManyHops));
        }
        if self.crypt.has_virtual() {
            return Err(CircuitError::Crypt(CryptError::VirtualHopPresent));
        }
        if self.relay_early_sent >= RELAY_EARLY_MAX {
            return Err(CircuitError::RelayEarlyExhausted);
        }
        let mut onionskin = Vec::new();
        let (pending, handshake_type) = start(key, message, rng, &mut onionskin)?;
        let handshake_type =
            handshake_type.ok_or(CircuitError::UnexpectedCell(Command::CreateFast as u8))?;
        let data = relay::extend2(specifiers, handshake_type, &onionskin)?;
        let last = self.crypt.hops() - 1;
        self.send_on(
            Command::RelayEarly,
            last,
            RelayCommand::Extend2,
            0,
            &data,
            rng,
            out,
        )?;
        self.relay_early_sent += 1;
        self.pending = Some(pending);
        Ok(())
    }

    pub fn join_virtual(
        &mut self,
        material: &[u8; crate::onion::crypt::MATERIAL_LEN],
    ) -> Result<usize, CircuitError> {
        if !self.is_open() {
            return Err(CircuitError::NotOpen);
        }
        let (layer, _binding) = crate::onion::crypt::HsLayer::new(material);
        self.crypt.push_virtual(layer)?;
        Ok(self.crypt.hops() - 1)
    }

    #[expect(clippy::too_many_arguments, reason = "one relay cell's every field")]
    fn send_on(
        &mut self,
        link_command: Command,
        hop: usize,
        command: RelayCommand,
        stream_id: u16,
        data: &[u8],
        drbg: &mut Drbg,
        out: &mut Vec<u8>,
    ) -> Result<SendmeTag, CircuitError> {
        let format = self
            .crypt
            .format(hop)
            .ok_or(CircuitError::Crypt(CryptError::NoSuchHop))?;
        let mut body = format.encode(command, stream_id, data, drbg)?;
        let tag = self.crypt.encrypt(hop, link_command as u8, &mut body)?;
        cell::encode_fixed(self.id, link_command, &body, out);
        Ok(tag)
    }

    pub fn send(
        &mut self,
        hop: usize,
        command: RelayCommand,
        stream_id: u16,
        data: &[u8],
        rng: &mut Drbg,
        out: &mut Vec<u8>,
    ) -> Result<SendmeTag, CircuitError> {
        if !self.is_open() {
            return Err(CircuitError::NotOpen);
        }
        self.send_on(Command::Relay, hop, command, stream_id, data, rng, out)
    }

    pub fn destroy(&mut self, reason: u8, out: &mut Vec<u8>) {
        if self.closed.is_none() {
            cell::encode_fixed(self.id, Command::Destroy, &[reason], out);
            self.closed = Some(reason);
        }
    }

    pub fn on_cell(&mut self, raw: &RawCell<'_>) -> Result<Event<'_>, CircuitError> {
        assert_eq!(raw.circ_id, self.id);
        if let Some(reason) = self.closed {
            return Err(CircuitError::Destroyed(reason));
        }
        let result = match raw.command {
            Command::CreatedFast | Command::Created2 => self.on_created(raw),
            Command::Relay => self.on_relay(raw.body),
            Command::Destroy => {
                let reason = raw.body.first().copied().unwrap_or(DESTROY_REASON_NONE);
                self.closed = Some(reason);
                Ok(Inbound::Destroyed { reason })
            }
            other => Err(CircuitError::UnexpectedCell(other as u8)),
        };
        match result {
            Err(error) => {
                self.closed = Some(DESTROY_REASON_PROTOCOL);
                Err(error)
            }
            Ok(Inbound::Extended {
                hop,
                server_message,
            }) => Ok(Event::Extended {
                hop,
                server_message,
            }),
            Ok(Inbound::Destroyed { reason }) => Ok(Event::Destroyed { reason }),
            Ok(Inbound::Relay { hop, tag, format }) => Ok(Event::Relay {
                hop,
                tag,
                cell: format.decode(&self.body)?,
            }),
        }
    }

    fn on_created(&mut self, raw: &RawCell<'_>) -> Result<Inbound, CircuitError> {
        if self.crypt.hops() != 0 {
            return Err(CircuitError::UnexpectedCell(raw.command as u8));
        }
        let reply = match (raw.command, &self.pending) {
            (Command::CreatedFast, Some(Pending::Fast(_))) => raw.body,
            (Command::Created2, Some(Pending::Ntor(_) | Pending::Ntor3(..))) => {
                length_prefixed(raw.body)?
            }
            _ => return Err(CircuitError::UnexpectedCell(raw.command as u8)),
        };
        let server_message = self.finish(reply)?;
        Ok(Inbound::Extended {
            hop: 0,
            server_message,
        })
    }

    fn finish(&mut self, reply: &[u8]) -> Result<Vec<u8>, CircuitError> {
        let pending = self.pending.take().ok_or(CircuitError::Unrecognized)?;
        let mut material = [0u8; TOR1_MATERIAL_LEN];
        let mut server_message = Vec::new();
        match pending {
            Pending::Fast(client) => client.finish(reply, &mut material)?,
            Pending::Ntor(client) => client.finish(reply, &mut material)?,
            Pending::Ntor3(client, request) => {
                let mut stream =
                    client.finish(reply, NTOR3_CIRCUIT_VERIFICATION, &mut server_message)?;
                if !extensions_well_formed(&server_message)
                    && !sim_canary!("circuit-skip-extensions")
                {
                    return Err(CircuitError::BadExtensions);
                }
                if request == Ntor3Request::Cgo {
                    let mut wide = [0u8; CGO_MATERIAL_LEN];
                    stream.squeeze(&mut wide);
                    let (layer, _binding) = CgoLayer::new(&wide);
                    wide.fill(0);
                    self.crypt.push_cgo(layer)?;
                    return Ok(server_message);
                }
                stream.squeeze(&mut material);
            }
        }
        let (layer, _binding) = Tor1Layer::new(&material);
        material.fill(0);
        self.crypt.push(layer)?;
        Ok(server_message)
    }

    fn on_relay(&mut self, body: &[u8]) -> Result<Inbound, CircuitError> {
        if self.crypt.hops() == 0 {
            return Err(CircuitError::UnexpectedCell(Command::Relay as u8));
        }
        self.body.copy_from_slice(
            body.get(..CELL_BODY_LEN)
                .ok_or(CircuitError::Unrecognized)?,
        );
        let (hop, tag) = self
            .crypt
            .decrypt(Command::Relay as u8, &mut self.body)
            .ok_or(CircuitError::Unrecognized)?;
        let format = self.crypt.format(hop).ok_or(CircuitError::Unrecognized)?;
        let parsed = format.decode(&self.body)?;
        match parsed.command() {
            Ok(RelayCommand::Extended2) => {
                if !extended2_allowed(self.pending.is_some(), hop, self.crypt.hops()) {
                    return Err(CircuitError::UnexpectedRelay(parsed.command));
                }
                let mut reply = [0u8; CELL_BODY_LEN];
                let found = relay::parse_extended2(parsed.data)?;
                let Some(reply) = reply.get_mut(..found.len()) else {
                    return Err(CircuitError::Relay(RelayError::Truncated));
                };
                reply.copy_from_slice(found);
                let server_message = self.finish(reply)?;
                Ok(Inbound::Extended {
                    hop: hop + 1,
                    server_message,
                })
            }
            Ok(RelayCommand::Truncated) => Err(CircuitError::Truncated(
                parsed.data.first().copied().unwrap_or(DESTROY_REASON_NONE),
            )),
            _ => Ok(Inbound::Relay { hop, tag, format }),
        }
    }
}

enum Inbound {
    Extended {
        hop: usize,
        server_message: Vec<u8>,
    },
    Relay {
        hop: usize,
        tag: SendmeTag,
        format: RelayFormat,
    },
    Destroyed {
        reason: u8,
    },
}

fn start(
    key: HopKey,
    message: &[u8],
    rng: &mut Drbg,
    onionskin: &mut Vec<u8>,
) -> Result<(Pending, Option<u16>), CircuitError> {
    Ok(match key {
        HopKey::Fast => {
            let (client, x) = FastClient::start(rng.array::<FAST_KEY_LEN>());
            onionskin.extend_from_slice(&x);
            (Pending::Fast(client), None)
        }
        HopKey::Ntor(relay) => {
            let (client, skin) = NtorClient::start(relay, rng.array::<KEY_LEN>());
            onionskin.extend_from_slice(&skin);
            (Pending::Ntor(client), Some(HANDSHAKE_NTOR))
        }
        HopKey::Ntor3(relay) => {
            let request = Ntor3Request::of(message).ok_or(CircuitError::BadRequestExtensions)?;
            let client = Ntor3Client::start(
                relay,
                rng.array::<KEY_LEN>(),
                message,
                NTOR3_CIRCUIT_VERIFICATION,
                onionskin,
            )?;
            (Pending::Ntor3(client, request), Some(HANDSHAKE_NTOR_V3))
        }
    })
}

fn extended2_allowed(pending: bool, hop: usize, hops: usize) -> bool {
    pending && hop + 1 == hops
}

fn extensions_well_formed(message: &[u8]) -> bool {
    let mut reader = Reader::new(message);
    let Ok(count) = reader.u8() else {
        return false;
    };
    let mut framed = true;
    for _ in 0..count {
        if extension(&mut reader).is_none() {
            framed = false;
            break;
        }
    }
    framed && reader.is_empty()
}

pub fn create2_cell(
    circ_id: u32,
    handshake_type: u16,
    onionskin: &[u8],
    out: &mut Vec<u8>,
) -> Result<(), CircuitError> {
    let mut body = [0u8; CELL_BODY_LEN];
    let len = u16::try_from(onionskin.len()).map_err(|_| RelayError::LengthTooLarge)?;
    let (head, rest) = body.split_at_mut(CREATE2_HEADER_LEN);
    let (kind, length) = head.split_at_mut(CREATE2_HEADER_LEN / 2);
    kind.copy_from_slice(&handshake_type.to_be_bytes());
    length.copy_from_slice(&len.to_be_bytes());
    rest.get_mut(..onionskin.len())
        .ok_or(RelayError::LengthTooLarge)?
        .copy_from_slice(onionskin);
    cell::encode_fixed(circ_id, Command::Create2, &body, out);
    Ok(())
}

pub fn parse_created2(body: &[u8]) -> Result<&[u8], CircuitError> {
    length_prefixed(body)
}

fn length_prefixed(body: &[u8]) -> Result<&[u8], CircuitError> {
    let mut reader = Reader::new(body);
    let len = reader
        .u16()
        .map_err(|_| CircuitError::Relay(RelayError::Truncated))?;
    reader
        .take(usize::from(len))
        .map_err(|_| CircuitError::Relay(RelayError::Truncated))
}
