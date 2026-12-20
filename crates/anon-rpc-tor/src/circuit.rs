use alloc::vec::Vec;

use crate::cell::{self, CELL_BODY_LEN, Command, RawCell};
use crate::crypt::{
    Body, ClientCrypt, CryptError, HOPS_MAX, SendmeTag, TOR1_MATERIAL_LEN, Tor1Layer,
};
use crate::handshake::{
    CREATE2_HEADER_LEN, FAST_KEY_LEN, FastClient, HandshakeError, KEY_LEN,
    NTOR3_CIRCUIT_VERIFICATION, Ntor3Client, Ntor3Key, NtorClient, NtorKey,
};
use crate::relay::{
    self, HANDSHAKE_NTOR, HANDSHAKE_NTOR_V3, LinkSpecifier, RelayCommand, RelayError,
};
use crate::rng::Drbg;
use crate::wire::Reader;

pub const RELAY_EARLY_MAX: u8 = 8;
pub const CIRC_ID_INITIATOR_BIT: u32 = 0x8000_0000;
pub const DESTROY_REASON_NONE: u8 = 0;
pub const DESTROY_REASON_PROTOCOL: u8 = 1;
pub const DESTROY_REASON_FINISHED: u8 = 9;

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
    Ntor3(Ntor3Client),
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
        rng: &mut Drbg,
        out: &mut Vec<u8>,
    ) -> Result<SendmeTag, CircuitError> {
        if data.len() > relay::RELAY_DATA_MAX {
            return Err(CircuitError::Relay(RelayError::LengthTooLarge));
        }
        let mut body = relay::encode(command, stream_id, data, rng);
        let tag = self.crypt.encrypt(hop, &mut body)?;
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
            Ok(Inbound::Relay { hop, tag }) => Ok(Event::Relay {
                hop,
                tag,
                cell: relay::RelayCell::decode(&self.body)?,
            }),
        }
    }

    fn on_created(&mut self, raw: &RawCell<'_>) -> Result<Inbound, CircuitError> {
        if self.crypt.hops() != 0 {
            return Err(CircuitError::UnexpectedCell(raw.command as u8));
        }
        let reply = match (raw.command, &self.pending) {
            (Command::CreatedFast, Some(Pending::Fast(_))) => raw.body,
            (Command::Created2, Some(Pending::Ntor(_) | Pending::Ntor3(_))) => {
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
            Pending::Ntor3(client) => {
                let mut stream =
                    client.finish(reply, NTOR3_CIRCUIT_VERIFICATION, &mut server_message)?;
                if !extensions_well_formed(&server_message) {
                    return Err(CircuitError::BadExtensions);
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
            .decrypt(&mut self.body)
            .ok_or(CircuitError::Unrecognized)?;
        let parsed = relay::RelayCell::decode(&self.body)?;
        match parsed.command() {
            Ok(RelayCommand::Extended2) => {
                if self.pending.is_none() || hop + 1 != self.crypt.hops() {
                    return Err(CircuitError::UnexpectedRelay(parsed.command));
                }
                let mut reply = [0u8; CELL_BODY_LEN];
                let found = relay::parse_extended2(parsed.data)?;
                let reply = reply
                    .get_mut(..found.len())
                    .ok_or(CircuitError::Relay(RelayError::Truncated))?;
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
            _ => Ok(Inbound::Relay { hop, tag }),
        }
    }
}

enum Inbound {
    Extended { hop: usize, server_message: Vec<u8> },
    Relay { hop: usize, tag: SendmeTag },
    Destroyed { reason: u8 },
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
            if !extensions_well_formed(message) {
                return Err(CircuitError::BadRequestExtensions);
            }
            let client = Ntor3Client::start(
                relay,
                rng.array::<KEY_LEN>(),
                message,
                NTOR3_CIRCUIT_VERIFICATION,
                onionskin,
            )?;
            (Pending::Ntor3(client), Some(HANDSHAKE_NTOR_V3))
        }
    })
}

fn extensions_well_formed(message: &[u8]) -> bool {
    let mut reader = Reader::new(message);
    let Ok(count) = reader.u8() else {
        return false;
    };
    for _ in 0..count {
        let framed = reader
            .u8()
            .and_then(|_| reader.u8())
            .and_then(|len| reader.take(usize::from(len)));
        if framed.is_err() {
            return false;
        }
    }
    reader.is_empty()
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
