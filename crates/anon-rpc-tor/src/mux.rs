use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use crate::cell::{self, CIRC_ID_LEN, CellError, Command, RawCell};
use crate::circuit::{
    Circuit, CircuitError, DESTROY_REASON_NONE, Event, HopKey, initiator_circ_id,
};
use crate::crypt::SendmeTag;
use crate::kind::{self, Kind};
use crate::relay::{Answer, Connected, RelayCommand};
use crate::rng::Drbg;
use crate::stream::{StreamError, StreamEvent, StreamMap};

pub const CIRCUITS_MAX: usize = 256;
pub const HALF_CLOSED_CIRCUITS_MAX: usize = 256;
pub const HALF_CLOSED_CELLS_MAX: u16 = 3_000;
pub const INPUT_MAX: usize = 64 * cell::FIXED_CELL_LEN + cell::VAR_BODY_LEN_MAX;
pub const CIRC_ID_ATTEMPTS: u32 = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MuxError {
    Cell(CellError),
    InputFull,
    UnexpectedCell(u8),
    RelayBeforeCreated(u32),
    HalfClosedFlood(u32),
    TooManyCircuits,
    CircIdsExhausted,
}

impl From<CellError> for MuxError {
    fn from(error: CellError) -> Self {
        Self::Cell(error)
    }
}

impl MuxError {
    pub fn kind(self) -> Kind {
        match self {
            Self::TooManyCircuits | Self::CircIdsExhausted => Kind::BadApiUsage,
            Self::Cell(_)
            | Self::InputFull
            | Self::UnexpectedCell(_)
            | Self::RelayBeforeCreated(_)
            | Self::HalfClosedFlood(_) => Kind::TorProtocolViolation,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OwnedAnswer {
    Hostname(Vec<u8>),
    V4([u8; 4]),
    V6([u8; 16]),
    TransientError,
    NontransientError,
    Unknown,
}

impl From<&Answer<'_>> for OwnedAnswer {
    fn from(answer: &Answer<'_>) -> Self {
        match answer {
            Answer::Hostname(name) => Self::Hostname(name.to_vec()),
            Answer::V4(address) => Self::V4(*address),
            Answer::V6(address) => Self::V6(*address),
            Answer::TransientError => Self::TransientError,
            Answer::NontransientError => Self::NontransientError,
            Answer::Unknown => Self::Unknown,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Note {
    Extended {
        circ_id: u32,
        hop: usize,
        server_message: Vec<u8>,
    },
    Connected {
        circ_id: u32,
        stream_id: u16,
        connected: Connected,
    },
    Data {
        circ_id: u32,
        stream_id: u16,
        hop: usize,
        tag: SendmeTag,
        len: usize,
    },
    HalfClosedData {
        circ_id: u32,
        hop: usize,
        tag: SendmeTag,
    },
    Ended {
        circ_id: u32,
        stream_id: u16,
        reason: u8,
        kind: Kind,
    },
    Resolved {
        circ_id: u32,
        stream_id: u16,
        answers: Vec<(OwnedAnswer, u32)>,
    },
    Relay {
        circ_id: u32,
        hop: usize,
        command: u8,
        stream_id: u16,
        tag: SendmeTag,
        data: Vec<u8>,
    },
    Closed {
        circ_id: u32,
        hops: usize,
        cause: Cause,
    },
}

pub struct Tunnel {
    pub circuit: Circuit,
    pub streams: StreamMap,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cause {
    Circuit(CircuitError),
    Stream(StreamError),
    Destroyed(u8),
}

impl Cause {
    pub fn destroy_reason(self) -> Option<u8> {
        match self {
            Self::Destroyed(reason) => Some(reason),
            Self::Circuit(_) | Self::Stream(_) => None,
        }
    }

    pub fn kind(self, hops: usize) -> Kind {
        match self {
            Self::Circuit(error) => error.kind(),
            Self::Stream(error) => error.kind(),
            Self::Destroyed(_) => kind::of_destroy(u8::try_from(hops).unwrap_or(u8::MAX)),
        }
    }
}

pub struct Mux {
    input: Vec<u8>,
    consumed: usize,
    tunnels: BTreeMap<u32, Box<Tunnel>>,
    half_closed: BTreeMap<u32, u16>,
}

impl Default for Mux {
    fn default() -> Self {
        Self::new()
    }
}

impl Mux {
    pub fn new() -> Self {
        Self {
            input: Vec::new(),
            consumed: 0,
            tunnels: BTreeMap::new(),
            half_closed: BTreeMap::new(),
        }
    }

    pub fn len(&self) -> usize {
        self.tunnels.len()
    }

    pub fn is_empty(&self) -> bool {
        self.tunnels.is_empty()
    }

    pub fn tunnel(&mut self, circ_id: u32) -> Option<&mut Tunnel> {
        self.tunnels.get_mut(&circ_id).map(Box::as_mut)
    }

    pub fn create(
        &mut self,
        key: HopKey,
        message: &[u8],
        rng: &mut Drbg,
        out: &mut Vec<u8>,
    ) -> Result<Result<u32, CircuitError>, MuxError> {
        if self.tunnels.len() >= CIRCUITS_MAX {
            return Err(MuxError::TooManyCircuits);
        }
        for _ in 0..CIRC_ID_ATTEMPTS {
            let id = initiator_circ_id(rng);
            if self.tunnels.contains_key(&id) || self.half_closed.contains_key(&id) {
                continue;
            }
            let circuit = match Circuit::create(id, key, message, rng, out) {
                Ok(circuit) => circuit,
                Err(error) => return Ok(Err(error)),
            };
            let streams = StreamMap::new(rng);
            self.tunnels
                .insert(id, Box::new(Tunnel { circuit, streams }));
            return Ok(Ok(id));
        }
        Err(MuxError::CircIdsExhausted)
    }

    pub fn close(&mut self, circ_id: u32, out: &mut Vec<u8>) {
        if self.tunnels.remove(&circ_id).is_some() {
            self.destroy_sent(circ_id, out);
        }
    }

    fn destroy_sent(&mut self, circ_id: u32, out: &mut Vec<u8>) {
        cell::encode_fixed(circ_id, Command::Destroy, &[DESTROY_REASON_NONE], out);
        if self.half_closed.len() >= HALF_CLOSED_CIRCUITS_MAX
            && let Some((&oldest, _)) = self.half_closed.iter().next()
        {
            self.half_closed.remove(&oldest);
        }
        self.half_closed.insert(circ_id, HALF_CLOSED_CELLS_MAX);
    }

    pub fn receive(&mut self, bytes: &[u8]) -> Result<(), MuxError> {
        assert!(self.consumed <= self.input.len());
        self.input.drain(..self.consumed);
        self.consumed = 0;
        if self.input.len() + bytes.len() > INPUT_MAX {
            return Err(MuxError::InputFull);
        }
        self.input.extend_from_slice(bytes);
        Ok(())
    }

    pub fn buffered(&self) -> usize {
        assert!(self.consumed <= self.input.len());
        self.input.len() - self.consumed
    }

    pub fn next(&mut self, out: &mut Vec<u8>) -> Result<Option<Note>, MuxError> {
        // Bound: each turn consumes one cell of `input`, which `INPUT_MAX` caps.
        loop {
            let input = core::mem::take(&mut self.input);
            let unread = input.get(self.consumed..).unwrap_or_default();
            let decoded = cell::decode(unread, CIRC_ID_LEN);
            let (note, used) = match decoded {
                Err(error) => {
                    self.input = input;
                    return Err(error.into());
                }
                Ok(None) => {
                    self.input = input;
                    if self.consumed == self.input.len() {
                        self.input.clear();
                        self.consumed = 0;
                        crate::wire::release(&mut self.input);
                    }
                    return Ok(None);
                }
                Ok(Some((raw, used))) => (self.on_cell(&raw, out), used),
            };
            self.input = input;
            self.consumed += used;
            assert!(self.consumed <= self.input.len());
            if let Some(note) = note? {
                return Ok(Some(note));
            }
        }
    }

    fn on_cell(&mut self, raw: &RawCell<'_>, out: &mut Vec<u8>) -> Result<Option<Note>, MuxError> {
        match raw.command {
            Command::Padding | Command::Vpadding => Ok(None),
            Command::Relay | Command::Destroy | Command::CreatedFast | Command::Created2 => {
                self.on_circuit_cell(raw, out)
            }
            other => Err(MuxError::UnexpectedCell(other as u8)),
        }
    }

    fn on_circuit_cell(
        &mut self,
        raw: &RawCell<'_>,
        out: &mut Vec<u8>,
    ) -> Result<Option<Note>, MuxError> {
        let circ_id = raw.circ_id;
        let Some(tunnel) = self.tunnels.get_mut(&circ_id) else {
            return self.on_half_closed(raw);
        };
        let built = tunnel.circuit.hops();
        match raw.command {
            Command::Relay if built == 0 => return Err(MuxError::RelayBeforeCreated(circ_id)),
            Command::CreatedFast | Command::Created2 if built != 0 => return Ok(None),
            _ => {}
        }
        match route(circ_id, tunnel, raw) {
            Ok(note) => {
                if let Some(Note::Closed { .. }) = note {
                    self.tunnels.remove(&circ_id);
                }
                Ok(note)
            }
            Err(cause) => {
                self.tunnels.remove(&circ_id);
                self.destroy_sent(circ_id, out);
                Ok(Some(Note::Closed {
                    circ_id,
                    hops: built,
                    cause,
                }))
            }
        }
    }

    fn on_half_closed(&mut self, raw: &RawCell<'_>) -> Result<Option<Note>, MuxError> {
        let circ_id = raw.circ_id;
        match (raw.command, self.half_closed.get_mut(&circ_id)) {
            (Command::Destroy, Some(_)) => {
                self.half_closed.remove(&circ_id);
                Ok(None)
            }
            (Command::Relay, Some(left)) => {
                *left = left
                    .checked_sub(1)
                    .ok_or(MuxError::HalfClosedFlood(circ_id))?;
                Ok(None)
            }
            _ => Ok(None),
        }
    }
}

fn route(circ_id: u32, tunnel: &mut Tunnel, raw: &RawCell<'_>) -> Result<Option<Note>, Cause> {
    let built = tunnel.circuit.hops();
    let event = tunnel.circuit.on_cell(raw).map_err(Cause::Circuit)?;
    match event {
        Event::Extended {
            hop,
            server_message,
        } => Ok(Some(Note::Extended {
            circ_id,
            hop,
            server_message,
        })),
        Event::Destroyed { reason } => Ok(Some(Note::Closed {
            circ_id,
            hops: built,
            cause: Cause::Destroyed(reason),
        })),
        Event::Relay { hop, tag, cell } => {
            let command = cell
                .command()
                .map_err(|error| Cause::Circuit(error.into()))?;
            if cell.stream_id == 0 || !is_stream_command(command) {
                return Ok(Some(Note::Relay {
                    circ_id,
                    hop,
                    command: command as u8,
                    stream_id: cell.stream_id,
                    tag,
                    data: cell.data.to_vec(),
                }));
            }
            let event = tunnel
                .streams
                .on_message(hop, command, cell.stream_id, cell.data)
                .map_err(Cause::Stream)?;
            Ok(stream_note(circ_id, hop, tag, event))
        }
    }
}

fn is_stream_command(command: RelayCommand) -> bool {
    matches!(
        command,
        RelayCommand::Connected | RelayCommand::Data | RelayCommand::End | RelayCommand::Resolved
    )
}

fn stream_note(circ_id: u32, hop: usize, tag: SendmeTag, event: StreamEvent<'_>) -> Option<Note> {
    match event {
        StreamEvent::Connected {
            stream_id,
            connected,
        } => Some(Note::Connected {
            circ_id,
            stream_id,
            connected,
        }),
        StreamEvent::Data { stream_id, len } => Some(Note::Data {
            circ_id,
            stream_id,
            hop,
            tag,
            len,
        }),
        StreamEvent::Ended { stream_id, reason } => Some(Note::Ended {
            circ_id,
            stream_id,
            reason,
            kind: kind::of_end_reason(reason),
        }),
        StreamEvent::Resolved { stream_id, answers } => Some(Note::Resolved {
            circ_id,
            stream_id,
            answers: answers
                .iter()
                .map(|(answer, ttl)| (OwnedAnswer::from(answer), *ttl))
                .collect(),
        }),
        StreamEvent::HalfClosedData => Some(Note::HalfClosedData { circ_id, hop, tag }),
        StreamEvent::Ignored => None,
    }
}
