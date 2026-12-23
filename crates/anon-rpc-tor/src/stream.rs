use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use crate::relay::{self, Answer, Connected, RelayCommand, RelayError};
use crate::rng::Drbg;

pub const STREAMS_MAX: usize = 512;
pub const HALF_CLOSED_MAX: usize = 512;
pub const INBOUND_MAX: usize = 500 * relay::RELAY_DATA_MAX;
pub const STREAM_ID_ATTEMPTS: u32 = 65_536;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Data,
    Dir,
    Resolve,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StreamError {
    TooManyStreams,
    IdsExhausted,
    UnknownStream(u16),
    WrongHop(u16),
    Unexpected { stream_id: u16, command: u8 },
    InboundFull(u16),
    Relay(RelayError),
}

impl From<RelayError> for StreamError {
    fn from(error: RelayError) -> Self {
        Self::Relay(error)
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum StreamEvent<'a> {
    Connected {
        stream_id: u16,
        connected: Connected,
    },
    Data {
        stream_id: u16,
        len: usize,
    },
    Ended {
        stream_id: u16,
        reason: u8,
    },
    Resolved {
        stream_id: u16,
        answers: Vec<(Answer<'a>, u32)>,
    },
    HalfClosedData,
    Ignored,
}

struct Entry {
    hop: usize,
    kind: Kind,
    connected: bool,
    inbound: Vec<u8>,
    ended: Option<u8>,
}

pub struct StreamMap {
    next_id: u16,
    open: BTreeMap<u16, Entry>,
    half_closed: BTreeMap<u16, usize>,
}

fn next(id: u16) -> u16 {
    if id == u16::MAX { 1 } else { id + 1 }
}

impl StreamMap {
    pub fn new(rng: &mut Drbg) -> Self {
        let id = u16::from_be_bytes(rng.array());
        Self {
            next_id: if id == 0 { 1 } else { id },
            open: BTreeMap::new(),
            half_closed: BTreeMap::new(),
        }
    }

    pub fn len(&self) -> usize {
        self.open.len()
    }

    pub fn is_empty(&self) -> bool {
        self.open.is_empty()
    }

    pub fn open(&mut self, kind: Kind, hop: usize) -> Result<u16, StreamError> {
        if self.open.len() >= STREAMS_MAX {
            return Err(StreamError::TooManyStreams);
        }
        for _ in 0..STREAM_ID_ATTEMPTS {
            let id = self.next_id;
            self.next_id = next(id);
            if !self.open.contains_key(&id) && !self.half_closed.contains_key(&id) {
                let entry = Entry {
                    hop,
                    kind,
                    connected: false,
                    inbound: Vec::new(),
                    ended: None,
                };
                self.open.insert(id, entry);
                return Ok(id);
            }
        }
        Err(StreamError::IdsExhausted)
    }

    pub fn hop(&self, stream_id: u16) -> Option<usize> {
        self.open.get(&stream_id).map(|entry| entry.hop)
    }

    pub fn is_connected(&self, stream_id: u16) -> bool {
        self.open
            .get(&stream_id)
            .is_some_and(|entry| entry.connected)
    }

    pub fn ended(&self, stream_id: u16) -> Option<u8> {
        self.open.get(&stream_id).and_then(|entry| entry.ended)
    }

    pub fn on_message<'a>(
        &mut self,
        hop: usize,
        command: RelayCommand,
        stream_id: u16,
        data: &'a [u8],
    ) -> Result<StreamEvent<'a>, StreamError> {
        let Some(entry) = self.open.get_mut(&stream_id) else {
            return self.on_half_closed(command, stream_id);
        };
        if entry.hop != hop {
            return Err(StreamError::WrongHop(stream_id));
        }
        let unexpected = StreamError::Unexpected {
            stream_id,
            command: command as u8,
        };
        if entry.ended.is_some() {
            return Err(unexpected);
        }
        match (entry.kind, command) {
            (Kind::Data | Kind::Dir, RelayCommand::Connected) if !entry.connected => {
                entry.connected = true;
                let connected = Connected::parse(data)?;
                Ok(StreamEvent::Connected {
                    stream_id,
                    connected,
                })
            }
            (Kind::Data | Kind::Dir, RelayCommand::Data)
                if entry.connected || sim_canary!("stream-data-before-connected") =>
            {
                if data.is_empty() {
                    return Err(StreamError::Relay(RelayError::EmptyData));
                }
                if entry.inbound.len() + data.len() > INBOUND_MAX {
                    return Err(StreamError::InboundFull(stream_id));
                }
                entry.inbound.extend_from_slice(data);
                Ok(StreamEvent::Data {
                    stream_id,
                    len: data.len(),
                })
            }
            (Kind::Resolve, RelayCommand::Resolved) => {
                let answers = relay::parse_resolved(data)?;
                entry.ended = Some(relay::END_REASON_DONE);
                Ok(StreamEvent::Resolved { stream_id, answers })
            }
            (_, RelayCommand::End) => {
                let reason = relay::end_reason(data);
                entry.ended = Some(reason);
                Ok(StreamEvent::Ended { stream_id, reason })
            }
            _ => Err(unexpected),
        }
    }

    fn on_half_closed<'a>(
        &mut self,
        command: RelayCommand,
        stream_id: u16,
    ) -> Result<StreamEvent<'a>, StreamError> {
        if !self.half_closed.contains_key(&stream_id) {
            if sim_canary!("stream-unknown-ignored") {
                return Ok(StreamEvent::Ignored);
            }
            return Err(StreamError::UnknownStream(stream_id));
        }
        match command {
            RelayCommand::End | RelayCommand::Resolved => {
                self.half_closed.remove(&stream_id);
                Ok(StreamEvent::Ignored)
            }
            RelayCommand::Data => Ok(StreamEvent::HalfClosedData),
            RelayCommand::Connected => Ok(StreamEvent::Ignored),
            _ => Err(StreamError::Unexpected {
                stream_id,
                command: command as u8,
            }),
        }
    }

    pub fn read(&mut self, stream_id: u16, out: &mut Vec<u8>, max: usize) -> usize {
        let Some(entry) = self.open.get_mut(&stream_id) else {
            return 0;
        };
        let take = entry.inbound.len().min(max);
        out.extend(entry.inbound.drain(..take));
        take
    }

    pub fn buffered(&self, stream_id: u16) -> usize {
        self.open
            .get(&stream_id)
            .map_or(0, |entry| entry.inbound.len())
    }

    pub fn close(&mut self, stream_id: u16) -> bool {
        let Some(entry) = self.open.remove(&stream_id) else {
            return false;
        };
        if entry.ended.is_some() {
            return false;
        }
        if self.half_closed.len() >= HALF_CLOSED_MAX
            && let Some((&oldest, _)) = self.half_closed.iter().min_by_key(|(_, order)| **order)
        {
            self.half_closed.remove(&oldest);
        }
        let order = self.half_closed.values().max().map_or(0, |order| order + 1);
        self.half_closed.insert(stream_id, order);
        true
    }
}
