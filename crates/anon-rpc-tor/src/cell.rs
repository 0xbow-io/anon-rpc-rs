use alloc::vec::Vec;

use crate::wire::{Reader, Truncated};

pub(crate) const CELL_BODY_LEN: usize = 509;
pub const CIRC_ID_LEN: usize = 4;
pub const CIRC_ID_LEN_VERSIONS: usize = 2;
const COMMAND_LEN: usize = 1;
const VAR_LENGTH_LEN: usize = 2;
pub const FIXED_CELL_LEN: usize = CIRC_ID_LEN + COMMAND_LEN + CELL_BODY_LEN;
pub(crate) const VAR_CELL_HEADER_LEN: usize = CIRC_ID_LEN + COMMAND_LEN + VAR_LENGTH_LEN;
pub(crate) const VAR_BODY_LEN_MAX: usize = u16::MAX as usize;

const _: () = assert!(FIXED_CELL_LEN == 514);
const _: () = assert!(VAR_CELL_HEADER_LEN < FIXED_CELL_LEN);
const _: () = assert!(CIRC_ID_LEN_VERSIONS < CIRC_ID_LEN);
const _: () = assert!(CIRC_ID_LEN == u32::BITS as usize / 8);
const _: () = assert!(CIRC_ID_LEN_VERSIONS == u16::BITS as usize / 8);
const _: () = assert!(VAR_LENGTH_LEN == u16::BITS as usize / 8);
const _: () = assert!(CELL_BODY_LEN < VAR_BODY_LEN_MAX);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum Command {
    Padding = 0,
    Create = 1,
    Created = 2,
    Relay = 3,
    Destroy = 4,
    CreateFast = 5,
    CreatedFast = 6,
    Versions = 7,
    Netinfo = 8,
    RelayEarly = 9,
    Create2 = 10,
    Created2 = 11,
    PaddingNegotiate = 12,
    Vpadding = 128,
    Certs = 129,
    AuthChallenge = 130,
    Authenticate = 131,
    Authorize = 132,
}

impl Command {
    pub fn from_u8(value: u8) -> Option<Self> {
        Some(match value {
            0 => Self::Padding,
            1 => Self::Create,
            2 => Self::Created,
            3 => Self::Relay,
            4 => Self::Destroy,
            5 => Self::CreateFast,
            6 => Self::CreatedFast,
            7 => Self::Versions,
            8 => Self::Netinfo,
            9 => Self::RelayEarly,
            10 => Self::Create2,
            11 => Self::Created2,
            12 => Self::PaddingNegotiate,
            128 => Self::Vpadding,
            129 => Self::Certs,
            130 => Self::AuthChallenge,
            131 => Self::Authenticate,
            132 => Self::Authorize,
            _ => return None,
        })
    }

    pub(crate) fn is_variable(value: u8) -> bool {
        value == Self::Versions as u8 || value >= 128
    }

    pub(crate) fn needs_circuit(self) -> bool {
        matches!(
            self,
            Self::Create
                | Self::Created
                | Self::Relay
                | Self::Destroy
                | Self::CreateFast
                | Self::CreatedFast
                | Self::RelayEarly
                | Self::Create2
                | Self::Created2
                | Self::PaddingNegotiate
        )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CellError {
    UnknownCommand(u8),
    CircuitIdZero(Command),
    CircuitIdNonzero(Command),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RawCell<'a> {
    pub circ_id: u32,
    pub command: Command,
    pub body: &'a [u8],
}

pub fn decode(input: &[u8], circ_id_len: usize) -> Result<Option<(RawCell<'_>, usize)>, CellError> {
    assert!(circ_id_len == CIRC_ID_LEN || circ_id_len == CIRC_ID_LEN_VERSIONS);
    match decode_total(input, circ_id_len) {
        Ok(decoded) => {
            let (cell, used) = decoded?;
            assert!(used <= input.len());
            check_circuit(&cell)?;
            Ok(Some((cell, used)))
        }
        Err(Truncated) => Ok(None),
    }
}

fn decode_total(
    input: &[u8],
    circ_id_len: usize,
) -> Result<Result<(RawCell<'_>, usize), CellError>, Truncated> {
    let mut reader = Reader::new(input);
    let circ_id = if circ_id_len == CIRC_ID_LEN {
        reader.u32()?
    } else {
        u32::from(reader.u16()?)
    };
    let value = reader.u8()?;
    let Some(command) = Command::from_u8(value) else {
        return Ok(Err(CellError::UnknownCommand(value)));
    };
    let (length_len, body_len) = if Command::is_variable(value) {
        (VAR_LENGTH_LEN, usize::from(reader.u16()?))
    } else {
        (0, CELL_BODY_LEN)
    };
    let body = reader.take(body_len)?;
    let used = input.len() - reader.remaining();
    assert_eq!(used, circ_id_len + COMMAND_LEN + length_len + body.len());
    Ok(Ok((
        RawCell {
            circ_id,
            command,
            body,
        },
        used,
    )))
}

fn check_circuit(cell: &RawCell<'_>) -> Result<(), CellError> {
    let needs = cell.command.needs_circuit();
    if needs && cell.circ_id == 0 {
        return Err(CellError::CircuitIdZero(cell.command));
    }
    if !needs && cell.circ_id != 0 {
        return Err(CellError::CircuitIdNonzero(cell.command));
    }
    Ok(())
}

pub fn encode_fixed(circ_id: u32, command: Command, body: &[u8], out: &mut Vec<u8>) {
    assert!(!Command::is_variable(command as u8));
    assert!(body.len() <= CELL_BODY_LEN);
    let start = out.len();
    out.extend_from_slice(&circ_id.to_be_bytes());
    out.push(command as u8);
    out.extend_from_slice(body);
    out.resize(start + FIXED_CELL_LEN, 0);
    assert_eq!(out.len() - start, FIXED_CELL_LEN);
}

pub fn encode_var(
    circ_id: u32,
    command: Command,
    body: &[u8],
    circ_id_len: usize,
    out: &mut Vec<u8>,
) {
    assert!(Command::is_variable(command as u8));
    assert!(body.len() <= VAR_BODY_LEN_MAX);
    let start = out.len();
    if circ_id_len == CIRC_ID_LEN_VERSIONS {
        let narrow = u16::try_from(circ_id).unwrap_or(u16::MAX);
        assert_eq!(u32::from(narrow), circ_id);
        out.extend_from_slice(&narrow.to_be_bytes());
    } else {
        assert_eq!(circ_id_len, CIRC_ID_LEN);
        out.extend_from_slice(&circ_id.to_be_bytes());
    }
    out.push(command as u8);
    let len = u16::try_from(body.len()).unwrap_or(u16::MAX);
    assert_eq!(usize::from(len), body.len());
    out.extend_from_slice(&len.to_be_bytes());
    out.extend_from_slice(body);
    assert_eq!(
        out.len() - start,
        circ_id_len + COMMAND_LEN + VAR_LENGTH_LEN + body.len()
    );
}
