use alloc::vec::Vec;

use crate::wire::Reader;

use super::params::CircuitParams;

pub(crate) const EXT_CC_REQUEST: u8 = 1;
pub(crate) const EXT_CC_RESPONSE: u8 = 2;
pub(crate) const CC_RESPONSE_LEN: usize = 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NegotiationError {
    Malformed,
    TrailingBytes,
    UnrequestedResponse,
    DuplicateResponse,
    UnknownExtension(u8),
    BadSendmeInc(u8),
    MissingResponse,
}

pub fn request_message(params: &CircuitParams) -> Vec<u8> {
    let mut message = Vec::new();
    if params.congestion_control() {
        message.extend_from_slice(&[1, EXT_CC_REQUEST, 0]);
    } else {
        message.push(0);
    }
    message
}

pub(crate) fn sendme_inc_acceptable(sendme_inc_cells: u8, consensus_cells: u8) -> bool {
    sendme_inc_cells != 0
        && sendme_inc_cells <= consensus_cells.saturating_add(1)
        && sendme_inc_cells >= consensus_cells.saturating_sub(1)
}

pub fn accept_reply(params: &mut CircuitParams, message: &[u8]) -> Result<(), NegotiationError> {
    let mut reader = Reader::new(message);
    let count = reader.u8().map_err(|_| NegotiationError::Malformed)?;
    let mut response: Option<u8> = None;
    for _ in 0..count {
        let kind = reader.u8().map_err(|_| NegotiationError::Malformed)?;
        let len = reader.u8().map_err(|_| NegotiationError::Malformed)?;
        let body = reader
            .take(usize::from(len))
            .map_err(|_| NegotiationError::Malformed)?;
        if kind != EXT_CC_RESPONSE {
            return Err(NegotiationError::UnknownExtension(kind));
        }
        let [sendme_inc] =
            <[u8; CC_RESPONSE_LEN]>::try_from(body).map_err(|_| NegotiationError::Malformed)?;
        if response.replace(sendme_inc).is_some() {
            return Err(NegotiationError::DuplicateResponse);
        }
    }
    if !reader.is_empty() {
        return Err(NegotiationError::TrailingBytes);
    }
    let enabled = params.congestion_control();
    match (enabled, response) {
        (false, None) => Ok(()),
        (false, Some(_)) => Err(NegotiationError::UnrequestedResponse),
        (true, None) => Err(NegotiationError::MissingResponse),
        (true, Some(sendme_inc)) => {
            if !sendme_inc_acceptable(sendme_inc, params.cwnd().sendme_inc_cells) {
                return Err(NegotiationError::BadSendmeInc(sendme_inc));
            }
            params.set_sendme_inc(sendme_inc);
            Ok(())
        }
    }
}
