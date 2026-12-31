use core::ops::Range;

use crate::error::SendError;
use crate::header::{FrameHeader, HEADER_BYTES_MAX, encode_header, encoded_len};
use crate::mask::{mask_in_place, mask_into};

pub const fn frame_len(payload_len: usize) -> usize {
    encoded_len(payload_len as u64, true) + payload_len
}

fn header(opcode: u8, payload_len: usize, mask: [u8; 4]) -> FrameHeader {
    FrameHeader {
        fin: true,
        rsv: 0,
        opcode,
        mask: Some(mask),
        payload_len: payload_len as u64,
    }
}

pub fn encode_frame(
    opcode: u8,
    payload: &[u8],
    mask: [u8; 4],
    out: &mut [u8],
) -> Result<usize, SendError> {
    let needed = frame_len(payload.len());
    let Some(frame) = out.get_mut(..needed) else {
        return Err(SendError::BufferTooSmall { needed });
    };
    let mut head = [0; HEADER_BYTES_MAX];
    let head_len = encode_header(&header(opcode, payload.len(), mask), &mut head);
    let (to_head, to_payload) = frame.split_at_mut(head_len);
    to_head.copy_from_slice(head.get(..head_len).unwrap_or_default());
    mask_into(payload, to_payload, mask);
    Ok(needed)
}

pub fn encode_in_place(
    opcode: u8,
    buf: &mut [u8],
    payload_len: usize,
    mask: [u8; 4],
) -> Result<Range<usize>, SendError> {
    let needed = HEADER_BYTES_MAX.saturating_add(payload_len);
    let Some(frame) = buf.get_mut(..needed) else {
        return Err(SendError::BufferTooSmall { needed });
    };
    let mut head = [0; HEADER_BYTES_MAX];
    let head_len = encode_header(&header(opcode, payload_len, mask), &mut head);
    let start = HEADER_BYTES_MAX - head_len;
    let (front, payload) = frame.split_at_mut(HEADER_BYTES_MAX);
    if let (Some(to), Some(from)) = (front.get_mut(start..), head.get(..head_len)) {
        to.copy_from_slice(from);
    }
    mask_in_place(payload, mask);
    Ok(start..needed)
}
