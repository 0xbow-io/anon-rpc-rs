use alloc::vec::Vec;

use crate::address::{RECIPIENT_LEN, Recipient};
use crate::reply::{BLOCK_LEN, BLOCKS_HEADER_LEN};
use crate::sphinx::unpad;
use crate::wire::{Reader, Writer};

pub const TAG_LEN: usize = 16;
const REPLIABLE: u8 = 1;
const REPLY: u8 = 2;
const REPLIABLE_DATA: u8 = 3;
const REPLIABLE_BLOCKS: u8 = 4;
const REPLY_DATA: u8 = 0;
const REPLY_BLOCK_REQUEST: u8 = 1;
pub const OVERHEAD: usize = 1 + TAG_LEN + 1 + BLOCKS_HEADER_LEN;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Data,
    Blocks,
}

pub fn len(blocks: usize, data_len: usize) -> usize {
    OVERHEAD + blocks * BLOCK_LEN + data_len
}

pub fn put_head(writer: &mut Writer<'_>, tag: &[u8; TAG_LEN], kind: Kind) {
    writer.put(&[REPLIABLE]);
    writer.put(tag);
    writer.put(&[match kind {
        Kind::Data => REPLIABLE_DATA,
        Kind::Blocks => REPLIABLE_BLOCKS,
    }]);
}

#[derive(Debug, PartialEq, Eq)]
pub enum Reply {
    Data(Vec<u8>),
    BlocksWanted(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BadReply {
    Padding,
    Kind,
    Length,
    Stranger,
}

pub fn parse_reply(mut padded: Vec<u8>, exit: &Recipient) -> Result<Reply, BadReply> {
    let message = unpad(&padded).ok_or(BadReply::Padding)?;
    let (&[REPLY, kind], body) = message.split_first_chunk().ok_or(BadReply::Length)? else {
        return Err(BadReply::Kind);
    };
    match kind {
        REPLY_DATA => {
            let end = message.len();
            padded.truncate(end);
            padded.drain(..2);
            Ok(Reply::Data(padded))
        }
        REPLY_BLOCK_REQUEST => block_request(body, exit),
        _ => Err(BadReply::Kind),
    }
}

fn block_request(body: &[u8], exit: &Recipient) -> Result<Reply, BadReply> {
    let mut reader = Reader::new(body);
    let from = reader
        .array::<RECIPIENT_LEN>()
        .map_err(|_| BadReply::Length)?;
    let amount = reader.u32().map_err(|_| BadReply::Length)?;
    if !reader.is_empty() {
        return Err(BadReply::Length);
    }
    if !exit.matches(&from) && !sim_canary!("reply-stranger-gets-blocks") {
        return Err(BadReply::Stranger);
    }
    Ok(Reply::BlocksWanted(amount))
}
