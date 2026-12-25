use alloc::vec::Vec;

use super::{Connection, Io, OUT_CAPACITY, Phase};
use crate::handshake::State;
use crate::provider::Provider;

pub(crate) struct Sent {
    pub out: Vec<u8>,
    pub ccs: bool,
    pub ccs_received: usize,
}

pub(crate) fn room(out: &[u8]) -> usize {
    OUT_CAPACITY.saturating_sub(out.len())
}

pub(crate) fn connection<P: Provider>(sent: Sent, state: State<P>) -> Connection<P> {
    assert!(sent.out.len() <= OUT_CAPACITY, "the hello fits the output");
    Connection {
        phase: Phase::Live(state),
        io: Io {
            out: sent.out,
            read: None,
            write: None,
            ccs_sent: sent.ccs,
        },
        rx: Vec::new(),
        plain_at: 0,
        plain_end: 0,
        hs: Vec::new(),
        ccs_received: sent.ccs_received,
        empty_records: 0,
        peer_closed: false,
    }
}
