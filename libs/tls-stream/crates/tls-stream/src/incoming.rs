use crate::bounds::INCOMING_BYTES_MAX;

pub(crate) type Scratch = [u8; INCOMING_BYTES_MAX];

pub(crate) enum Incoming {
    Released,
    Held(Held),
}

pub(crate) struct Held {
    bytes: Box<[u8]>,
    taken: usize,
}

impl Incoming {
    pub(crate) fn unread(&self) -> &[u8] {
        match self {
            Self::Released => &[],
            Self::Held(held) => held.bytes.get(held.taken..).unwrap_or_default(),
        }
    }

    pub(crate) fn consume(&mut self, used: usize) {
        let Self::Held(held) = self else {
            assert!(used == 0, "a released buffer holds no octets");
            return;
        };
        assert!(
            held.taken + used <= held.bytes.len(),
            "input takes held octets"
        );
        held.taken += used;
        if held.taken == held.bytes.len() {
            *self = Self::Released;
        }
    }

    pub(crate) fn keep(&mut self, rest: &[u8]) {
        assert!(
            matches!(self, Self::Released),
            "octets are kept only when none are held"
        );
        assert!(
            rest.len() <= INCOMING_BYTES_MAX,
            "a read keeps at most its scratch buffer"
        );
        if !rest.is_empty() {
            *self = Self::Held(Held {
                bytes: rest.into(),
                taken: 0,
            });
        }
    }
}
