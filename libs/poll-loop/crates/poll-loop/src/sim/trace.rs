use std::fmt::Write as _;
use std::net::SocketAddr;

const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0100_0000_01b3;

#[derive(Debug)]
pub(super) enum Event {
    Spawn {
        slot: u32,
    },
    Poll {
        slot: Option<u32>,
    },
    Advance,
    Arm {
        deadline_ms: u64,
    },
    Fire {
        deadline_ms: u64,
    },
    Connect {
        address: SocketAddr,
        conn: Option<u64>,
    },
    Refused {
        address: SocketAddr,
    },
    TimedOut {
        address: SocketAddr,
    },
    Accept {
        conn: u64,
    },
    Write {
        conn: u64,
        side: u8,
        bytes: u64,
        deliver_ms: u64,
    },
    Read {
        conn: u64,
        side: u8,
        bytes: u64,
    },
    Close {
        conn: u64,
        side: u8,
    },
    Gone {
        conn: u64,
        side: u8,
    },
    Reset {
        conn: u64,
    },
    Resolve {
        found: u32,
    },
    Load {
        found: bool,
    },
    Store {
        bytes: u64,
    },
    Entropy {
        bytes: u64,
    },
    HeavyDeferred,
}

fn address_word(address: &SocketAddr) -> u64 {
    let mut word = u64::from(address.port());
    let octets = match address.ip() {
        std::net::IpAddr::V4(ip) => ip.to_ipv6_mapped().octets(),
        std::net::IpAddr::V6(ip) => ip.octets(),
    };
    for octet in octets {
        word = (word ^ u64::from(octet)).wrapping_mul(FNV_PRIME);
    }
    word
}

impl Event {
    fn words(&self) -> (u8, [u64; 4]) {
        match *self {
            Self::Spawn { slot } => (1, [u64::from(slot), 0, 0, 0]),
            Self::Poll { slot } => (2, [slot.map_or(u64::MAX, u64::from), 0, 0, 0]),
            Self::Advance => (3, [0; 4]),
            Self::Arm { deadline_ms } => (4, [deadline_ms, 0, 0, 0]),
            Self::Fire { deadline_ms } => (5, [deadline_ms, 0, 0, 0]),
            Self::Connect { address, conn } => {
                (6, [address_word(&address), conn.unwrap_or(u64::MAX), 0, 0])
            }
            Self::Refused { address } => (7, [address_word(&address), 0, 0, 0]),
            Self::Accept { conn } => (8, [conn, 0, 0, 0]),
            Self::Write {
                conn,
                side,
                bytes,
                deliver_ms,
            } => (9, [conn, u64::from(side), bytes, deliver_ms]),
            Self::Read { conn, side, bytes } => (10, [conn, u64::from(side), bytes, 0]),
            Self::Close { conn, side } => (11, [conn, u64::from(side), 0, 0]),
            Self::Gone { conn, side } => (12, [conn, u64::from(side), 0, 0]),
            Self::Reset { conn } => (13, [conn, 0, 0, 0]),
            Self::Resolve { found } => (14, [u64::from(found), 0, 0, 0]),
            Self::Load { found } => (15, [u64::from(found), 0, 0, 0]),
            Self::Store { bytes } => (16, [bytes, 0, 0, 0]),
            Self::Entropy { bytes } => (17, [bytes, 0, 0, 0]),
            Self::TimedOut { address } => (18, [address_word(&address), 0, 0, 0]),
            Self::HeavyDeferred => (19, [0; 4]),
        }
    }
}

pub(super) struct Trace {
    digest: u64,
    seed: u64,
    print: bool,
    line: String,
}

impl Trace {
    pub(super) fn new(seed: u64, print: bool) -> Self {
        Self {
            digest: FNV_OFFSET,
            seed,
            print,
            line: String::new(),
        }
    }

    pub(super) fn record(&mut self, now_ms: u64, event: &Event) {
        let (kind, words) = event.words();
        self.absorb(&[kind]);
        for word in [now_ms].into_iter().chain(words) {
            self.absorb(&word.to_le_bytes());
        }
        if self.print {
            self.line.clear();
            if write!(self.line, "{now_ms} ms {event:?}").is_ok() {
                eprintln!("sim {}: {}", self.seed, self.line);
            }
        }
    }

    fn absorb(&mut self, bytes: &[u8]) {
        for byte in bytes {
            self.digest = (self.digest ^ u64::from(*byte)).wrapping_mul(FNV_PRIME);
        }
    }

    pub(super) fn digest(&self) -> u64 {
        self.digest
    }
}
