#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct Flags(pub u16);

impl Flags {
    pub const FAST: u16 = 1 << 0;
    pub const STABLE: u16 = 1 << 1;
    pub const GUARD: u16 = 1 << 2;
    pub const EXIT: u16 = 1 << 3;
    pub const V2DIR: u16 = 1 << 4;
    pub const BAD_EXIT: u16 = 1 << 5;
    pub const MIDDLE_ONLY: u16 = 1 << 6;
    pub const HSDIR: u16 = 1 << 7;
    pub const NO_ED_CONSENSUS: u16 = 1 << 8;

    pub fn has(self, flag: u16) -> bool {
        self.0 & flag == flag
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PortRange {
    pub low: u16,
    pub high: u16,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PortPolicy<'a> {
    pub accept: bool,
    pub ranges: &'a [PortRange],
}

pub const PORT_POLICY_REJECT_ALL: PortPolicy<'static> = PortPolicy {
    accept: true,
    ranges: &[],
};

impl PortPolicy<'_> {
    pub fn allows_port(&self, port: u16) -> bool {
        if port == 0 {
            return false;
        }
        let listed = self
            .ranges
            .iter()
            .any(|range| range.low <= port && port <= range.high);
        listed == self.accept
    }

    pub(crate) fn allows_some_port(&self) -> bool {
        if self.accept {
            return self.ranges.iter().any(|range| range.low <= range.high);
        }
        let mut covered = 0u32;
        for range in self.ranges {
            if range.low <= range.high {
                covered += u32::from(range.high - range.low) + 1;
            }
        }
        covered < u32::from(u16::MAX)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FamilyId<'a> {
    Ed25519([u8; 32]),
    Unrecognized(&'a [u8]),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bandwidth {
    pub value: u32,
    pub measured: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Microdesc<'a> {
    pub ed25519_id: [u8; 32],
    pub family_ids: &'a [FamilyId<'a>],
    pub ipv4_policy: PortPolicy<'a>,
    pub ipv6_policy: PortPolicy<'a>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Relay<'a> {
    pub rsa_id: [u8; 20],
    pub ipv4: [u8; 4],
    pub or_port: u16,
    pub ipv6: Option<([u8; 16], u16)>,
    pub flags: Flags,
    pub dir_cache_protocol: bool,
    pub bandwidth: Bandwidth,
    pub microdesc: Option<Microdesc<'a>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct RelayIds {
    pub ed25519: [u8; 32],
    pub rsa: [u8; 20],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Address {
    V4([u8; 4]),
    V6([u8; 16]),
}

impl Relay<'_> {
    pub fn usable(&self) -> Option<&Microdesc<'_>> {
        if self.flags.has(Flags::NO_ED_CONSENSUS) {
            return None;
        }
        self.microdesc.as_ref()
    }

    pub fn ids(&self) -> Option<RelayIds> {
        self.usable().map(|md| RelayIds {
            ed25519: md.ed25519_id,
            rsa: self.rsa_id,
        })
    }

    pub fn addresses(&self) -> impl Iterator<Item = Address> + '_ {
        core::iter::once(Address::V4(self.ipv4)).chain(self.ipv6.map(|(ip, _)| Address::V6(ip)))
    }

    pub(crate) fn is_fast(&self) -> bool {
        self.flags.has(Flags::FAST)
    }

    pub(crate) fn is_stable(&self) -> bool {
        self.flags.has(Flags::STABLE)
    }

    pub(crate) fn is_dir_cache(&self) -> bool {
        self.flags.has(Flags::V2DIR) && self.dir_cache_protocol
    }

    pub(crate) fn is_suitable_as_guard(&self) -> bool {
        self.flags.has(Flags::GUARD) && self.is_fast() && self.is_stable()
    }

    pub(crate) fn is_hs_point(&self) -> bool {
        self.is_fast() && self.is_stable() && !self.flags.has(Flags::MIDDLE_ONLY)
    }

    pub(crate) fn exit_policy(&self, ipv6: bool) -> PortPolicy<'_> {
        match self.usable() {
            Some(md) if !self.flags.has(Flags::BAD_EXIT) => {
                if ipv6 {
                    md.ipv6_policy
                } else {
                    md.ipv4_policy
                }
            }
            _ => PORT_POLICY_REJECT_ALL,
        }
    }

    pub(crate) fn allows_some_exit_port(&self) -> bool {
        self.exit_policy(false).allows_some_port() || self.exit_policy(true).allows_some_port()
    }
}
