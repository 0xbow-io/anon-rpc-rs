use alloc::boxed::Box;
use alloc::vec::Vec;

use crate::path::select::{DirectoryError, FAMILY_IDS_MAX, PORT_RANGES_MAX, RELAYS_MAX};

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

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FamilyId {
    Ed25519([u8; 32]),
    Unrecognized(Box<[u8]>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bandwidth {
    pub value: u32,
    pub measured: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MicrodescInput<'a> {
    pub ed25519_id: [u8; 32],
    pub family_ids: &'a [FamilyId],
    pub ipv4_policy: PortPolicy<'a>,
    pub ipv6_policy: PortPolicy<'a>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RelayInput<'a> {
    pub rsa_id: [u8; 20],
    pub ipv4: [u8; 4],
    pub or_port: u16,
    pub ipv6: Option<([u8; 16], u16)>,
    pub flags: Flags,
    pub dir_cache_protocol: bool,
    pub bandwidth: Bandwidth,
    pub microdesc: Option<MicrodescInput<'a>>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Span {
    start: u32,
    len: u16,
}

impl Span {
    fn of<T>(items: &[T], start: usize) -> Self {
        let start = u32::try_from(start);
        let len = u16::try_from(items.len());
        assert!(
            start.is_ok() && len.is_ok(),
            "RELAYS_MAX and the per-microdescriptor maxima keep spans in range"
        );
        Self {
            start: start.unwrap_or(0),
            len: len.unwrap_or(0),
        }
    }

    fn get<T>(self, items: &[T]) -> &[T] {
        let start = self.start as usize;
        items
            .get(start..start + usize::from(self.len))
            .unwrap_or_default()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct PolicySpan {
    accept: bool,
    ranges: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Microdesc {
    pub ed25519_id: [u8; 32],
    family_ids: Span,
    ipv4_policy: PolicySpan,
    ipv6_policy: PolicySpan,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Relay {
    pub rsa_id: [u8; 20],
    pub ipv4: [u8; 4],
    pub or_port: u16,
    pub ipv6: Option<([u8; 16], u16)>,
    pub flags: Flags,
    pub dir_cache_protocol: bool,
    pub bandwidth: Bandwidth,
    pub microdesc: Option<Microdesc>,
    exits_some_port: bool,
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

impl Relay {
    pub fn usable(&self) -> Option<&Microdesc> {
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

    pub(crate) fn allows_some_exit_port(&self) -> bool {
        self.exits_some_port
    }

    fn exits(&self) -> bool {
        self.usable().is_some() && !self.flags.has(Flags::BAD_EXIT)
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RelayTable {
    relays: Vec<Relay>,
    family_ids: Vec<FamilyId>,
    ranges: Vec<PortRange>,
    rejected: Option<DirectoryError>,
}

fn policy_valid(policy: &PortPolicy<'_>) -> bool {
    if policy.ranges.len() > PORT_RANGES_MAX {
        return false;
    }
    let mut floor = 1u32;
    for range in policy.ranges {
        if u32::from(range.low) < floor || range.low > range.high {
            return false;
        }
        floor = u32::from(range.high) + 1;
    }
    true
}

impl RelayTable {
    pub(crate) fn with_capacity(relays: usize) -> Self {
        let mut table = Self::default();
        table.relays.reserve_exact(relays.min(RELAYS_MAX));
        table
    }

    pub fn from_inputs(inputs: &[RelayInput<'_>]) -> Self {
        let mut table = Self::with_capacity(inputs.len());
        for input in inputs {
            table.push(input);
        }
        table
    }

    pub(crate) fn push(&mut self, input: &RelayInput<'_>) {
        if self.relays.len() >= RELAYS_MAX {
            self.reject(DirectoryError::TooManyRelays);
            return;
        }
        self.relays.push(Relay {
            rsa_id: input.rsa_id,
            ipv4: input.ipv4,
            or_port: input.or_port,
            ipv6: input.ipv6,
            flags: input.flags,
            dir_cache_protocol: input.dir_cache_protocol,
            bandwidth: input.bandwidth,
            microdesc: None,
            exits_some_port: false,
        });
        if let Some(md) = &input.microdesc {
            self.set_microdesc(self.relays.len() - 1, md);
        }
    }

    pub(crate) fn set_microdesc(&mut self, index: usize, md: &MicrodescInput<'_>) {
        if md.family_ids.len() > FAMILY_IDS_MAX {
            return self.reject(DirectoryError::TooManyFamilyIds);
        }
        if !policy_valid(&md.ipv4_policy) || !policy_valid(&md.ipv6_policy) {
            return self.reject(DirectoryError::BadPortPolicy);
        }
        let stored = Microdesc {
            ed25519_id: md.ed25519_id,
            family_ids: self.append_families(md.family_ids),
            ipv4_policy: self.append_policy(&md.ipv4_policy),
            ipv6_policy: self.append_policy(&md.ipv6_policy),
        };
        let Some(relay) = self.relays.get_mut(index) else {
            return;
        };
        relay.microdesc = Some(stored);
        let exits = relay.exits();
        relay.exits_some_port =
            exits && (md.ipv4_policy.allows_some_port() || md.ipv6_policy.allows_some_port());
    }

    fn append_families(&mut self, family_ids: &[FamilyId]) -> Span {
        let span = Span::of(family_ids, self.family_ids.len());
        self.family_ids.extend_from_slice(family_ids);
        span
    }

    fn append_policy(&mut self, policy: &PortPolicy<'_>) -> PolicySpan {
        let ranges = Span::of(policy.ranges, self.ranges.len());
        self.ranges.extend_from_slice(policy.ranges);
        PolicySpan {
            accept: policy.accept,
            ranges,
        }
    }

    fn reject(&mut self, error: DirectoryError) {
        self.rejected.get_or_insert(error);
    }

    pub(crate) fn shrink_to_fit(&mut self) {
        self.family_ids.shrink_to_fit();
        self.ranges.shrink_to_fit();
    }

    pub(crate) fn rejected(&self) -> Option<DirectoryError> {
        self.rejected
    }

    pub fn relays(&self) -> &[Relay] {
        &self.relays
    }

    pub(crate) fn family_ids(&self, md: &Microdesc) -> &[FamilyId] {
        md.family_ids.get(&self.family_ids)
    }

    pub(crate) fn policy(&self, md: &Microdesc, ipv6: bool) -> PortPolicy<'_> {
        let span = if ipv6 { md.ipv6_policy } else { md.ipv4_policy };
        PortPolicy {
            accept: span.accept,
            ranges: span.ranges.get(&self.ranges),
        }
    }

    pub(crate) fn exit_policy(&self, relay: &Relay, ipv6: bool) -> PortPolicy<'_> {
        match relay.usable() {
            Some(md) if relay.exits() => self.policy(md, ipv6),
            _ => PORT_POLICY_REJECT_ALL,
        }
    }
}
