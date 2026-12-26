use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;

use crate::path::params::{NetParams, ParamsError};
use crate::path::random::{self, WeightError};
use crate::path::relay::{Address, FamilyId, Relay, RelayIds, RelayTable};
use crate::path::weights::{WeightRole, Weights, WeightsError};
use crate::rng::{Drbg, RetriesExhausted};

pub(crate) const RELAYS_MAX: usize = 65_536;
pub(crate) const FAMILY_IDS_MAX: usize = 64;
pub(crate) const PORT_RANGES_MAX: usize = crate::dir::PORT_RANGES_MAX;
pub(crate) const PICK_MAX: usize = 256;

const _: () = assert!(RELAYS_MAX == crate::dir::RELAYS_MAX);
const _: () = assert!(FAMILY_IDS_MAX == crate::dir::FAMILY_IDS_MAX);
const _: () = assert!(RELAYS_MAX <= u32::MAX as usize);
const _: () = assert!(PICK_MAX <= RELAYS_MAX);
const _: () = assert!(super::params::SAMPLE_MAX as usize <= PICK_MAX);
const _: () = assert!(super::params::L2_POOL_MAX as usize <= PICK_MAX);
pub const LONG_LIVED_PORTS: [u16; 12] = [
    21, 22, 706, 1863, 5050, 5190, 5222, 5223, 6523, 6667, 6697, 8300,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DirectoryError {
    TooManyRelays,
    DuplicateRsaId,
    DuplicateEd25519Id,
    TooManyFamilyIds,
    BadPortPolicy,
    Weights(WeightsError),
    Params(ParamsError),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ImpossibleIds;

pub(crate) struct DirectoryIndex {
    weights: Weights,
    params: NetParams,
    valid_after_s: u64,
    relays_len: usize,
    by_rsa: BTreeMap<[u8; 20], usize>,
    by_ed25519: BTreeMap<[u8; 32], usize>,
}

enum Index<'a> {
    Owned(Box<DirectoryIndex>),
    Shared(&'a DirectoryIndex),
}

pub struct Directory<'a> {
    table: &'a RelayTable,
    index: Index<'a>,
}

impl DirectoryIndex {
    pub(crate) fn new(
        table: &RelayTable,
        bandwidth_weights: &[(&str, i32)],
        params: &[(&str, i32)],
        valid_after_s: u64,
    ) -> Result<Self, DirectoryError> {
        if let Some(error) = table.rejected() {
            return Err(error);
        }
        let relays = table.relays();
        let params = NetParams::from_pairs(params).map_err(DirectoryError::Params)?;
        let weights = Weights::new(relays, bandwidth_weights, params.bw_weight_scale)
            .map_err(DirectoryError::Weights)?;
        let mut by_rsa = BTreeMap::new();
        let mut by_ed25519 = BTreeMap::new();
        for (index, relay) in relays.iter().enumerate() {
            if by_rsa.insert(relay.rsa_id, index).is_some() {
                return Err(DirectoryError::DuplicateRsaId);
            }
            let Some(md) = &relay.microdesc else {
                continue;
            };
            if by_ed25519.insert(md.ed25519_id, index).is_some() {
                return Err(DirectoryError::DuplicateEd25519Id);
            }
        }
        Ok(Self {
            weights,
            params,
            valid_after_s,
            relays_len: relays.len(),
            by_rsa,
            by_ed25519,
        })
    }
}

impl<'a> Directory<'a> {
    pub fn new(
        table: &'a RelayTable,
        bandwidth_weights: &[(&str, i32)],
        params: &[(&str, i32)],
        valid_after_s: u64,
    ) -> Result<Self, DirectoryError> {
        let index = DirectoryIndex::new(table, bandwidth_weights, params, valid_after_s)?;
        Ok(Self {
            table,
            index: Index::Owned(Box::new(index)),
        })
    }

    pub(crate) fn indexed(table: &'a RelayTable, index: &'a DirectoryIndex) -> Self {
        assert_eq!(table.relays().len(), index.relays_len);
        Self {
            table,
            index: Index::Shared(index),
        }
    }

    fn index(&self) -> &DirectoryIndex {
        match &self.index {
            Index::Owned(index) => index,
            Index::Shared(index) => index,
        }
    }

    pub fn relays(&self) -> &'a [Relay] {
        self.table.relays()
    }

    pub fn relay(&self, index: usize) -> Option<&'a Relay> {
        self.table.relays().get(index)
    }

    pub fn table(&self) -> &'a RelayTable {
        self.table
    }

    pub fn params(&self) -> &NetParams {
        &self.index().params
    }

    pub fn weights(&self) -> &Weights {
        &self.index().weights
    }

    pub fn has_enough_paths(&self) -> bool {
        crate::path::weights::has_enough_paths(
            self.relays(),
            self.weights(),
            self.params().paths_pct_min,
        )
    }

    pub fn valid_after_s(&self) -> u64 {
        self.index().valid_after_s
    }

    pub fn usable(&self) -> impl Iterator<Item = (usize, &'a Relay)> + '_ {
        self.relays()
            .iter()
            .enumerate()
            .filter(|(_, relay)| relay.usable().is_some())
    }

    pub fn by_ids(&self, ids: &RelayIds) -> Option<usize> {
        let index = *self.index().by_ed25519.get(&ids.ed25519)?;
        let relay = self.relays().get(index)?;
        relay.usable()?;
        (relay.rsa_id == ids.rsa).then_some(index)
    }

    pub fn lookup(&self, ids: &RelayIds) -> Result<Option<usize>, ImpossibleIds> {
        let usable = |index: &usize| {
            self.relays()
                .get(*index)
                .is_some_and(|relay| relay.usable().is_some())
        };
        let by_ed = self
            .index()
            .by_ed25519
            .get(&ids.ed25519)
            .copied()
            .filter(usable);
        let by_rsa = self.index().by_rsa.get(&ids.rsa).copied().filter(usable);
        let index = match (by_ed, by_rsa) {
            (None, None) => return Ok(None),
            (Some(ed), Some(rsa)) if ed != rsa => return Err(ImpossibleIds),
            (Some(index), _) | (None, Some(index)) => index,
        };
        let relay = self.relays().get(index).ok_or(ImpossibleIds)?;
        let md = relay.usable().ok_or(ImpossibleIds)?;
        if relay.rsa_id == ids.rsa && md.ed25519_id == ids.ed25519 {
            Ok(Some(index))
        } else {
            Err(ImpossibleIds)
        }
    }

    pub(crate) fn ids_listed(&self, ids: &RelayIds) -> Option<bool> {
        let Some(&index) = self.index().by_rsa.get(&ids.rsa) else {
            return Some(false);
        };
        let relay = self.relays().get(index)?;
        if relay.flags.has(crate::path::relay::Flags::NO_ED_CONSENSUS) {
            return Some(false);
        }
        relay.microdesc.map(|md| md.ed25519_id == ids.ed25519)
    }

    pub fn weight(&self, index: usize, role: WeightRole) -> u64 {
        self.relays()
            .get(index)
            .map_or(0, |relay| self.index().weights.weight(relay, role))
    }

    pub fn weight_by_rsa_id(&self, rsa: &[u8; 20], role: WeightRole) -> Option<u64> {
        let index = *self.index().by_rsa.get(rsa)?;
        Some(self.weight(index, role))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SubnetConfig {
    pub(crate) ipv4_prefix: u8,
    pub(crate) ipv6_prefix: u8,
}

impl SubnetConfig {
    pub const DEFAULT: Self = Self {
        ipv4_prefix: 16,
        ipv6_prefix: 32,
    };
    pub(crate) const NONE: Self = Self {
        ipv4_prefix: 33,
        ipv6_prefix: 129,
    };

    pub fn same_subnet(&self, a: &Address, b: &Address) -> bool {
        match (a, b) {
            (Address::V4(a), Address::V4(b)) => prefix_equal(
                u128::from(u32::from_be_bytes(*a)),
                u128::from(u32::from_be_bytes(*b)),
                32,
                self.ipv4_prefix,
            ),
            (Address::V6(a), Address::V6(b)) => prefix_equal(
                u128::from_be_bytes(*a),
                u128::from_be_bytes(*b),
                128,
                self.ipv6_prefix,
            ),
            _ => false,
        }
    }

    fn union(self, other: Self) -> Self {
        Self {
            ipv4_prefix: self.ipv4_prefix.min(other.ipv4_prefix),
            ipv6_prefix: self.ipv6_prefix.min(other.ipv6_prefix),
        }
    }
}

fn prefix_equal(a: u128, b: u128, width: u32, prefix: u8) -> bool {
    let prefix = u32::from(prefix);
    if prefix > width {
        return false;
    }
    let shift = width - prefix;
    a.checked_shr(shift).unwrap_or(0) == b.checked_shr(shift).unwrap_or(0)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TargetPort {
    pub ipv6: bool,
    pub port: u16,
}

impl TargetPort {
    fn supported_by(self, table: &RelayTable, relay: &Relay) -> bool {
        table.exit_policy(relay, self.ipv6).allows_port(self.port)
    }

    fn needs_stable(self) -> bool {
        LONG_LIVED_PORTS.contains(&self.port)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UsageKind<'u> {
    AnyExit,
    ExitToAllPorts(&'u [TargetPort]),
    ExitToAnyPort(&'u [TargetPort]),
    Middle,
    IntroPoint,
    Guard,
    Vanguard,
    DirectoryCache,
    RendPoint,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Usage<'u> {
    pub kind: UsageKind<'u>,
    pub(crate) need_stable: bool,
}

impl<'u> Usage<'u> {
    pub fn any_exit() -> Self {
        Self::of(UsageKind::AnyExit, false)
    }

    pub fn exit_to_all_ports(ports: &'u [TargetPort]) -> Self {
        let need_stable = ports.iter().any(|p| p.needs_stable());
        Self::of(UsageKind::ExitToAllPorts(ports), need_stable)
    }

    pub fn exit_to_any_port(ports: &'u [TargetPort]) -> Self {
        let any_stable = ports.iter().any(|p| p.needs_stable());
        let any_unstable = ports.iter().any(|p| !p.needs_stable());
        Self::of(UsageKind::ExitToAnyPort(ports), any_stable && !any_unstable)
    }

    pub fn middle(final_hop: Option<&Usage<'_>>) -> Self {
        Self::of(UsageKind::Middle, final_hop.is_none_or(|u| u.need_stable))
    }

    pub fn intro_point() -> Self {
        Self::of(UsageKind::IntroPoint, true)
    }

    pub fn guard() -> Self {
        Self::of(UsageKind::Guard, true)
    }

    pub fn vanguard() -> Self {
        Self::of(UsageKind::Vanguard, true)
    }

    pub fn directory_cache() -> Self {
        Self::of(UsageKind::DirectoryCache, false)
    }

    pub fn rend_point() -> Self {
        Self::of(UsageKind::RendPoint, true)
    }

    fn of(kind: UsageKind<'u>, need_stable: bool) -> Self {
        Self { kind, need_stable }
    }

    pub fn role(&self) -> WeightRole {
        match self.kind {
            UsageKind::AnyExit | UsageKind::ExitToAllPorts(_) | UsageKind::ExitToAnyPort(_) => {
                WeightRole::Exit
            }
            UsageKind::Middle | UsageKind::Vanguard => WeightRole::Middle,
            UsageKind::IntroPoint => WeightRole::HsIntro,
            UsageKind::Guard => WeightRole::Guard,
            UsageKind::DirectoryCache => WeightRole::BeginDir,
            UsageKind::RendPoint => WeightRole::HsRend,
        }
    }

    pub fn permits(&self, table: &RelayTable, relay: &Relay) -> bool {
        if !relay.is_fast() || (self.need_stable && !relay.is_stable()) {
            return false;
        }
        match self.kind {
            UsageKind::AnyExit => relay.allows_some_exit_port(),
            UsageKind::ExitToAllPorts(ports) => ports.iter().all(|p| p.supported_by(table, relay)),
            UsageKind::ExitToAnyPort(ports) => {
                let stable_ok = relay.is_stable()
                    && ports
                        .iter()
                        .any(|p| p.needs_stable() && p.supported_by(table, relay));
                stable_ok
                    || ports
                        .iter()
                        .any(|p| !p.needs_stable() && p.supported_by(table, relay))
            }
            UsageKind::Middle | UsageKind::Vanguard => true,
            UsageKind::IntroPoint | UsageKind::RendPoint => relay.is_hs_point(),
            UsageKind::Guard => relay.is_suitable_as_guard() && relay.is_dir_cache(),
            UsageKind::DirectoryCache => relay.is_dir_cache(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum RelayId {
    Ed25519([u8; 32]),
    Rsa([u8; 20]),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Exclusion {
    ids: BTreeSet<RelayId>,
    addresses: Vec<Address>,
    families: Vec<usize>,
    subnet: SubnetConfig,
    use_family_ids: bool,
}

impl Exclusion {
    pub fn none() -> Self {
        Self {
            ids: BTreeSet::new(),
            addresses: Vec::new(),
            families: Vec::new(),
            subnet: SubnetConfig::NONE,
            use_family_ids: false,
        }
    }

    pub fn identities(ids: impl IntoIterator<Item = RelayIds>) -> Self {
        let mut exclusion = Self::none();
        for id in ids {
            exclusion.ids.insert(RelayId::Ed25519(id.ed25519));
            exclusion.ids.insert(RelayId::Rsa(id.rsa));
        }
        exclusion
    }

    pub fn same_family(relays: &[usize], subnet: SubnetConfig, use_family_ids: bool) -> Self {
        Self {
            families: relays.to_vec(),
            subnet,
            use_family_ids,
            ..Self::none()
        }
    }

    pub fn channel_target(ids: RelayIds, addresses: &[Address], subnet: SubnetConfig) -> Self {
        let mut exclusion = Self::identities([ids]);
        exclusion.addresses = addresses.to_vec();
        exclusion.subnet = subnet;
        exclusion
    }

    pub fn extend(&mut self, other: &Self) {
        self.ids.extend(other.ids.iter().copied());
        self.addresses.extend_from_slice(&other.addresses);
        self.families.extend_from_slice(&other.families);
        self.subnet = self.subnet.union(other.subnet);
        self.use_family_ids |= other.use_family_ids;
    }

    pub fn permits(&self, dir: &Directory<'_>, relay: &Relay) -> bool {
        let Some(md) = relay.usable() else {
            return false;
        };
        if self.ids.contains(&RelayId::Ed25519(md.ed25519_id))
            || self.ids.contains(&RelayId::Rsa(relay.rsa_id))
        {
            return false;
        }
        if relay.addresses().any(|a| {
            self.addresses
                .iter()
                .any(|b| self.subnet.same_subnet(&a, b))
        }) {
            return false;
        }
        !self.families.iter().any(|&index| {
            dir.relay(index)
                .is_some_and(|other| self.extended_family(dir.table(), relay, other))
        })
    }

    fn extended_family(&self, table: &RelayTable, a: &Relay, b: &Relay) -> bool {
        let (Some(a_md), Some(b_md)) = (a.usable(), b.usable()) else {
            return false;
        };
        if a.rsa_id == b.rsa_id && a_md.ed25519_id == b_md.ed25519_id {
            return true;
        }
        if self.use_family_ids && shares_family_id(table.family_ids(a_md), table.family_ids(b_md)) {
            return true;
        }
        a.addresses()
            .any(|x| b.addresses().any(|y| self.subnet.same_subnet(&x, &y)))
    }
}

fn shares_family_id(a: &[FamilyId], b: &[FamilyId]) -> bool {
    a.iter().any(|id| b.contains(id))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Selector<'u> {
    usage: Usage<'u>,
    usage_strict: bool,
    exclusions: Vec<Exclusion>,
}

impl<'u> Selector<'u> {
    pub fn new(usage: Usage<'u>, exclusion: Exclusion) -> Self {
        Self {
            usage,
            usage_strict: true,
            exclusions: alloc::vec![exclusion],
        }
    }

    pub fn mark_usage_flexible(&mut self) {
        self.usage_strict = false;
    }

    pub(crate) fn push_exclusion(&mut self, exclusion: Exclusion) {
        self.exclusions.push(exclusion);
    }

    pub fn usage(&self) -> &Usage<'u> {
        &self.usage
    }

    pub fn permits(&self, dir: &Directory<'_>, relay: &Relay) -> bool {
        self.usage.permits(dir.table(), relay)
            && self.exclusions.iter().all(|e| e.permits(dir, relay))
    }

    fn relaxed(&self) -> Option<Self> {
        if self.usage_strict {
            return None;
        }
        Some(Self {
            usage: Usage::middle(Some(&self.usage)),
            usage_strict: true,
            exclusions: self.exclusions.clone(),
        })
    }

    fn permitted(&self, dir: &Directory<'_>) -> Permitted {
        let mut words = alloc::vec![0u64; dir.relays().len().div_ceil(WORD_BITS)];
        let mut count = 0usize;
        for (index, relay) in dir.usable() {
            if self.permits(dir, relay)
                && let Some(word) = words.get_mut(index / WORD_BITS)
            {
                *word |= 1 << (index % WORD_BITS);
                count += 1;
            }
        }
        Permitted {
            words,
            count,
            role: self.usage.role(),
        }
    }

    pub fn select_relay(
        &self,
        rng: &mut Drbg,
        dir: &Directory<'_>,
    ) -> Result<Option<usize>, RetriesExhausted> {
        let chosen = pick_relay(rng, dir, &self.permitted(dir))?;
        if chosen.is_some() {
            return Ok(chosen);
        }
        match self.relaxed() {
            Some(relaxed) => pick_relay(rng, dir, &relaxed.permitted(dir)),
            None => Ok(None),
        }
    }

    pub fn select_n_relays(
        &self,
        rng: &mut Drbg,
        dir: &Directory<'_>,
        n: usize,
    ) -> Result<Vec<usize>, RetriesExhausted> {
        let chosen = pick_n_relays(rng, dir, &self.permitted(dir), n)?;
        if !chosen.is_empty() {
            return Ok(chosen);
        }
        match self.relaxed() {
            Some(relaxed) => pick_n_relays(rng, dir, &relaxed.permitted(dir), n),
            None => Ok(chosen),
        }
    }
}

const WORD_BITS: usize = u64::BITS as usize;

struct Permitted {
    words: Vec<u64>,
    count: usize,
    role: WeightRole,
}

#[derive(Clone)]
struct Members<'w> {
    words: core::iter::Enumerate<core::slice::Iter<'w, u64>>,
    base: usize,
    word: u64,
}

impl Iterator for Members<'_> {
    type Item = usize;

    fn next(&mut self) -> Option<usize> {
        // Bound: each pass consumes one word of the bitmap, so at most RELAYS_MAX / 64 passes.
        while self.word == 0 {
            let (position, word) = self.words.next()?;
            self.base = position * WORD_BITS;
            self.word = *word;
        }
        let bit = usize::try_from(self.word.trailing_zeros()).unwrap_or(0);
        self.word &= self.word - 1;
        Some(self.base + bit)
    }
}

impl Permitted {
    fn member(&self, position: usize) -> Option<usize> {
        let mut remaining = position;
        for (index, &word) in self.words.iter().enumerate() {
            let ones = word.count_ones() as usize;
            if remaining < ones {
                let mut word = word;
                // Bound: `remaining` is below the 64 bits of one word.
                for _ in 0..remaining {
                    word &= word - 1;
                }
                return Some(index * WORD_BITS + word.trailing_zeros() as usize);
            }
            remaining -= ones;
        }
        None
    }

    fn members(&self) -> Members<'_> {
        Members {
            words: self.words.iter().enumerate(),
            base: 0,
            word: 0,
        }
    }
}

fn pick_relay(
    rng: &mut Drbg,
    dir: &Directory<'_>,
    permitted: &Permitted,
) -> Result<Option<usize>, RetriesExhausted> {
    if permitted.count == 0 {
        return Ok(None);
    }
    let weights = permitted
        .members()
        .map(|index| dir.weight(index, permitted.role));
    let position = match random::weighted_index(rng, weights) {
        Ok(position) => position,
        Err(WeightError::AllZero) => random::index_below(rng, permitted.count),
        Err(WeightError::Empty | WeightError::Overflow) => return Ok(None),
        Err(WeightError::RetriesExhausted) => return Err(RetriesExhausted),
    };
    Ok(permitted.member(position))
}

fn pick_n_relays(
    rng: &mut Drbg,
    dir: &Directory<'_>,
    permitted: &Permitted,
    n: usize,
) -> Result<Vec<usize>, RetriesExhausted> {
    assert!(n <= PICK_MAX);
    let role = permitted.role;
    let nonzero = permitted
        .members()
        .filter(|index| dir.weight(*index, role) > 0)
        .count();
    let mut chosen: Vec<usize> = if nonzero >= n {
        weighted_without_replacement(rng, dir, permitted, n, |index| dir.weight(index, role))?
    } else if nonzero > 0 {
        permitted
            .members()
            .filter(|index| dir.weight(*index, role) > 0)
            .collect()
    } else if permitted.count >= n {
        weighted_without_replacement(rng, dir, permitted, n, |_| 1)?
    } else {
        permitted.members().collect()
    };
    random::shuffle(rng, &mut chosen);
    Ok(chosen)
}

fn weighted_without_replacement(
    rng: &mut Drbg,
    dir: &Directory<'_>,
    permitted: &Permitted,
    n: usize,
    weight: impl Fn(usize) -> u64,
) -> Result<Vec<usize>, RetriesExhausted> {
    assert!(dir.relays().len() <= RELAYS_MAX);
    let mut members: Vec<u32> = Vec::new();
    members.reserve_exact(permitted.count.min(RELAYS_MAX));
    members.extend(
        permitted
            .members()
            .filter_map(|index| u32::try_from(index).ok()),
    );
    let mut leaves: Vec<u64> = Vec::new();
    leaves.reserve_exact(members.len() + 1);
    leaves.push(0);
    leaves.extend(members.iter().map(|index| weight(*index as usize)));
    let mut tree = Fenwick::new(leaves);
    let mut chosen = Vec::new();
    for _ in 0..n {
        let total = tree.total();
        if total == 0 {
            break;
        }
        let target = random::u64_rejection_inclusive(rng, 0, total - 1)?;
        let position = tree.find(target);
        let Some(index) = members.get(position).map(|index| *index as usize) else {
            break;
        };
        tree.remove(position, weight(index));
        chosen.push(index);
    }
    Ok(chosen)
}

struct Fenwick {
    tree: Vec<u64>,
    total: u64,
}

fn lowest_bit(i: usize) -> usize {
    i & i.wrapping_neg()
}

impl Fenwick {
    fn new(mut tree: Vec<u64>) -> Self {
        let mut total = 0u64;
        for i in 1..tree.len() {
            total = total.saturating_add(tree.get(i).copied().unwrap_or(0));
        }
        assert!(total < u64::MAX);
        for i in 1..tree.len() {
            let parent = i + lowest_bit(i);
            let value = tree.get(i).copied().unwrap_or(0);
            if let Some(slot) = tree.get_mut(parent) {
                *slot += value;
            }
        }
        Self { tree, total }
    }

    fn total(&self) -> u64 {
        self.total
    }

    fn find(&self, target: u64) -> usize {
        let len = self.tree.len() - 1;
        let mut position = 0usize;
        let mut remaining = target;
        let mut step = if len == 0 { 0 } else { 1 << len.ilog2() };
        for _ in 0..usize::BITS {
            if step == 0 {
                break;
            }
            if let Some(&weight) = self.tree.get(position + step)
                && weight <= remaining
            {
                position += step;
                remaining -= weight;
            }
            step >>= 1;
        }
        position
    }

    fn remove(&mut self, position: usize, weight: u64) {
        let mut i = position + 1;
        for _ in 0..usize::BITS {
            let Some(slot) = self.tree.get_mut(i) else {
                break;
            };
            *slot -= weight;
            i += lowest_bit(i);
        }
        self.total -= weight;
    }
}
