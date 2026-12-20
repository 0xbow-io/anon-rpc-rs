use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;
use core::cell::OnceCell;
use core::net::{IpAddr, SocketAddr};

use crate::dir::{self, Consensus, MD_DIGEST_LEN, Microdesc, ProtoKind, RouterStatus, Weight};
use crate::handshake::{Ntor3Key, NtorKey};
use crate::onion::hsdir::SharedRandom as HsDirSrv;
use crate::path::relay::{Bandwidth, FamilyId, Flags, PortPolicy, PortRange, Relay, RelayIds};
use crate::path::select::{Directory, DirectoryError, DirectoryIndex};
use crate::relay::LinkSpecifier;

pub(crate) const MICRODESCS_MAX: usize = dir::RELAYS_MAX;
pub(crate) const RELAY_NTOR_V3: u8 = 4;
pub(crate) const FLOWCTRL_CC: u8 = 2;
pub(crate) const DIRCACHE_V2: u8 = 2;

const FLAG_MAP: [(u16, u16); 9] = [
    (dir::flags::FAST, Flags::FAST),
    (dir::flags::STABLE, Flags::STABLE),
    (dir::flags::GUARD, Flags::GUARD),
    (dir::flags::EXIT, Flags::EXIT),
    (dir::flags::V2DIR, Flags::V2DIR),
    (dir::flags::BAD_EXIT, Flags::BAD_EXIT),
    (dir::flags::MIDDLE_ONLY, Flags::MIDDLE_ONLY),
    (dir::flags::HSDIR, Flags::HSDIR),
    (dir::flags::NO_ED_CONSENSUS, Flags::NO_ED_CONSENSUS),
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct NetRelay {
    pub(crate) rsa_id: [u8; 20],
    pub(crate) ipv4: [u8; 4],
    pub(crate) or_port: u16,
    pub(crate) ipv6: Option<([u8; 16], u16)>,
    pub(crate) flags: Flags,
    pub(crate) bandwidth: Bandwidth,
    pub(crate) md_digest: [u8; MD_DIGEST_LEN],
    pub(crate) md: Option<u32>,
    pub(crate) relay_mask: u64,
    pub(crate) flowctrl_mask: u64,
    pub(crate) dircache_mask: u64,
    pub(crate) hsdir_mask: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum OwnedFamily {
    Ed25519([u8; 32]),
    Unrecognized(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct NetMd {
    pub(crate) ed25519_id: [u8; 32],
    pub(crate) ntor_key: [u8; 32],
    family: Vec<OwnedFamily>,
    ipv4_ranges: Vec<PortRange>,
    ipv6_ranges: Vec<PortRange>,
}

pub(crate) struct NetDir {
    relays: Vec<NetRelay>,
    mds: Vec<NetMd>,
    weights: Vec<(String, i32)>,
    params: Vec<(String, i32)>,
    valid_after_s: u64,
    pub(crate) fresh_until_s: u64,
    pub(crate) valid_until_s: u64,
    pub(crate) shared_random_current: Option<HsDirSrv>,
    pub(crate) shared_random_previous: Option<HsDirSrv>,
    pub(crate) required_relay_mask: u64,
    index: OnceCell<Result<Box<DirectoryIndex>, DirectoryError>>,
}

fn flags_of(router: &RouterStatus<'_>) -> Flags {
    let mut flags = 0u16;
    for (theirs, ours) in FLAG_MAP {
        if router.flags & theirs != 0 {
            flags |= ours;
        }
    }
    Flags(flags)
}

fn ipv6_of(router: &RouterStatus<'_>) -> Option<([u8; 16], u16)> {
    router.addresses.iter().find_map(|address| match address {
        SocketAddr::V6(v6) => Some((v6.ip().octets(), v6.port())),
        SocketAddr::V4(_) => None,
    })
}

fn relay_of(router: &RouterStatus<'_>) -> NetRelay {
    let protocols = router.protocols();
    let bandwidth = match router.weight {
        Weight::Measured(value) => Bandwidth {
            value,
            measured: true,
        },
        Weight::Unmeasured(value) => Bandwidth {
            value,
            measured: false,
        },
    };
    NetRelay {
        rsa_id: router.rsa_identity,
        ipv4: router.ipv4.octets(),
        or_port: router.or_port,
        ipv6: ipv6_of(router),
        flags: flags_of(router),
        bandwidth,
        md_digest: router.md_digest,
        md: None,
        relay_mask: protocols.known_mask(ProtoKind::Relay),
        flowctrl_mask: protocols.known_mask(ProtoKind::FlowCtrl),
        dircache_mask: protocols.known_mask(ProtoKind::DirCache),
        hsdir_mask: protocols.known_mask(ProtoKind::HSDir),
    }
}

fn ranges(policy: &dir::PortPolicy) -> Vec<PortRange> {
    policy
        .allowed()
        .iter()
        .map(|&(low, high)| PortRange { low, high })
        .collect()
}

pub(crate) fn md_of(md: &Microdesc<'_>) -> NetMd {
    let family = md
        .family_ids
        .iter()
        .map(|id| match id {
            dir::FamilyId::Ed25519(key) => OwnedFamily::Ed25519(*key),
            dir::FamilyId::Unrecognized(text) => OwnedFamily::Unrecognized(String::from(*text)),
        })
        .collect();
    NetMd {
        ed25519_id: md.ed25519_id,
        ntor_key: md.ntor_onion_key,
        family,
        ipv4_ranges: ranges(&md.ipv4_policy),
        ipv6_ranges: ranges(&md.ipv6_policy),
    }
}

fn shared_random(value: Option<&dir::SharedRandom>) -> Option<HsDirSrv> {
    value.map(|shared| HsDirSrv {
        value: shared.value,
        timestamp_s: shared.timestamp_s.and_then(|at_s| u64::try_from(at_s).ok()),
    })
}

fn seconds(value: i64) -> u64 {
    u64::try_from(value).unwrap_or(0)
}

fn pairs(params: &dir::Params<'_>) -> Vec<(String, i32)> {
    params
        .iter()
        .map(|(name, value)| (String::from(name), value))
        .collect()
}

impl NetDir {
    pub(crate) fn new(consensus: &Consensus<'_>) -> Self {
        Self {
            relays: consensus.relays.iter().map(relay_of).collect(),
            mds: Vec::new(),
            weights: pairs(&consensus.bandwidth_weights),
            params: pairs(&consensus.params),
            valid_after_s: seconds(consensus.valid_after_s),
            fresh_until_s: seconds(consensus.fresh_until_s),
            valid_until_s: seconds(consensus.valid_until_s),
            shared_random_current: shared_random(consensus.shared_random_current.as_ref()),
            shared_random_previous: shared_random(consensus.shared_random_previous.as_ref()),
            required_relay_mask: consensus
                .required_relay_protocols()
                .known_mask(ProtoKind::Relay),
            index: OnceCell::new(),
        }
    }

    pub(crate) fn relays(&self) -> &[NetRelay] {
        &self.relays
    }

    pub(crate) fn valid_after_s(&self) -> u64 {
        self.valid_after_s
    }

    pub(crate) fn missing_digests(&self) -> Vec<[u8; MD_DIGEST_LEN]> {
        self.relays
            .iter()
            .filter(|relay| relay.md.is_none())
            .map(|relay| relay.md_digest)
            .collect()
    }

    pub(crate) fn add_microdescs(&mut self, found: &BTreeMap<[u8; MD_DIGEST_LEN], NetMd>) -> usize {
        let mut added = 0usize;
        for relay in &mut self.relays {
            if relay.md.is_some() || self.mds.len() >= MICRODESCS_MAX {
                continue;
            }
            let Some(md) = found.get(&relay.md_digest) else {
                continue;
            };
            let index = u32::try_from(self.mds.len()).unwrap_or(u32::MAX);
            self.mds.push(md.clone());
            relay.md = Some(index);
            added += 1;
        }
        if added > 0 && !sim_canary!("client-stale-directory-cache") {
            self.index = OnceCell::new();
        }
        added
    }

    pub(crate) fn md_count(&self) -> usize {
        self.relays
            .iter()
            .filter(|relay| relay.md.is_some())
            .count()
    }

    pub(crate) fn param_pairs(&self) -> Vec<(&str, i32)> {
        self.params
            .iter()
            .map(|(name, value)| (name.as_str(), *value))
            .collect()
    }

    pub(crate) fn md(&self, index: usize) -> Option<&NetMd> {
        let relay = self.relays.get(index)?;
        self.mds.get(usize::try_from(relay.md?).ok()?)
    }

    pub(crate) fn exit_ranges(&self, index: usize) -> Vec<PortRange> {
        self.md(index)
            .map(|md| md.ipv4_ranges.clone())
            .unwrap_or_default()
    }

    pub(crate) fn ids(&self, index: usize) -> Option<RelayIds> {
        let relay = self.relays.get(index)?;
        let md = self.md(index)?;
        Some(RelayIds {
            ed25519: md.ed25519_id,
            rsa: relay.rsa_id,
        })
    }

    pub(crate) fn by_ed(&self, ed25519_id: &[u8; 32]) -> Option<usize> {
        (0..self.relays.len()).find(|&index| {
            self.md(index)
                .is_some_and(|md| md.ed25519_id == *ed25519_id)
        })
    }

    pub(crate) fn hop(&self, index: usize, ntor3_message: Option<&[u8]>) -> Option<HopSpec> {
        let relay = self.relays.get(index)?;
        let md = self.md(index)?;
        let ids = self.ids(index)?;
        let key = if supports(relay.relay_mask, RELAY_NTOR_V3) {
            HopKind::Ntor3(Ntor3Key {
                ed_id: md.ed25519_id,
                onion_key: md.ntor_key,
            })
        } else {
            HopKind::Ntor(NtorKey {
                rsa_id: relay.rsa_id,
                onion_key: md.ntor_key,
            })
        };
        let address = SocketAddr::new(IpAddr::from(relay.ipv4), relay.or_port);
        Some(HopSpec {
            ids,
            address,
            kind: key,
            message: ntor3_message.map(<[u8]>::to_vec).unwrap_or_default(),
            flow_control: supports(relay.flowctrl_mask, FLOWCTRL_CC),
            verbatim: Vec::new(),
        })
    }

    pub(crate) fn with_directory<R>(
        &self,
        f: impl FnOnce(&Directory<'_>) -> R,
    ) -> Result<R, DirectoryError> {
        let arena: Vec<FamilyId<'_>> = self
            .mds
            .iter()
            .flat_map(|md| md.family.iter())
            .map(|family| match family {
                OwnedFamily::Ed25519(key) => FamilyId::Ed25519(*key),
                OwnedFamily::Unrecognized(text) => FamilyId::Unrecognized(text.as_bytes()),
            })
            .collect();
        let mut starts = Vec::new();
        let mut at = 0usize;
        for md in &self.mds {
            starts.push(at);
            at += md.family.len();
        }
        assert_eq!(at, arena.len());
        let relays: Vec<Relay<'_>> = self
            .relays
            .iter()
            .map(|relay| self.view(relay, &arena, &starts))
            .collect();
        let index = self
            .index
            .get_or_init(|| self.build_index(&relays))
            .as_ref()
            .map_err(|error| *error)?;
        Ok(f(&Directory::indexed(&relays, index)))
    }

    fn build_index(&self, relays: &[Relay<'_>]) -> Result<Box<DirectoryIndex>, DirectoryError> {
        let weights: Vec<(&str, i32)> = self
            .weights
            .iter()
            .map(|(name, value)| (name.as_str(), *value))
            .collect();
        let params = self.param_pairs();
        DirectoryIndex::new(relays, &weights, &params, self.valid_after_s).map(Box::new)
    }

    fn view<'a>(
        &'a self,
        relay: &'a NetRelay,
        arena: &'a [FamilyId<'a>],
        starts: &[usize],
    ) -> Relay<'a> {
        let microdesc = relay.md.and_then(|index| {
            let index = usize::try_from(index).ok()?;
            let md = self.mds.get(index)?;
            let start = *starts.get(index)?;
            Some(crate::path::relay::Microdesc {
                ed25519_id: md.ed25519_id,
                family_ids: arena.get(start..start + md.family.len())?,
                ipv4_policy: PortPolicy {
                    accept: true,
                    ranges: &md.ipv4_ranges,
                },
                ipv6_policy: PortPolicy {
                    accept: true,
                    ranges: &md.ipv6_ranges,
                },
            })
        });
        Relay {
            rsa_id: relay.rsa_id,
            ipv4: relay.ipv4,
            or_port: relay.or_port,
            ipv6: relay.ipv6,
            flags: relay.flags,
            dir_cache_protocol: supports(relay.dircache_mask, DIRCACHE_V2),
            bandwidth: relay.bandwidth,
            microdesc,
        }
    }
}

pub(crate) fn supports(mask: u64, version: u8) -> bool {
    version < 64 && mask & (1 << version) != 0
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum HopKind {
    Fast,
    Ntor(NtorKey),
    Ntor3(Ntor3Key),
}

#[derive(Clone, PartialEq, Eq)]
pub(crate) struct HopSpec {
    pub(crate) ids: RelayIds,
    pub(crate) address: SocketAddr,
    pub(crate) kind: HopKind,
    pub(crate) message: Vec<u8>,
    pub(crate) flow_control: bool,
    pub(crate) verbatim: Vec<LinkSpecifier>,
}

impl HopSpec {
    pub(crate) fn specifiers(&self) -> Vec<LinkSpecifier> {
        if !self.verbatim.is_empty() {
            return self.verbatim.clone();
        }
        let mut out = Vec::new();
        match self.address {
            SocketAddr::V4(v4) => out.push(LinkSpecifier::Ipv4(v4.ip().octets(), v4.port())),
            SocketAddr::V6(v6) => out.push(LinkSpecifier::Ipv6(v6.ip().octets(), v6.port())),
        }
        out.push(LinkSpecifier::RsaId(self.ids.rsa));
        out.push(LinkSpecifier::Ed25519Id(self.ids.ed25519));
        out
    }
}
