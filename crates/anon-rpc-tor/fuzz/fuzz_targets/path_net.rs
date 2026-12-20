use std::net::{Ipv4Addr, Ipv6Addr, SocketAddr};
use std::time::{Duration, SystemTime};

use anon_rpc_tor::path::relay::{
    Bandwidth, FamilyId, Flags, MicrodescInput, PORT_POLICY_REJECT_ALL, PortPolicy, PortRange,
    RelayInput, RelayTable,
};
use tor_llcrypto::pk::ed25519::Ed25519Identity;

use crate::bytes::Bytes;
use tor_netdir::NetDir;
use tor_netdir::testnet::{NodeBuilders, construct_custom_netdir_with_params};
use tor_netdoc::doc::microdesc::MicrodescAndHash;
use tor_netdoc::doc::netstatus::md::NetworkStatus as MdConsensus;
use tor_netdoc::doc::netstatus::{
    Lifetime, MdRouterStatusBuilder, RelayBandwidth, SharedRandStatuses,
};
use tor_netdoc::types::family::HappyFamilyId;
use tor_netdoc::types::relay_flags::{RelayFlag, RelayFlags};

pub const RELAYS: usize = 40;

const POLICIES: [&[(u16, u16)]; 8] = [
    &[(80, 80)],
    &[(80, 80), (443, 443)],
    &[(1, 65535)],
    &[(22, 22), (80, 80), (6667, 6667)],
    &[(1, 79), (81, 65535)],
    &[(443, 443)],
    &[(1, 1000)],
    &[(8300, 8300)],
];

pub const WEIGHT_NAMES: [&str; 19] = [
    "Wbd", "Wbe", "Wbg", "Wbm", "Wdb", "Web", "Wed", "Wee", "Weg", "Wem", "Wgb", "Wgd", "Wgg",
    "Wgm", "Wmb", "Wmd", "Wme", "Wmg", "Wmm",
];

pub const PARAM_NAMES: [&str; 8] = [
    "bwweightscale",
    "use-family-ids",
    "guard-hs-l2-number",
    "guard-hs-l2-lifetime-min",
    "guard-hs-l2-lifetime-max",
    "guard-n-primary-guards",
    "guard-max-sample-size",
    "guard-min-filtered-sample-size",
];

#[derive(Clone, Debug)]
pub struct Policy {
    pub accept: bool,
    pub ranges: Vec<PortRange>,
}

impl Policy {
    fn pick(b: &mut Bytes<'_>) -> Self {
        let choice = b.u8();
        let ranges = POLICIES[usize::from(choice % 8)];
        Self {
            accept: choice & 0x80 == 0,
            ranges: ranges
                .iter()
                .map(|&(low, high)| PortRange { low, high })
                .collect(),
        }
    }

    fn text(&self) -> String {
        let kind = if self.accept { "accept" } else { "reject" };
        let ranges: Vec<String> = self
            .ranges
            .iter()
            .map(|r| {
                if r.low == r.high {
                    r.low.to_string()
                } else {
                    format!("{}-{}", r.low, r.high)
                }
            })
            .collect();
        format!("{kind} {}", ranges.join(","))
    }

    fn view(&self) -> PortPolicy<'_> {
        PortPolicy {
            accept: self.accept,
            ranges: &self.ranges,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Spec {
    pub rsa: [u8; 20],
    pub ed: [u8; 32],
    pub ipv4: [u8; 4],
    pub ipv6: Option<[u8; 16]>,
    pub flags: u16,
    pub dir_cache: bool,
    pub bandwidth: u32,
    pub measured: bool,
    pub family: Vec<FamilyId>,
    pub ipv4_policy: Policy,
    pub ipv6_policy: Option<Policy>,
    pub omit_md: bool,
}

pub const OR_PORT: u16 = 9001;

impl Spec {
    fn pick(b: &mut Bytes<'_>, index: u8) -> Self {
        let mut rsa = [0u8; 20];
        rsa[0] = b.u8();
        rsa[1] = index;
        let mut ed = [b.u8(); 32];
        ed[0] = index;
        let ip_byte = b.u8();
        let ipv4 = [10, ip_byte & 3, (ip_byte >> 2) & 3, index];
        let v6 = b.u8();
        let ipv6 = (v6 & 1 == 1).then(|| {
            let mut ip = [0u8; 16];
            ip[0] = 0x20;
            ip[1] = 0x01;
            ip[4] = (v6 >> 1) & 3;
            ip[15] = index;
            ip
        });
        let rare = b.u8();
        let mut flags = u16::from(b.u8())
            & (Flags::FAST
                | Flags::STABLE
                | Flags::GUARD
                | Flags::EXIT
                | Flags::V2DIR
                | Flags::HSDIR);
        for (shift, flag) in [
            (0, Flags::BAD_EXIT),
            (3, Flags::MIDDLE_ONLY),
            (6, Flags::NO_ED_CONSENSUS),
        ] {
            if (rare >> shift) & 7 == 0 {
                flags |= flag;
            }
        }
        let dir_cache = b.bool();
        let bandwidth = u32::from(b.u8() % 32) * 1000;
        let measured = b.u8() % 8 != 0;
        let family_byte = b.u8();
        let family = (0..family_byte % 3)
            .map(|k| FamilyId::Ed25519([(family_byte >> 2).wrapping_add(k) % 6; 32]))
            .collect();
        let ipv4_policy = Policy::pick(b);
        let ipv6_policy = b.bool().then(|| Policy::pick(b));
        let omit_md = b.u8() % 16 == 0;
        Self {
            rsa,
            ed,
            ipv4,
            ipv6,
            flags,
            dir_cache,
            bandwidth,
            measured,
            family,
            ipv4_policy,
            ipv6_policy,
            omit_md,
        }
    }

    pub fn relay(&self) -> RelayInput<'_> {
        RelayInput {
            rsa_id: self.rsa,
            ipv4: self.ipv4,
            or_port: OR_PORT,
            ipv6: self.ipv6.map(|ip| (ip, OR_PORT)),
            flags: Flags(self.flags),
            dir_cache_protocol: self.dir_cache,
            bandwidth: Bandwidth {
                value: self.bandwidth,
                measured: self.measured,
            },
            microdesc: (!self.omit_md).then(|| MicrodescInput {
                ed25519_id: self.ed,
                family_ids: &self.family,
                ipv4_policy: self.ipv4_policy.view(),
                ipv6_policy: self
                    .ipv6_policy
                    .as_ref()
                    .map_or(PORT_POLICY_REJECT_ALL, Policy::view),
            }),
        }
    }

    fn arti_flags(&self) -> RelayFlags {
        let mut flags = RelayFlag::Running | RelayFlag::Valid;
        let table = [
            (Flags::FAST, RelayFlag::Fast),
            (Flags::STABLE, RelayFlag::Stable),
            (Flags::GUARD, RelayFlag::Guard),
            (Flags::EXIT, RelayFlag::Exit),
            (Flags::V2DIR, RelayFlag::V2Dir),
            (Flags::BAD_EXIT, RelayFlag::BadExit),
            (Flags::MIDDLE_ONLY, RelayFlag::MiddleOnly),
            (Flags::HSDIR, RelayFlag::HSDir),
            (Flags::NO_ED_CONSENSUS, RelayFlag::NoEdConsensus),
        ];
        for (ours, theirs) in table {
            if self.flags & ours != 0 {
                flags.insert(theirs);
            }
        }
        flags
    }

    fn fill_arti(&self, nb: &mut NodeBuilders) {
        let mut md = MicrodescAndHash::builder();
        md.ntor_key((*b"----nothing in dirmgr uses this-").into())
            .ed25519_id(Ed25519Identity::from(self.ed));
        for id in &self.family {
            if let FamilyId::Ed25519(bytes) = id {
                md.add_family_id(HappyFamilyId::Ed25519(Ed25519Identity::from(*bytes)));
            }
        }
        md.parse_ipv4_policy(&self.ipv4_policy.text())
            .expect("menu policies parse");
        if let Some(policy) = &self.ipv6_policy {
            md.parse_ipv6_policy(&policy.text())
                .expect("menu policies parse");
        }
        let mut rs = MdRouterStatusBuilder::new();
        rs.identity(self.rsa.into())
            .add_or_port(SocketAddr::from((Ipv4Addr::from(self.ipv4), OR_PORT)))
            .set_flags(self.arti_flags())
            .weight(if self.measured {
                RelayBandwidth::Measured(self.bandwidth)
            } else {
                RelayBandwidth::Unmeasured(self.bandwidth)
            });
        if let Some(ip) = self.ipv6 {
            rs.add_or_port(SocketAddr::from((Ipv6Addr::from(ip), OR_PORT)));
        }
        let protos = if self.dir_cache { "DirCache=2" } else { "" };
        rs.protos(protos.parse().expect("fixed protocol lists parse"));
        nb.md = md;
        nb.rs = rs;
        nb.omit_md = self.omit_md;
    }
}

pub struct Net {
    pub specs: Vec<Spec>,
    pub weights: Vec<(&'static str, i32)>,
    pub params: Vec<(&'static str, i32)>,
    pub valid_after_s: u64,
    pub shared_random: Option<SharedRandStatuses>,
}

impl Net {
    pub fn pick(b: &mut Bytes<'_>, valid_after_s: u64) -> Self {
        let mut specs: Vec<Spec> = (0..RELAYS as u8)
            .map(|index| Spec::pick(b, index))
            .collect();
        specs.sort_by_key(|spec| spec.rsa);
        let mut weights = Vec::new();
        let mask = b.u32();
        for (bit, name) in WEIGHT_NAMES.iter().enumerate() {
            if mask & (1 << bit) != 0 {
                let raw = b.u16();
                let value = if raw & 0x8000 != 0 {
                    -i32::from(raw & 0xff)
                } else {
                    i32::from(raw & 0x3fff)
                };
                weights.push((*name, value));
            }
        }
        let mut params = vec![("bwweightscale", 1), ("min_paths_for_circs_pct", 25)];
        let param_mask = b.u8();
        for (bit, name) in PARAM_NAMES.iter().enumerate() {
            if param_mask & (1 << bit) != 0 {
                let value = i32::from(b.u16() as i16);
                params.retain(|(key, _)| key != name);
                params.push((name, value));
            }
        }
        Self {
            specs,
            weights,
            params,
            valid_after_s,
            shared_random: None,
        }
    }

    pub fn relays(&self) -> RelayTable {
        let inputs: Vec<RelayInput<'_>> = self.specs.iter().map(Spec::relay).collect();
        RelayTable::from_inputs(&inputs)
    }

    pub fn arti(&self) -> Option<NetDir> {
        let valid_after = SystemTime::UNIX_EPOCH + Duration::from_secs(self.valid_after_s);
        let lifetime = Lifetime::new(
            valid_after,
            valid_after + Duration::from_secs(3600),
            valid_after + Duration::from_secs(3 * 3600),
        )
        .ok()?;
        let by_index: Vec<&Spec> = {
            let mut order: Vec<&Spec> = self.specs.iter().collect();
            order.sort_by_key(|spec| spec.rsa[1]);
            order
        };
        let weights = self.weights.clone();
        let shared_random = self.shared_random.clone();
        let params: Vec<(String, i32)> = self
            .params
            .iter()
            .map(|(k, v)| ((*k).to_owned(), *v))
            .collect();
        let netdir = construct_custom_netdir_with_params(
            |index, nb: &mut NodeBuilders, consensus: &mut MdConsensus| {
                by_index[index].fill_arti(nb);
                if index == 0 {
                    if let Some(shared_random) = &shared_random {
                        consensus.preamble.shared_rand = shared_random.clone();
                    }
                    for (name, value) in &weights {
                        consensus
                            .footer
                            .consensus
                            .bandwidth_weights
                            .set((*name).to_owned(), *value);
                    }
                }
            },
            params,
            Some(lifetime),
        )
        .ok()?;
        netdir.unwrap_if_sufficient().ok()
    }
}
