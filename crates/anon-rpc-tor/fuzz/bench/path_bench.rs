#[path = "../fuzz_targets/path_bytes.rs"]
#[expect(
    dead_code,
    reason = "the bench draws through the adapter and reads no fuzz bytes"
)]
mod bytes;
#[path = "../fuzz_targets/path_cbt_oracle.rs"]
#[expect(
    dead_code,
    reason = "the bench times the estimate and ignores the oracle's other paths"
)]
mod cbt_oracle;
mod counting;

use std::collections::{BTreeMap, BTreeSet};
use std::hint::black_box;
use std::net::SocketAddr;
use std::process::ExitCode;
use std::time::{Duration, Instant, SystemTime};

use anon_rpc_tor::path::build::{self, ExitRequest};
use anon_rpc_tor::path::cbt::{Action, Cbt};
use anon_rpc_tor::path::guard::{GuardSet, GuardUsage, GuardUsageKind, Now};
use anon_rpc_tor::path::manager::{GuardMgr, GuardStatus};
use anon_rpc_tor::path::params::NetParams;
use anon_rpc_tor::path::relay::{
    Bandwidth, FamilyId, Flags, MicrodescInput, PortPolicy, PortRange, RelayInput, RelayTable,
};
use anon_rpc_tor::path::select::{Directory, Exclusion, Selector, SubnetConfig, TargetPort, Usage};
use anon_rpc_tor::path::state::{decode_guards, encode_guards};
use anon_rpc_tor::rng::{Drbg, SEED_LEN};
use bytes::ArtiRng;
use futures::FutureExt as _;
use tor_guardmgr::{GuardUsageBuilder, TestConfig};
use tor_linkspec::HasRelayIds as _;
use tor_netdir::{FamilyRules, MdReceiver as _, NetDir, PartialNetDir, Relay as ArtiRelay};
use tor_netdoc::AllowAnnotations;
use tor_netdoc::doc::microdesc::{MicrodescAndHash, MicrodescReader};
use tor_netdoc::doc::netstatus::RelayWeight;
use tor_netdoc::doc::netstatus::md::{NetworkStatus, NetworkStatusUnverified};
use tor_netdoc::parse2::{self, NetdocParseableUnverified as _, ParseInput};
use tor_netdoc::types::family::HappyFamilyId;
use tor_netdoc::types::relay_flags::RelayFlag;
use tor_persist::{StateMgr as _, TestingStateMgr};
use tor_relay_selection::{RelayExclusion, RelaySelectionConfig, RelaySelector, RelayUsage};
use tor_rtcompat::ToplevelBlockOn as _;
use tor_rtmock::MockRuntime;

#[global_allocator]
static GLOBAL: counting::Counting = counting::Counting;

const USAGE: &str = "usage: path_bench <consensus> <microdescs> <ours|arti> <case> <iterations>";
const CASES: [&str; 10] = [
    "enough_paths",
    "select_exit",
    "select_middle_family",
    "exit_path",
    "select_n_guards",
    "guard_sample",
    "guard_select",
    "cbt_estimate",
    "state_encode",
    "state_decode",
];
const SEED: [u8; SEED_LEN] = [0x5a; SEED_LEN];
const HTTPS_PORT: u16 = 443;
const GUARD_DRAWS: usize = 20;
const CBT_HISTORY: usize = 1000;

struct Owned {
    rsa: [u8; 20],
    ipv4: ([u8; 4], u16),
    ipv6: Option<([u8; 16], u16)>,
    flags: u16,
    dir_cache: bool,
    bandwidth: Bandwidth,
    md: Option<OwnedMd>,
}

struct OwnedMd {
    ed: [u8; 32],
    family_ed: Vec<[u8; 32]>,
    family_other: Vec<String>,
    ipv4_policy: (bool, Vec<PortRange>),
    ipv6_policy: (bool, Vec<PortRange>),
}

fn policy(text: &str) -> (bool, Vec<PortRange>) {
    let (keyword, list) = text
        .split_once(' ')
        .expect("a policy has a keyword and a list");
    let ranges = list
        .split(',')
        .map(|item| {
            let (low, high) = item.split_once('-').unwrap_or((item, item));
            PortRange {
                low: low.parse().expect("a port"),
                high: high.parse().expect("a port"),
            }
        })
        .collect();
    (keyword == "accept", ranges)
}

const FLAG_TABLE: [(RelayFlag, u16); 9] = [
    (RelayFlag::Fast, Flags::FAST),
    (RelayFlag::Stable, Flags::STABLE),
    (RelayFlag::Guard, Flags::GUARD),
    (RelayFlag::Exit, Flags::EXIT),
    (RelayFlag::V2Dir, Flags::V2DIR),
    (RelayFlag::BadExit, Flags::BAD_EXIT),
    (RelayFlag::MiddleOnly, Flags::MIDDLE_ONLY),
    (RelayFlag::HSDir, Flags::HSDIR),
    (RelayFlag::NoEdConsensus, Flags::NO_ED_CONSENSUS),
];

fn owned(consensus: &NetworkStatus, microdescs: &[MicrodescAndHash]) -> Vec<Owned> {
    let by_digest: BTreeMap<[u8; 32], &MicrodescAndHash> =
        microdescs.iter().map(|md| (*md.digest(), md)).collect();
    consensus
        .routers
        .iter()
        .map(|rs| {
            let mut ipv4 = None;
            let mut ipv6 = None;
            for addr in rs.addrs() {
                match addr {
                    SocketAddr::V4(a) if ipv4.is_none() => ipv4 = Some((a.ip().octets(), a.port())),
                    SocketAddr::V6(a) if ipv6.is_none() => ipv6 = Some((a.ip().octets(), a.port())),
                    _ => {}
                }
            }
            let flags = FLAG_TABLE
                .iter()
                .filter(|(theirs, _)| rs.flags().contains(*theirs))
                .fold(0u16, |all, (_, ours)| all | ours);
            let bandwidth = match rs.bandwidth() {
                RelayWeight::Measured(v) => Bandwidth {
                    value: *v,
                    measured: true,
                },
                RelayWeight::Unmeasured(v) => Bandwidth {
                    value: *v,
                    measured: false,
                },
                _ => Bandwidth {
                    value: 0,
                    measured: false,
                },
            };
            let md = by_digest.get(rs.md_digest()).map(|md| {
                let mut family_ed = Vec::new();
                let mut family_other = Vec::new();
                for id in md.family_ids() {
                    match id {
                        HappyFamilyId::Ed25519(ed) => {
                            family_ed.push(ed.as_bytes().try_into().expect("32 bytes"));
                        }
                        HappyFamilyId::Unrecognized(text) => family_other.push(text.clone()),
                        _ => {}
                    }
                }
                OwnedMd {
                    ed: md.ed25519_id().as_bytes().try_into().expect("32 bytes"),
                    family_ed,
                    family_other,
                    ipv4_policy: policy(&md.ipv4_policy().to_string()),
                    ipv6_policy: policy(&md.ipv6_policy().to_string()),
                }
            });
            Owned {
                rsa: rs.rsa_identity().as_bytes().try_into().expect("20 bytes"),
                ipv4: ipv4.unwrap_or(([0; 4], 0)),
                ipv6,
                flags,
                dir_cache: rs
                    .protovers()
                    .supports_named_subver(tor_protover::named::DIRCACHE_CONSDIFF),
                bandwidth,
                md,
            }
        })
        .collect()
}

fn families(owned: &[Owned]) -> Vec<Vec<FamilyId>> {
    owned
        .iter()
        .map(|o| {
            o.md.as_ref().map_or_else(Vec::new, |md| {
                md.family_ed
                    .iter()
                    .map(|ed| FamilyId::Ed25519(*ed))
                    .chain(
                        md.family_other
                            .iter()
                            .map(|t| FamilyId::Unrecognized(Box::from(t.as_bytes()))),
                    )
                    .collect()
            })
        })
        .collect()
}

fn relays(owned: &[Owned], families: &[Vec<FamilyId>]) -> RelayTable {
    let inputs: Vec<RelayInput<'_>> = owned
        .iter()
        .zip(families)
        .map(|(o, family)| RelayInput {
            rsa_id: o.rsa,
            ipv4: o.ipv4.0,
            or_port: o.ipv4.1,
            ipv6: o.ipv6,
            flags: Flags(o.flags),
            dir_cache_protocol: o.dir_cache,
            bandwidth: o.bandwidth,
            microdesc: o.md.as_ref().map(|md| MicrodescInput {
                ed25519_id: md.ed,
                family_ids: family,
                ipv4_policy: PortPolicy {
                    accept: md.ipv4_policy.0,
                    ranges: &md.ipv4_policy.1,
                },
                ipv6_policy: PortPolicy {
                    accept: md.ipv6_policy.0,
                    ranges: &md.ipv6_policy.1,
                },
            }),
        })
        .collect();
    RelayTable::from_inputs(&inputs)
}

fn consensus_list<'t>(text: &'t str, keyword: &str) -> Vec<(&'t str, i32)> {
    let line = text
        .lines()
        .find_map(|line| line.strip_prefix(keyword))
        .unwrap_or("");
    line.split_whitespace()
        .filter_map(|pair| {
            let (key, value) = pair.split_once('=')?;
            Some((key, value.parse().ok()?))
        })
        .collect()
}

fn parse_consensus(text: &str) -> NetworkStatus {
    let input = ParseInput::new(text, "consensus");
    parse2::parse_netdoc::<NetworkStatusUnverified>(&input)
        .expect("the fixture parses")
        .unwrap_unverified()
        .0
}

fn parse_microdescs(text: &str) -> Vec<MicrodescAndHash> {
    MicrodescReader::new(text, &AllowAnnotations::AnnotationsNotAllowed)
        .expect("the fixture reads")
        .map(|md| md.expect("each microdescriptor parses").into_microdesc())
        .collect()
}

fn arti_partial(consensus: NetworkStatus, microdescs: Vec<MicrodescAndHash>) -> PartialNetDir {
    let mut partial = PartialNetDir::new(consensus, None);
    for md in microdescs {
        partial.add_microdesc(md);
    }
    partial
}

fn arti_netdir(consensus: NetworkStatus, microdescs: Vec<MicrodescAndHash>) -> NetDir {
    arti_partial(consensus, microdescs)
        .unwrap_if_sufficient()
        .expect("the fixture holds enough microdescriptors")
}

#[expect(
    clippy::disallowed_types,
    reason = "Arti's selection config takes its long-lived ports as a HashSet"
)]
type PortSet = std::collections::HashSet<u16>;

struct Ctx<'a> {
    partial: PartialNetDir,
    netdir: NetDir,
    dir: Directory<'a>,
    ports: PortSet,
    valid_after_s: u64,
}

impl Ctx<'_> {
    fn cfg(&self) -> RelaySelectionConfig<'_> {
        RelaySelectionConfig {
            long_lived_ports: &self.ports,
            subnet_config: tor_netdir::SubnetConfig::new(16, 32),
        }
    }

    fn arti_relay(&self, index: usize) -> ArtiRelay<'_> {
        let rsa = self.dir.relays()[index].rsa_id;
        self.netdir
            .by_id(&tor_llcrypto::pk::rsa::RsaIdentity::from(rsa))
            .expect("usable in both directories")
    }

    fn first_usable(&self, flag: u16) -> usize {
        self.dir
            .usable()
            .find(|(_, r)| r.flags.has(flag) && r.flags.has(Flags::FAST))
            .map(|(i, _)| i)
            .expect("the consensus lists such a relay")
    }

    fn now(&self) -> Now {
        Now {
            wall_s: self.valid_after_s + 600,
            mono_ms: 0,
        }
    }
}

fn rsa(relay: &ArtiRelay<'_>) -> [u8; 20] {
    relay
        .rsa_identity()
        .expect("rsa")
        .as_bytes()
        .try_into()
        .expect("20 bytes")
}

type Measured = (Duration, counting::Usage);

fn timed(iterations: u64, mut step: impl FnMut()) -> Measured {
    counting::measure(|| {
        #[expect(clippy::disallowed_methods, reason = "a benchmark reads the clock")]
        let start = Instant::now();
        for _ in 0..iterations {
            step();
        }
        start.elapsed()
    })
}

fn enough_paths(ctx: &Ctx<'_>, ours: bool, n: u64) -> Measured {
    if ours {
        timed(n, || {
            black_box(ctx.dir.has_enough_paths());
        })
    } else {
        timed(n, || {
            black_box(ctx.partial.have_enough_paths());
        })
    }
}

fn select_exit(ctx: &Ctx<'_>, ours: bool, n: u64) -> Measured {
    let ports = [TargetPort {
        ipv6: false,
        port: HTTPS_PORT,
    }];
    if ours {
        let selector = Selector::new(Usage::exit_to_all_ports(&ports), Exclusion::none());
        let mut rng = Drbg::new(&SEED);
        timed(n, || {
            black_box(selector.select_relay(&mut rng, &ctx.dir).ok());
        })
    } else {
        let cfg = ctx.cfg();
        let usage = RelayUsage::exit_to_all_ports(
            &cfg,
            vec![tor_relay_selection::TargetPort::ipv4(HTTPS_PORT)],
        );
        let selector = RelaySelector::new(usage, RelayExclusion::no_relays_excluded());
        let mut rng = ArtiRng(Drbg::new(&SEED));
        timed(n, || {
            black_box(
                selector
                    .select_relay(&mut rng, &ctx.netdir)
                    .0
                    .map(|r| rsa(&r)),
            );
        })
    }
}

fn select_middle_family(ctx: &Ctx<'_>, ours: bool, n: u64) -> Measured {
    let guard = ctx.first_usable(Flags::GUARD);
    let exit = ctx.first_usable(Flags::EXIT);
    if ours {
        let use_ids = ctx.dir.params().use_family_ids;
        let any = Usage::any_exit();
        let selector = Selector::new(
            Usage::middle(Some(&any)),
            Exclusion::same_family(&[guard, exit], SubnetConfig::DEFAULT, use_ids),
        );
        let mut rng = Drbg::new(&SEED);
        timed(n, || {
            black_box(selector.select_relay(&mut rng, &ctx.dir).ok());
        })
    } else {
        let cfg = ctx.cfg();
        let rules = FamilyRules::from(ctx.netdir.params());
        let exclusion = RelayExclusion::exclude_relays_in_same_family(
            &cfg,
            vec![ctx.arti_relay(guard), ctx.arti_relay(exit)],
            rules,
        );
        let selector = RelaySelector::new(
            RelayUsage::middle_relay(Some(&RelayUsage::any_exit(&cfg))),
            exclusion,
        );
        let mut rng = ArtiRng(Drbg::new(&SEED));
        timed(n, || {
            black_box(
                selector
                    .select_relay(&mut rng, &ctx.netdir)
                    .0
                    .map(|r| rsa(&r)),
            );
        })
    }
}

fn arti_exit_path(
    ctx: &Ctx<'_>,
    rng: &mut ArtiRng,
    guard: &ArtiRelay<'_>,
) -> Option<[[u8; 20]; 2]> {
    let cfg = ctx.cfg();
    let rules = FamilyRules::from(ctx.netdir.params());
    let guard_exclusion =
        RelayExclusion::exclude_relays_in_same_family(&cfg, vec![guard.clone()], rules);
    let usage = RelayUsage::exit_to_all_ports(
        &cfg,
        vec![tor_relay_selection::TargetPort::ipv4(HTTPS_PORT)],
    );
    let selector = RelaySelector::new(usage, guard_exclusion.clone());
    let exit = selector.select_relay(rng, &ctx.netdir).0?;
    let mut exclusion =
        RelayExclusion::exclude_relays_in_same_family(&cfg, vec![exit.clone()], rules);
    exclusion.extend(&guard_exclusion);
    let middle = RelaySelector::new(RelayUsage::middle_relay(Some(selector.usage())), exclusion)
        .select_relay(rng, &ctx.netdir)
        .0?;
    Some([rsa(&middle), rsa(&exit)])
}

fn exit_path(ctx: &Ctx<'_>, ours: bool, n: u64) -> Measured {
    let guard = ctx.first_usable(Flags::GUARD);
    let ports = [TargetPort {
        ipv6: false,
        port: HTTPS_PORT,
    }];
    if ours {
        let mut rng = Drbg::new(&SEED);
        timed(n, || {
            black_box(build::exit_path(&mut rng, &ctx.dir, guard, ExitRequest::Ports(&ports)).ok());
        })
    } else {
        let arti_guard = ctx.arti_relay(guard);
        let mut rng = ArtiRng(Drbg::new(&SEED));
        timed(n, || {
            black_box(arti_exit_path(ctx, &mut rng, &arti_guard));
        })
    }
}

fn select_n_guards(ctx: &Ctx<'_>, ours: bool, n: u64) -> Measured {
    if ours {
        let selector = Selector::new(Usage::guard(), Exclusion::none());
        let mut rng = Drbg::new(&SEED);
        timed(n, || {
            black_box(
                selector
                    .select_n_relays(&mut rng, &ctx.dir, GUARD_DRAWS)
                    .ok(),
            );
        })
    } else {
        let selector = RelaySelector::new(
            RelayUsage::new_guard(),
            RelayExclusion::no_relays_excluded(),
        );
        let mut rng = ArtiRng(Drbg::new(&SEED));
        timed(n, || {
            black_box(
                selector
                    .select_n_relays(&mut rng, GUARD_DRAWS, &ctx.netdir)
                    .0
                    .len(),
            );
        })
    }
}

fn inclusion(ctx: &Ctx<'_>, ours: bool, seed: u8, draws: u64) -> BTreeMap<[u8; 20], u64> {
    let mut counts = BTreeMap::new();
    let seed = [seed; SEED_LEN];
    if ours {
        let selector = Selector::new(Usage::guard(), Exclusion::none());
        let mut rng = Drbg::new(&seed);
        for _ in 0..draws {
            for index in selector
                .select_n_relays(&mut rng, &ctx.dir, GUARD_DRAWS)
                .expect("draws end within RETRIES_MAX")
            {
                *counts.entry(ctx.dir.relays()[index].rsa_id).or_insert(0) += 1;
            }
        }
    } else {
        let selector = RelaySelector::new(
            RelayUsage::new_guard(),
            RelayExclusion::no_relays_excluded(),
        );
        let mut rng = ArtiRng(Drbg::new(&seed));
        for _ in 0..draws {
            for relay in selector
                .select_n_relays(&mut rng, GUARD_DRAWS, &ctx.netdir)
                .0
            {
                *counts.entry(rsa(&relay)).or_insert(0) += 1;
            }
        }
    }
    counts
}

#[expect(
    clippy::cast_precision_loss,
    reason = "the distribution report divides draw counts far below 2^52"
)]
fn total_variation(a: &BTreeMap<[u8; 20], u64>, b: &BTreeMap<[u8; 20], u64>) -> f64 {
    let sum_a: u64 = a.values().sum();
    let sum_b: u64 = b.values().sum();
    let keys: BTreeSet<&[u8; 20]> = a.keys().chain(b.keys()).collect();
    let distance: f64 = keys
        .into_iter()
        .map(|k| {
            let pa = a.get(k).copied().unwrap_or(0) as f64 / sum_a as f64;
            let pb = b.get(k).copied().unwrap_or(0) as f64 / sum_b as f64;
            (pa - pb).abs()
        })
        .sum();
    distance / 2.0
}

fn select_n_distribution(ctx: &Ctx<'_>, draws: u64) {
    let ours_a = inclusion(ctx, true, 1, draws);
    let ours_b = inclusion(ctx, true, 2, draws);
    let arti_a = inclusion(ctx, false, 3, draws);
    let arti_b = inclusion(ctx, false, 4, draws);
    println!(
        "select_n_distribution draws={draws} n={GUARD_DRAWS} tv_ours_arti={:.5} tv_ours_ours={:.5} tv_arti_arti={:.5} relays_ours={} relays_arti={}",
        total_variation(&ours_a, &arti_a),
        total_variation(&ours_a, &ours_b),
        total_variation(&arti_a, &arti_b),
        ours_a.len(),
        arti_a.len(),
    );
}

fn runtime(ctx: &Ctx<'_>) -> MockRuntime {
    MockRuntime::builder()
        .starting_wallclock(SystemTime::UNIX_EPOCH + Duration::from_secs(ctx.now().wall_s))
        .build()
}

fn arti_mgr(rt: &MockRuntime, state: &TestingStateMgr) -> tor_guardmgr::GuardMgr<MockRuntime> {
    tor_guardmgr::GuardMgr::new(rt.clone(), state.clone(), &TestConfig::default())
        .expect("guard manager")
}

fn locked_state() -> TestingStateMgr {
    let state = TestingStateMgr::new();
    assert!(state.try_lock().expect("testing lock").held());
    state
}

fn guard_sample(ctx: &Ctx<'_>, ours: bool, n: u64) -> Measured {
    let now = ctx.now();
    if ours {
        let mut rng = Drbg::new(&SEED);
        timed(n, || {
            let mut mgr = GuardMgr::new(GuardSet::default(), now);
            mgr.update(&mut rng, Some(&ctx.dir), now)
                .expect("draws end within RETRIES_MAX");
            black_box(mgr.guards().sample().len());
        })
    } else {
        let rt = runtime(ctx);
        let state = locked_state();
        timed(n, || {
            let mgr = arti_mgr(&rt, &state);
            mgr.install_test_netdir(&ctx.netdir);
            black_box(&mgr);
        })
    }
}

fn guard_select(ctx: &Ctx<'_>, ours: bool, n: u64) -> Measured {
    let now = ctx.now();
    if ours {
        let mut rng = Drbg::new(&SEED);
        let mut mgr = GuardMgr::new(GuardSet::default(), now);
        mgr.update(&mut rng, Some(&ctx.dir), now)
            .expect("draws end within RETRIES_MAX");
        let usage = GuardUsage {
            kind: GuardUsageKind::Data,
            avoid: &[],
        };
        timed(n, || {
            let pick = mgr
                .select_guard(&mut rng, Some(&ctx.dir), &usage, None, now)
                .expect("a guard");
            mgr.report(&mut rng, pick.request, GuardStatus::Success, now)
                .expect("draws end within RETRIES_MAX");
            black_box(mgr.drain_answers());
        })
    } else {
        let rt = runtime(ctx);
        let state = locked_state();
        let mgr = arti_mgr(&rt, &state);
        mgr.install_test_netdir(&ctx.netdir);
        #[expect(clippy::disallowed_methods, reason = "a benchmark reads the clock")]
        let start = Instant::now();
        let ((), usage) = counting::measure(|| {
            rt.clone().block_on(async {
                for _ in 0..n {
                    let usage = GuardUsageBuilder::default().build().expect("usage");
                    let (hop, monitor, usable) = mgr.select_guard(usage).expect("a guard");
                    monitor.succeeded();
                    rt.progress_until_stalled().await;
                    black_box((hop, usable.now_or_never()));
                }
            });
        });
        (start.elapsed(), usage)
    }
}

fn cbt_times() -> Vec<u32> {
    let mut x: u64 = 0x2545_f491_4f6c_dd1d;
    (0..CBT_HISTORY)
        .map(|_| {
            x = x
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            let tail = u32::try_from(x >> 54).expect("ten bits");
            300 + tail * tail / 300 + u32::try_from((x >> 20) & 0xff).expect("eight bits")
        })
        .collect()
}

fn cbt_estimate(_: &Ctx<'_>, ours: bool, n: u64) -> Measured {
    let times = cbt_times();
    let params = NetParams::default().cbt;
    let action = Action::BuildCircuit { length: 3 };
    if ours {
        let mut cbt = Cbt::from_times(&times).expect("a full history");
        cbt.update_params(&params);
        let mut k = 0usize;
        timed(n, || {
            cbt.note_hop_completed(2, u64::from(times[k % CBT_HISTORY]), true);
            k += 1;
            black_box(cbt.timeouts(action));
        })
    } else {
        let mut oracle = cbt_oracle::Oracle::new(&params);
        for t in &times {
            oracle.note_hop_completed(2, Duration::from_millis(u64::from(*t)), true);
        }
        let mut k = 0usize;
        timed(n, || {
            oracle.note_hop_completed(
                2,
                Duration::from_millis(u64::from(times[k % CBT_HISTORY])),
                true,
            );
            k += 1;
            black_box(oracle.timeouts(action.timeout_scale()));
        })
    }
}

fn warmed_ours(ctx: &Ctx<'_>) -> GuardSet {
    let now = ctx.now();
    let mut rng = Drbg::new(&SEED);
    let mut mgr = GuardMgr::new(GuardSet::default(), now);
    mgr.update(&mut rng, Some(&ctx.dir), now)
        .expect("draws end within RETRIES_MAX");
    let usage = GuardUsage {
        kind: GuardUsageKind::Data,
        avoid: &[],
    };
    let pick = mgr
        .select_guard(&mut rng, Some(&ctx.dir), &usage, None, now)
        .expect("a guard");
    mgr.report(&mut rng, pick.request, GuardStatus::Success, now)
        .expect("draws end within RETRIES_MAX");
    mgr.guards().clone()
}

fn warmed_arti(
    ctx: &Ctx<'_>,
    rt: &MockRuntime,
    state: &TestingStateMgr,
) -> tor_guardmgr::GuardMgr<MockRuntime> {
    let mgr = arti_mgr(rt, state);
    mgr.install_test_netdir(&ctx.netdir);
    rt.clone().block_on(async {
        let (_, monitor, _) = mgr
            .select_guard(GuardUsageBuilder::default().build().expect("usage"))
            .expect("a guard");
        monitor.succeeded();
        rt.progress_until_stalled().await;
    });
    mgr
}

fn state_encode(ctx: &Ctx<'_>, ours: bool, n: u64) -> Measured {
    if ours {
        let set = warmed_ours(ctx);
        eprintln!(
            "state bytes ours={} guards={}",
            encode_guards(&set).len(),
            set.sample().len()
        );
        timed(n, || {
            black_box(encode_guards(&set));
        })
    } else {
        let rt = runtime(ctx);
        let state = locked_state();
        let mgr = warmed_arti(ctx, &rt, &state);
        mgr.store_persistent_state().expect("store");
        let json: serde_json::Value = state.load("guards").expect("load").expect("stored");
        let text = serde_json::to_string_pretty(&json).expect("json");
        eprintln!(
            "state bytes arti={} guards={}",
            text.len(),
            json["default"]["guards"].as_array().map_or(0, Vec::len)
        );
        timed(n, || {
            mgr.store_persistent_state().expect("store");
        })
    }
}

fn state_decode(ctx: &Ctx<'_>, ours: bool, n: u64) -> Measured {
    if ours {
        let text = encode_guards(&warmed_ours(ctx));
        timed(n, || {
            black_box(decode_guards(text.as_bytes()).expect("round trip"));
        })
    } else {
        let rt = runtime(ctx);
        let state = locked_state();
        let mgr = warmed_arti(ctx, &rt, &state);
        mgr.store_persistent_state().expect("store");
        timed(n, || {
            mgr.reload_persistent_state().expect("reload");
        })
    }
}

fn case_fn(case: &str) -> Option<fn(&Ctx<'_>, bool, u64) -> Measured> {
    let run: fn(&Ctx<'_>, bool, u64) -> Measured = match case {
        "enough_paths" => enough_paths,
        "select_exit" => select_exit,
        "select_middle_family" => select_middle_family,
        "exit_path" => exit_path,
        "select_n_guards" => select_n_guards,
        "guard_sample" => guard_sample,
        "guard_select" => guard_select,
        "cbt_estimate" => cbt_estimate,
        "state_encode" => state_encode,
        "state_decode" => state_decode,
        _ => return None,
    };
    Some(run)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    let [_, consensus_path, md_path, side, case, iterations] = args.as_slice() else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };
    let ours = match side.as_str() {
        "ours" => true,
        "arti" => false,
        _ => {
            eprintln!("{USAGE}");
            return ExitCode::from(2);
        }
    };
    let Ok(n) = iterations.parse::<u64>() else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };
    let consensus = std::fs::read_to_string(consensus_path).expect("the consensus reads");
    let microdescs = std::fs::read_to_string(md_path).expect("the microdescriptors read");
    let parsed = parse_consensus(&consensus);
    let mds = parse_microdescs(&microdescs);
    let owned = owned(&parsed, &mds);
    let partial = arti_partial(parsed.clone(), mds.clone());
    let netdir = arti_netdir(parsed, mds);
    let valid_after_s = netdir
        .lifetime()
        .valid_after()
        .duration_since(SystemTime::UNIX_EPOCH)
        .expect("after the epoch")
        .as_secs();
    let families = families(&owned);
    let relays = relays(&owned, &families);
    let weights = consensus_list(&consensus, "bandwidth-weights ");
    let params = consensus_list(&consensus, "params ");
    let dir = Directory::new(&relays, &weights, &params, valid_after_s)
        .expect("the fixture builds a directory");
    let ctx = Ctx {
        partial,
        netdir,
        dir,
        ports: anon_rpc_tor::path::select::LONG_LIVED_PORTS
            .into_iter()
            .collect(),
        valid_after_s,
    };
    if case == "select_n_distribution" {
        select_n_distribution(&ctx, n);
        return ExitCode::SUCCESS;
    }
    let Some(run) = case_fn(case) else {
        eprintln!("{USAGE}; cases: {}", CASES.join(" "));
        return ExitCode::from(2);
    };
    let (elapsed, usage) = run(&ctx, ours, n);
    let n_f = n.max(1);
    println!(
        "{case} {side} relays={} ns_per_op={} allocations_per_op={} peak_heap_bytes={}",
        ctx.dir.relays().len(),
        elapsed.as_nanos() / u128::from(n_f),
        usage.allocations / n_f,
        usage.peak_bytes,
    );
    ExitCode::SUCCESS
}
