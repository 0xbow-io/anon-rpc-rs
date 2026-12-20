use std::collections::BTreeSet;
use std::time::{Duration, SystemTime};

use crate::bytes::{ArtiRng, Bytes, assert_same_stream, rng_pair};
use crate::net::Net;
use anon_rpc_tor::path::build::{self, ExitRequest, HsTerminal};
use anon_rpc_tor::path::guard::{RetryDelay, randomize_time_s};
use anon_rpc_tor::path::params::VanguardParams;
use anon_rpc_tor::path::relay::{Relay, RelayIds};
use anon_rpc_tor::path::select::{
    Directory, Exclusion, LONG_LIVED_PORTS, Selector, SubnetConfig, TargetPort, Usage,
};
use anon_rpc_tor::path::vanguard::{self, Vanguard, VanguardSet};
use anon_rpc_tor::path::weights::WeightRole;
use rand::seq::IndexedRandom;
use tor_basic_utils::RngExt as _;
use tor_basic_utils::retry::RetryDelay as ArtiRetryDelay;
use tor_linkspec::{HasRelayIds, RelayIdSet};
use tor_netdir::{FamilyRules, NetDir, RelayWeight, WeightRole as ArtiRole};
use tor_relay_selection::{
    LowLevelRelayPredicate, RelayExclusion, RelaySelectionConfig, RelaySelector, RelayUsage,
};

pub fn run(data: &[u8]) {
    let mut b = Bytes(data);
    let choice = usize::from(b.u8() % 8);
    match CHECKS.get(choice) {
        Some(check) => with_net(&mut b, *check),
        None if choice == 5 => retry(&mut b),
        None if choice == 6 => randomize(&mut b),
        None => lifetime(&mut b),
    }
}

pub const CHECKS: [fn(&Ctx<'_>, &mut Bytes<'_>); 5] =
    [weights, select_one, exit_path, hs_path, select_many];

#[expect(
    clippy::disallowed_types,
    reason = "Arti's RelaySelectionConfig takes its long-lived ports as a HashSet"
)]
type PortSet = std::collections::HashSet<u16>;

pub struct Ctx<'a> {
    netdir: &'a NetDir,
    ours: &'a Directory<'a>,
    cfg_ports: PortSet,
}

impl<'a> Ctx<'a> {
    pub fn new(netdir: &'a NetDir, ours: &'a Directory<'a>) -> Self {
        let ctx = Self {
            netdir,
            ours,
            cfg_ports: LONG_LIVED_PORTS.into_iter().collect(),
        };
        let ours_usable: Vec<[u8; 20]> = ctx.ours.usable().map(|(_, r)| r.rsa_id).collect();
        let arti_usable: Vec<[u8; 20]> = ctx.netdir.relays().map(|r| rsa(&r)).collect();
        assert_eq!(
            ours_usable, arti_usable,
            "both directories list the same usable relays"
        );
        ctx
    }
}

fn with_net(b: &mut Bytes<'_>, check: fn(&Ctx<'_>, &mut Bytes<'_>)) {
    let net = Net::pick(b, 1_700_000_000);
    let Some(netdir) = net.arti() else {
        return;
    };
    let relays = net.relays();
    let ours = Directory::new(&relays, &net.weights, &net.params, net.valid_after_s)
        .expect("the harness builds distinct identities");
    check(&Ctx::new(&netdir, &ours), b);
}

fn rsa(relay: &tor_netdir::Relay<'_>) -> [u8; 20] {
    relay
        .rsa_identity()
        .expect("relays have RSA ids")
        .as_bytes()
        .try_into()
        .expect("20 bytes")
}

fn cfg(ports: &PortSet) -> RelaySelectionConfig<'_> {
    RelaySelectionConfig {
        long_lived_ports: ports,
        subnet_config: tor_netdir::SubnetConfig::new(16, 32),
    }
}

const ROLES: [(WeightRole, ArtiRole); 7] = [
    (WeightRole::Guard, ArtiRole::Guard),
    (WeightRole::Middle, ArtiRole::Middle),
    (WeightRole::Exit, ArtiRole::Exit),
    (WeightRole::BeginDir, ArtiRole::BeginDir),
    (WeightRole::HsIntro, ArtiRole::HsIntro),
    (WeightRole::HsRend, ArtiRole::HsRend),
    (WeightRole::Unweighted, ArtiRole::Unweighted),
];

fn weights(ctx: &Ctx<'_>, _: &mut Bytes<'_>) {
    for (index, relay) in ctx.ours.relays().iter().enumerate() {
        for (ours, theirs) in ROLES {
            let arti = ctx.netdir.weight_by_rsa_id(&relay.rsa_id.into(), theirs);
            assert_eq!(arti, Some(RelayWeight::from(ctx.ours.weight(index, ours))));
        }
    }
}

const PORTS: [u16; 7] = [80, 443, 22, 6667, 8300, 1, 65535];

fn ports(b: &mut Bytes<'_>) -> Vec<TargetPort> {
    (0..b.u8() % 4)
        .map(|_| {
            let pick = b.u8();
            TargetPort {
                ipv6: pick & 0x80 != 0,
                port: PORTS[usize::from(pick % 7)],
            }
        })
        .collect()
}

fn arti_ports(ports: &[TargetPort]) -> Vec<tor_relay_selection::TargetPort> {
    ports
        .iter()
        .map(|p| {
            if p.ipv6 {
                tor_relay_selection::TargetPort::ipv6(p.port)
            } else {
                tor_relay_selection::TargetPort::ipv4(p.port)
            }
        })
        .collect()
}

fn usages<'p>(
    kind: u8,
    ports: &'p [TargetPort],
    c: &RelaySelectionConfig<'_>,
) -> (Usage<'p>, RelayUsage) {
    match kind % 11 {
        0 => (Usage::any_exit(), RelayUsage::any_exit(c)),
        1 => (
            Usage::exit_to_all_ports(ports),
            RelayUsage::exit_to_all_ports(c, arti_ports(ports)),
        ),
        2 => (
            Usage::exit_to_any_port(ports),
            RelayUsage::exit_to_any_port(c, arti_ports(ports)),
        ),
        3 => (Usage::middle(None), RelayUsage::middle_relay(None)),
        4 => (
            Usage::middle(Some(&Usage::any_exit())),
            RelayUsage::middle_relay(Some(&RelayUsage::any_exit(c))),
        ),
        5 => (Usage::intro_point(), RelayUsage::new_intro_point()),
        6 => (Usage::guard(), RelayUsage::new_guard()),
        7 => (Usage::vanguard(), RelayUsage::vanguard()),
        8 => (Usage::directory_cache(), RelayUsage::directory_cache()),
        9 => (Usage::rend_point(), RelayUsage::new_rend_point()),
        _ => (
            build::hs_intermediate_usage(),
            RelayUsage::middle_relay(Some(&RelayUsage::new_intro_point())),
        ),
    }
}

fn arti_relay<'d>(netdir: &'d NetDir, relay: &Relay) -> tor_netdir::Relay<'d> {
    let ids = relay.ids().expect("usable relays have ids");
    netdir
        .by_ids(&arti_ids(&ids))
        .expect("usable relays are in both directories")
}

fn arti_ids(ids: &RelayIds) -> tor_linkspec::RelayIds {
    tor_linkspec::RelayIds::builder()
        .ed_identity(ids.ed25519.into())
        .rsa_identity(ids.rsa.into())
        .build()
        .expect("both ids given")
}

fn ids_of(relay: &tor_netdir::Relay<'_>) -> RelayIds {
    RelayIds {
        ed25519: relay
            .ed_identity()
            .expect("usable")
            .as_bytes()
            .try_into()
            .expect("32 bytes"),
        rsa: rsa(relay),
    }
}

fn pick_usable<'a>(ctx: &Ctx<'a>, b: &mut Bytes<'_>) -> Option<(usize, &'a Relay)> {
    let usable: Vec<(usize, &Relay)> = ctx.ours.usable().collect();
    if usable.is_empty() {
        return None;
    }
    usable.get(usize::from(b.u8()) % usable.len()).copied()
}

fn exclusions<'d>(ctx: &'d Ctx<'_>, b: &mut Bytes<'_>) -> (Exclusion, RelayExclusion<'d>) {
    let c = cfg(&ctx.cfg_ports);
    let rules = FamilyRules::from(ctx.netdir.params());
    let use_ids = ctx.ours.params().use_family_ids;
    let mut ours = Exclusion::none();
    let mut theirs = RelayExclusion::no_relays_excluded();
    for _ in 0..b.u8() % 3 {
        let kind = b.u8();
        let Some((index, relay)) = pick_usable(ctx, b) else {
            break;
        };
        let arti = arti_relay(ctx.netdir, relay);
        if kind.is_multiple_of(2) {
            ours.extend(&Exclusion::identities(relay.ids()));
            let set: RelayIdSet = arti.identities().map(|id| id.to_owned()).collect();
            theirs.extend(&RelayExclusion::exclude_identities(set));
        } else {
            ours.extend(&Exclusion::same_family(
                &[index],
                SubnetConfig::DEFAULT,
                use_ids,
            ));
            theirs.extend(&RelayExclusion::exclude_relays_in_same_family(
                &c,
                vec![arti],
                rules,
            ));
        }
    }
    (ours, theirs)
}

fn select_one(ctx: &Ctx<'_>, b: &mut Bytes<'_>) {
    let kind = b.u8();
    let flexible = b.bool();
    let target_ports = ports(b);
    let c = cfg(&ctx.cfg_ports);
    let (usage, arti_usage) = usages(kind, &target_ports, &c);
    let (exclusion, arti_exclusion) = exclusions(ctx, b);
    let mut ours = Selector::new(usage, exclusion);
    let mut theirs = RelaySelector::new(arti_usage, arti_exclusion);
    if flexible {
        ours.mark_usage_flexible();
        theirs.mark_usage_flexible();
    }
    let (mut our_rng, mut arti_rng) = rng_pair(&b.seed());
    let picked = ours
        .select_relay(&mut our_rng, ctx.ours)
        .expect("draws end within RETRIES_MAX")
        .map(|i| ctx.ours.relays()[i].rsa_id);
    let (arti, _) = theirs.select_relay(&mut arti_rng, ctx.netdir);
    assert_eq!(picked, arti.map(|r| rsa(&r)));
    assert_same_stream(&mut our_rng, &mut arti_rng);
}

fn exit_path(ctx: &Ctx<'_>, b: &mut Bytes<'_>) {
    let Some((guard, guard_relay)) = pick_usable(ctx, b) else {
        return;
    };
    let target_ports = ports(b);
    let request = match b.u8() % 3 {
        0 => ExitRequest::Ports(&target_ports),
        1 => ExitRequest::Any,
        _ => ExitRequest::TimeoutTesting,
    };
    let (mut our_rng, mut arti_rng) = rng_pair(&b.seed());
    let ours = build::exit_path(&mut our_rng, ctx.ours, guard, request);
    let c = cfg(&ctx.cfg_ports);
    let rules = FamilyRules::from(ctx.netdir.params());
    let arti_guard = arti_relay(ctx.netdir, guard_relay);
    let guard_exclusion =
        RelayExclusion::exclude_relays_in_same_family(&c, vec![arti_guard], rules);
    let mut selector = match request {
        ExitRequest::Ports(p) => RelaySelector::new(
            RelayUsage::exit_to_all_ports(&c, arti_ports(p)),
            guard_exclusion.clone(),
        ),
        ExitRequest::Any | ExitRequest::TimeoutTesting => {
            RelaySelector::new(RelayUsage::any_exit(&c), guard_exclusion.clone())
        }
    };
    if request == ExitRequest::TimeoutTesting {
        selector.mark_usage_flexible();
    }
    let arti = arti_three_hop(ctx, &mut arti_rng, &selector, &guard_exclusion, rules);
    let ours = ours
        .ok()
        .map(|hops| hops.map(|i| ctx.ours.relays()[i].rsa_id)[1..].to_vec());
    assert_eq!(ours, arti);
    assert_same_stream(&mut our_rng, &mut arti_rng);
}

fn arti_three_hop(
    ctx: &Ctx<'_>,
    rng: &mut ArtiRng,
    selector: &RelaySelector<'_>,
    guard_exclusion: &RelayExclusion<'_>,
    rules: FamilyRules,
) -> Option<Vec<[u8; 20]>> {
    let c = cfg(&ctx.cfg_ports);
    let (exit, _) = selector.select_relay(rng, ctx.netdir);
    let exit = exit?;
    let mut exclusion =
        RelayExclusion::exclude_relays_in_same_family(&c, vec![exit.clone()], rules);
    exclusion.extend(guard_exclusion);
    let middle_selector =
        RelaySelector::new(RelayUsage::middle_relay(Some(selector.usage())), exclusion);
    let (middle, _) = middle_selector.select_relay(rng, ctx.netdir);
    Some(vec![rsa(&middle?), rsa(&exit)])
}

fn hs_path(ctx: &Ctx<'_>, b: &mut Bytes<'_>) {
    let Some((guard, guard_relay)) = pick_usable(ctx, b) else {
        return;
    };
    let terminal = if b.bool() {
        HsTerminal::RendPoint
    } else {
        HsTerminal::Intermediate
    };
    let mut set_ids: Vec<RelayIds> = Vec::new();
    for _ in 0..b.u8() % 6 {
        if let Some((_, relay)) = pick_usable(ctx, b) {
            let ids = relay.ids().expect("usable");
            if !set_ids.contains(&ids) {
                set_ids.push(ids);
            }
        }
    }
    let set = VanguardSet::from_vanguards(
        set_ids
            .iter()
            .map(|ids| Vanguard {
                ids: *ids,
                expires_s: u64::MAX,
            })
            .collect(),
    )
    .expect("distinct ids under the pool maximum");
    let target = b
        .bool()
        .then(|| pick_usable(ctx, b))
        .flatten()
        .and_then(|(_, r)| r.ids());
    let (mut our_rng, mut arti_rng) = rng_pair(&b.seed());
    let ours = build::hs_path(&mut our_rng, ctx.ours, guard, Some(&set), terminal, target)
        .ok()
        .map(|hops| hops.map(|i| ctx.ours.relays()[i].rsa_id).to_vec());
    let guard_ids = guard_relay.ids().expect("usable");
    let arti = arti_hs(ctx, &mut arti_rng, guard_ids, &set_ids, terminal, target);
    assert_eq!(ours, arti);
    assert_same_stream(&mut our_rng, &mut arti_rng);
}

fn identity_exclusion<'d>(ids: &[RelayIds]) -> RelayExclusion<'d> {
    let set: RelayIdSet = ids
        .iter()
        .flat_map(|ids| {
            arti_ids(ids)
                .identities()
                .map(|id| id.to_owned())
                .collect::<Vec<_>>()
        })
        .collect();
    RelayExclusion::exclude_identities(set)
}

fn arti_hs(
    ctx: &Ctx<'_>,
    rng: &mut ArtiRng,
    guard: RelayIds,
    set: &[RelayIds],
    terminal: HsTerminal,
    target: Option<RelayIds>,
) -> Option<Vec<[u8; 20]>> {
    if set.is_empty() {
        return None;
    }
    let target_exclusion = || {
        target.map_or_else(RelayExclusion::no_relays_excluded, |t| {
            identity_exclusion(&[t])
        })
    };
    let intermediate = || RelayUsage::middle_relay(Some(&RelayUsage::new_intro_point()));
    let mut l2_selector = RelaySelector::new(intermediate(), target_exclusion());
    l2_selector.push_restriction(identity_exclusion(&[guard]).into());
    let good: Vec<tor_netdir::Relay<'_>> = set
        .iter()
        .filter_map(|ids| {
            let relay = ctx.netdir.by_ids(&arti_ids(ids))?;
            l2_selector
                .low_level_predicate_permits_relay(&relay)
                .then_some(relay)
        })
        .collect();
    let l2 = good.choose(rng)?.clone();
    let terminal_usage = match terminal {
        HsTerminal::RendPoint => RelayUsage::new_rend_point(),
        HsTerminal::Intermediate => intermediate(),
    };
    let mut middle_selector = RelaySelector::new(terminal_usage, target_exclusion());
    middle_selector.push_restriction(identity_exclusion(&[ids_of(&l2), guard]).into());
    let (middle, _) = middle_selector.select_relay(rng, ctx.netdir);
    Some(vec![guard.rsa, rsa(&l2), rsa(&middle?)])
}

fn select_many(ctx: &Ctx<'_>, b: &mut Bytes<'_>) {
    let kind = b.u8();
    let n = usize::from(b.u8() % 9);
    let target_ports = ports(b);
    let c = cfg(&ctx.cfg_ports);
    let (usage, arti_usage) = usages(kind, &target_ports, &c);
    let ours = Selector::new(usage, Exclusion::none());
    let theirs = RelaySelector::new(arti_usage, RelayExclusion::no_relays_excluded());
    let (mut our_rng, mut arti_rng) = rng_pair(&b.seed());
    let picked = ours
        .select_n_relays(&mut our_rng, ctx.ours, n)
        .expect("draws end within RETRIES_MAX");
    let (arti, _) = theirs.select_n_relays(&mut arti_rng, n, ctx.netdir);
    assert_eq!(
        picked.len(),
        arti.len(),
        "pick_n_relays draws differ by design; the counts must not"
    );
    let eligible: Vec<(usize, u64)> = ctx
        .ours
        .usable()
        .filter(|(_, r)| ours.permits(ctx.ours, r))
        .map(|(i, r)| (i, ctx.ours.weights().weight(r, ours.usage().role())))
        .collect();
    let any_nonzero = eligible.iter().any(|(_, w)| *w > 0);
    let distinct: BTreeSet<usize> = picked.iter().copied().collect();
    assert_eq!(distinct.len(), picked.len());
    for index in picked {
        let entry = eligible
            .iter()
            .find(|(i, _)| *i == index)
            .expect("picked relays are eligible");
        assert!(!any_nonzero || entry.1 > 0);
    }
}

fn retry(b: &mut Bytes<'_>) {
    let base_ms = b.u32();
    let (mut our_rng, mut arti_rng) = rng_pair(&b.seed());
    let mut ours = RetryDelay::from_ms(base_ms);
    let mut theirs = ArtiRetryDelay::from_msec(base_ms);
    for step in 0..b.u8() % 16 {
        if step % 5 == 4 && b.bool() {
            ours.reset();
            theirs.reset();
        }
        let arti = theirs.next_delay(&mut arti_rng);
        assert_eq!(
            Duration::from_millis(u64::from(ours.next_ms(&mut our_rng))),
            arti
        );
    }
    assert_same_stream(&mut our_rng, &mut arti_rng);
}

fn arti_randomize(rng: &mut ArtiRng, when: SystemTime, max: Duration) -> SystemTime {
    let offset = rng.gen_range_infallible(..=max);
    let random = when
        .checked_sub(offset)
        .unwrap_or(SystemTime::UNIX_EPOCH)
        .max(SystemTime::UNIX_EPOCH);
    let secs = random
        .duration_since(SystemTime::UNIX_EPOCH)
        .expect("not before the epoch")
        .as_secs();
    SystemTime::UNIX_EPOCH + Duration::from_secs(secs - secs % 10)
}

fn randomize(b: &mut Bytes<'_>) {
    let now_s = u64::from(b.u32()) * u64::from(b.u8() % 4 + 1);
    let lifetime_s = u64::from(b.u16() % 3650 + 1) * 86_400;
    let (mut our_rng, mut arti_rng) = rng_pair(&b.seed());
    let ours =
        randomize_time_s(&mut our_rng, now_s, lifetime_s).expect("draws end within RETRIES_MAX");
    let when = SystemTime::UNIX_EPOCH + Duration::from_secs(now_s);
    let arti = arti_randomize(&mut arti_rng, when, Duration::from_secs(lifetime_s) / 10);
    assert_eq!(SystemTime::UNIX_EPOCH + Duration::from_secs(ours), arti);
    assert_same_stream(&mut our_rng, &mut arti_rng);
}

fn lifetime(b: &mut Bytes<'_>) {
    let low = u64::from(b.u32() % 2_000_000 + 1);
    let high = low + u64::from(b.u32() % 2_000_000) * u64::from(b.bool());
    let params = VanguardParams {
        l2_count: 4,
        l2_lifetime_min_s: low,
        l2_lifetime_max_s: high,
    };
    let (mut our_rng, mut arti_rng) = rng_pair(&b.seed());
    let ours = vanguard::lifetime_ns(&mut our_rng, &params).expect("draws end within RETRIES_MAX");
    let range = Duration::from_secs(low)..=Duration::from_secs(high);
    let first = arti_rng
        .gen_range_checked(range.clone())
        .expect("low <= high");
    let second = arti_rng.gen_range_checked(range).expect("low <= high");
    assert_eq!(Duration::from_nanos(ours), first.max(second));
    assert_same_stream(&mut our_rng, &mut arti_rng);
}
