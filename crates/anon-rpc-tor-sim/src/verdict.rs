use std::collections::{BTreeMap, BTreeSet};

use anon_rpc_tor::client::Component;
use anon_rpc_tor::kind::Kind;

use crate::client::{
    DirectorySize, FALLBACKS, FALLBACKS_FROM, Fault, GUARDS, ONION_REQUEST, Outcome, Plan, Verdict,
    Warm,
};
use crate::onion::Behavior as OnionBehavior;
use crate::relay::Event;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expect {
    Bootstraps,
    BootFails(Kind),
    OpensOrTimesOut,
}

pub fn expect(fault: Fault) -> Expect {
    match fault {
        Fault::ClockSkew => Expect::BootFails(Kind::ClockSkew),
        Fault::ObsoleteSoftware => Expect::BootFails(Kind::SoftwareDeprecated),
        Fault::CorruptState => Expect::BootFails(Kind::PersistentStateCorrupted),
        Fault::PermissionDenied => Expect::BootFails(Kind::FsPermissions),
        Fault::CacheReadFailed => Expect::BootFails(Kind::CacheAccessFailed),
        Fault::AllCachesLying => Expect::BootFails(Kind::TorDirectoryError),
        Fault::SilentRelay { .. } | Fault::SlowerThanHistory => Expect::OpensOrTimesOut,
        _ => Expect::Bootstraps,
    }
}

fn exercised(outcome: &Outcome) -> bool {
    let observed = &outcome.observed;
    let asked = |wanted: usize| {
        observed
            .events
            .iter()
            .any(|event| matches!(event, Event::DirRequest { relay, .. } if *relay == wanted))
    };
    match outcome.plan.fault {
        Fault::RefuseConnect { relay } | Fault::MitmTls { relay } | Fault::BrokenTls { relay } => {
            observed.connects.contains(&relay)
        }
        Fault::SlowCache { relay }
        | Fault::LyingCache { relay }
        | Fault::TruncatingCache { relay }
        | Fault::ResetCache { relay } => asked(relay),
        Fault::GuardsDown => observed.connects.iter().any(|relay| *relay < 2),
        Fault::GuardsFlap => observed.connects.iter().any(|relay| *relay < GUARDS),
        Fault::SilentConnect { relay } => observed.connects.contains(&relay),
        Fault::SilentFallbacks => observed
            .connects
            .iter()
            .any(|relay| (FALLBACKS_FROM + 2..FALLBACKS_FROM + FALLBACKS).contains(relay)),
        Fault::SilentRelay { .. } => observed.stalled > 0,
        Fault::SilentExit { relay } => observed
            .events
            .iter()
            .any(|event| matches!(event, Event::Begin { exit, .. } if *exit == relay)),
        Fault::LyingMicrodescs { .. } => observed.events.iter().any(
            |event| matches!(event, Event::DirRequest { path, .. } if path.starts_with("/tor/micro/")),
        ),
        _ => true,
    }
}

fn check_boot_failure(outcome: &Outcome, kind: Kind) -> Result<(), String> {
    let observed = &outcome.observed;
    if observed.boot_failure != Some(kind) {
        return Err(format!(
            "bootstrap ended {:?}, not {kind:?}",
            observed.boot_failure
        ));
    }
    if observed.bootstrapped != 0 {
        return Err(String::from("bootstrapped although it failed"));
    }
    for (request, failed) in &observed.failed {
        if *failed != kind {
            return Err(format!("request {request} failed {failed:?}, not {kind:?}"));
        }
    }
    let opens = outcome.plan.opens.len() + usize::from(outcome.plan.onion.is_some());
    if observed.failed.len() != opens {
        return Err(String::from("a request outlived the failed bootstrap"));
    }
    Ok(())
}

fn check_opens(outcome: &Outcome, timeouts_allowed: bool) -> Result<(), String> {
    let observed = &outcome.observed;
    if let Some(kind) = observed.boot_failure {
        return Err(format!("bootstrap failed {kind:?}"));
    }
    if observed.bootstrapped != 1 {
        return Err(format!("bootstrapped {} times", observed.bootstrapped));
    }
    if !observed
        .progress
        .last()
        .is_some_and(|text| text.starts_with("100%"))
    {
        return Err(format!("progress ended at {:?}", observed.progress.last()));
    }
    for (request, sent) in &observed.sent {
        if *request == ONION_REQUEST {
            continue;
        }
        match observed.failed.get(request) {
            Some(Kind::TorNetworkTimeout) if timeouts_allowed => continue,
            Some(kind) => return Err(format!("request {request} failed {kind:?}")),
            None => {}
        }
        let stream = observed.opened.get(request);
        if let Some(Some(kind)) = stream.and_then(|stream| observed.ended.get(&stream.0)) {
            return Err(format!("request {request} ended {kind:?}"));
        }
        if observed.echoed.get(request) != Some(sent) {
            return Err(format!("request {request} echoed other bytes than it sent"));
        }
    }
    Ok(())
}

fn check_isolation(outcome: &Outcome) -> Result<(), String> {
    let mut keys: BTreeMap<(usize, u32), &str> = BTreeMap::new();
    for event in &outcome.observed.events {
        let Event::Begin {
            circuit,
            host,
            flags,
            ..
        } = event
        else {
            continue;
        };
        if *flags != 1 {
            return Err(format!("BEGIN flags {flags}, not IPV6_OKAY"));
        }
        let key = host.split('-').next().unwrap_or_default();
        if let Some(other) = keys.insert(*circuit, key)
            && other != key
        {
            return Err(format!("{other} and {key} shared circuit {circuit:?}"));
        }
    }
    Ok(())
}

fn check_congestion(outcome: &Outcome) -> Result<(), String> {
    let events = &outcome.observed.events;
    let exits: Vec<usize> = events
        .iter()
        .filter_map(|event| match event {
            Event::Begin { exit, .. } => Some(*exit),
            _ => None,
        })
        .collect();
    for exit in exits {
        let negotiated = events.iter().any(|event| {
            matches!(event, Event::Negotiated { relay, congestion_control: true } if *relay == exit)
        });
        if negotiated != outcome.plan.congestion_control {
            return Err(format!(
                "exit {exit} negotiated congestion control {negotiated}"
            ));
        }
    }
    Ok(())
}

fn check_warm(outcome: &Outcome) -> Result<(), String> {
    let plan: &Plan = &outcome.plan;
    if plan.warm == Warm::Cold
        || outcome.observed.bootstrapped != 1
        || plan.fault == Fault::FullDisk
    {
        return Ok(());
    }
    if outcome.observed.warm_bootstrapped != 1 {
        return Err(String::from("the warm start did not bootstrap"));
    }
    let refetched =
        outcome.observed.warm_events.iter().any(
            |event| matches!(event, Event::DirRequest { path, .. } if path.contains("consensus")),
        );
    if refetched {
        return Err(String::from(
            "the warm start fetched a consensus it had stored",
        ));
    }
    if outcome.observed.warm_refetched > 0 {
        return Err(format!(
            "the warm start fetched {} microdescriptors it had stored",
            outcome.observed.warm_refetched
        ));
    }
    let fallbacks = FALLBACKS_FROM..FALLBACKS_FROM + FALLBACKS;
    let guards_down = plan.fault == Fault::GuardsFlap;
    if let Some(relay) = outcome
        .observed
        .warm_connects
        .iter()
        .find(|relay| fallbacks.contains(*relay) && !guards_down)
    {
        return Err(format!(
            "the warm start reached fallback {relay} although it knew its directory guards"
        ));
    }
    Ok(())
}

fn check_refresh(outcome: &Outcome) -> Result<(), String> {
    let observed = &outcome.observed;
    if !outcome.plan.refresh || observed.bootstrapped != 1 || observed.boot_failure.is_some() {
        return Ok(());
    }
    let fallbacks = FALLBACKS_FROM..FALLBACKS_FROM + FALLBACKS;
    if observed.refresh_dir_relays.is_empty() {
        return Err(String::from("the client never refreshed its consensus"));
    }
    let guards_down = outcome.plan.fault == Fault::GuardsFlap;
    if let Some(relay) = observed
        .refresh_dir_relays
        .iter()
        .find(|relay| fallbacks.contains(*relay) && !guards_down)
    {
        return Err(format!("the consensus refresh went to fallback {relay}"));
    }
    let installed = observed
        .refresh_spans
        .iter()
        .any(|span| span.component == Component::Boot && span.event == "microdescs");
    if !installed {
        return Err(String::from("the refreshed consensus was never installed"));
    }
    if observed.refresh_refetched > 0 {
        return Err(format!(
            "the refresh fetched {} microdescriptors the store already held",
            observed.refresh_refetched
        ));
    }
    if !observed.refresh_echoed && expect(outcome.plan.fault) != Expect::OpensOrTimesOut {
        return Err(String::from(
            "a stream opened after the refresh did not echo",
        ));
    }
    Ok(())
}

fn check_guards(outcome: &Outcome) -> Result<(), String> {
    let observed = &outcome.observed;
    let Some(listed_unlisted) = observed
        .unlisted_guards
        .checked_sub(observed.dropped_unlisted)
    else {
        return Err(format!(
            "{} dropped guards are stored as unlisted, but only {} guards are unlisted",
            observed.dropped_unlisted, observed.unlisted_guards
        ));
    };
    if outcome.plan.fault == Fault::None && listed_unlisted > 0 {
        return Err(format!(
            "the client stored {listed_unlisted} listed guards as unlisted"
        ));
    }
    Ok(())
}

fn check_stalls(outcome: &Outcome) -> Result<(), String> {
    match outcome.observed.stalls_open.first() {
        Some(circuit) => Err(format!(
            "circuit {circuit:?} stalled at the silent relay and was never closed"
        )),
        None => Ok(()),
    }
}

fn rotation_planned(outcome: &Outcome) -> bool {
    let observed = &outcome.observed;
    outcome.plan.rotate_guards && !observed.refresh_dir_relays.is_empty()
}

fn check_rotation(outcome: &Outcome) -> Result<(), String> {
    let observed = &outcome.observed;
    if !rotation_planned(outcome) {
        return Ok(());
    }
    if let Some(relay) = observed
        .refresh_creates
        .iter()
        .find(|relay| observed.refresh_dropped.contains(relay))
    {
        return Err(format!(
            "the client built a circuit through guard {relay} after the consensus dropped it"
        ));
    }
    let stored = outcome.plan.fault != Fault::FullDisk;
    if stored && observed.dropped_unlisted != observed.refresh_dropped.len() {
        return Err(format!(
            "the client stored {} of {} dropped guards as unlisted",
            observed.dropped_unlisted,
            observed.refresh_dropped.len()
        ));
    }
    Ok(())
}

fn rotation_exercised(outcome: &Outcome) -> bool {
    let observed = &outcome.observed;
    !rotation_planned(outcome) || !observed.refresh_dropped.is_empty()
}

pub fn onion_expect(behavior: OnionBehavior) -> Option<Kind> {
    match behavior {
        OnionBehavior::Honest => None,
        OnionBehavior::Missing => Some(Kind::OnionServiceNotFound),
        OnionBehavior::BadSignature => Some(Kind::TorProtocolViolation),
        OnionBehavior::IntroRefused => Some(Kind::OnionServiceConnectionFailed),
        OnionBehavior::RendezvousSilent => Some(Kind::RemoteNetworkTimeout),
    }
}

const MD_LANES: usize = 4;
const MD_HEDGE_DEADLINE_MS: u64 = 60_000;
const CONSENSUS_RACE_DEADLINE_MS: u64 = 10_000;
const DEAD_FALLBACKS_READY_MS: u64 = 5_000;
const STATE_WRITE_GAP_MIN_MS: u64 = 5_000;

fn md_caches(outcome: &Outcome) -> Vec<usize> {
    outcome
        .observed
        .events
        .iter()
        .filter_map(|event| match event {
            Event::DirRequest { relay, path } if path.starts_with("/tor/micro/") => Some(*relay),
            _ => None,
        })
        .collect()
}

fn md_span(outcome: &Outcome, event: &str) -> Option<u64> {
    outcome
        .observed
        .spans
        .iter()
        .find(|span| span.component == Component::Boot && span.event == event)
        .map(|span| span.elapsed_ms)
}

fn check_md_lanes(outcome: &Outcome) -> Result<(), String> {
    let retry = outcome
        .observed
        .spans
        .iter()
        .find(|span| span.component == Component::Boot && span.event == "retry");
    if let Some(span) = retry {
        return Err(format!(
            "a healthy network cost a directory retry: {}",
            span.detail
        ));
    }
    let lanes = match outcome.plan.directory {
        DirectorySize::Large => 1,
        DirectorySize::Small => MD_LANES,
    };
    let fallbacks = FALLBACKS_FROM..FALLBACKS_FROM + FALLBACKS;
    let (early, late): (Vec<usize>, Vec<usize>) = md_caches(outcome)
        .into_iter()
        .partition(|relay| fallbacks.contains(relay));
    let distinct = |caches: &[usize]| caches.iter().copied().collect::<BTreeSet<usize>>().len();
    if distinct(&early) != early.len().min(lanes) || distinct(&late) > lanes {
        return Err(format!(
            "microdescriptor batches did not keep to {lanes} lanes: {early:?} then {late:?}"
        ));
    }
    Ok(())
}

fn check_certs(outcome: &Outcome) -> Result<(), String> {
    if outcome.plan.fault != Fault::None || outcome.plan.warm != Warm::Cold {
        return Ok(());
    }
    let spans = &outcome.observed.spans;
    let Some(phase) = spans
        .iter()
        .find(|span| span.component == Component::Boot && span.event == "authority-certs")
    else {
        return Ok(());
    };
    let early = spans.iter().any(|span| {
        let answered =
            span.event.ends_with("authority-certs") && span.elapsed_ms > phase.elapsed_ms;
        let overtaken = span.event == "cancelled" && span.detail == "prefetch-authority-certs";
        span.component == Component::Fetch && (answered || overtaken)
    });
    if early {
        return Ok(());
    }
    Err(format!(
        "the client waited {} ms for certificates it asked for only after the consensus",
        phase.elapsed_ms
    ))
}

fn check_early_data(outcome: &Outcome) -> Result<(), String> {
    if outcome.plan.fault != Fault::None {
        return Ok(());
    }
    let mut circuits: BTreeMap<(usize, u32), bool> = BTreeMap::new();
    for event in &outcome.observed.events {
        if let Event::FirstData {
            circuit,
            with_begin,
        } = event
        {
            *circuits.entry(*circuit).or_default() |= *with_begin;
        }
    }
    let late = circuits.values().filter(|early| !**early).count();
    if late > 0 {
        return Err(format!(
            "on {late} circuits no stream sent its first bytes with its BEGIN"
        ));
    }
    let waited = outcome
        .observed
        .events
        .iter()
        .filter(|event| matches!(event, Event::MicrodescRequest { with_begin: false }))
        .count();
    if waited > 0 {
        return Err(format!(
            "{waited} microdescriptor requests waited for CONNECTED"
        ));
    }
    Ok(())
}

fn check_guard_channel(outcome: &Outcome) -> Result<(), String> {
    let observed = &outcome.observed;
    match observed.guard_link_open {
        Some(false) => Err(String::from(
            "the client reported a guard channel while no guard link was open",
        )),
        None if outcome.plan.fault == Fault::None && observed.bootstrapped == 1 => Err(
            String::from("the client never reported a guard channel after bootstrap"),
        ),
        _ => Ok(()),
    }
}

fn check_idle_links(outcome: &Outcome) -> Result<(), String> {
    if outcome.plan.fault == Fault::SlowerThanHistory {
        return Ok(());
    }
    match outcome.observed.idle_links {
        Some(idle) if idle > 0 => Err(format!(
            "{idle} channels stayed open for directory circuits alone after the microdescriptors settled"
        )),
        _ => Ok(()),
    }
}

fn check_held_text(outcome: &Outcome) -> Result<(), String> {
    let held_len = outcome.observed.held_consensus_len;
    if outcome.observed.bootstrapped > 0 && held_len > 0 {
        return Err(format!(
            "the client still holds {held_len} bytes of consensus text after storing it"
        ));
    }
    let md_len = outcome.observed.held_microdesc_len;
    if outcome.observed.bootstrapped > 0 && md_len > 0 {
        return Err(format!(
            "the client still holds {md_len} bytes of microdescriptor text after storing it"
        ));
    }
    let warm_len = outcome.observed.warm_held_consensus_len;
    if outcome.observed.warm_bootstrapped > 0 && warm_len > 0 {
        return Err(format!(
            "the client still holds {warm_len} bytes of consensus text it loaded from storage"
        ));
    }
    Ok(())
}

fn check_stores(outcome: &Outcome) -> Result<(), String> {
    let boot_span = |events: &[&str]| {
        outcome
            .observed
            .spans
            .iter()
            .find(|span| span.component == Component::Boot && events.contains(&span.event))
            .map(|span| span.at_ms)
    };
    let settled_ms = boot_span(&["microdescs-complete", "microdescs-deferred"]).unwrap_or(u64::MAX);
    let refresh_ms = boot_span(&["ready"]).unwrap_or(u64::MAX);
    let ready: Vec<u64> = outcome
        .observed
        .guard_stores_ms
        .iter()
        .copied()
        .filter(|at_ms| *at_ms > settled_ms && *at_ms < refresh_ms)
        .collect();
    let hurried = ready
        .windows(2)
        .filter(|pair| pair[1].saturating_sub(pair[0]) < STATE_WRITE_GAP_MIN_MS)
        .count();
    if hurried > 0 {
        return Err(format!(
            "the client wrote guard state {hurried} times soon after the last write"
        ));
    }
    let redundant = outcome.observed.redundant_stores;
    if redundant > 0 && outcome.plan.fault != Fault::FullDisk {
        return Err(format!(
            "the client rewrote unchanged state {redundant} times"
        ));
    }
    Ok(())
}

fn check_md(outcome: &Outcome) -> Result<(), String> {
    let observed = &outcome.observed;
    if observed.bootstrapped != 1 || observed.boot_failure.is_some() {
        return Ok(());
    }
    match outcome.plan.fault {
        Fault::None => check_md_lanes(outcome),
        Fault::SlowCache { relay } if md_caches(outcome).contains(&relay) => {
            match md_span(outcome, "microdescs-complete") {
                Some(elapsed_ms) if elapsed_ms < MD_HEDGE_DEADLINE_MS => Ok(()),
                other => Err(format!(
                    "a silent cache held microdescriptors back: completed {other:?}"
                )),
            }
        }
        Fault::SilentConnect { .. } => {
            let at_ms = observed
                .spans
                .iter()
                .find(|span| span.component == Component::Boot && span.event == "consensus")
                .map(|span| span.at_ms);
            match at_ms {
                Some(at_ms) if at_ms < CONSENSUS_RACE_DEADLINE_MS => Ok(()),
                other => Err(format!(
                    "a fallback that never connects held the consensus back: {other:?}"
                )),
            }
        }
        Fault::SilentFallbacks => {
            let ready_ms = observed
                .spans
                .iter()
                .find(|span| span.component == Component::Boot && span.event == "bootstrap")
                .map(|span| span.at_ms);
            match ready_ms {
                Some(at_ms) if at_ms < DEAD_FALLBACKS_READY_MS => Ok(()),
                other => Err(format!(
                    "fallbacks that never connect held bootstrap back: ready at {other:?}"
                )),
            }
        }
        Fault::LyingMicrodescs { relay } => {
            if md_span(outcome, "microdescs-deferred").is_none() {
                return Err(String::from(
                    "the unanswerable microdescriptor was never deferred",
                ));
            }
            let used = observed
                .events
                .iter()
                .any(|event| matches!(event, Event::Begin { exit, .. } if *exit == relay));
            if used {
                return Err(format!(
                    "the client used relay {relay} without its microdescriptor"
                ));
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

const ONION_SPANS: [&str; 4] = [
    "descriptor",
    "rendezvous-established",
    "intro",
    "rendezvous",
];

fn check_onion_success(outcome: &Outcome, strict: bool) -> Result<(), String> {
    let observed = &outcome.observed;
    if observed.echoed.get(&ONION_REQUEST) != observed.sent.get(&ONION_REQUEST) {
        return Err(String::from(
            "the onion service echoed other bytes than it sent",
        ));
    }
    let onion = || {
        observed
            .spans
            .iter()
            .filter(|span| span.component == Component::Onion)
    };
    for event in ONION_SPANS {
        if !onion().any(|span| span.event == event) {
            return Err(format!("no onion {event} span"));
        }
    }
    if strict && let Some(span) = onion().find(|span| span.event.ends_with("-failed")) {
        return Err(format!(
            "an honest onion service cost a failed attempt: {} {}",
            span.event, span.detail
        ));
    }
    Ok(())
}

fn check_onion(outcome: &Outcome) -> Result<(), String> {
    let observed = &outcome.observed;
    let Some(behavior) = outcome.plan.onion else {
        return Ok(());
    };
    if observed.bootstrapped != 1 || expect(outcome.plan.fault) != Expect::Bootstraps {
        return Ok(());
    }
    let strict = matches!(outcome.plan.fault, Fault::None | Fault::FullDisk);
    let failed = observed.failed.get(&ONION_REQUEST).copied();
    match (onion_expect(behavior), failed) {
        (_, Some(_)) if !strict => Ok(()),
        (None, None) => check_onion_success(outcome, strict),
        (None, Some(kind)) => Err(format!("the onion request failed {kind:?}")),
        (Some(wanted), failed) if failed == Some(wanted) => Ok(()),
        (Some(wanted), failed) => Err(format!(
            "{behavior:?} ended the onion request {failed:?}, not {wanted:?}"
        )),
    }
}

fn check_wakes(outcome: &Outcome) -> Result<(), String> {
    match outcome.observed.stale_wakes.first() {
        Some((now_ms, wake_ms, source)) => Err(format!(
            "stale wake: after a tick at {now_ms} ms the next wake was {wake_ms} ms, from {source}, so no timer was armed ({} ticks)",
            outcome.observed.stale_wakes.len()
        )),
        None => Ok(()),
    }
}

pub fn verdict(outcome: &Outcome) -> Verdict {
    let checked = match expect(outcome.plan.fault) {
        Expect::BootFails(kind) => check_boot_failure(outcome, kind),
        Expect::Bootstraps => check_opens(outcome, false),
        Expect::OpensOrTimesOut => check_opens(outcome, true),
    }
    .and_then(|()| check_isolation(outcome))
    .and_then(|()| check_congestion(outcome))
    .and_then(|()| check_warm(outcome))
    .and_then(|()| check_refresh(outcome))
    .and_then(|()| check_guards(outcome))
    .and_then(|()| check_rotation(outcome))
    .and_then(|()| check_stalls(outcome))
    .and_then(|()| check_onion(outcome))
    .and_then(|()| check_md(outcome))
    .and_then(|()| check_stores(outcome))
    .and_then(|()| check_held_text(outcome))
    .and_then(|()| check_idle_links(outcome))
    .and_then(|()| check_guard_channel(outcome))
    .and_then(|()| check_certs(outcome))
    .and_then(|()| check_early_data(outcome))
    .and_then(|()| check_wakes(outcome));
    match checked {
        Err(reason) => Verdict::Fail(reason),
        Ok(()) if !exercised(outcome) => {
            Verdict::Inconclusive(format!("{:?} never came into play", outcome.plan.fault))
        }
        Ok(()) if !rotation_exercised(outcome) => Verdict::Inconclusive(String::from(
            "the client used no guard before the rotated consensus",
        )),
        Ok(()) => Verdict::Pass(outcome.digest),
    }
}
