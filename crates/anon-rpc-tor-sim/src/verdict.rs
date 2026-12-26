use std::collections::{BTreeMap, BTreeSet};
use std::net::IpAddr;

use anon_rpc_tor::client::{Component, IsolationKey, MD_FILE_WASTE_PERCENT_MAX, Scope};
use anon_rpc_tor::kind::Kind;
use anon_rpc_tor::path::params::NetParams;

use crate::client::{
    ADDRESSED_REQUEST, BESIDE_REQUEST, BESIDE_SLACK_MS, BOOT_MS_MAX, BOOT_RESTARTS_MAX,
    CONNECTS_PER_ATTEMPT_MAX, DirectorySize, FALLBACKS, FALLBACKS_FROM, Fault, GUARDS,
    LOCAL_REQUEST, ONION_REQUEST, OPEN_END_SLACK_MS, OPEN_TIMEOUT_MS, Outage, Outcome,
    PRIMARY_REFUSING, Plan, READY_TIMEOUT_MS, RESTART_DELAY_MAX_MS, RESTART_DELAY_MIN_MS, Verdict,
    Warm,
};
use crate::onion::Behavior as OnionBehavior;
use crate::relay::Event;

pub const RELAY_DATA_BYTES_MAX: u64 = 498;
pub const PACED_WINDOW_CELLS: u64 = 500;
pub const XOFF_CELLS: u64 = 500;
pub const XOFF_BYTES_PER_CELL: u64 = 488;
pub const CIRCUIT_WINDOW_CELLS: u64 = 1_000;
pub const PACED_WINDOW_BYTES_MAX: u64 = PACED_WINDOW_CELLS * RELAY_DATA_BYTES_MAX;
pub const PACED_XOFF_BYTES_MAX: u64 =
    XOFF_CELLS * XOFF_BYTES_PER_CELL + CIRCUIT_WINDOW_CELLS * RELAY_DATA_BYTES_MAX;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expect {
    Bootstraps,
    BootFails(Kind),
    Waits(Kind),
    Outage(Outage),
    OpensOrTimesOut,
    StreamsCut(Kind),
}

pub fn expect(fault: Fault) -> Expect {
    match fault {
        Fault::ClockSkew | Fault::SlowClock => Expect::BootFails(Kind::ClockSkew),
        Fault::ObsoleteSoftware => Expect::BootFails(Kind::SoftwareDeprecated),
        Fault::CorruptState => Expect::BootFails(Kind::PersistentStateCorrupted),
        Fault::PermissionDenied => Expect::BootFails(Kind::FsPermissions),
        Fault::CacheReadFailed => Expect::BootFails(Kind::CacheAccessFailed),
        Fault::AllCachesLying => Expect::Waits(Kind::TorDirectoryError),
        Fault::Outage(outage) => Expect::Outage(outage),
        Fault::SilentRelay { .. } | Fault::SlowerThanHistory => Expect::OpensOrTimesOut,
        Fault::GuardHangsUp => Expect::StreamsCut(Kind::CircuitCollapse),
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
        Fault::RefuseConnect { relay }
        | Fault::MitmTls { relay }
        | Fault::BrokenTls { relay }
        | Fault::SilentConnect { relay }
        | Fault::LyingClock { relay } => observed.connects.contains(&relay),
        Fault::SlowCache { relay }
        | Fault::LyingCache { relay }
        | Fault::TruncatingCache { relay }
        | Fault::ResetCache { relay } => asked(relay),
        Fault::GuardsDown => observed.connects.iter().any(|relay| *relay < 2),
        Fault::GuardsFlap => observed.connects.iter().any(|relay| *relay < GUARDS),
        Fault::GuardRetries { create, refusing } => {
            let refused = if create {
                &observed.refused_creates_ms
            } else {
                &observed.refused_connects_ms
            };
            !refused.is_empty()
                && (refusing <= PRIMARY_REFUSING
                    || observed.first_refusal_primary.values().any(|primary| !primary))
        }
        Fault::UnlistedGuard => observed.unlisted_marked,
        Fault::LegacyRelay { relay } => observed
            .events
            .iter()
            .any(|event| matches!(event, Event::Begin { exit, .. } if *exit == relay)),
        Fault::SilentFallbacks => observed
            .connects
            .iter()
            .any(|relay| (FALLBACKS_FROM + 2..FALLBACKS_FROM + FALLBACKS).contains(relay)),
        Fault::SilentRelay { .. } => observed.stalled > 0,
        Fault::Outage(_) => observed.down_connects > 0,
        Fault::GuardHangsUp | Fault::GuardLostAtReady => observed.hung_up_ms.is_some(),
        Fault::OfflineAtReady => observed.down_ticks > 0,
        Fault::SilentExit { relay } => observed
            .events
            .iter()
            .any(|event| matches!(event, Event::Begin { exit, .. } if *exit == relay)),
        Fault::TornAppend => observed.torn_appends > 0,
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
    let opens = outcome.plan.opens.len()
        + usize::from(outcome.plan.onion.is_some())
        + outcome.plan.addressed.len();
    if observed.failed.len() != opens {
        return Err(String::from("a request outlived the failed bootstrap"));
    }
    Ok(())
}

fn check_restart_waits(outcome: &Outcome) -> Result<(), String> {
    let longest_ms = outcome.observed.longest_wait_ms;
    if longest_ms > RESTART_DELAY_MAX_MS {
        return Err(format!(
            "a bootstrap waited {longest_ms} ms to start again, over {RESTART_DELAY_MAX_MS}"
        ));
    }
    Ok(())
}

fn check_wait(outcome: &Outcome, kind: Kind) -> Result<(), String> {
    let observed = &outcome.observed;
    if let Some(failed) = observed.boot_failure {
        return Err(format!(
            "bootstrap gave up {failed:?} before the caller's timeout"
        ));
    }
    if observed.bootstrapped != 0 {
        return Err(String::from(
            "bootstrapped although no directory could be had",
        ));
    }
    if observed.boot_waiting != Some(kind) {
        return Err(format!(
            "at the caller's timeout the bootstrap waited on {:?}, not {kind:?}",
            observed.boot_waiting
        ));
    }
    let restarts_max = READY_TIMEOUT_MS / RESTART_DELAY_MIN_MS;
    if u64::from(observed.boot_restarts) > restarts_max {
        return Err(format!(
            "{} restarts in {READY_TIMEOUT_MS} ms, over {restarts_max}",
            observed.boot_restarts
        ));
    }
    let said = observed
        .progress
        .iter()
        .any(|text| text.contains("waiting to retry the directory") && text.contains(kind.name()));
    if !said {
        return Err(String::from(
            "no bootstrap status said that it waits to retry, or why",
        ));
    }
    if observed.cut_waits > 0 {
        return Err(String::from(
            "an open made during the wait started the bootstrap again at once",
        ));
    }
    let opens = outcome.plan.opens.len()
        + usize::from(outcome.plan.onion.is_some())
        + outcome.plan.addressed.len()
        + observed.wait_opens;
    if observed.failed.len() != opens {
        return Err(format!(
            "{} of {opens} requests ended while the bootstrap waited",
            observed.failed.len()
        ));
    }
    if let Some((request, failed)) = observed.failed.iter().find(|(_, failed)| **failed != kind) {
        return Err(format!("request {request} failed {failed:?}, not {kind:?}"));
    }
    Ok(())
}

fn check_one_attempt(outcome: &Outcome) -> Result<(), String> {
    let slower = outcome.plan.fault == Fault::SlowerThanHistory;
    let mut timeouts = 0usize;
    let mut other = false;
    for span in &outcome.observed.spans {
        if span.component != Component::Boot {
            continue;
        }
        match span.event {
            "load-state" => (timeouts, other) = (0, false),
            "retry" if span.detail == Kind::TorNetworkTimeout.name() => timeouts += 1,
            "retry" => other = true,
            "restart-wait" if slower && !other && timeouts >= FALLBACKS => {}
            "restart-wait" if slower => {
                return Err(format!(
                    "the bootstrap started again after {timeouts} directory timeouts, before every fallback timed out"
                ));
            }
            "restart-wait" => {
                return Err(String::from(
                    "the bootstrap started again in a world one attempt can bootstrap",
                ));
            }
            _ => {}
        }
    }
    Ok(())
}

fn check_timeout_resets(outcome: &Outcome) -> Result<(), String> {
    let params = NetParams::default().cbt;
    let recent_len = usize::try_from(params.success_count).unwrap_or(usize::MAX);
    let timeouts_max = usize::try_from(params.timeouts_max).unwrap_or(usize::MAX);
    let mut recent: std::collections::VecDeque<bool> = std::collections::VecDeque::new();
    let mut due = false;
    for span in &outcome.observed.spans {
        if span.component != Component::Circuit {
            continue;
        }
        let succeeded = match span.event {
            "timeouts-reset" if due => {
                recent.clear();
                due = false;
                continue;
            }
            "timeouts-reset" => {
                let late = recent.iter().filter(|ok| !**ok).count();
                return Err(format!(
                    "the build-time estimate reset after {late} timeouts in the last {} builds",
                    recent.len()
                ));
            }
            _ if due => {
                return Err(format!(
                    "more than {timeouts_max} of the last {recent_len} builds timed out, and the estimate kept"
                ));
            }
            "timeout" if span.detail != "hops 0" => false,
            _ if span.detail.starts_with("build ") => true,
            _ => continue,
        };
        if recent.len() >= recent_len {
            recent.pop_front();
        }
        recent.push_back(succeeded);
        due = recent.iter().filter(|ok| !**ok).count() > timeouts_max;
    }
    Ok(())
}

fn check_outage_costs(outcome: &Outcome) -> Result<(), String> {
    let observed = &outcome.observed;
    if observed.cut_waits > 0 {
        return Err(String::from(
            "an open made during the wait started the bootstrap again at once",
        ));
    }
    if let Some(reason) = observed.stale_reasons.first() {
        return Err(format!(
            "the client gave '{reason}', not the reason its last finished attempt ended with"
        ));
    }
    let waits = observed
        .spans
        .iter()
        .filter(|span| span.component == Component::Boot && span.event == "restart-wait")
        .count();
    let attempts = u32::try_from(waits).expect("bounded") + 2;
    if observed.down_connects > attempts * CONNECTS_PER_ATTEMPT_MAX {
        return Err(format!(
            "{} connects while the network was down, over {CONNECTS_PER_ATTEMPT_MAX} for each of {attempts} attempts",
            observed.down_connects
        ));
    }
    if let Some(kind) = observed.reason_after_ready {
        return Err(format!("a ready client still says it waits on {kind:?}"));
    }
    Ok(())
}

fn check_held_ends(outcome: &Outcome, request: u64) -> Result<(), String> {
    let observed = &outcome.observed;
    let asked_ms = observed.asked_ms.get(&request).copied().unwrap_or_default();
    let by_ms = asked_ms + OPEN_TIMEOUT_MS + OPEN_END_SLACK_MS;
    let ended_ms = observed
        .failed_ms
        .get(&request)
        .copied()
        .or(observed.ready_at_ms);
    if ended_ms.is_none_or(|ended_ms| ended_ms > by_ms) {
        return Err(format!(
            "request {request}, asked at {asked_ms} ms, was still held at {by_ms} ms; it ended at {ended_ms:?}"
        ));
    }
    Ok(())
}

fn check_outage_opens(outcome: &Outcome, kinds: &[Kind]) -> Result<(), String> {
    let observed = &outcome.observed;
    for (request, sent) in &observed.sent {
        check_held_ends(outcome, *request)?;
        match observed.failed.get(request) {
            Some(kind) if kinds.contains(kind) => {}
            Some(kind) => return Err(format!("request {request} failed {kind:?}, not {kinds:?}")),
            None if observed.echoed.get(request) == Some(sent) => {}
            None => return Err(format!("request {request} neither failed nor echoed")),
        }
    }
    Ok(())
}

fn check_block(outcome: &Outcome, outage: Outage) -> Result<(), String> {
    let observed = &outcome.observed;
    let kind = outage.block_kind();
    let Some(block) = &observed.blocked else {
        return Err(format!(
            "the bootstrap never blocked; it ended {:?} after {} restarts",
            observed.boot_failure, observed.boot_restarts
        ));
    };
    if block.kind != kind || block.restarts != BOOT_RESTARTS_MAX {
        return Err(format!(
            "blocked {:?} after {} restarts, not {kind:?} after {BOOT_RESTARTS_MAX}",
            block.kind, block.restarts
        ));
    }
    if block.last_wait.as_deref() != Some(block.reason.as_str()) {
        return Err(format!(
            "blocked with '{}' after waiting on {:?}",
            block.reason, block.last_wait
        ));
    }
    let down = kind == Kind::TorAccessFailed;
    if down && outage.back_ms.is_some_and(|back_ms| block.at_ms >= back_ms) {
        return Err(format!(
            "blocked only at {} ms, after the network returned",
            block.at_ms
        ));
    }
    if observed.restarts_after_block != Some(0) {
        return Err(format!(
            "the next bootstrap kept {:?} restarts",
            observed.restarts_after_block
        ));
    }
    let after = outage.kind_after_block();
    let recovered = observed.bootstrapped == 1;
    if recovered != after.is_none() || (after.is_some() && observed.rewaited != after) {
        return Err(format!(
            "after the block the next bootstrap ended ready {recovered}, waiting on {:?}, not {after:?}",
            observed.rewaited
        ));
    }
    Ok(())
}

fn check_outage(outcome: &Outcome, outage: Outage) -> Result<(), String> {
    check_outage_costs(outcome)?;
    let observed = &outcome.observed;
    if !outage.recovers() {
        check_block(outcome, outage)?;
        return check_outage_opens(outcome, &[Kind::TorAccessFailed, Kind::TorDirectoryError]);
    }
    let back_ms = outage.back_ms.unwrap_or_default();
    let ready_by_ms = back_ms + RESTART_DELAY_MAX_MS + BOOT_MS_MAX;
    let late = observed.ready_at_ms.is_none_or(|at| at > ready_by_ms);
    if observed.bootstrapped != 1 || late || observed.blocked.is_some() {
        return Err(format!(
            "the network came back at {back_ms} ms; ready at {:?} ms, not by {ready_by_ms}; blocked {:?}",
            observed.ready_at_ms, observed.blocked
        ));
    }
    check_outage_opens(outcome, &[Kind::TorAccessFailed])
}

pub fn check_progress(progress: &[String], skewed: bool) -> Result<(), String> {
    let usable = progress.iter().skip_while(|text| !text.starts_with("100%"));
    if let Some(text) = usable.into_iter().find(|text| !text.starts_with("100%")) {
        return Err(format!(
            "progress fell back after the directory was usable: {text}"
        ));
    }
    match progress.iter().find(|text| text.contains("Clock is")) {
        Some(text) if !skewed => Err(format!("a right clock was called wrong: {text}")),
        _ => Ok(()),
    }
}

fn check_opens(outcome: &Outcome, timeouts_allowed: bool) -> Result<(), String> {
    check_opens_cut(outcome, timeouts_allowed, None)
}

fn check_opens_cut(
    outcome: &Outcome,
    timeouts_allowed: bool,
    cut: Option<Kind>,
) -> Result<(), String> {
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
        match stream.and_then(|stream| observed.ended.get(&stream.0)) {
            Some(Some(kind)) if Some(*kind) == cut => {
                let echoed = observed.echoed.get(request).map_or(&[][..], Vec::as_slice);
                if !sent.starts_with(echoed) {
                    return Err(format!("request {request} echoed other bytes than it sent"));
                }
                continue;
            }
            Some(Some(Kind::TorNetworkTimeout))
                if timeouts_allowed
                    && stream.is_some_and(|stream| !observed.connected.contains(&stream.0)) =>
            {
                continue;
            }
            Some(Some(kind)) => return Err(format!("request {request} ended {kind:?}")),
            _ => {}
        }
        if observed.echoed.get(request) != Some(sent) {
            return Err(format!("request {request} echoed other bytes than it sent"));
        }
    }
    Ok(())
}

fn names(begun: &str, host: &str) -> bool {
    let bare = |text: &str| {
        text.strip_prefix('[')
            .and_then(|inner| inner.strip_suffix(']'))
            .map_or_else(|| text.to_owned(), str::to_owned)
    };
    match (bare(begun).parse::<IpAddr>(), bare(host).parse::<IpAddr>()) {
        (Ok(begun), Ok(host)) => begun == host,
        _ => begun.eq_ignore_ascii_case(host),
    }
}

fn check_addressed(outcome: &Outcome) -> Result<(), String> {
    let observed = &outcome.observed;
    let begun: Vec<&str> = observed
        .events
        .iter()
        .chain(&observed.warm_events)
        .filter_map(|event| match event {
            Event::Begin { host, .. } => Some(host.as_str()),
            _ => None,
        })
        .collect();
    for (request, open) in (ADDRESSED_REQUEST..).zip(&outcome.plan.addressed) {
        let as_given = format!("{}:{}", open.host, open.port);
        if begun.contains(&as_given.as_str()) {
            return Err(format!(
                "an exit received a BEGIN for {as_given:?}, where Arti writes {:?}",
                open.addrport
            ));
        }
        let connected = observed
            .opened
            .get(&request)
            .is_some_and(|stream| observed.connected.contains(&stream.0));
        if connected && !begun.contains(&open.addrport.as_str()) {
            return Err(format!(
                "{as_given:?} connected without a BEGIN for {:?}",
                open.addrport
            ));
        }
    }
    Ok(())
}

pub const RELAUNCH_FIRST_MS: u64 = 1_000;
pub const RELAUNCH_GROWTH: u64 = 3;
pub const RELAUNCH_BY_MS: u64 = RELAUNCH_FIRST_MS + RELAUNCH_FIRST_MS * RELAUNCH_GROWTH;
pub const SPARE_CIRCUITS: u32 = 2;
pub const SPARE_TRIES_MAX: u32 = 16;
pub const OFFLINE_CONNECTS_MAX: u32 = SPARE_CIRCUITS * SPARE_TRIES_MAX;
pub const OFFLINE_TICKS_MAX: u32 = 60;

fn check_preemptive(outcome: &Outcome) -> Result<(), String> {
    let observed = &outcome.observed;
    match outcome.plan.fault {
        Fault::GuardLostAtReady => {
            let Some(lost_ms) = observed.hung_up_ms else {
                return Err(String::from("the guard channel never failed"));
            };
            match observed.spare_relaunched_ms {
                Some(at_ms) if at_ms <= lost_ms + RELAUNCH_BY_MS => Ok(()),
                other => Err(format!(
                    "the guard channel failed at {lost_ms} ms; the next spare circuit launched at {other:?}, not by {} ms",
                    lost_ms + RELAUNCH_BY_MS
                )),
            }
        }
        Fault::OfflineAtReady => {
            let (connects, ticks) = (observed.down_connects, observed.down_ticks);
            if connects > OFFLINE_CONNECTS_MAX || ticks > OFFLINE_TICKS_MAX {
                return Err(format!(
                    "offline for a minute the client connected {connects} times and woke {ticks} times, past {OFFLINE_CONNECTS_MAX} and {OFFLINE_TICKS_MAX}"
                ));
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn check_local(outcome: &Outcome) -> Result<(), String> {
    let observed = &outcome.observed;
    for (request, open) in (LOCAL_REQUEST..).zip(&outcome.plan.local) {
        let target = (open.host.as_str(), open.port);
        let began = observed
            .events
            .iter()
            .chain(&observed.warm_events)
            .any(|event| {
                matches!(event, Event::Begin { host, .. }
                if host.rsplit_once(':').is_some_and(|(begun, _)| names(begun, &open.host)))
            });
        if began {
            return Err(format!(
                "an exit received a BEGIN for local target {target:?}"
            ));
        }
        match observed.local_failed.get(&request) {
            Some(&(kind, 0)) if kind == open.kind => {}
            other => {
                return Err(format!(
                    "local target {target:?} gave {other:?}, not {:?} at once",
                    open.kind
                ));
            }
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
        let addressed =
            outcome.plan.addressed.iter().any(|open| {
                *host == open.addrport || *host == format!("{}:{}", open.host, open.port)
            });
        let key = if addressed {
            "iso0"
        } else {
            host.split('-').next().unwrap_or_default()
        };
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
            matches!(event, Event::Negotiated { relay, congestion_control: true, .. } if *relay == exit)
        });
        let wanted = outcome.plan.congestion_control
            && outcome.plan.fault != (Fault::LegacyRelay { relay: exit });
        if negotiated != wanted {
            return Err(format!(
                "exit {exit} negotiated congestion control {negotiated}"
            ));
        }
    }
    check_cgo(events).and_then(|()| check_flow(events))
}

fn check_beside_slow(outcome: &Outcome) -> Result<(), String> {
    let observed = &outcome.observed;
    let (Some(asked_ms), Some(answered_ms)) = (
        observed.asked_ms.get(&BESIDE_REQUEST),
        observed.answered_ms.get(&BESIDE_REQUEST),
    ) else {
        return Ok(());
    };
    let took_ms = answered_ms - asked_ms;
    let window_wait_ms = beside_window_wait_ms(outcome, *asked_ms);
    let most_ms = window_wait_ms + outcome.plan.latency_ms + BESIDE_SLACK_MS;
    if took_ms > most_ms {
        return Err(format!(
            "the stream opened beside the slow body took {took_ms} ms, over {most_ms} ms after {window_wait_ms} ms waiting for the circuit window"
        ));
    }
    Ok(())
}

fn beside_window_wait_ms(outcome: &Outcome, asked_ms: u64) -> u64 {
    let Some(beside) = crate::client::beside_of(&outcome.plan) else {
        return 0;
    };
    let scope = Scope::Isolation(IsolationKey(beside.isolation));
    outcome
        .observed
        .spans
        .iter()
        .filter(|span| span.component == Component::Circuit && span.event == "window-wait")
        .filter(|span| span.scope == scope && span.at_ms > asked_ms)
        .find(|span| span.at_ms.saturating_sub(span.elapsed_ms) <= asked_ms)
        .map_or(0, |span| span.at_ms - asked_ms)
}

fn check_paced(outcome: &Outcome) -> Result<(), String> {
    let bound_bytes = if outcome.plan.congestion_control {
        PACED_XOFF_BYTES_MAX
    } else {
        PACED_WINDOW_BYTES_MAX
    };
    for request in outcome.plan.readers.keys() {
        let unread = outcome
            .observed
            .unread_max
            .get(request)
            .copied()
            .unwrap_or(0);
        let backlog = outcome
            .observed
            .paced_backlog
            .get(request)
            .copied()
            .unwrap_or(0);
        let most_bytes = bound_bytes + 2 * backlog;
        if unread > most_bytes {
            return Err(format!(
                "request {request} held {unread} unread bytes, over {most_bytes}"
            ));
        }
    }
    Ok(())
}

fn check_flow(events: &[Event]) -> Result<(), String> {
    for event in events {
        if let Event::FlowFault { relay, role, fault } = event {
            return Err(format!("{role} relay {relay} saw {fault}"));
        }
    }
    Ok(())
}

fn check_cgo(events: &[Event]) -> Result<(), String> {
    for event in events {
        if let Event::Negotiated {
            relay,
            congestion_control: true,
            cgo: false,
            offered: true,
        } = event
        {
            return Err(format!(
                "relay {relay} offers CGO and negotiated congestion control, but the client asked for tor1"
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
    if outcome.observed.warm_restarted {
        return Err(String::from(
            "the warm start's bootstrap started again in a world one attempt can bootstrap",
        ));
    }
    let refetched =
        outcome.observed.warm_events.iter().any(
            |event| matches!(event, Event::DirRequest { path, .. } if path.contains("consensus")),
        );
    if outcome.observed.aged_stale_guards > 0 {
        return Err(format!(
            "the warm start {} days on kept {} guards past their lifetime",
            plan.warm_age_s / 86_400,
            outcome.observed.aged_stale_guards
        ));
    }
    if outcome.observed.aged_dropped_live > 0 {
        return Err(format!(
            "the warm start {} days on dropped {} guards inside their lifetime",
            plan.warm_age_s / 86_400,
            outcome.observed.aged_dropped_live
        ));
    }
    let corrupt = plan.fault == Fault::CorruptConsensus || plan.warm_age_s > 0;
    if refetched != corrupt {
        return Err(String::from(if corrupt {
            "the warm start kept a stored consensus that does not parse or has expired"
        } else {
            "the warm start fetched a consensus it had stored"
        }));
    }
    let corrupt_mds = usize::from(plan.fault == Fault::CorruptMicrodesc);
    if outcome.observed.warm_refetched != corrupt_mds {
        return Err(format!(
            "the warm start fetched {} microdescriptors it had stored, {corrupt_mds} of them corrupt",
            outcome.observed.warm_refetched
        ));
    }
    let fallbacks = FALLBACKS_FROM..FALLBACKS_FROM + FALLBACKS;
    let guards_down = plan.fault == Fault::GuardsFlap || plan.warm_age_s > 0;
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
        OnionBehavior::Honest | OnionBehavior::Large => None,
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

fn lanes_built_in_time(outcome: &Outcome) -> usize {
    let fallbacks = FALLBACKS_FROM..FALLBACKS_FROM + FALLBACKS;
    let events = &outcome.observed.events;
    let last_md = events.iter().rposition(|event| {
        matches!(event, Event::DirRequest { relay, path }
            if path.starts_with("/tor/micro/") && fallbacks.contains(relay))
    });
    let Some(last_md) = last_md else {
        return 0;
    };
    events
        .iter()
        .take(last_md)
        .filter_map(|event| match event {
            Event::Create { relay } if fallbacks.contains(relay) => Some(*relay),
            _ => None,
        })
        .collect::<BTreeSet<usize>>()
        .len()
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
    let spread = early.len().min(lanes).min(lanes_built_in_time(outcome));
    if distinct(&early) > lanes || distinct(&early) < spread || distinct(&late) > lanes {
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

const CELLS_PER_TURN: u32 = 1;

fn check_turns(outcome: &Outcome) -> Result<(), String> {
    for event in &outcome.observed.events {
        if let Event::FirstTurn { request, overtaken } = event
            && *overtaken > CELLS_PER_TURN
        {
            return Err(format!(
                "one stream sent {overtaken} cells while request {request} waited to send its first"
            ));
        }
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
    if outcome.observed.refresh_unended {
        return Err(String::from(
            "a refresh begun at ready did not end within the step bound",
        ));
    }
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

fn check_spent_circuits(outcome: &Outcome) -> Result<(), String> {
    match outcome.observed.spent_circuits {
        0 => Ok(()),
        spent => Err(format!(
            "{spent} circuits stayed open with no stream after they stopped taking new ones"
        )),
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

fn check_md_file(outcome: &Outcome) -> Result<(), String> {
    let observed = &outcome.observed;
    let reread = observed.md_rereads.iter().find(|check| {
        u128::from(check.waste_bytes) * 100
            <= u128::from(check.live_bytes) * u128::from(MD_FILE_WASTE_PERCENT_MAX)
    });
    if let Some(check) = reread {
        return Err(format!(
            "the client read or rewrote the whole microdescriptor file with {} stale bytes beside {} live ones and no failed write",
            check.waste_bytes, check.live_bytes
        ));
    }
    let plain = matches!(outcome.plan.fault, Fault::None | Fault::TornAppend);
    let warm_failed = outcome.plan.warm != Warm::Cold && observed.warm_bootstrapped != 1;
    if !plain || observed.bootstrapped != 1 || observed.boot_failure.is_some() || warm_failed {
        return Ok(());
    }
    let Some(check) = observed.md_file else {
        return Ok(());
    };
    if check.unstored > 0 {
        return Err(format!(
            "the stored microdescriptors lack {} of the directory's",
            check.unstored
        ));
    }
    let bound = u128::from(check.live_bytes) * u128::from(MD_FILE_WASTE_PERCENT_MAX);
    if check.loaded && u128::from(check.waste_bytes) * 100 > bound {
        return Err(format!(
            "the stored microdescriptors hold {} stale bytes beside {} live ones",
            check.waste_bytes, check.live_bytes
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

fn check_padding(outcome: &Outcome) -> Result<(), String> {
    let padding = &outcome.observed.padding;
    if let Some(fault) = padding.faults.first() {
        return Err(format!("{fault} ({} padding faults)", padding.faults.len()));
    }
    if padding.negotiations > 0 {
        return Err(format!(
            "the client sent {} PADDING_NEGOTIATE cells; at the consensus defaults Arti sends none",
            padding.negotiations
        ));
    }
    Ok(())
}

fn check_window(outcome: &Outcome) -> Result<(), String> {
    let faults = &outcome.observed.window_faults;
    faults.first().map_or(Ok(()), |fault| {
        Err(format!("{fault} ({} window faults kept)", faults.len()))
    })
}

const PRIMARY_RETRY_MS_FLOOR: u64 = 30_000;
const NONPRIMARY_RETRY_MS_FLOOR: u64 = 150_000;
const PARALLEL_ATTEMPTS_MS: u64 = 500;

fn retry_floor_ms(first_primary: &BTreeMap<usize, bool>, relay: usize) -> u64 {
    if first_primary.get(&relay) == Some(&false) {
        NONPRIMARY_RETRY_MS_FLOOR
    } else {
        PRIMARY_RETRY_MS_FLOOR
    }
}

fn retried_early(
    attempts: &[(usize, u64)],
    first_primary: &BTreeMap<usize, bool>,
) -> Option<(usize, u64, u64, u64)> {
    let mut last: BTreeMap<usize, u64> = BTreeMap::new();
    for &(relay, at_ms) in attempts {
        match last.get(&relay) {
            Some(&before_ms) if at_ms.saturating_sub(before_ms) < PARALLEL_ATTEMPTS_MS => {}
            Some(&before_ms) if at_ms - before_ms < retry_floor_ms(first_primary, relay) => {
                let floor_ms = retry_floor_ms(first_primary, relay);
                return Some((relay, before_ms, at_ms, floor_ms));
            }
            _ => {
                last.insert(relay, at_ms);
            }
        }
    }
    None
}

fn check_guard_retries(outcome: &Outcome) -> Result<(), String> {
    if !matches!(outcome.plan.fault, Fault::GuardRetries { .. }) {
        return Ok(());
    }
    let observed = &outcome.observed;
    let early = [
        ("connect", &observed.refused_connects_ms),
        ("CREATE2", &observed.refused_creates_ms),
    ]
    .into_iter()
    .find_map(|(what, attempts)| {
        retried_early(attempts, &observed.first_refusal_primary).map(|early| (what, early))
    });
    let short = observed.retry_delays_ms.iter().find(|&&(relay, delay_ms)| {
        delay_ms < retry_floor_ms(&observed.first_refusal_primary, relay)
    });
    if let Some(&(relay, delay_ms)) = short {
        return Err(format!(
            "guard {relay} failed and the client set its retry {delay_ms} ms later, inside its {} ms retry floor",
            retry_floor_ms(&observed.first_refusal_primary, relay)
        ));
    }
    match early {
        Some((what, (relay, before_ms, at_ms, floor_ms))) => Err(format!(
            "guard {relay} failed a {what} at {before_ms} ms and was tried again at {at_ms} ms, inside its {floor_ms} ms retry floor"
        )),
        None => Ok(()),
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
        Expect::Waits(kind) => check_wait(outcome, kind),
        Expect::Outage(outage) => check_outage(outcome, outage),
        Expect::Bootstraps => check_opens(outcome, false).and_then(|()| check_one_attempt(outcome)),
        Expect::OpensOrTimesOut => {
            check_opens(outcome, true).and_then(|()| check_one_attempt(outcome))
        }
        Expect::StreamsCut(kind) => check_opens_cut(outcome, false, Some(kind)),
    }
    .and_then(|()| check_restart_waits(outcome))
    .and_then(|()| check_local(outcome))
    .and_then(|()| check_preemptive(outcome))
    .and_then(|()| check_addressed(outcome))
    .and_then(|()| check_isolation(outcome))
    .and_then(|()| check_timeout_resets(outcome))
    .and_then(|()| check_congestion(outcome))
    .and_then(|()| check_paced(outcome))
    .and_then(|()| check_beside_slow(outcome))
    .and_then(|()| check_warm(outcome))
    .and_then(|()| check_refresh(outcome))
    .and_then(|()| check_guards(outcome))
    .and_then(|()| check_rotation(outcome))
    .and_then(|()| check_stalls(outcome))
    .and_then(|()| check_onion(outcome))
    .and_then(|()| check_md(outcome))
    .and_then(|()| check_stores(outcome))
    .and_then(|()| check_held_text(outcome))
    .and_then(|()| check_md_file(outcome))
    .and_then(|()| check_idle_links(outcome))
    .and_then(|()| check_spent_circuits(outcome))
    .and_then(|()| check_guard_channel(outcome))
    .and_then(|()| check_certs(outcome))
    .and_then(|()| check_early_data(outcome))
    .and_then(|()| check_turns(outcome))
    .and_then(|()| check_wakes(outcome))
    .and_then(|()| check_padding(outcome))
    .and_then(|()| check_window(outcome))
    .and_then(|()| check_guard_retries(outcome))
    .and_then(|()| {
        check_progress(
            &outcome.observed.progress,
            matches!(
                outcome.plan.fault,
                Fault::ClockSkew | Fault::SlowClock | Fault::ToleratedSkew
            ),
        )
    });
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
