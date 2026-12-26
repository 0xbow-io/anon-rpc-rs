use std::collections::BTreeMap;

use anon_rpc_tor::kind::Kind;
use anon_rpc_tor::path::cbt::TIME_HISTORY_LEN;
use anon_rpc_tor::path::state;
use anon_rpc_tor_native::{Area, CONNECT_MS_MAX, EVENTS_QUEUE_MAX, Failure, SpanRecord};
use anon_rpc_tor_sim::relay::Event as RelayEvent;
use anon_rpc_tor_sim::verdict::{check_progress, onion_expect};

use crate::plan::{Fault, Refresh, Upgrade};
use crate::run::{ONION_OPEN, Observed, Opened, Outcome};

const WAIT_STATUS: &str = "waiting to retry the directory: ";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    Pass([u8; 32]),
    Fail(String),
    Inconclusive(String),
}

fn boot_kind(fault: Fault) -> Option<Kind> {
    match fault {
        Fault::ClockSkew => Some(Kind::ClockSkew),
        Fault::PermissionDenied => Some(Kind::FsPermissions),
        Fault::CorruptState => Some(Kind::PersistentStateCorrupted),
        Fault::LockFails => Some(Kind::PersistentStateAccessFailed),
        _ => None,
    }
}

fn check_failed_boot(outcome: &Outcome, kind: Kind) -> Result<(), String> {
    let observed = &outcome.observed;
    let Some(Err(failure)) = &observed.boot else {
        return Err(format!("bootstrap ended {:?}, not {kind:?}", observed.boot));
    };
    if failure.kind() != Some(kind) {
        return Err(format!("bootstrap failed {failure}, not {kind:?}"));
    }
    if kind == Kind::FsPermissions && !failure.is_storage() {
        return Err(String::from(
            "a permission failure is not a storage failure",
        ));
    }
    if !observed.blocked.iter().any(|blocked| blocked == failure) {
        return Err(String::from(
            "the blocked bootstrap never reached the event sink",
        ));
    }
    if outcome.plan.fault != Fault::CorruptState {
        return (observed.ready == 0)
            .then_some(())
            .ok_or_else(|| String::from("ready although the bootstrap failed"));
    }
    if !observed.moves.iter().any(|line| line.contains("guards")) {
        return Err(format!("recovery moved {:?}", observed.moves));
    }
    match &observed.reboot {
        Some(Ok(())) => Ok(()),
        other => Err(format!("the bootstrap after recovery ended {other:?}")),
    }
}

fn check_no_network(outcome: &Outcome) -> Result<(), String> {
    let observed = &outcome.observed;
    match &observed.boot_waiting {
        Some(waiting) if waiting.kind() == Some(Kind::TorAccessFailed) => {}
        other => {
            return Err(format!(
                "without a network the bootstrap's wait reason read {other:?}, not TorAccessFailed"
            ));
        }
    }
    let Some(Err(failure)) = &observed.boot else {
        return Err(format!(
            "without a network the bootstrap ended {:?}",
            observed.boot
        ));
    };
    let shown = observed
        .progress
        .iter()
        .rev()
        .find_map(|text| text.split_once(WAIT_STATUS).map(|(_, reason)| reason));
    if failure.kind() != Some(Kind::TorAccessFailed) || shown != Some(&failure.to_string()) {
        return Err(format!(
            "without a network the bootstrap blocked with '{failure}' after waiting on {shown:?}"
        ));
    }
    if !observed.blocked.contains(failure) || observed.ready > 0 {
        return Err(String::from(
            "the blocked bootstrap never reached the event sink",
        ));
    }
    Ok(())
}

fn check_boot(outcome: &Outcome) -> Result<(), String> {
    let observed = &outcome.observed;
    if outcome.plan.fault == Fault::NoNetwork {
        return check_no_network(outcome);
    }
    if let Some(kind) = boot_kind(outcome.plan.fault) {
        return check_failed_boot(outcome, kind);
    }
    match &observed.boot {
        Some(Ok(())) => {}
        Some(Err(failure)) if outcome.plan.fault == Fault::LoopFaults && !failure.is_storage() => {
            return Ok(());
        }
        other => return Err(format!("bootstrap ended {other:?}")),
    }
    if observed.ready == 0 {
        return Err(String::from("bootstrapped without a ready event"));
    }
    if !observed
        .progress
        .last()
        .is_some_and(|text| text.starts_with("100%"))
    {
        return Err(format!("progress ended at {:?}", observed.progress.last()));
    }
    Ok(())
}

fn booted(outcome: &Outcome) -> bool {
    let observed = &outcome.observed;
    matches!(observed.boot, Some(Ok(()))) || matches!(observed.reboot, Some(Ok(())))
}

fn failure_allowed(outcome: &Outcome, opened: &Opened) -> bool {
    match outcome.plan.fault {
        Fault::LoopFaults => true,
        Fault::RefusingExits => refused_before_connected(opened),
        Fault::SilentRelay { .. } | Fault::BlackHole { .. } | Fault::MuteRelay { .. } => matches!(
            opened,
            Opened::Refused(failure) if failure.kind() == Some(Kind::TorNetworkTimeout)
        ),
        _ => false,
    }
}

pub fn refused_before_connected(opened: &Opened) -> bool {
    matches!(
        opened,
        Opened::Broke { kind: Some(kind), connected: false, .. } if kind == "ExitPolicyRejected"
    )
}

fn check_open(outcome: &Outcome, request: u64, opened: &Opened) -> Result<(), String> {
    if let Opened::Echoed { matches, len } = opened {
        return matches
            .then_some(())
            .ok_or_else(|| format!("request {request} echoed {len} other bytes"));
    }
    if request == ONION_OPEN
        && let Some(wanted) = outcome.plan.onion.and_then(onion_expect)
        && let Opened::Refused(failure) = opened
        && failure.kind() == Some(wanted)
    {
        return Ok(());
    }
    if failure_allowed(outcome, opened) {
        return Ok(());
    }
    Err(format!("request {request} ended {opened:?}"))
}

fn check_opens(outcome: &Outcome) -> Result<(), String> {
    if !booted(outcome) {
        return Ok(());
    }
    let observed = &outcome.observed;
    let planned = outcome.plan.opens.len() + usize::from(outcome.plan.onion.is_some());
    if observed.opens.len() != planned {
        return Err(format!(
            "{} of {planned} opens answered",
            observed.opens.len()
        ));
    }
    for (request, opened) in &observed.opens {
        check_open(outcome, *request, opened)?;
    }
    if let Some(wanted) = outcome.plan.onion.and_then(onion_expect)
        && let Some(Opened::Echoed { .. }) = observed.opens.get(&ONION_OPEN)
    {
        return Err(format!("an onion service that fails {wanted:?} answered"));
    }
    Ok(())
}

fn check_local(outcome: &Outcome) -> Result<(), String> {
    let observed = &outcome.observed;
    if observed.local.len() != outcome.plan.local.len() {
        return Err(format!(
            "{} of {} local targets answered",
            observed.local.len(),
            outcome.plan.local.len()
        ));
    }
    for (open, (failure, waited_ms)) in outcome.plan.local.iter().zip(&observed.local) {
        let target = (open.host.as_str(), open.port);
        let began = observed.relay_events.iter().any(|event| {
            matches!(event, RelayEvent::Begin { host, .. }
                if host.rsplit_once(':').is_some_and(|(begun, _)| begun == open.host))
        });
        if began {
            return Err(format!(
                "an exit received a BEGIN for local target {target:?}"
            ));
        }
        let kind = failure.as_ref().and_then(Failure::tor_kind);
        if kind != Some(open.kind.name()) || *waited_ms != 0 {
            return Err(format!(
                "local target {target:?} gave {failure:?} after {waited_ms} ms, not {:?} at once",
                open.kind
            ));
        }
    }
    Ok(())
}

fn check_isolation(outcome: &Outcome) -> Result<(), String> {
    let mut keys: BTreeMap<(usize, u32), &str> = BTreeMap::new();
    for event in &outcome.observed.relay_events {
        let RelayEvent::Begin { circuit, host, .. } = event else {
            continue;
        };
        let key = host.split('-').next().unwrap_or_default();
        if let Some(other) = keys.insert(*circuit, key)
            && other != key
        {
            return Err(format!("{other} and {key} shared circuit {circuit:?}"));
        }
    }
    Ok(())
}

const CLIENT_WIDE: [&str; 5] = ["boot", "client", "fetch", "storage", "store"];

fn shared_span(span: &SpanRecord) -> bool {
    matches!(span.component, "channel" | "net")
        || (span.component, span.event) == ("circuit", "guard-report")
        || (span.component, span.event) == ("circuit", "timeouts-reset")
}

fn owned_span(span: &SpanRecord) -> bool {
    !CLIENT_WIDE.contains(&span.component) || span.event == "fetch-onion-descriptor"
}

fn tally<'a>(spans: impl Iterator<Item = &'a SpanRecord>) -> BTreeMap<(&'a str, &'a str), u64> {
    let mut counts = BTreeMap::new();
    for span in spans.filter(|span| owned_span(span)) {
        *counts.entry((span.component, span.event)).or_insert(0) += 1;
    }
    counts
}

fn check_owned_spans(observed: &Observed) -> Result<(), String> {
    let Some((nobody, groups)) = observed.group_spans.split_last() else {
        return Ok(());
    };
    if let Some(span) = groups.iter().flatten().find(|span| shared_span(span)) {
        return Err(format!(
            "an isolated handle saw the client's {}.{} span",
            span.component, span.event
        ));
    }
    if let Some(span) = nobody
        .iter()
        .find(|span| owned_span(span) || shared_span(span))
    {
        return Err(format!(
            "a handle whose isolation failed saw a {}.{} span",
            span.component, span.event
        ));
    }
    if let Some(span) = groups
        .iter()
        .flatten()
        .find(|span| span.detail.contains("circ="))
    {
        return Err(format!(
            "an isolated handle saw a process-wide circuit id in {}.{}",
            span.component, span.event
        ));
    }
    let whole = tally(observed.spans.iter());
    for (key, seen) in tally(groups.iter().flatten()) {
        let made = whole.get(&key).copied().unwrap_or(0);
        if seen > made {
            return Err(format!(
                "the isolation groups saw {seen} {}.{} spans of the client's {made}: a group saw another's",
                key.0, key.1
            ));
        }
    }
    Ok(())
}

fn stream_opens(spans: &[SpanRecord]) -> usize {
    spans
        .iter()
        .filter(|span| (span.component, span.event) == ("stream", "open"))
        .count()
}

fn group_bounds(outcome: &Outcome, group: u64) -> (usize, usize) {
    let observed = &outcome.observed;
    let mut requests: Vec<u64> = (0..outcome.plan.opens.len())
        .filter(|&index| outcome.plan.opens[index].group == group)
        .map(|index| u64::try_from(index).expect("few opens"))
        .collect();
    if group == 0 && observed.opens.contains_key(&ONION_OPEN) {
        requests.push(ONION_OPEN);
    }
    let connected = requests
        .iter()
        .filter(|request| {
            matches!(
                observed.opens.get(request),
                Some(
                    Opened::Echoed { .. }
                        | Opened::Broke {
                            connected: true,
                            ..
                        }
                )
            )
        })
        .count();
    (connected, requests.len())
}

fn check_group_owners(outcome: &Outcome) -> Result<(), String> {
    let Some((_, groups)) = outcome.observed.group_spans.split_last() else {
        return Ok(());
    };
    let whole_queue = usize::try_from(EVENTS_QUEUE_MAX).expect("small");
    for (group, spans) in (0u64..).zip(groups) {
        let (connected, planned) = group_bounds(outcome, group);
        let seen = stream_opens(spans);
        if seen > planned || (spans.len() < whole_queue && seen < connected) {
            return Err(format!(
                "group {group} saw {seen} stream opens for {connected} connected of {planned} planned: a span reached the wrong group"
            ));
        }
        if group != 0
            && let Some(span) = spans.iter().find(|span| span.component == "onion")
        {
            return Err(format!(
                "group {group}, which opened no onion connection, saw onion.{}",
                span.event
            ));
        }
    }
    Ok(())
}

fn check_spans(outcome: &Outcome) -> Result<(), String> {
    check_owned_spans(&outcome.observed)?;
    check_group_owners(outcome)?;
    if !booted(outcome) {
        return Ok(());
    }
    for component in ["boot", "channel", "circuit", "net", "storage"] {
        if !outcome
            .observed
            .spans
            .iter()
            .any(|span| span.component == component)
        {
            return Err(format!("no {component} span reached the event sink"));
        }
    }
    Ok(())
}

fn check_files(outcome: &Outcome) -> Result<(), String> {
    let files = &outcome.observed.files;
    let stuck = outcome.plan.fault == Fault::RemoveFails;
    if !files.torn && !stuck && files.map.keys().any(|(_, name)| name.starts_with('.')) {
        return Err(String::from("a staging file outlived its store"));
    }
    let healthy = matches!(
        outcome.plan.fault,
        Fault::None
            | Fault::RefusedConnect { .. }
            | Fault::SilentRelay { .. }
            | Fault::BlackHole { .. }
            | Fault::MuteRelay { .. }
            | Fault::CorruptState
            | Fault::RemoveFails
    );
    if !booted(outcome) || !healthy {
        return Ok(());
    }
    let guards = files.map.get(&(Area::State, String::from("guards")));
    if guards.is_none_or(|bytes| state::decode_guards(bytes).is_err()) {
        return Err(String::from("the stored guard state does not decode"));
    }
    if !files
        .map
        .contains_key(&(Area::Cache, String::from("consensus-microdesc")))
    {
        return Err(String::from("the consensus was not cached"));
    }
    check_build_times(outcome)
}

fn check_build_times(outcome: &Outcome) -> Result<(), String> {
    let built = outcome
        .observed
        .spans
        .iter()
        .filter(|span| span.detail.starts_with("build "))
        .count();
    let stored = outcome
        .observed
        .files
        .map
        .get(&(Area::State, String::from("build-times")))
        .map_or(0, |bytes| {
            bytes
                .split(|byte| *byte == b'\n')
                .filter(|line| line.starts_with(b"t "))
                .count()
        });
    if stored < built.min(TIME_HISTORY_LEN) {
        return Err(format!(
            "a clean close left {stored} of {built} build times on disk"
        ));
    }
    Ok(())
}

fn check_full_disk(outcome: &Outcome) -> Result<(), String> {
    let refused = matches!(
        outcome.plan.fault,
        Fault::FullDisk | Fault::RenameFails | Fault::RemoveFails
    );
    if !refused || !booted(outcome) {
        return Ok(());
    }
    let reported = outcome
        .observed
        .spans
        .iter()
        .any(|span| span.component == "storage" && span.event == "store-failed");
    reported
        .then_some(())
        .ok_or_else(|| String::from("a refused write never reached the event sink"))
}

fn check_warm(outcome: &Outcome) -> Result<(), String> {
    let observed = &outcome.observed;
    if !outcome.plan.warm || observed.stalled.is_some() {
        return Ok(());
    }
    if let Some(stall) = &observed.warm_stalled {
        return Err(format!("the restart stalled: {stall}"));
    }
    match &observed.warm {
        Some(Ok(())) => Ok(()),
        Some(Err(failure)) if outcome.plan.fault == Fault::LoopFaults && !failure.is_storage() => {
            Ok(())
        }
        other => Err(format!("the restart ended {other:?}")),
    }
}

fn dir_requests(outcome: &Outcome, part: &str) -> usize {
    outcome
        .observed
        .relay_events
        .iter()
        .filter(|event| matches!(event, RelayEvent::DirRequest { path, .. } if path.contains(part)))
        .count()
}

fn check_planted_guards(outcome: &Outcome) -> Result<(), String> {
    let files = &outcome.observed.files;
    let guards = files
        .map
        .get(&(Area::State, String::from("guards")))
        .and_then(|bytes| state::decode_guards(bytes).ok())
        .ok_or_else(|| String::from("the upgrade left no readable guard state"))?;
    for planted in &outcome.observed.planted {
        let Some(guard) = guards
            .sample()
            .iter()
            .find(|guard| guard.ids == planted.ids)
        else {
            return Err(String::from(
                "the upgrade dropped a guard the older release chose",
            ));
        };
        let confirmed_kept = planted
            .confirmed_at_s
            .is_none_or(|at_s| guard.confirmed_at_s == Some(at_s));
        if guard.added_at_s != planted.added_at_s || !confirmed_kept {
            return Err(String::from(
                "the upgrade changed a guard's sampled or confirmed date",
            ));
        }
    }
    Ok(())
}

fn check_upgrade(outcome: &Outcome) -> Result<(), String> {
    let Some(kind) = outcome.plan.upgrade else {
        return Ok(());
    };
    let observed = &outcome.observed;
    if observed.boot != Some(Ok(())) {
        return Err(format!(
            "the first start after the upgrade ended {:?}",
            observed.boot
        ));
    }
    if observed.warm_old_reads != Some(0) {
        return Err(format!(
            "the start after the upgrade read the older release's files {:?} times",
            observed.warm_old_reads
        ));
    }
    let kept = (Area::State, anon_rpc_tor::upgrade::ARTI_GUARDS.to_owned());
    if !observed.files.map.contains_key(&kept) {
        return Err(String::from(
            "the upgrade deleted the older release's guards",
        ));
    }
    match kind {
        Upgrade::Valid => {
            let fetched = dir_requests(outcome, "consensus") + dir_requests(outcome, "/micro/");
            if fetched > 0 {
                return Err(format!(
                    "a valid imported cache still fetched {fetched} documents"
                ));
            }
            let old_db = (Area::Cache, anon_rpc_tor::upgrade::ARTI_DIR_DB.to_owned());
            if observed.files.map.contains_key(&old_db) {
                return Err(String::from("the imported directory cache was left behind"));
            }
            check_planted_guards(outcome)
        }
        Upgrade::Stale => {
            let at = |component: &str, event: &str| {
                observed
                    .spans
                    .iter()
                    .position(|span| span.component == component && span.event == event)
            };
            let fetched = at("fetch", "fetch-consensus");
            if fetched.is_none() || fetched > at("boot", "bootstrap") {
                return Err(String::from("a stale imported consensus was used"));
            }
            check_planted_guards(outcome)
        }
        Upgrade::Torn | Upgrade::TooLarge => Ok(()),
    }
}

fn check_idle(outcome: &Outcome) -> Result<(), String> {
    if !outcome.plan.idle || !booted(outcome) {
        return Ok(());
    }
    let fetches = outcome
        .observed
        .relay_events
        .iter()
        .filter(|event| matches!(event, RelayEvent::DirRequest { path, .. } if path.contains("consensus")))
        .count();
    (fetches > 1)
        .then_some(())
        .ok_or_else(|| String::from("the client never woke to refresh its consensus while idle"))
}

fn check_deadlines(outcome: &Outcome) -> Result<(), String> {
    let observed = &outcome.observed;
    for span in &observed.spans {
        let bounded =
            span.component == "net" && matches!(span.event, "connect-failed" | "handshake-timeout");
        if bounded && span.elapsed_ms > CONNECT_MS_MAX {
            return Err(format!("a {} took {} ms", span.event, span.elapsed_ms));
        }
    }
    for link in &observed.muted_links {
        let closed_ms = link.closed_ms.unwrap_or(observed.end_ms);
        if closed_ms - link.accepted_ms > CONNECT_MS_MAX {
            return Err(format!(
                "a link to the muted relay stayed open {} ms",
                closed_ms - link.accepted_ms
            ));
        }
    }
    Ok(())
}

fn check_refresh(outcome: &Outcome) -> Result<(), String> {
    let (Some(refresh), Some(seen)) = (outcome.plan.refresh, &outcome.observed.refresh) else {
        return Ok(());
    };
    if seen.mirror_mismatches > 0 {
        return Err(format!(
            "FileDisk and the simulated disk disagreed on {} appends",
            seen.mirror_mismatches
        ));
    }
    if refresh == Refresh::Clean && seen.unstored > 0 {
        return Err(format!(
            "after a refresh with no failed write the stored file lacks {} listed microdescriptors",
            seen.unstored
        ));
    }
    if let Some(stall) = &seen.restart_stalled {
        return Err(format!("the restart stalled: {stall}"));
    }
    if seen.restart != Some(Ok(())) || !seen.restart_echoed {
        return Err(format!(
            "after a {refresh:?} refresh the restart booted {:?} and echoed {}",
            seen.restart, seen.restart_echoed
        ));
    }
    if seen.refetched_whole > 0 {
        return Err(format!(
            "the restart fetched {} microdescriptors it had stored whole",
            seen.refetched_whole
        ));
    }
    if seen.restart_unstored > 0 {
        return Err(format!(
            "after the restart the stored file lacks {} listed microdescriptors",
            seen.restart_unstored
        ));
    }
    Ok(())
}

fn unexercised(outcome: &Outcome) -> Option<String> {
    let observed = &outcome.observed;
    if let Some(refresh) = outcome.plan.refresh {
        let appended = observed
            .refresh
            .as_ref()
            .is_some_and(|seen| seen.appends > 0);
        let fired = match refresh {
            Refresh::PowerLossCut | Refresh::PowerLossPartial | Refresh::CacheDeleted => {
                observed.files.torn
            }
            Refresh::Clean | Refresh::AppendFull | Refresh::AppendRefused => appended,
        };
        if !fired {
            return Some(format!("the {refresh:?} refresh never appended"));
        }
    }
    let fired = match outcome.plan.fault {
        Fault::RefusedConnect { .. } => observed
            .spans
            .iter()
            .any(|span| span.component == "net" && span.event == "connect-failed"),
        Fault::LoopFaults => observed
            .injected
            .is_some_and(|injected| injected.refused + injected.resets > 0),
        Fault::TearGuards => observed.files.torn,
        Fault::FullDisk => observed.files.refused_writes > 0,
        Fault::BlackHole { .. } => observed.spans.iter().any(|span| {
            span.component == "net" && span.event == "connect-failed" && span.detail == "timed out"
        }),
        Fault::MuteRelay { .. } => !observed.muted_links.is_empty(),
        Fault::RefusingExits => observed.opens.values().any(refused_before_connected),
        _ => true,
    };
    (!fired).then(|| format!("{:?} never came into play", outcome.plan.fault))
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

pub fn verdict(outcome: &Outcome) -> Verdict {
    if let Some(stall) = &outcome.observed.stalled {
        return Verdict::Fail(format!("the world stalled: {stall}"));
    }
    let checked = check_boot(outcome)
        .and_then(|()| check_opens(outcome))
        .and_then(|()| check_local(outcome))
        .and_then(|()| check_isolation(outcome))
        .and_then(|()| check_spans(outcome))
        .and_then(|()| check_files(outcome))
        .and_then(|()| check_full_disk(outcome))
        .and_then(|()| check_idle(outcome))
        .and_then(|()| check_deadlines(outcome))
        .and_then(|()| check_warm(outcome))
        .and_then(|()| check_upgrade(outcome))
        .and_then(|()| check_refresh(outcome))
        .and_then(|()| check_padding(outcome))
        .and_then(|()| {
            check_progress(
                &outcome.observed.progress,
                outcome.plan.fault == Fault::ClockSkew,
            )
        });
    match (checked, unexercised(outcome)) {
        (Err(reason), _) => Verdict::Fail(reason),
        (Ok(()), Some(reason)) => Verdict::Inconclusive(reason),
        (Ok(()), None) => Verdict::Pass(outcome.digest),
    }
}
