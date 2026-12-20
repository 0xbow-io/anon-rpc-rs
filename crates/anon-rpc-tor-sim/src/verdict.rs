use std::collections::BTreeMap;

use anon_rpc_tor::client::Component;
use anon_rpc_tor::kind::Kind;

use crate::client::{FALLBACKS, FALLBACKS_FROM, Fault, Outcome, Plan, Verdict, Warm};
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
        Fault::SilentRelay { .. } => Expect::OpensOrTimesOut,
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
        Fault::RefuseConnect { relay } | Fault::MitmTls { relay } => {
            observed.connects.contains(&relay)
        }
        Fault::SlowCache { relay }
        | Fault::LyingCache { relay }
        | Fault::TruncatingCache { relay }
        | Fault::ResetCache { relay } => asked(relay),
        Fault::GuardsDown => observed.connects.iter().any(|relay| *relay < 2),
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
    if observed.failed.len() != outcome.plan.opens.len() {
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
        match observed.failed.get(request) {
            Some(Kind::TorNetworkTimeout) if timeouts_allowed => continue,
            Some(kind) => return Err(format!("request {request} failed {kind:?}")),
            None => {}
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
    let fallbacks = FALLBACKS_FROM..FALLBACKS_FROM + FALLBACKS;
    if let Some(relay) = outcome
        .observed
        .warm_connects
        .iter()
        .find(|relay| fallbacks.contains(*relay))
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
    if let Some(relay) = observed
        .refresh_dir_relays
        .iter()
        .find(|relay| fallbacks.contains(*relay))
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
    if !observed.refresh_echoed && expect(outcome.plan.fault) != Expect::OpensOrTimesOut {
        return Err(String::from(
            "a stream opened after the refresh did not echo",
        ));
    }
    Ok(())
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
    .and_then(|()| check_refresh(outcome));
    match checked {
        Err(reason) => Verdict::Fail(reason),
        Ok(()) if !exercised(outcome) => {
            Verdict::Inconclusive(format!("{:?} never came into play", outcome.plan.fault))
        }
        Ok(()) => Verdict::Pass(outcome.digest),
    }
}
