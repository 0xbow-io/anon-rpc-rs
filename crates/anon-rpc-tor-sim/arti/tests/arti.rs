use anon_rpc_tor::cell::Command;
use anon_rpc_tor::circuit::CircuitError;
use anon_rpc_tor::kind::Kind;
use anon_rpc_tor::relay::RelayCommand;
use anon_rpc_tor::sim::{CANARIES, arm};
use anon_rpc_tor_sim::world;
use anon_rpc_tor_sim_arti::arti::{self, ArtiFailure, ArtiOutcome, Observed, Sent};

const SEEDS: &[u64] = &[
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 24, 30, 31, 33, 34, 50, 52, 53,
    128, 264, 478,
];
const CANARY_SEEDS: &[u64] = &[62, 67];

const KNOWN: &[(u64, &str)] = &[];

fn observe(seed: u64) -> (Observed, ArtiOutcome) {
    let reference = world::run(seed);
    let ours = arti::ours(seed);
    assert_eq!(
        ours.digest, reference.digest,
        "seed {seed}: the observed run left world::run's path"
    );
    assert_eq!(
        ours.result, reference.result,
        "seed {seed}: the observed run ended differently"
    );
    assert_eq!(
        ours.diverged, None,
        "seed {seed}: the tap left Network::serve's path"
    );
    let theirs = arti::run(seed);
    assert_eq!(
        theirs.diverged, None,
        "seed {seed}: the tap left Network::serve's path under Arti"
    );
    (ours, theirs)
}

fn names(sent: &[Sent]) -> String {
    let words: Vec<String> = sent
        .iter()
        .map(|sent| match *sent {
            Sent::Link(command) => format!("{:?}", Command::from_u8(command)),
            Sent::Relay {
                early,
                hop,
                command,
            } => format!(
                "{}{:?}@{hop:?}",
                if early { "early " } else { "" },
                command.map(RelayCommand::from_u8)
            ),
        })
        .collect();
    words.join(", ")
}

fn disagreement(ours: &Observed, theirs: &ArtiOutcome) -> Option<String> {
    let both_ok = ours.result.is_ok() && theirs.result.is_ok();
    let ends = match (&ours.result, &theirs.result) {
        (Ok(ours), Ok(theirs)) => ours == theirs,
        (Err(failure), Err(_)) => {
            let ours_kind = world::kind(failure).map(Kind::name);
            ours_kind.is_some()
                && ours_kind == theirs.cause().and_then(ArtiFailure::kind)
                && refuses_extensions(failure) == arti_refuses_extensions(theirs)
        }
        _ => false,
    };
    let commands = if both_ok {
        same_but_for_sendme_order(&ours.sent, &theirs.sent)
    } else {
        same_until_failure(&ours.sent, &theirs.sent)
    };
    if ends && commands {
        return None;
    }
    Some(format!(
        "{:?}\n  ours: {:?}\n        [{}]\n  arti: {:?}\n        cause {:?}\n        [{}]",
        ours.plan,
        ours.result.as_ref().map(Vec::len),
        names(&ours.sent),
        theirs.result.as_ref().map(Vec::len),
        theirs.cause(),
        names(&theirs.sent),
    ))
}

fn same_but_for_sendme_order(ours: &[Sent], theirs: &[Sent]) -> bool {
    let sendme = |sent: &&Sent| matches!(sent, Sent::Relay { command, .. } if *command == Some(RelayCommand::Sendme as u8));
    ours.iter()
        .filter(|sent| !sendme(sent))
        .eq(theirs.iter().filter(|sent| !sendme(sent)))
        && ours.iter().filter(sendme).eq(theirs.iter().filter(sendme))
}

fn same_until_failure(ours: &[Sent], theirs: &[Sent]) -> bool {
    let destroy = Sent::Link(Command::Destroy as u8);
    let ends = theirs.iter().rev().take_while(|sent| **sent == destroy);
    let theirs = &theirs[..theirs.len() - ends.count()];
    if theirs.len() >= ours.len() {
        return theirs == ours;
    }
    ours.starts_with(theirs)
        && ours[theirs.len()..].iter().all(|sent| {
            matches!(sent, Sent::Relay { command, .. } if *command == Some(RelayCommand::Data as u8))
        })
}

fn refuses_extensions(failure: &world::Failure) -> bool {
    matches!(
        failure,
        world::Failure::Circuit {
            error: CircuitError::BadExtensions,
            ..
        }
    )
}

fn arti_refuses_extensions(theirs: &ArtiOutcome) -> bool {
    matches!(
        theirs.cause(),
        Some(ArtiFailure::Error { detail, .. }) if detail.contains("ntor v3 extensions")
    )
}

fn replays(first: &ArtiOutcome, again: &ArtiOutcome) -> bool {
    first.sent == again.sent
        && first.result.as_ref().map_err(ArtiFailure::kind)
            == again.result.as_ref().map_err(ArtiFailure::kind)
        && first.cause().and_then(ArtiFailure::kind) == again.cause().and_then(ArtiFailure::kind)
}

fn differential(seed: u64) -> Option<String> {
    let (ours, theirs) = observe(seed);
    disagreement(&ours, &theirs)
}

#[test]
fn committed_seeds_agree_with_arti_and_catch_canaries() {
    let mut unexplained = Vec::new();
    let mut found = Vec::new();
    let seeds: Vec<u64> = SEEDS.iter().chain(CANARY_SEEDS).copied().collect();
    for &seed in &seeds {
        assert!(
            replays(&arti::run(seed), &arti::run(seed)),
            "seed {seed}: Arti replayed differently"
        );
        let Some(report) = differential(seed) else {
            continue;
        };
        found.push(seed);
        match KNOWN.iter().find(|(known, _)| *known == seed) {
            Some((_, reason)) => println!("seed {seed}: known disagreement: {reason}"),
            None => unexplained.push(format!("seed {seed}: {report}")),
        }
    }
    let stale: Vec<u64> = KNOWN
        .iter()
        .map(|&(seed, _)| seed)
        .filter(|seed| !found.contains(seed))
        .collect();
    assert!(unexplained.is_empty(), "{}", unexplained.join("\n"));
    assert!(
        stale.is_empty(),
        "seeds {stale:?} now agree; drop them from KNOWN"
    );
    let agreeing: Vec<u64> = seeds
        .into_iter()
        .filter(|seed| !found.contains(seed))
        .collect();
    let mut uncaught = Vec::new();
    for canary in CANARIES
        .iter()
        .filter(|canary| !canary.name.starts_with("client-"))
    {
        arm(Some(canary.name));
        let caught = agreeing.iter().find(|&&seed| differential(seed).is_some());
        arm(None);
        match caught {
            Some(seed) => println!("canary {}: Arti disagrees on seed {seed}", canary.name),
            None => uncaught.push(canary.name),
        }
    }
    assert!(
        uncaught.is_empty(),
        "no agreeing seed tells {uncaught:?} from Arti"
    );
}

fn row(ours: &Observed, theirs: &ArtiOutcome) -> String {
    let fault = format!("{:?}", ours.plan.fault);
    let fault = fault.split(' ').next().unwrap_or_default().to_owned();
    let ours_kind = match &ours.result {
        Ok(_) => "ok",
        Err(failure) => world::kind(failure).map_or("none", |kind| kind.name()),
    };
    let api = match &theirs.result {
        Ok(_) => "ok",
        Err(failure) => failure.kind().unwrap_or("none"),
    };
    let cause = theirs.cause().and_then(ArtiFailure::kind).unwrap_or("-");
    format!("{fault:<20} ours {ours_kind:<22} arti {api:<22} cause {cause}")
}

#[test]
#[ignore = "a hunt: SIM_FROM and SIM_COUNT pick the seeds"]
fn hunt() {
    let from: u64 = std::env::var("SIM_FROM").map_or(0, |v| v.parse().expect("SIM_FROM"));
    let count: u64 = std::env::var("SIM_COUNT").map_or(256, |v| v.parse().expect("SIM_COUNT"));
    let mut explained = std::collections::BTreeMap::<&str, Vec<u64>>::new();
    let mut table = std::collections::BTreeMap::<String, u64>::new();
    let mut unexplained = Vec::new();
    for seed in from..from + count {
        let (ours, theirs) = observe(seed);
        if !replays(&theirs, &arti::run(seed)) {
            unexplained.push(format!("seed {seed}: Arti replayed differently"));
        }
        let Some(report) = disagreement(&ours, &theirs) else {
            *table.entry(row(&ours, &theirs)).or_default() += 1;
            continue;
        };
        match KNOWN.iter().find(|(known, _)| *known == seed) {
            Some(&(_, reason)) => explained.entry(reason).or_default().push(seed),
            None => unexplained.push(format!("seed {seed}: {report}")),
        }
    }
    for (row, seeds) in &table {
        println!("{seeds:>6}  {row}");
    }
    for (reason, seeds) in &explained {
        println!("{} seeds: {reason}\n  {seeds:?}", seeds.len());
    }
    assert!(unexplained.is_empty(), "{}", unexplained.join("\n"));
}

#[test]
#[ignore = "re-picks CANARY_SEEDS: the first seed under SIM_COUNT that agrees with Arti unarmed and not armed"]
fn find_seeds() {
    let count: u64 = std::env::var("SIM_COUNT").map_or(512, |v| v.parse().expect("SIM_COUNT"));
    let agreeing: Vec<u64> = (0..count)
        .filter(|&seed| differential(seed).is_none())
        .collect();
    let mut seeds = std::collections::BTreeSet::new();
    for canary in CANARIES
        .iter()
        .filter(|canary| !canary.name.starts_with("client-"))
    {
        arm(Some(canary.name));
        let caught = agreeing
            .iter()
            .copied()
            .find(|&seed| differential(seed).is_some());
        arm(None);
        let seed = caught
            .unwrap_or_else(|| panic!("no seed under {count} tells {} from Arti", canary.name));
        println!("canary {}: seed {seed}", canary.name);
        seeds.insert(seed);
    }
    println!("{:?}", seeds.into_iter().collect::<Vec<_>>());
}
