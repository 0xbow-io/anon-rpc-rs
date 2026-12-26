use anon_rpc_tor::path::relay::RelayIds;
use anon_rpc_tor::path::state::decode_guards;
use anon_rpc_tor::upgrade::json::JSON_BYTES_MAX;
use anon_rpc_tor::upgrade::{ARTI_DIR_DB, ARTI_GUARDS};
use anon_rpc_tor_native::Area;
use anon_rpc_tor_sim::client::{self, SHARED_RANDOM, VALID_AFTER_S};
use anon_rpc_tor_sim::dirauth::{self, ConsensusPlan};

use crate::arti;
use crate::disk::Files;
use crate::plan::{Fault, Plan, Upgrade, network_plan};
use crate::run::{Observed, drive, start};

pub const STALE_S: u64 = 5 * 86_400;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Planted {
    pub ids: RelayIds,
    pub added_at_s: u64,
    pub confirmed_at_s: Option<u64>,
}

fn file(files: &Files, area: Area, name: &str) -> Vec<u8> {
    files
        .map
        .get(&(area, name.to_owned()))
        .cloned()
        .unwrap_or_else(|| panic!("the older release's run stored {name}"))
}

fn text(files: &Files, name: &str) -> String {
    String::from_utf8(file(files, Area::Cache, name)).expect("stored text")
}

fn older_release(seed: u64, plan: &Plan) -> Files {
    let cold = Plan {
        fault: Fault::None,
        opens: Vec::new(),
        warm: false,
        idle: false,
        upgrade: None,
        ..plan.clone()
    };
    let mut started = start(seed, &cold, Files::default(), None);
    let tor = started.tor.clone();
    let (result, _) = drive(&mut started, async move {
        let booted = tor.bootstrap().await;
        tor.close().await;
        Observed {
            boot: Some(booted),
            ..Observed::default()
        }
    });
    let booted = result.ok().and_then(|observed| observed.boot);
    assert_eq!(booted, Some(Ok(())), "the older release's run booted");
    started.disk.files()
}

fn stale_consensus(seed: u64, plan: &Plan) -> String {
    let world = client::world(seed, &network_plan(plan));
    let signers: Vec<usize> = (0..world.authorities.len()).collect();
    let stale = ConsensusPlan {
        valid_after_s: VALID_AFTER_S - STALE_S,
        congestion_control: plan.congestion_control,
        future_protocols: false,
        shared_random: Some(SHARED_RANDOM),
        desc_len_max: None,
    };
    dirauth::consensus(stale, &world.authorities, &signers, &world.descs)
}

fn planted(guards: &[u8]) -> Vec<Planted> {
    let set = decode_guards(guards).expect("the run stored readable guards");
    set.sample()
        .iter()
        .map(|guard| Planted {
            ids: guard.ids,
            added_at_s: guard.added_at_s,
            confirmed_at_s: guard.confirmed_at_s,
        })
        .collect()
}

pub fn files(seed: u64, plan: &Plan, kind: Upgrade) -> (Files, Vec<Planted>) {
    let ours = older_release(seed, plan);
    let guards = file(&ours, Area::State, "guards");
    let mut guards_json = arti::guards_json(&guards);
    let timeouts = ours
        .map
        .get(&(Area::State, String::from("build-times")))
        .map(|bytes| arti::timeouts_json(bytes));
    let mut consensus = text(&ours, "consensus-microdesc");
    let cache = arti::cache(
        &consensus,
        &text(&ours, "authority-certs"),
        &text(&ours, "microdescs"),
        VALID_AFTER_S,
        kind == Upgrade::TooLarge,
    );
    match kind {
        Upgrade::Valid | Upgrade::Torn => {}
        Upgrade::TooLarge => guards_json.push_str(&" ".repeat(JSON_BYTES_MAX)),
        Upgrade::Stale => consensus = stale_consensus(seed, plan),
    }
    let mut files = Files::default();
    arti::plant(
        &mut files,
        Some(guards_json),
        timeouts,
        Some((cache, consensus)),
    );
    if kind == Upgrade::Torn {
        for (area, name) in [(Area::State, ARTI_GUARDS), (Area::Cache, ARTI_DIR_DB)] {
            let bytes = files
                .map
                .get_mut(&(area, name.to_owned()))
                .expect("planted");
            bytes.truncate(bytes.len() / 2);
        }
    }
    (files, planted(&guards))
}
