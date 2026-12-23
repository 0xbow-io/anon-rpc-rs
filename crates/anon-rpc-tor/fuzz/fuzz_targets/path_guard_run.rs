use std::collections::BTreeMap;
use std::time::{Duration, SystemTime};

use crate::bytes::Bytes;
use anon_rpc_tor::path::guard::{Guard, GuardSet, GuardUsage, GuardUsageKind, Now, OrAddrs};
use anon_rpc_tor::path::manager::{GuardMgr, GuardStatus, PickError, RequestId};
use anon_rpc_tor::path::relay::{Relay, RelayIds};
use anon_rpc_tor::path::select::Directory;
use anon_rpc_tor::rng::Drbg;
use futures::FutureExt as _;
use tor_guardmgr::{
    ExternalActivity, GuardMonitor, GuardUsable, GuardUsageBuilder, GuardUsageKind as ArtiKind,
    TestConfig,
};
use tor_linkspec::HasRelayIds;
use tor_persist::{StateMgr, TestingStateMgr};
use tor_rtmock::MockRuntime;

const OPS_MAX: usize = 48;

struct Run<'d> {
    rt: MockRuntime,
    start_s: u64,
    arti: tor_guardmgr::GuardMgr<MockRuntime>,
    state: TestingStateMgr,
    ours: GuardMgr,
    dir: &'d Directory<'d>,
    rng: Drbg,
    elapsed_s: u64,
    monitors: Vec<(RequestId, Option<GuardMonitor>, Option<GuardUsable>)>,
    our_answers: BTreeMap<RequestId, bool>,
    clock_frozen: bool,
    exact: bool,
}

pub fn runtime(start_s: u64) -> MockRuntime {
    MockRuntime::builder()
        .starting_wallclock(SystemTime::UNIX_EPOCH + Duration::from_secs(start_s))
        .build()
}

pub async fn run(
    rt: MockRuntime,
    start_s: u64,
    netdir: &tor_netdir::NetDir,
    dir: &Directory<'_>,
    data: Vec<u8>,
    exact: bool,
) {
    let state = TestingStateMgr::new();
    assert!(state.try_lock().expect("testing lock").held());
    let arti = tor_guardmgr::GuardMgr::new(rt.clone(), state.clone(), &TestConfig::default())
        .expect("guard manager");
    arti.install_test_netdir(netdir);
    rt.progress_until_stalled().await;
    let now = Now {
        wall_s: start_s,
        mono_ms: 0,
    };
    let mut rng = Drbg::new(&[7; anon_rpc_tor::rng::SEED_LEN]);
    let mut fresh = GuardMgr::new(GuardSet::default(), now);
    fresh
        .update(&mut rng, Some(dir), now)
        .expect("draws end within RETRIES_MAX");
    let arti_sample = arti_sample(&arti, &state, dir);
    let mut ours_set: Vec<RelayIds> = fresh.guards().sample().iter().map(|g| g.ids).collect();
    let mut theirs_set: Vec<RelayIds> = arti_sample.iter().map(|g| g.ids).collect();
    ours_set.sort();
    theirs_set.sort();
    if exact {
        assert_eq!(
            ours_set, theirs_set,
            "the sample holds every eligible guard on both sides"
        );
    } else {
        assert_eq!(
            ours_set.len(),
            theirs_set.len(),
            "both managers sample as many guards"
        );
    }
    let set = GuardSet::from_parts(arti_sample, Vec::new()).expect("a valid sample");
    let mut ours = GuardMgr::new(set, now);
    ours.update(&mut rng, Some(dir), now)
        .expect("draws end within RETRIES_MAX");
    let mut run = Run {
        rt,
        start_s,
        arti,
        state,
        ours,
        dir,
        rng,
        elapsed_s: 0,
        monitors: Vec::new(),
        our_answers: BTreeMap::new(),
        clock_frozen: false,
        exact,
    };
    let mut b = Bytes(&data);
    for _ in 0..OPS_MAX {
        if b.0.is_empty() {
            break;
        }
        run.step(&mut b).await;
        run.compare_answers();
        run.compare_confirmed();
    }
}

fn arti_json(
    arti: &tor_guardmgr::GuardMgr<MockRuntime>,
    state: &TestingStateMgr,
) -> serde_json::Value {
    arti.store_persistent_state().expect("store");
    state
        .load::<serde_json::Value>("guards")
        .expect("load")
        .expect("stored")
}

fn rsa_of(id: &serde_json::Value) -> [u8; 20] {
    let text = id["rsa"].as_str().expect("rsa id");
    let mut out = [0u8; 20];
    for (i, byte) in out.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&text[2 * i..2 * i + 2], 16).expect("hex");
    }
    out
}

fn ids_for(dir: &Directory<'_>, rsa: [u8; 20]) -> RelayIds {
    dir.relays()
        .iter()
        .find(|r| r.rsa_id == rsa)
        .and_then(Relay::ids)
        .expect("sampled guards are usable relays")
}

fn arti_sample(
    arti: &tor_guardmgr::GuardMgr<MockRuntime>,
    state: &TestingStateMgr,
    dir: &Directory<'_>,
) -> Vec<Guard> {
    let json = arti_json(arti, state);
    json["default"]["guards"]
        .as_array()
        .expect("guard list")
        .iter()
        .map(|g| {
            let ids = ids_for(dir, rsa_of(&g["id"]));
            let relay = dir
                .relays()
                .iter()
                .find(|r| r.rsa_id == ids.rsa)
                .expect("listed");
            let added =
                humantime::parse_rfc3339(g["added_at"].as_str().expect("time")).expect("rfc3339");
            let added_s = added
                .duration_since(SystemTime::UNIX_EPOCH)
                .expect("after epoch")
                .as_secs();
            let addrs = OrAddrs {
                ipv4: (relay.ipv4, relay.or_port),
                ipv6: relay.ipv6,
            };
            Guard::new(ids, addrs, added_s)
        })
        .collect()
}

impl Run<'_> {
    fn now(&self) -> Now {
        Now {
            wall_s: self.start_s + self.elapsed_s,
            mono_ms: self.elapsed_s * 1000,
        }
    }

    async fn step(&mut self, b: &mut Bytes<'_>) {
        if !self.exact {
            let kind = if b.bool() {
                GuardUsageKind::Data
            } else {
                GuardUsageKind::OneHopDirectory
            };
            return self.select_primary(kind);
        }
        match b.u8() % 7 {
            0 => self.select(GuardUsageKind::Data),
            1 => self.select(GuardUsageKind::OneHopDirectory),
            2 | 3 => self.report(b).await,
            4 => self.advance(b).await,
            5 => self.note_dir_cache(b).await,
            _ => {
                self.arti.mark_all_guards_retriable();
                self.ours.mark_all_retriable();
            }
        }
    }

    fn select(&mut self, kind: GuardUsageKind) {
        let usage = GuardUsage { kind, avoid: &[] };
        let now = self.now();
        let ours = self
            .ours
            .select_guard(&mut self.rng, Some(self.dir), &usage, None, now);
        let arti_kind = match kind {
            GuardUsageKind::Data => ArtiKind::Data,
            GuardUsageKind::OneHopDirectory => ArtiKind::OneHopDirectory,
        };
        let arti_usage = GuardUsageBuilder::default()
            .kind(arti_kind)
            .build()
            .expect("usage");
        let theirs = self.arti.select_guard(arti_usage);
        match (ours, theirs) {
            (Ok(pick), Ok((hop, monitor, mut usable))) => {
                let rsa: [u8; 20] = hop
                    .rsa_identity()
                    .expect("rsa")
                    .as_bytes()
                    .try_into()
                    .expect("20");
                assert_eq!(pick.ids.rsa, rsa, "both managers pick the same guard");
                let ready = (&mut usable).now_or_never();
                assert_eq!(pick.usable_now, ready == Some(Ok(true)));
                let usable = (!pick.usable_now).then_some(usable);
                self.monitors.push((pick.request, Some(monitor), usable));
            }
            (
                Err(PickError::AllGuardsDown { .. }),
                Err(tor_guardmgr::PickGuardError::AllGuardsDown { .. }),
            ) => {}
            (Err(PickError::NeedFallback), Err(_)) => {
                assert_eq!(kind, GuardUsageKind::OneHopDirectory);
            }
            (ours, theirs) => panic!(
                "managers disagree: {ours:?} against {:?}",
                theirs.map(|t| t.0)
            ),
        }
    }

    fn select_primary(&mut self, kind: GuardUsageKind) {
        let usage = GuardUsage { kind, avoid: &[] };
        let now = self.now();
        let ours = self
            .ours
            .select_guard(&mut self.rng, Some(self.dir), &usage, None, now)
            .expect("a primary guard");
        let arti_kind = match kind {
            GuardUsageKind::Data => ArtiKind::Data,
            GuardUsageKind::OneHopDirectory => ArtiKind::OneHopDirectory,
        };
        let arti_usage = GuardUsageBuilder::default()
            .kind(arti_kind)
            .build()
            .expect("usage");
        let (hop, _, _) = self.arti.select_guard(arti_usage).expect("a primary guard");
        let rsa: [u8; 20] = hop
            .rsa_identity()
            .expect("rsa")
            .as_bytes()
            .try_into()
            .expect("20");
        let primary: Vec<[u8; 20]> = self
            .ours
            .guards()
            .primary()
            .iter()
            .map(|ids| ids.rsa)
            .collect();
        assert!(
            primary.contains(&ours.ids.rsa),
            "our pick is a primary guard"
        );
        assert!(
            primary.contains(&rsa),
            "Arti's pick is one of our primary guards"
        );
    }

    async fn report(&mut self, b: &mut Bytes<'_>) {
        let open: Vec<usize> = (0..self.monitors.len())
            .filter(|&i| self.monitors[i].1.is_some())
            .collect();
        if open.is_empty() {
            return;
        }
        let index = open[usize::from(b.u8()) % open.len()];
        let status = match b.u8() % 4 {
            0 | 1 => GuardStatus::Success,
            2 => GuardStatus::Failure,
            _ => {
                if b.bool() {
                    GuardStatus::AttemptAbandoned
                } else {
                    GuardStatus::Indeterminate
                }
            }
        };
        let (request, monitor, _) = &mut self.monitors[index];
        let Some(monitor) = monitor.take() else {
            return;
        };
        let request = *request;
        match status {
            GuardStatus::Success => monitor.succeeded(),
            GuardStatus::Failure => monitor.failed(),
            GuardStatus::AttemptAbandoned => monitor.attempt_abandoned(),
            GuardStatus::Indeterminate => monitor.report(tor_guardmgr::GuardStatus::Indeterminate),
        }
        self.rt.progress_until_stalled().await;
        let now = self.now();
        self.ours
            .report(&mut self.rng, request, status, now)
            .expect("draws end within RETRIES_MAX");
        if status == GuardStatus::Failure {
            self.clock_frozen = true;
        }
    }

    async fn note_dir_cache(&mut self, b: &mut Bytes<'_>) {
        let sample: Vec<RelayIds> = self.ours.guards().sample().iter().map(|g| g.ids).collect();
        if sample.is_empty() {
            return;
        }
        let ids = sample[usize::from(b.u8()) % sample.len()];
        let ok = b.bool();
        let theirs = tor_linkspec::RelayIds::builder()
            .ed_identity(tor_llcrypto::pk::ed25519::Ed25519Identity::new(ids.ed25519))
            .rsa_identity(tor_llcrypto::pk::rsa::RsaIdentity::from(ids.rsa))
            .build()
            .expect("both identities");
        if ok {
            self.arti
                .note_external_success(&theirs, ExternalActivity::DirCache);
        } else {
            self.arti
                .note_external_failure(&theirs, ExternalActivity::DirCache);
            self.clock_frozen = true;
        }
        self.rt.progress_until_stalled().await;
        let now = self.now();
        self.ours
            .note_dir_cache_result(&mut self.rng, &ids, ok, now);
    }

    async fn advance(&mut self, b: &mut Bytes<'_>) {
        if self.clock_frozen {
            return;
        }
        let seconds = match b.u8() % 8 {
            0 => 601,
            1 => 16,
            _ => u64::from(b.u8() % 20) + 1,
        };
        for _ in 0..seconds {
            self.rt.advance_by(Duration::from_secs(1)).await;
            self.elapsed_s += 1;
            let now = self.now();
            self.ours
                .update(&mut self.rng, Some(self.dir), now)
                .expect("draws end within RETRIES_MAX");
        }
        self.rt.progress_until_stalled().await;
    }

    fn compare_answers(&mut self) {
        for (request, usable) in self.ours.drain_answers() {
            assert!(self.our_answers.insert(request, usable).is_none());
        }
        for (request, _, usable) in &mut self.monitors {
            let Some(future) = usable else {
                continue;
            };
            let theirs = future.now_or_never();
            let ours = self.our_answers.get(request).copied();
            match theirs {
                Some(Ok(answer)) => {
                    assert_eq!(
                        ours,
                        Some(answer),
                        "both managers answer the waiting circuit alike"
                    );
                    *usable = None;
                }
                Some(Err(_)) => panic!("Arti dropped a pending answer"),
                None => assert_eq!(ours, None, "Arti still waits; so must we"),
            }
        }
    }

    fn compare_confirmed(&mut self) {
        let json = arti_json(&self.arti, &self.state);
        compare_import(&json);
        let theirs: Vec<[u8; 20]> = json["default"]["confirmed"]
            .as_array()
            .expect("confirmed list")
            .iter()
            .map(rsa_of)
            .collect();
        let ours: Vec<[u8; 20]> = self
            .ours
            .guards()
            .confirmed()
            .iter()
            .map(|ids| ids.rsa)
            .collect();
        assert_eq!(ours, theirs, "the confirmed lists match in order");
    }
}

fn unix_s(value: &serde_json::Value) -> Option<u64> {
    let text = value.as_str()?;
    let time = humantime::parse_rfc3339(text).expect("rfc3339");
    Some(
        time.duration_since(SystemTime::UNIX_EPOCH)
            .expect("after epoch")
            .as_secs(),
    )
}

fn compare_import(json: &serde_json::Value) {
    let text = serde_json::to_string_pretty(json).expect("serializable");
    let set = anon_rpc_tor::upgrade::guard_set(text.as_bytes())
        .expect("the importer reads the guard state Arti wrote");
    let theirs = json["default"]["guards"].as_array().expect("guard list");
    let usable: Vec<&serde_json::Value> = theirs.iter().filter(|g| g["disabled"].is_null()).collect();
    assert_eq!(set.sample().len(), usable.len(), "the importer keeps every usable guard");
    for (ours, theirs) in set.sample().iter().zip(usable) {
        assert_eq!(ours.ids.rsa, rsa_of(&theirs["id"]), "the sample order holds");
        assert_eq!(Some(ours.added_at_s), unix_s(&theirs["added_at"]), "the sampled date holds");
        assert_eq!(ours.confirmed_at_s, unix_s(&theirs["confirmed_at"]), "the confirmed date holds");
        assert_eq!(ours.unlisted_since_s, unix_s(&theirs["unlisted_since"]), "the unlisted date holds");
    }
    let confirmed: Vec<[u8; 20]> = json["default"]["confirmed"]
        .as_array()
        .expect("confirmed list")
        .iter()
        .map(rsa_of)
        .collect();
    let imported: Vec<[u8; 20]> = set.confirmed().iter().map(|ids| ids.rsa).collect();
    assert_eq!(imported, confirmed, "the confirmed order holds");
}
