use loom::sync::Arc;
use loom::sync::atomic::{AtomicUsize, Ordering};
use loom::thread;

use crate::canary;
use crate::claims::Claims;
use crate::start::{Start, Started};

const PREEMPTIONS_MAX: usize = 3;

const CANARIES: &[(&str, fn())] = &[
    (
        "claims-install-overwrites",
        two_claims_race_to_install_one_chunk,
    ),
    (
        "start-reports-running-early",
        a_thread_that_cannot_start_fails_every_spawn,
    ),
    (
        "start-marks-a-failure-started",
        a_thread_that_cannot_start_fails_every_spawn,
    ),
    (
        "retire-leaves-the-seat",
        a_close_before_any_spawn_starts_no_thread,
    ),
];

fn model(check: impl Fn() + Sync + Send + 'static) {
    let mut builder = loom::model::Builder::new();
    builder.preemption_bound = Some(PREEMPTIONS_MAX);
    builder.check(check);
}

struct Seat(Arc<AtomicUsize>);

impl Drop for Seat {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
}

struct Counts {
    starts: Arc<AtomicUsize>,
    drops: Arc<AtomicUsize>,
}

impl Counts {
    fn new() -> (Counts, Arc<Start<Seat>>) {
        let drops = Arc::new(AtomicUsize::new(0));
        let start = Arc::new(Start::new(Seat(drops.clone())));
        let counts = Counts {
            starts: Arc::new(AtomicUsize::new(0)),
            drops,
        };
        (counts, start)
    }

    fn spawn(&self, start: &Start<Seat>, launches: bool) -> Started<()> {
        start.ensure(|seat| {
            self.starts.fetch_add(1, Ordering::SeqCst);
            drop(seat);
            if launches { Ok(()) } else { Err(()) }
        })
    }

    fn clone(&self) -> Counts {
        Counts {
            starts: self.starts.clone(),
            drops: self.drops.clone(),
        }
    }
}

fn running(started: &Started<()>) -> bool {
    matches!(started, Started::Running)
}

fn two_first_spawns_start_one_thread() {
    model(|| {
        let (counts, start) = Counts::new();
        let (other, racing) = (counts.clone(), start.clone());
        let first = thread::spawn(move || running(&other.spawn(&racing, true)));
        let second = running(&counts.spawn(&start, true));
        assert!(
            first.join().unwrap() && second,
            "both first spawns see the loop running"
        );
        assert_eq!(counts.starts.load(Ordering::SeqCst), 1, "one thread starts");
        assert_eq!(counts.drops.load(Ordering::SeqCst), 1, "the parts go once");
    });
}

fn a_spawn_racing_a_close_starts_at_most_once() {
    model(|| {
        let (counts, start) = Counts::new();
        let (other, racing) = (counts.clone(), start.clone());
        let spawned = thread::spawn(move || running(&other.spawn(&racing, true)));
        let retired = start.retire();
        let took = retired.is_some();
        drop(retired);
        let ran = spawned.join().unwrap();
        assert!(
            ran != took,
            "either the spawn starts the loop or the close drops its parts"
        );
        let starts = counts.starts.load(Ordering::SeqCst);
        assert_eq!(
            starts,
            usize::from(ran),
            "a thread starts only for a running spawn"
        );
        assert_eq!(counts.drops.load(Ordering::SeqCst), 1, "the parts go once");
        assert!(
            !running(&counts.spawn(&start, true)) || ran,
            "a close holds"
        );
    });
}

fn a_close_before_any_spawn_starts_no_thread() {
    model(|| {
        let (counts, start) = Counts::new();
        drop(start.retire());
        let racing = start.clone();
        let other = counts.clone();
        let spawned = thread::spawn(move || running(&other.spawn(&racing, true)));
        let here = running(&counts.spawn(&start, true));
        assert!(
            !spawned.join().unwrap() && !here,
            "a closed loop refuses spawns"
        );
        assert_eq!(counts.starts.load(Ordering::SeqCst), 0, "no thread starts");
        assert_eq!(
            counts.drops.load(Ordering::SeqCst),
            1,
            "the close drops the parts"
        );
    });
}

fn a_thread_that_cannot_start_fails_every_spawn() {
    model(|| {
        let (counts, start) = Counts::new();
        let (other, racing) = (counts.clone(), start.clone());
        let first = thread::spawn(move || running(&other.spawn(&racing, false)));
        let second = running(&counts.spawn(&start, false));
        assert!(
            !first.join().unwrap() && !second,
            "no spawn sees a loop that never started"
        );
        assert!(
            !running(&counts.spawn(&start, true)),
            "a failed start stays failed"
        );
        assert_eq!(
            counts.starts.load(Ordering::SeqCst),
            1,
            "the start is tried once"
        );
        assert_eq!(counts.drops.load(Ordering::SeqCst), 1, "the parts go once");
    });
}

fn two_claims_race_to_install_one_chunk() {
    model(|| {
        let claims = Arc::new(Claims::new());
        let racing = claims.clone();
        let other = thread::spawn(move || {
            let (slot, generation) = racing.claim().expect("a free slot");
            racing.release(slot, generation);
            (slot, generation)
        });
        let (slot, first) = claims.claim().expect("a free slot");
        claims.release(slot, first);
        let (again, second) = claims.claim().expect("a free slot");
        let (theirs, generation) = other.join().unwrap();
        if again == slot {
            assert!(
                second > first,
                "a slot's generation moves on at each release"
            );
        }
        assert!(claims.live(again, second), "a held claim is live");
        assert!(
            !claims.live(theirs, generation),
            "a released claim is not live"
        );
    });
}

#[test]
fn models_hold() {
    canary::arm(None);
    two_first_spawns_start_one_thread();
    a_spawn_racing_a_close_starts_at_most_once();
    a_close_before_any_spawn_starts_no_thread();
    a_thread_that_cannot_start_fails_every_spawn();
    two_claims_race_to_install_one_chunk();
}

#[test]
fn each_canary_fails_its_model() {
    for (name, check) in CANARIES {
        canary::arm(Some(name));
        let caught = std::panic::catch_unwind(check).is_err();
        canary::arm(None);
        assert!(caught, "the canary {name} passed its model");
    }
}
