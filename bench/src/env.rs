//! What every lane shares: the config, the results directory, the busy-core
//! sampler, and a queue that runs samples at once.

use crate::busy::Busy;
use crate::config::Frontend;
use serde_json::Value;
use std::collections::{HashMap, VecDeque};
use std::fs::File;
use std::io::Write;
use std::path::PathBuf;
use std::sync::{Condvar, Mutex};
use std::time::{SystemTime, UNIX_EPOCH};

pub struct Env {
    pub config: Frontend,
    pub out: PathBuf,
    pub busy: Busy,
    pub slots: Slots,
    files: Mutex<HashMap<String, File>>,
}

impl Env {
    pub fn new(config: Frontend, out: PathBuf, limit: usize) -> Result<Self, String> {
        std::fs::create_dir_all(&out).map_err(|e| format!("{}: {e}", out.display()))?;
        Ok(Self {
            config,
            out,
            busy: Busy::start()?,
            slots: Slots::new(limit),
            files: Mutex::new(HashMap::new()),
        })
    }

    /// Appends one line to `<name>.jsonl` in the results directory, at once, so
    /// a killed run keeps its samples.
    pub fn record(&self, name: &str, line: &Value) {
        let mut files = self.files.lock().unwrap();
        let file = files.entry(name.to_owned()).or_insert_with(|| {
            std::fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(self.out.join(format!("{name}.jsonl")))
                .unwrap_or_else(|e| results_failed(&e))
        });
        writeln!(file, "{line}").unwrap_or_else(|e| results_failed(&e));
    }
}

/// Exits rather than unwinds, since a panic here would leave its slot held and hang
/// the run.
fn results_failed(error: &std::io::Error) -> ! {
    eprintln!("can't write results: {error}");
    std::process::exit(2);
}

pub fn unix_now() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_secs())
}

/// Runs `tasks` with at most `limit` going at a time.
pub fn at_once<'a>(limit: usize, tasks: Vec<Box<dyn FnOnce() + Send + 'a>>) {
    let queue = Mutex::new(tasks.into_iter().collect::<VecDeque<_>>());
    std::thread::scope(|scope| {
        for _ in 0..limit.max(1) {
            scope.spawn(|| {
                loop {
                    let task = queue.lock().unwrap().pop_front();
                    match task {
                        Some(task) => task(),
                        None => return,
                    }
                }
            });
        }
    });
}

/// A sample and what it competes for, such as a provider's network.
pub struct Keyed<'a> {
    pub key: String,
    pub run: Box<dyn FnOnce() + Send + 'a>,
}

/// The samples running across every lane of a run: at most `limit` in all and at
/// most a cap per key, granted in the order they were queued for each key. A key at
/// its cap holds up only its own samples.
pub struct Slots {
    limit: usize,
    state: Mutex<SlotState>,
    freed: Condvar,
}

#[derive(Default)]
struct SlotState {
    next_ticket: u64,
    waiting: Vec<(u64, String)>,
    running: HashMap<String, usize>,
    total: usize,
}

impl Slots {
    pub fn new(limit: usize) -> Self {
        Self {
            limit: limit.max(1),
            state: Mutex::new(SlotState::default()),
            freed: Condvar::new(),
        }
    }

    fn enqueue(&self, key: &str) -> u64 {
        let mut state = self.state.lock().unwrap();
        state.next_ticket += 1;
        let ticket = state.next_ticket;
        state.waiting.push((ticket, key.to_owned()));
        ticket
    }

    fn take(&self, ticket: u64, key: &str, cap: usize) {
        let mut state = self.state.lock().unwrap();
        loop {
            let first = state
                .waiting
                .iter()
                .find(|(_, k)| k == key)
                .is_some_and(|(t, _)| *t == ticket);
            let room = state.running.get(key).copied().unwrap_or(0) < cap;
            if first && room && state.total < self.limit {
                state.waiting.retain(|(t, _)| *t != ticket);
                *state.running.entry(key.to_owned()).or_default() += 1;
                state.total += 1;
                self.freed.notify_all();
                return;
            }
            state = self.freed.wait(state).unwrap();
        }
    }

    fn release(&self, key: &str) {
        let mut state = self.state.lock().unwrap();
        *state.running.get_mut(key).unwrap() -= 1;
        state.total -= 1;
        self.freed.notify_all();
    }

    /// Runs `tasks`, each when its key has a slot, and returns when all are done.
    pub fn run<'a>(&self, cap: &(dyn Fn(&str) -> usize + Sync), tasks: Vec<Keyed<'a>>) {
        std::thread::scope(|scope| {
            for task in tasks {
                let ticket = self.enqueue(&task.key);
                scope.spawn(move || {
                    self.take(ticket, &task.key, cap(&task.key));
                    (task.run)();
                    self.release(&task.key);
                });
            }
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[test]
    fn slots_hold_caps_across_lanes() {
        let slots = Slots::new(5);
        let a_running = AtomicUsize::new(0);
        let a_peak = AtomicUsize::new(0);
        let total = AtomicUsize::new(0);
        let total_peak = AtomicUsize::new(0);
        let order = Mutex::new(Vec::new());
        let lane = || {
            let mut tasks = Vec::new();
            for i in 0..12 {
                let key = if i % 3 == 0 { "b" } else { "a" };
                let (a_running, a_peak, total, total_peak, order) =
                    (&a_running, &a_peak, &total, &total_peak, &order);
                tasks.push(Keyed {
                    key: key.to_owned(),
                    run: Box::new(move || {
                        order.lock().unwrap().push(i);
                        let now = total.fetch_add(1, Ordering::SeqCst) + 1;
                        total_peak.fetch_max(now, Ordering::SeqCst);
                        if key == "a" {
                            let now = a_running.fetch_add(1, Ordering::SeqCst) + 1;
                            a_peak.fetch_max(now, Ordering::SeqCst);
                        }
                        std::thread::sleep(std::time::Duration::from_millis(5));
                        if key == "a" {
                            a_running.fetch_sub(1, Ordering::SeqCst);
                        }
                        total.fetch_sub(1, Ordering::SeqCst);
                    }),
                });
            }
            tasks
        };
        let cap = |key: &str| if key == "a" { 2 } else { 6 };
        std::thread::scope(|scope| {
            scope.spawn(|| slots.run(&cap, lane()));
            scope.spawn(|| slots.run(&cap, lane()));
        });
        assert_eq!(order.lock().unwrap().len(), 24);
        assert!(a_peak.load(Ordering::SeqCst) <= 2);
        assert!(total_peak.load(Ordering::SeqCst) <= 5);
    }

    #[test]
    fn runs_every_task_within_the_limit() {
        let running = AtomicUsize::new(0);
        let peak = AtomicUsize::new(0);
        let done = AtomicUsize::new(0);
        let tasks: Vec<Box<dyn FnOnce() + Send + '_>> = (0..20)
            .map(|_| {
                Box::new(|| {
                    let now = running.fetch_add(1, Ordering::SeqCst) + 1;
                    peak.fetch_max(now, Ordering::SeqCst);
                    std::thread::sleep(std::time::Duration::from_millis(5));
                    running.fetch_sub(1, Ordering::SeqCst);
                    done.fetch_add(1, Ordering::SeqCst);
                }) as Box<dyn FnOnce() + Send + '_>
            })
            .collect();
        at_once(4, tasks);
        assert_eq!(done.load(Ordering::SeqCst), 20);
        assert!(peak.load(Ordering::SeqCst) <= 4);
    }
}
