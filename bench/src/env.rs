use crate::busy::Busy;
use crate::config::Frontend;
use serde_json::Value;
use std::collections::{HashMap, VecDeque};
use std::fs::File;
use std::io::Write;
use std::path::PathBuf;
use std::sync::{Condvar, Mutex, PoisonError};
use std::time::{SystemTime, UNIX_EPOCH};

pub(crate) struct Env {
    pub(crate) config: Frontend,
    pub(crate) out: PathBuf,
    pub(crate) busy: Busy,
    pub(crate) slots: Slots,
    files: Mutex<HashMap<String, File>>,
}

impl Env {
    pub(crate) fn new(config: Frontend, out: PathBuf, limit: usize) -> Result<Self, String> {
        std::fs::create_dir_all(&out).map_err(|e| format!("{}: {e}", out.display()))?;
        Ok(Self {
            config,
            out,
            busy: Busy::start()?,
            slots: Slots::new(limit),
            files: Mutex::new(HashMap::new()),
        })
    }

    pub(crate) fn record(&self, name: &str, line: &Value) {
        let mut files = self.files.lock().unwrap_or_else(PoisonError::into_inner);
        let file = files.entry(name.to_owned()).or_insert_with(|| {
            std::fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(self.out.join(format!("{name}.jsonl")))
                .unwrap_or_else(|e| exit_without_unwinding(&e))
        });
        writeln!(file, "{line}").unwrap_or_else(|e| exit_without_unwinding(&e));
    }
}

fn exit_without_unwinding(error: &std::io::Error) -> ! {
    eprintln!("can't write results: {error}");
    std::process::exit(2);
}

pub(crate) fn unix_now() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_secs())
}

pub(crate) fn at_once<'a>(limit: usize, tasks: Vec<Box<dyn FnOnce() + Send + 'a>>) {
    let queue = Mutex::new(tasks.into_iter().collect::<VecDeque<_>>());
    std::thread::scope(|scope| {
        for _ in 0..limit.max(1) {
            scope.spawn(|| {
                // Bound: the queue is filled before the threads start, and each pass takes one task.
                loop {
                    let task = queue
                        .lock()
                        .unwrap_or_else(PoisonError::into_inner)
                        .pop_front();
                    match task {
                        Some(task) => task(),
                        None => return,
                    }
                }
            });
        }
    });
}

pub(crate) struct Keyed<'a> {
    pub(crate) key: String,
    pub(crate) run: Box<dyn FnOnce() + Send + 'a>,
}

pub(crate) struct Slots {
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
    pub(crate) fn new(limit: usize) -> Self {
        Self {
            limit: limit.max(1),
            state: Mutex::new(SlotState::default()),
            freed: Condvar::new(),
        }
    }

    fn enqueue(&self, key: &str) -> u64 {
        let mut state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        state.next_ticket += 1;
        let ticket = state.next_ticket;
        state.waiting.push((ticket, key.to_owned()));
        ticket
    }

    fn take(&self, ticket: u64, key: &str, cap: usize) {
        let mut state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        // Bound: each running sample frees its slot when it ends, waking this until the ticket gets one.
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
            state = self
                .freed
                .wait(state)
                .unwrap_or_else(PoisonError::into_inner);
        }
    }

    fn release(&self, key: &str) {
        let mut state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        let running = state.running.get(key).copied().unwrap_or(0);
        assert!(
            running > 0,
            "a slot for {key} was released without being taken"
        );
        assert!(state.total > 0, "a slot was released with none taken");
        state.running.insert(key.to_owned(), running - 1);
        state.total -= 1;
        self.freed.notify_all();
    }

    pub(crate) fn run<'a>(&self, cap: &(dyn Fn(&str) -> usize + Sync), tasks: Vec<Keyed<'a>>) {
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
