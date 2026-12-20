use crate::busy::Busy;
use crate::config::Frontend;
use serde_json::Value;
use std::collections::HashMap;
use std::fs::File;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::mpsc::{Receiver, SyncSender, sync_channel};
use std::time::{SystemTime, UNIX_EPOCH};

const RECORD_MAILBOX_CAPACITY: usize = 64;
const SLOT_MAILBOX_CAPACITY: usize = 64;
const OWNED_MAILBOX_CAPACITY: usize = 64;
const TASK_MAILBOX_CAPACITY: usize = 1;

pub(crate) type Task<'a> = Box<dyn FnOnce() + Send + 'a>;

pub(crate) struct Env {
    pub(crate) config: Frontend,
    pub(crate) busy: Busy,
    pub(crate) slots: Slots,
    records: SyncSender<Record>,
}

struct Record {
    name: String,
    line: String,
    written: SyncSender<()>,
}

impl Env {
    pub(crate) fn new(config: Frontend, out: PathBuf, limit: usize) -> Result<Self, String> {
        std::fs::create_dir_all(&out).map_err(|e| format!("{}: {e}", out.display()))?;
        let (records, inbox) = sync_channel(RECORD_MAILBOX_CAPACITY);
        std::thread::spawn(move || write_records(&out, &inbox));
        Ok(Self {
            config,
            busy: Busy::start()?,
            slots: Slots::new(limit),
            records,
        })
    }

    pub(crate) fn record(&self, name: &str, line: &Value) {
        let (written, done) = sync_channel(1);
        let record = Record {
            name: name.to_owned(),
            line: line.to_string(),
            written,
        };
        if self.records.send(record).is_ok() {
            let _ = done.recv();
        }
    }
}

fn write_records(out: &Path, inbox: &Receiver<Record>) {
    let mut files: HashMap<String, File> = HashMap::new();
    for record in inbox {
        let file = files.entry(record.name).or_insert_with_key(|name| {
            std::fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(out.join(format!("{name}.jsonl")))
                .unwrap_or_else(|e| exit_without_unwinding(&e))
        });
        writeln!(file, "{}", record.line).unwrap_or_else(|e| exit_without_unwinding(&e));
        let _ = record.written.send(());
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

pub(crate) fn owned<S: Send, M: Send>(
    mut state: S,
    mut apply: impl FnMut(&mut S, M) + Send,
    produce: impl FnOnce(&SyncSender<M>),
) -> S {
    let (mailbox, inbox) = sync_channel(OWNED_MAILBOX_CAPACITY);
    std::thread::scope(|scope| {
        let owner = scope.spawn(move || {
            for message in inbox {
                apply(&mut state, message);
            }
            state
        });
        produce(&mailbox);
        drop(mailbox);
        owner
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
    })
}

pub(crate) fn gathered<M: Send>(produce: impl FnOnce(&SyncSender<M>)) -> Vec<M> {
    owned(Vec::new(), Vec::push, produce)
}

pub(crate) fn at_once<'a>(limit: usize, tasks: Vec<Task<'a>>) {
    let workers = limit.max(1);
    let (ready, idle) = sync_channel::<usize>(workers);
    std::thread::scope(|scope| {
        let mut mailboxes: Vec<SyncSender<Task<'a>>> = Vec::with_capacity(workers);
        for worker in 0..workers {
            let (mailbox, inbox) = sync_channel::<Task<'a>>(TASK_MAILBOX_CAPACITY);
            mailboxes.push(mailbox);
            let ready = ready.clone();
            scope.spawn(move || {
                // Bound: ends when the queue's owner drops this worker's mailbox after the last task.
                while ready.send(worker).is_ok() {
                    let Ok(task) = inbox.recv() else {
                        return;
                    };
                    task();
                }
            });
        }
        drop(ready);
        for task in tasks {
            let Some(mailbox) = idle.recv().ok().and_then(|worker| mailboxes.get(worker)) else {
                break;
            };
            let _ = mailbox.send(task);
        }
    });
}

pub(crate) struct Keyed<'a> {
    pub(crate) key: String,
    pub(crate) run: Task<'a>,
}

pub(crate) struct Slots {
    mailbox: SyncSender<SlotRequest>,
}

enum SlotRequest {
    Enqueue {
        key: String,
        ticket: SyncSender<u64>,
    },
    Take {
        ticket: u64,
        key: String,
        cap: usize,
        granted: SyncSender<()>,
    },
    Release {
        key: String,
    },
}

struct Parked {
    ticket: u64,
    key: String,
    cap: usize,
    granted: SyncSender<()>,
}

struct SlotOwner {
    limit: usize,
    next_ticket: u64,
    waiting: Vec<(u64, String)>,
    parked: Vec<Parked>,
    running: HashMap<String, usize>,
    total: usize,
}

impl Slots {
    pub(crate) fn new(limit: usize) -> Self {
        let (mailbox, inbox) = sync_channel(SLOT_MAILBOX_CAPACITY);
        let mut owner = SlotOwner {
            limit: limit.max(1),
            next_ticket: 0,
            waiting: Vec::new(),
            parked: Vec::new(),
            running: HashMap::new(),
            total: 0,
        };
        std::thread::spawn(move || {
            for request in inbox {
                owner.handle(request);
            }
        });
        Self { mailbox }
    }

    fn enqueue(&self, key: &str) -> u64 {
        let (ticket, issued) = sync_channel(1);
        let request = SlotRequest::Enqueue {
            key: key.to_owned(),
            ticket,
        };
        let issued = self
            .mailbox
            .send(request)
            .ok()
            .and_then(|()| issued.recv().ok());
        assert!(issued.is_some(), "the slot owner stopped");
        issued.unwrap_or_default()
    }

    fn take(&self, ticket: u64, key: &str, cap: usize) {
        let (granted, grant) = sync_channel(1);
        let request = SlotRequest::Take {
            ticket,
            key: key.to_owned(),
            cap,
            granted,
        };
        let got = self.mailbox.send(request).is_ok() && grant.recv().is_ok();
        assert!(got, "the slot owner stopped");
    }

    fn release(&self, key: &str) {
        let request = SlotRequest::Release {
            key: key.to_owned(),
        };
        assert!(self.mailbox.send(request).is_ok(), "the slot owner stopped");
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

impl SlotOwner {
    fn handle(&mut self, request: SlotRequest) {
        match request {
            SlotRequest::Enqueue { key, ticket } => {
                self.next_ticket += 1;
                self.waiting.push((self.next_ticket, key));
                let _ = ticket.send(self.next_ticket);
            }
            SlotRequest::Take {
                ticket,
                key,
                cap,
                granted,
            } => {
                let at = self.parked.partition_point(|parked| parked.ticket < ticket);
                let parked = Parked {
                    ticket,
                    key,
                    cap,
                    granted,
                };
                self.parked.insert(at, parked);
            }
            SlotRequest::Release { key } => {
                let running = self.running.get(&key).copied().unwrap_or(0);
                assert!(
                    running > 0,
                    "a slot for {key} was released without being taken"
                );
                assert!(self.total > 0, "a slot was released with none taken");
                self.running.insert(key, running - 1);
                self.total -= 1;
            }
        }
        self.grant();
    }

    fn grant(&mut self) {
        for parked in std::mem::take(&mut self.parked) {
            let first = self
                .waiting
                .iter()
                .find(|(_, key)| *key == parked.key)
                .is_some_and(|(ticket, _)| *ticket == parked.ticket);
            let room = self.running.get(&parked.key).copied().unwrap_or(0) < parked.cap;
            if first && room && self.total < self.limit {
                self.waiting.retain(|(ticket, _)| *ticket != parked.ticket);
                *self.running.entry(parked.key).or_default() += 1;
                self.total += 1;
                let _ = parked.granted.send(());
            } else {
                self.parked.push(parked);
            }
        }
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
        let ran = AtomicUsize::new(0);
        let lane = || {
            let mut tasks = Vec::new();
            for i in 0..12 {
                let key = if i % 3 == 0 { "b" } else { "a" };
                let (a_running, a_peak, total, total_peak, ran) =
                    (&a_running, &a_peak, &total, &total_peak, &ran);
                tasks.push(Keyed {
                    key: key.to_owned(),
                    run: Box::new(move || {
                        ran.fetch_add(1, Ordering::SeqCst);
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
        assert_eq!(ran.load(Ordering::SeqCst), 24);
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
