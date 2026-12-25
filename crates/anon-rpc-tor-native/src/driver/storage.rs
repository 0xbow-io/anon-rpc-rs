use std::task::{Context, Poll};

use anon_rpc_tor::client::{Input, Key, OUTPUTS_MAX, Output, StorageError, Transport};
use channel::oneshot;
use poll_loop::BoxFuture;

use super::Driver;
use crate::bounds::STORAGE_JOBS_MAX;
use crate::storage::{DiskError, Storage};

const KEYS: usize = Key::ALL.len();
const IN_FLIGHT_MAX: usize = 2 * KEYS + STORAGE_JOBS_MAX as usize;

type Loaded = Result<Option<Vec<u8>>, DiskError>;
type Moves = Option<Vec<String>>;
type Recover = (oneshot::Sender<Moves>, BoxFuture<Moves>);

struct Job<T> {
    key: Key,
    started_ms: u64,
    future: BoxFuture<T>,
}

pub(super) struct Pending {
    storage: Storage,
    loads: Vec<Job<Loaded>>,
    stores: Vec<Job<Result<(), DiskError>>>,
    recovers: Vec<Recover>,
}

impl Pending {
    pub(super) fn new(storage: Storage) -> Pending {
        Pending {
            storage,
            loads: Vec::new(),
            stores: Vec::new(),
            recovers: Vec::new(),
        }
    }

    pub(super) fn storing(&self) -> usize {
        self.stores.len()
    }

    pub(super) fn next_stored(
        &mut self,
        cx: &mut Context<'_>,
    ) -> Option<(Key, Result<(), DiskError>)> {
        take_ready(&mut self.stores, cx).map(|(key, _, stored)| (key, stored))
    }

    fn in_flight(&self) -> usize {
        self.loads.len() + self.stores.len() + self.recovers.len()
    }

    pub(super) fn load(&mut self, key: Key, started_ms: u64) {
        let future = self.storage.load(key);
        self.loads.push(Job {
            key,
            started_ms,
            future,
        });
        assert!(self.in_flight() <= IN_FLIGHT_MAX);
    }

    pub(super) fn store(&mut self, key: Key, bytes: Vec<u8>, started_ms: u64) {
        let future = self.storage.store(key, bytes);
        self.stores.push(Job {
            key,
            started_ms,
            future,
        });
        assert!(self.in_flight() <= IN_FLIGHT_MAX);
    }

    pub(super) fn append(&mut self, key: Key, offset_bytes: u64, bytes: Vec<u8>, started_ms: u64) {
        let future = self.storage.append(key, offset_bytes, bytes);
        self.stores.push(Job {
            key,
            started_ms,
            future,
        });
        assert!(self.in_flight() <= IN_FLIGHT_MAX);
    }

    pub(super) fn move_aside(&mut self, reply: oneshot::Sender<Option<Vec<String>>>) {
        if self.recovers.len() >= STORAGE_JOBS_MAX as usize {
            drop(reply.send(None));
            return;
        }
        let future = self.storage.move_aside();
        self.recovers.push((reply, future));
    }
}

fn take_ready<T>(jobs: &mut Vec<Job<T>>, cx: &mut Context<'_>) -> Option<(Key, u64, T)> {
    for at in 0..jobs.len().min(IN_FLIGHT_MAX) {
        let job = jobs.get_mut(at)?;
        if let Poll::Ready(value) = job.future.as_mut().poll(cx) {
            let job = jobs.remove(at);
            return Some((job.key, job.started_ms, value));
        }
    }
    None
}

pub(super) fn storage_error(error: DiskError, armed: Option<&'static str>) -> StorageError {
    if error == DiskError::Permission && sim_canary!(armed, "storage-permission-untyped") {
        return StorageError::AccessFailed;
    }
    error.storage_error()
}

impl<T: Transport> Driver<T> {
    pub(super) fn poll_storage(&mut self, cx: &mut Context<'_>) -> bool {
        let mut progressed = false;
        for _ in 0..IN_FLIGHT_MAX {
            if let Some((key, started_ms, loaded)) = take_ready(&mut self.storage.loads, cx) {
                self.loaded(key, started_ms, loaded);
            } else if let Some((key, started_ms, stored)) = take_ready(&mut self.storage.stores, cx)
            {
                self.stored(key, started_ms, stored);
            } else if !self.poll_recovers(cx) {
                break;
            }
            progressed = true;
        }
        progressed
    }

    fn loaded(&mut self, key: Key, started_ms: u64, loaded: Loaded) {
        let detail = key.file_name();
        let result = match loaded {
            Ok(Some(bytes)) => {
                self.span("storage", "load", started_ms, detail);
                return self.feed(Input::Loaded {
                    key,
                    result: Ok(bytes),
                });
            }
            Ok(None) => StorageError::Missing,
            Err(error) => {
                self.span("storage", "load-failed", started_ms, &error.to_string());
                storage_error(error, self.armed)
            }
        };
        self.feed(Input::Loaded {
            key,
            result: Err(result),
        });
    }

    pub(super) fn flush_stores(&mut self, cx: &mut Context<'_>) {
        for _ in 0..IN_FLIGHT_MAX {
            let Some((key, stored)) = self.storage.next_stored(cx) else {
                return;
            };
            if sim_canary!(self.armed, "flush-drops-rewrites") {
                continue;
            }
            let result = stored.map_err(|error| storage_error(error, self.armed));
            let Ok(client) = &mut self.client else {
                return;
            };
            client.handle(Input::Stored { key, result });
            for _ in 0..OUTPUTS_MAX {
                let Some(output) = client.poll_output() else {
                    break;
                };
                match output {
                    Output::Store { key, bytes } => {
                        self.storage.store(key, bytes, self.net.now_ms());
                    }
                    Output::Append {
                        key,
                        offset_bytes,
                        bytes,
                    } => {
                        let now_ms = self.net.now_ms();
                        self.storage.append(key, offset_bytes, bytes, now_ms);
                    }
                    _ => {}
                }
            }
        }
    }

    fn stored(&mut self, key: Key, started_ms: u64, stored: Result<(), DiskError>) {
        let result = match stored {
            Ok(()) => {
                self.span("storage", "store", started_ms, key.file_name());
                Ok(())
            }
            Err(error) => {
                let event = if sim_canary!(self.armed, "store-failure-unreported") {
                    "store"
                } else {
                    "store-failed"
                };
                self.span("storage", event, started_ms, &error.to_string());
                Err(storage_error(error, self.armed))
            }
        };
        self.feed(Input::Stored { key, result });
    }

    fn poll_recovers(&mut self, cx: &mut Context<'_>) -> bool {
        let recovers = &mut self.storage.recovers;
        for at in 0..recovers.len().min(IN_FLIGHT_MAX) {
            let Some((_, future)) = recovers.get_mut(at) else {
                return false;
            };
            if let Poll::Ready(moves) = future.as_mut().poll(cx) {
                let (reply, _) = recovers.remove(at);
                drop(reply.send(moves));
                return true;
            }
        }
        false
    }
}
