mod file;
mod keeper;
mod thread;
mod upgrade;

use std::fmt;
use std::io::ErrorKind;

use anon_rpc_tor::client::{Key, StorageError};
use anon_rpc_tor::upgrade::sqlite::PageSource;
use channel::{mpsc, oneshot};
use poll_loop::BoxFuture;

pub use file::FileDisk;
pub(crate) use keeper::Keeper;

use crate::bounds::STORAGE_JOBS_MAX;
use crate::failure::Failure;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Area {
    State,
    Cache,
}

impl Area {
    pub(crate) fn of(key: Key) -> Area {
        if key.in_state_dir() {
            Area::State
        } else {
            Area::Cache
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DiskError {
    Permission,
    Full,
    TooLarge,
    Io(ErrorKind),
}

impl DiskError {
    pub fn of(error: &std::io::Error) -> DiskError {
        match error.kind() {
            ErrorKind::PermissionDenied | ErrorKind::ReadOnlyFilesystem => DiskError::Permission,
            ErrorKind::StorageFull | ErrorKind::QuotaExceeded => DiskError::Full,
            ErrorKind::FileTooLarge => DiskError::TooLarge,
            kind => DiskError::Io(kind),
        }
    }

    pub(crate) fn storage_error(self) -> StorageError {
        match self {
            DiskError::Permission => StorageError::Permission,
            DiskError::Full => StorageError::Full,
            DiskError::TooLarge | DiskError::Io(_) => StorageError::AccessFailed,
        }
    }
}

impl fmt::Display for DiskError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DiskError::Permission => f.write_str("permission denied"),
            DiskError::Full => f.write_str("the disk is full"),
            DiskError::TooLarge => f.write_str("the file is over its bound"),
            DiskError::Io(kind) => write!(f, "{kind}"),
        }
    }
}

pub trait Disk: Send + 'static {
    fn lock_state(&mut self) -> Result<bool, DiskError>;

    fn read(&mut self, area: Area, name: &str) -> Result<Option<Vec<u8>>, DiskError>;

    fn write_new(&mut self, area: Area, name: &str, bytes: &[u8]) -> Result<(), DiskError>;

    fn append(
        &mut self,
        area: Area,
        name: &str,
        offset_bytes: u64,
        bytes: &[u8],
    ) -> Result<(), DiskError>;

    fn rename(&mut self, area: Area, from: &str, to: &str) -> Result<(), DiskError>;

    fn remove(&mut self, area: Area, name: &str) -> Result<(), DiskError>;

    fn exists(&mut self, area: Area, name: &str) -> Result<bool, DiskError>;

    fn pages(&mut self, area: Area, name: &str) -> Result<Option<Box<dyn PageSource>>, DiskError> {
        let bytes = self.read(area, name)?;
        Ok(bytes.map(|bytes| Box::new(bytes) as Box<dyn PageSource>))
    }

    #[cfg(feature = "sim")]
    fn held_store(&self) -> Option<BoxFuture<()>> {
        None
    }
}

pub(crate) enum Job {
    Load(Key, oneshot::Sender<Result<Option<Vec<u8>>, DiskError>>),
    Store(Key, Vec<u8>, oneshot::Sender<Result<(), DiskError>>),
    Append(Key, u64, Vec<u8>, oneshot::Sender<Result<(), DiskError>>),
    MoveAside(oneshot::Sender<Option<Vec<String>>>),
}

enum Route {
    Thread(mpsc::Sender<Job>),
    Inline(Box<Keeper<Box<dyn Disk>>>),
}

pub struct Storage {
    route: Route,
}

impl Storage {
    pub fn threaded(disk: impl Disk, nonce: u64) -> Result<Storage, Failure> {
        let (jobs, inbox) = mpsc::channel(STORAGE_JOBS_MAX);
        thread::start(Keeper::new(Box::new(disk), nonce), inbox)?;
        Ok(Storage {
            route: Route::Thread(jobs),
        })
    }

    pub fn inline(disk: impl Disk, nonce: u64) -> Storage {
        Storage {
            route: Route::Inline(Box::new(Keeper::new(Box::new(disk), nonce))),
        }
    }

    #[cfg(feature = "sim")]
    pub fn arm(&mut self, armed: Option<&'static str>) {
        if let Route::Inline(keeper) = &mut self.route {
            keeper.armed = armed;
        }
    }

    pub(crate) fn load(&mut self, key: Key) -> BoxFuture<Result<Option<Vec<u8>>, DiskError>> {
        match &mut self.route {
            Route::Inline(keeper) => {
                let loaded = keeper.load(key);
                keeper.settle();
                ready(loaded)
            }
            Route::Thread(jobs) => ask(jobs.clone(), |reply| Job::Load(key, reply), closed()),
        }
    }

    pub(crate) fn store(&mut self, key: Key, bytes: Vec<u8>) -> BoxFuture<Result<(), DiskError>> {
        match &mut self.route {
            Route::Inline(keeper) => {
                #[cfg(feature = "sim")]
                if let Some(held) = keeper.held_store() {
                    let stored = keeper.store(key, &bytes);
                    return Box::pin(async move {
                        held.await;
                        stored
                    });
                }
                ready(keeper.store(key, &bytes))
            }
            Route::Thread(jobs) => ask(
                jobs.clone(),
                |reply| Job::Store(key, bytes, reply),
                closed(),
            ),
        }
    }

    pub(crate) fn append(
        &mut self,
        key: Key,
        offset_bytes: u64,
        bytes: Vec<u8>,
    ) -> BoxFuture<Result<(), DiskError>> {
        match &mut self.route {
            Route::Inline(keeper) => ready(keeper.append(key, offset_bytes, &bytes)),
            Route::Thread(jobs) => ask(
                jobs.clone(),
                |reply| Job::Append(key, offset_bytes, bytes, reply),
                closed(),
            ),
        }
    }

    pub(crate) fn move_aside(&mut self) -> BoxFuture<Option<Vec<String>>> {
        match &mut self.route {
            Route::Inline(keeper) => ready(keeper.move_aside()),
            Route::Thread(jobs) => ask(jobs.clone(), Job::MoveAside, None),
        }
    }
}

fn closed<T>() -> Result<T, DiskError> {
    Err(DiskError::Io(ErrorKind::BrokenPipe))
}

fn ready<T: Send + 'static>(value: T) -> BoxFuture<T> {
    Box::pin(std::future::ready(value))
}

fn ask<T: Send + 'static>(
    mut jobs: mpsc::Sender<Job>,
    job: impl FnOnce(oneshot::Sender<T>) -> Job,
    gone: T,
) -> BoxFuture<T> {
    let (reply, answer) = oneshot::channel();
    let job = job(reply);
    Box::pin(async move {
        if jobs.send(job).await.is_err() {
            return gone;
        }
        answer.await.unwrap_or(gone)
    })
}
