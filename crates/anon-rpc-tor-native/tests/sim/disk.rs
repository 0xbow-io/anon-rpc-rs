#![expect(
    clippy::disallowed_types,
    reason = "the simulated disk outlives one driver, so a restart reads what the run before it stored"
)]

use std::collections::BTreeMap;
use std::future::poll_fn;
use std::io::ErrorKind;
use std::sync::{Arc, Mutex};
use std::task::{Poll, Waker};

use anon_rpc_tor_native::{Area, Disk, DiskError};
use poll_loop::BoxFuture;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DiskFault {
    None,
    Full,
    PermissionDenied,
    TearGuards,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Files {
    pub map: BTreeMap<(Area, String), Vec<u8>>,
    pub refused_writes: u32,
    pub torn: bool,
    pub crashed: bool,
    pub lock_holder: Option<u64>,
    pub stores_held: Option<u64>,
    pub state_writes: BTreeMap<u64, u32>,
    pub old_reads: u32,
}

pub struct SimDisk {
    files: Arc<Mutex<Files>>,
    wakers: Arc<Mutex<Vec<Waker>>>,
    fault: DiskFault,
    holder: u64,
}

const NO_HOLDER: u64 = 0;

impl Clone for SimDisk {
    fn clone(&self) -> SimDisk {
        SimDisk {
            files: Arc::clone(&self.files),
            wakers: Arc::clone(&self.wakers),
            fault: self.fault,
            holder: NO_HOLDER,
        }
    }
}

impl Drop for SimDisk {
    fn drop(&mut self) {
        if let Ok(mut files) = self.files.lock()
            && files.lock_holder == Some(self.holder)
        {
            files.lock_holder = None;
        }
    }
}

const CRASHED: DiskError = DiskError::Io(ErrorKind::BrokenPipe);

impl SimDisk {
    pub fn new(files: Files, fault: DiskFault) -> SimDisk {
        SimDisk {
            files: Arc::new(Mutex::new(files)),
            wakers: Arc::new(Mutex::new(Vec::new())),
            fault,
            holder: NO_HOLDER,
        }
    }

    pub fn holder(&self, holder: u64) -> SimDisk {
        assert_ne!(holder, NO_HOLDER);
        SimDisk {
            files: Arc::clone(&self.files),
            wakers: Arc::clone(&self.wakers),
            fault: self.fault,
            holder,
        }
    }

    pub fn hold_stores(&self, holder: u64) {
        self.files.lock().expect("the disk lock").stores_held = Some(holder);
    }

    pub fn release_stores(&self) {
        self.files.lock().expect("the disk lock").stores_held = None;
        for waker in self.wakers.lock().expect("the waker lock").drain(..) {
            waker.wake();
        }
    }

    pub fn files(&self) -> Files {
        self.files.lock().expect("the disk lock").clone()
    }

    fn with<T>(
        &self,
        run: impl FnOnce(&mut Files) -> Result<T, DiskError>,
    ) -> Result<T, DiskError> {
        let mut files = self.files.lock().expect("the disk lock");
        if files.crashed {
            return Err(CRASHED);
        }
        run(&mut files)
    }
}

fn is_guards(name: &str) -> bool {
    name == "guards" || name.starts_with(".guards.")
}

impl Disk for SimDisk {
    fn lock_state(&mut self) -> Result<bool, DiskError> {
        let holder = self.holder;
        self.with(|files| match files.lock_holder {
            Some(other) if other != holder => Ok(false),
            _ => {
                files.lock_holder = Some(holder);
                Ok(true)
            }
        })
    }

    fn read(&mut self, area: Area, name: &str) -> Result<Option<Vec<u8>>, DiskError> {
        let fault = self.fault;
        self.with(|files| {
            if fault == DiskFault::PermissionDenied && area == Area::State {
                return Err(DiskError::Permission);
            }
            if name.starts_with("state/") || name.starts_with("dir") {
                files.old_reads += 1;
            }
            Ok(files.map.get(&(area, name.to_owned())).cloned())
        })
    }

    fn write_new(&mut self, area: Area, name: &str, bytes: &[u8]) -> Result<(), DiskError> {
        let fault = self.fault;
        self.with(|files| {
            let key = (area, name.to_owned());
            if files.map.contains_key(&key) {
                return Err(DiskError::Io(ErrorKind::AlreadyExists));
            }
            match fault {
                DiskFault::Full => {
                    files.refused_writes += 1;
                    return Err(DiskError::Full);
                }
                DiskFault::TearGuards if is_guards(name) && !files.torn => {
                    files.map.insert(key, bytes[..bytes.len() / 2].to_vec());
                    files.torn = true;
                    files.crashed = true;
                    return Err(CRASHED);
                }
                _ => {}
            }
            files.map.insert(key, bytes.to_vec());
            Ok(())
        })
    }

    fn append(
        &mut self,
        area: Area,
        name: &str,
        offset_bytes: u64,
        bytes: &[u8],
    ) -> Result<(), DiskError> {
        let fault = self.fault;
        self.with(|files| {
            if fault == DiskFault::Full {
                files.refused_writes += 1;
                return Err(DiskError::Full);
            }
            let file = files
                .map
                .get_mut(&(area, name.to_owned()))
                .ok_or(DiskError::Io(ErrorKind::NotFound))?;
            let offset = usize::try_from(offset_bytes).map_err(|_| DiskError::TooLarge)?;
            if file.len() < offset {
                return Err(DiskError::Io(ErrorKind::UnexpectedEof));
            }
            file.truncate(offset);
            file.extend_from_slice(bytes);
            Ok(())
        })
    }

    fn rename(&mut self, area: Area, from: &str, to: &str) -> Result<(), DiskError> {
        let holder = self.holder;
        self.with(|files| {
            let bytes = files
                .map
                .remove(&(area, from.to_owned()))
                .ok_or(DiskError::Io(ErrorKind::NotFound))?;
            files.map.insert((area, to.to_owned()), bytes);
            if area == Area::State {
                *files.state_writes.entry(holder).or_default() += 1;
            }
            Ok(())
        })
    }

    fn remove(&mut self, area: Area, name: &str) -> Result<(), DiskError> {
        self.with(|files| {
            files.map.remove(&(area, name.to_owned()));
            Ok(())
        })
    }

    fn held_store(&self) -> Option<BoxFuture<()>> {
        let holder = self.holder;
        let held = self
            .files
            .lock()
            .is_ok_and(|files| files.stores_held == Some(holder));
        held.then(|| {
            let files = Arc::clone(&self.files);
            let wakers = Arc::clone(&self.wakers);
            Box::pin(poll_fn(move |cx| {
                let still = files
                    .lock()
                    .is_ok_and(|files| files.stores_held == Some(holder));
                if !still {
                    return Poll::Ready(());
                }
                wakers
                    .lock()
                    .expect("the waker lock")
                    .push(cx.waker().clone());
                Poll::Pending
            })) as BoxFuture<()>
        })
    }

    fn exists(&mut self, area: Area, name: &str) -> Result<bool, DiskError> {
        self.with(|files| Ok(files.map.contains_key(&(area, name.to_owned()))))
    }
}
