#![expect(
    clippy::disallowed_types,
    reason = "the simulated disk outlives one driver, so a restart reads what the run before it stored"
)]

use std::collections::BTreeMap;
use std::io::ErrorKind;
use std::sync::{Arc, Mutex};

use anon_rpc_tor_native::{Area, Disk, DiskError};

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
}

#[derive(Clone)]
pub struct SimDisk {
    files: Arc<Mutex<Files>>,
    fault: DiskFault,
}

const CRASHED: DiskError = DiskError::Io(ErrorKind::BrokenPipe);

impl SimDisk {
    pub fn new(files: Files, fault: DiskFault) -> SimDisk {
        SimDisk {
            files: Arc::new(Mutex::new(files)),
            fault,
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
        self.with(|_| Ok(true))
    }

    fn read(&mut self, area: Area, name: &str) -> Result<Option<Vec<u8>>, DiskError> {
        let fault = self.fault;
        self.with(|files| {
            if fault == DiskFault::PermissionDenied && area == Area::State {
                return Err(DiskError::Permission);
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

    fn rename(&mut self, area: Area, from: &str, to: &str) -> Result<(), DiskError> {
        self.with(|files| {
            let bytes = files
                .map
                .remove(&(area, from.to_owned()))
                .ok_or(DiskError::Io(ErrorKind::NotFound))?;
            files.map.insert((area, to.to_owned()), bytes);
            Ok(())
        })
    }

    fn remove(&mut self, area: Area, name: &str) -> Result<(), DiskError> {
        self.with(|files| {
            files.map.remove(&(area, name.to_owned()));
            Ok(())
        })
    }

    fn exists(&mut self, area: Area, name: &str) -> Result<bool, DiskError> {
        self.with(|files| Ok(files.map.contains_key(&(area, name.to_owned()))))
    }
}
