use std::fs::{self, File, TryLockError};
use std::io::{ErrorKind, Read as _, Write as _};
use std::path::{Path, PathBuf};

use anon_rpc_tor::upgrade::sqlite::{DbError, PageSource};

use super::{Area, Disk, DiskError};
use crate::bounds::STORED_BYTES_MAX;
use crate::config::Dirs;

const LOCK_NAME: &str = "state.lock";

pub struct FileDisk {
    dirs: Dirs,
    lock: Option<File>,
    made: [bool; 2],
}

impl FileDisk {
    pub fn new(dirs: Dirs) -> FileDisk {
        FileDisk {
            dirs,
            lock: None,
            made: [false; 2],
        }
    }

    fn made(&mut self, area: Area) -> &mut bool {
        let [state, cache] = &mut self.made;
        match area {
            Area::State => state,
            Area::Cache => cache,
        }
    }

    fn create(&mut self, area: Area, name: &str) -> std::io::Result<File> {
        if !*self.made(area) {
            fs::create_dir_all(self.dir(area))?;
            *self.made(area) = true;
        }
        match File::create_new(self.path(area, name)) {
            Err(error) if error.kind() == ErrorKind::NotFound => {
                fs::create_dir_all(self.dir(area))?;
                File::create_new(self.path(area, name))
            }
            created => created,
        }
    }

    fn dir(&self, area: Area) -> &Path {
        match area {
            Area::State => &self.dirs.state_dir,
            Area::Cache => &self.dirs.cache_dir,
        }
    }

    fn path(&self, area: Area, name: &str) -> PathBuf {
        self.dir(area).join(name)
    }
}

fn disk_error(error: &std::io::Error) -> DiskError {
    DiskError::of(error)
}

impl Disk for FileDisk {
    fn lock_state(&mut self) -> Result<bool, DiskError> {
        fs::create_dir_all(&self.dirs.state_dir).map_err(|e| disk_error(&e))?;
        let file = File::options()
            .create(true)
            .truncate(false)
            .write(true)
            .open(self.dirs.state_dir.join(LOCK_NAME))
            .map_err(|e| disk_error(&e))?;
        match file.try_lock() {
            Ok(()) => {
                self.lock = Some(file);
                Ok(true)
            }
            Err(TryLockError::WouldBlock) => Ok(false),
            Err(TryLockError::Error(error)) => Err(disk_error(&error)),
        }
    }

    fn read(&mut self, area: Area, name: &str) -> Result<Option<Vec<u8>>, DiskError> {
        let file = match File::open(self.path(area, name)) {
            Ok(file) => file,
            Err(error) if error.kind() == ErrorKind::NotFound => return Ok(None),
            Err(error) => return Err(disk_error(&error)),
        };
        let length = file.metadata().map_err(|e| disk_error(&e))?.len();
        if length > STORED_BYTES_MAX {
            return Err(DiskError::TooLarge);
        }
        let exact = usize::try_from(length).map_err(|_| DiskError::TooLarge)?;
        let mut bytes = Vec::new();
        bytes
            .try_reserve_exact(exact)
            .map_err(|_| DiskError::TooLarge)?;
        file.take(STORED_BYTES_MAX + 1)
            .read_to_end(&mut bytes)
            .map_err(|e| disk_error(&e))?;
        if u64::try_from(bytes.len()).map_or(true, |read| read > STORED_BYTES_MAX) {
            return Err(DiskError::TooLarge);
        }
        Ok(Some(bytes))
    }

    fn write_new(&mut self, area: Area, name: &str, bytes: &[u8]) -> Result<(), DiskError> {
        let mut file = self.create(area, name).map_err(|e| disk_error(&e))?;
        file.write_all(bytes).map_err(|e| disk_error(&e))?;
        sync_file(&file)
    }

    fn append(
        &mut self,
        area: Area,
        name: &str,
        offset_bytes: u64,
        bytes: &[u8],
    ) -> Result<(), DiskError> {
        let file = File::options()
            .write(true)
            .open(self.path(area, name))
            .map_err(|e| disk_error(&e))?;
        let len_bytes = file.metadata().map_err(|e| disk_error(&e))?.len();
        let added = u64::try_from(bytes.len()).map_err(|_| DiskError::TooLarge)?;
        if len_bytes < offset_bytes {
            return Err(DiskError::Io(ErrorKind::UnexpectedEof));
        }
        if offset_bytes.saturating_add(added) > STORED_BYTES_MAX {
            return Err(DiskError::TooLarge);
        }
        file.set_len(offset_bytes).map_err(|e| disk_error(&e))?;
        write_at(&file, offset_bytes, bytes).map_err(|e| disk_error(&e))?;
        sync_file(&file)
    }

    fn rename(&mut self, area: Area, from: &str, to: &str) -> Result<(), DiskError> {
        fs::rename(self.path(area, from), self.path(area, to)).map_err(|e| disk_error(&e))?;
        sync_dir(self.dir(area))
    }

    fn remove(&mut self, area: Area, name: &str) -> Result<(), DiskError> {
        match fs::remove_file(self.path(area, name)) {
            Err(error) if error.kind() != ErrorKind::NotFound => Err(disk_error(&error)),
            _ => Ok(()),
        }
    }

    fn exists(&mut self, area: Area, name: &str) -> Result<bool, DiskError> {
        fs::exists(self.path(area, name)).map_err(|e| disk_error(&e))
    }

    fn pages(&mut self, area: Area, name: &str) -> Result<Option<Box<dyn PageSource>>, DiskError> {
        let file = match File::open(self.path(area, name)) {
            Ok(file) => file,
            Err(error) if error.kind() == ErrorKind::NotFound => return Ok(None),
            Err(error) => return Err(disk_error(&error)),
        };
        let len_bytes = file.metadata().map_err(|e| disk_error(&e))?.len();
        if len_bytes > STORED_BYTES_MAX {
            return Err(DiskError::TooLarge);
        }
        Ok(Some(Box::new(FilePages { file, len_bytes })))
    }
}

struct FilePages {
    file: File,
    len_bytes: u64,
}

impl PageSource for FilePages {
    fn len_bytes(&self) -> u64 {
        self.len_bytes
    }

    fn read_exact_at(&mut self, offset: u64, out: &mut [u8]) -> Result<(), DbError> {
        let end = u64::try_from(out.len())
            .ok()
            .and_then(|len| offset.checked_add(len));
        if end.is_none_or(|end| end > self.len_bytes) {
            return Err(DbError::Unreadable);
        }
        read_at(&self.file, offset, out).map_err(|_| DbError::Unreadable)
    }
}

#[cfg(unix)]
fn read_at(file: &File, offset: u64, out: &mut [u8]) -> std::io::Result<()> {
    std::os::unix::fs::FileExt::read_exact_at(file, out, offset)
}

#[cfg(windows)]
fn read_at(file: &File, offset: u64, out: &mut [u8]) -> std::io::Result<()> {
    let mut done = 0usize;
    // Bound: each turn reads at least one byte or returns; out.len() bytes end it.
    while done < out.len() {
        let at = offset + u64::try_from(done).map_err(|_| ErrorKind::InvalidInput)?;
        let read = std::os::windows::fs::FileExt::seek_read(file, &mut out[done..], at)?;
        if read == 0 {
            return Err(ErrorKind::UnexpectedEof.into());
        }
        done += read;
    }
    Ok(())
}

#[cfg(unix)]
fn write_at(file: &File, offset: u64, bytes: &[u8]) -> std::io::Result<()> {
    std::os::unix::fs::FileExt::write_all_at(file, bytes, offset)
}

#[cfg(windows)]
fn write_at(file: &File, offset: u64, bytes: &[u8]) -> std::io::Result<()> {
    let mut done = 0usize;
    // Bound: each turn writes at least one byte or returns; bytes.len() bytes end it.
    while done < bytes.len() {
        let at = offset + u64::try_from(done).map_err(|_| ErrorKind::InvalidInput)?;
        let wrote = std::os::windows::fs::FileExt::seek_write(file, &bytes[done..], at)?;
        if wrote == 0 {
            return Err(ErrorKind::WriteZero.into());
        }
        done += wrote;
    }
    Ok(())
}

#[cfg(not(target_vendor = "apple"))]
fn sync_file(file: &File) -> Result<(), DiskError> {
    file.sync_all().map_err(|e| disk_error(&e))
}

#[cfg(target_vendor = "apple")]
#[expect(
    clippy::unnecessary_wraps,
    reason = "std's sync on Apple is F_FULLFSYNC; the other systems' twin can fail"
)]
fn sync_file(_file: &File) -> Result<(), DiskError> {
    Ok(())
}

#[cfg(all(unix, not(target_vendor = "apple")))]
fn sync_dir(dir: &Path) -> Result<(), DiskError> {
    File::open(dir)
        .and_then(|opened| opened.sync_all())
        .map_err(|e| disk_error(&e))
}

#[cfg(any(not(unix), target_vendor = "apple"))]
#[expect(
    clippy::unnecessary_wraps,
    reason = "Windows has no handle to sync a directory through std, and std's sync on Apple is F_FULLFSYNC; the twin can fail"
)]
fn sync_dir(_dir: &Path) -> Result<(), DiskError> {
    Ok(())
}
