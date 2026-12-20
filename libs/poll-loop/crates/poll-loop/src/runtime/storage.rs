use std::fmt::Write as _;
use std::fs::{self, File};
use std::io::{ErrorKind, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use super::{Shared, helpers, shared};
use crate::bounds::STORED_BYTES_MAX;
use crate::key;
use crate::seam::{Bound, NetError};

const SUFFIX_BYTES: usize = 8;

pub(super) async fn load(shared: Arc<Shared>, key: String) -> Result<Option<Vec<u8>>, NetError> {
    key::check(&key)?;
    let Some(dir) = shared.storage_dir.clone() else {
        return Ok(None);
    };
    helpers::run(&shared, move || read(&dir.join(key))).await
}

pub(super) async fn store(
    shared: Arc<Shared>,
    key: String,
    bytes: Vec<u8>,
) -> Result<(), NetError> {
    key::check(&key)?;
    if u64::try_from(bytes.len()).map_or(true, |length| length > STORED_BYTES_MAX) {
        return Err(NetError::Full(Bound::StoredBytes));
    }
    let Some(dir) = shared.storage_dir.clone() else {
        return Ok(());
    };
    helpers::run(&shared, move || write(&dir, &key, &bytes)).await
}

fn storage_error(error: &std::io::Error) -> NetError {
    NetError::Storage(error.kind())
}

fn read(path: &Path) -> Result<Option<Vec<u8>>, NetError> {
    let file = match File::open(path) {
        Ok(file) => file,
        Err(error) if error.kind() == ErrorKind::NotFound => return Ok(None),
        Err(error) => return Err(storage_error(&error)),
    };
    let length = file
        .metadata()
        .map_err(|error| storage_error(&error))?
        .len();
    if length > STORED_BYTES_MAX {
        return Err(NetError::Full(Bound::StoredBytes));
    }
    let mut bytes = Vec::new();
    file.take(STORED_BYTES_MAX + 1)
        .read_to_end(&mut bytes)
        .map_err(|error| storage_error(&error))?;
    if u64::try_from(bytes.len()).map_or(true, |read| read > STORED_BYTES_MAX) {
        return Err(NetError::Full(Bound::StoredBytes));
    }
    Ok(Some(bytes))
}

fn write(dir: &Path, key: &str, bytes: &[u8]) -> Result<(), NetError> {
    fs::create_dir_all(dir).map_err(|error| storage_error(&error))?;
    let staging = staging_path(dir, key)?;
    let written = File::create_new(&staging).and_then(|mut file| {
        file.write_all(bytes)?;
        file.sync_all()
    });
    let renamed = written.and_then(|()| fs::rename(&staging, dir.join(key)));
    if let Err(error) = renamed {
        drop(fs::remove_file(&staging));
        return Err(storage_error(&error));
    }
    sync_dir(dir)
}

#[cfg(unix)]
fn sync_dir(dir: &Path) -> Result<(), NetError> {
    File::open(dir)
        .and_then(|opened| opened.sync_all())
        .map_err(|error| storage_error(&error))
}

#[cfg(not(unix))]
#[expect(
    clippy::unnecessary_wraps,
    reason = "Windows has no handle to sync a directory through std; the unix twin can fail"
)]
fn sync_dir(_dir: &Path) -> Result<(), NetError> {
    Ok(())
}

fn staging_path(dir: &Path, key: &str) -> Result<PathBuf, NetError> {
    let mut suffix = [0_u8; SUFFIX_BYTES];
    shared::fill_entropy(&mut suffix)?;
    let mut hex = String::new();
    for byte in suffix {
        write!(hex, "{byte:02x}").map_err(|_| NetError::Storage(ErrorKind::Other))?;
    }
    Ok(dir.join(format!(".{key}.{hex}.staged")))
}
