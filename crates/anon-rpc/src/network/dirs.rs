use std::{
    ffi::OsString,
    path::{Path, PathBuf},
};

use super::{SharedClient, registry::Registry};
use crate::Error;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Dirs {
    pub(super) state_dir: PathBuf,
    pub(super) cache_dir: PathBuf,
}

pub(super) type Identity = [(u64, u64); 2];

pub(super) type Clients<S = ()> = Registry<(Dirs, S), (Identity, S)>;

pub(super) fn shared<S: Copy + Ord>(
    clients: &Clients<S>,
    dirs: Dirs,
    settings: S,
    start: impl FnOnce(Dirs) -> Result<SharedClient, Error>,
) -> Result<SharedClient, Error> {
    crate::paths::check([dirs.state_dir.as_path(), dirs.cache_dir.as_path()])?;
    let named = |(dirs, settings): &(Dirs, S)| Some((identity(dirs)?, *settings));
    let key = (dirs.key(), settings);
    let alias = identity(&dirs).map(|found| (found, settings));
    if let Some(found) = &alias
        && let Some(shared) = clients.aliased(found, named)?
    {
        return Ok(shared);
    }
    clients.client(key, alias, || start(dirs))
}

#[cfg(unix)]
fn identity(dirs: &Dirs) -> Option<Identity> {
    use std::os::unix::fs::MetadataExt;
    let of = |dir: &Path| {
        std::fs::metadata(dir)
            .ok()
            .filter(std::fs::Metadata::is_dir)
            .map(|found| (found.dev(), found.ino()))
    };
    Some([of(&dirs.state_dir)?, of(&dirs.cache_dir)?])
}

#[cfg(not(unix))]
fn identity(_dirs: &Dirs) -> Option<Identity> {
    None
}

impl Dirs {
    fn key(&self) -> Dirs {
        Dirs {
            state_dir: canonical(&self.state_dir),
            cache_dir: canonical(&self.cache_dir),
        }
    }
}

fn canonical(dir: &Path) -> PathBuf {
    let absolute = std::path::absolute(dir).unwrap_or_else(|_| dir.to_path_buf());
    let mut missing = Vec::new();
    // Bound: each turn moves one component up the path, which has finitely many.
    for found in absolute.ancestors() {
        if let Ok(resolved) = found.canonicalize() {
            return lexical(resolved, missing.iter().rev());
        }
        if let Some(name) = found.file_name() {
            missing.push(name.to_owned());
        } else if found.parent().is_some() {
            missing.push(OsString::from(".."));
        }
    }
    absolute
}

fn lexical<'a>(mut path: PathBuf, rest: impl Iterator<Item = &'a OsString>) -> PathBuf {
    for name in rest {
        if name == ".." {
            path.pop();
        } else {
            path.push(name);
        }
    }
    path
}
