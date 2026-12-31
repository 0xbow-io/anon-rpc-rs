use std::sync::Arc;

use anon_rpc_nox::directory::{Directory, USABLE_S};
use poll_loop::Net;

use crate::bounds::{FAILED_EXITS_MAX, STORED_BYTES_MAX};
use crate::config::Dirs;

const DIRECTORY_KEY: &str = "directory";
const EXITS_KEY: &str = "failed-exits";
const ADDRESS_LEN: usize = 20;

#[derive(Clone)]
pub(crate) struct Storage {
    net: Arc<dyn Net>,
    dirs: Dirs,
}

pub(crate) struct Kept {
    pub directory: Option<Directory>,
    pub failed_exits: Vec<[u8; ADDRESS_LEN]>,
}

impl Storage {
    pub(crate) fn new(net: Arc<dyn Net>, dirs: Dirs) -> Storage {
        Storage { net, dirs }
    }

    async fn load(&self, cache: bool, key: &str) -> Option<Vec<u8>> {
        let dir = if cache {
            &self.dirs.cache_dir
        } else {
            &self.dirs.state_dir
        };
        let bytes = self.net.load(dir, key).await.ok().flatten()?;
        (bytes.len() <= STORED_BYTES_MAX).then_some(bytes)
    }

    pub(crate) async fn kept(self) -> Kept {
        let now_unix = self.net.unix_time_s();
        let directory = self
            .load(true, DIRECTORY_KEY)
            .await
            .and_then(|bytes| Directory::decode(&bytes))
            .filter(|directory| {
                directory.verified_unix <= now_unix
                    && now_unix - directory.verified_unix <= USABLE_S
            });
        let exits = self.load(false, EXITS_KEY).await.unwrap_or_default();
        let failed_exits = exits
            .as_chunks::<ADDRESS_LEN>()
            .0
            .iter()
            .take(FAILED_EXITS_MAX)
            .copied()
            .collect();
        Kept {
            directory,
            failed_exits,
        }
    }

    fn write(&self, cache: bool, key: &'static str, bytes: Vec<u8>) {
        let dir = if cache {
            self.dirs.cache_dir.clone()
        } else {
            self.dirs.state_dir.clone()
        };
        let net = Arc::clone(&self.net);
        let task = async move {
            let _ = net.store(&dir, key, bytes).await;
        };
        let _ = self.net.spawn(Box::pin(task));
    }

    pub(crate) fn save_directory(&self, directory: &Directory) {
        let mut bytes = Vec::new();
        directory.encode(&mut bytes);
        self.write(true, DIRECTORY_KEY, bytes);
    }

    pub(crate) fn save_failed_exits(&self, exits: &[[u8; ADDRESS_LEN]]) {
        let bytes = exits
            .iter()
            .take(FAILED_EXITS_MAX)
            .flatten()
            .copied()
            .collect();
        self.write(false, EXITS_KEY, bytes);
    }

    pub(crate) fn clear(&self) -> Vec<String> {
        self.write(true, DIRECTORY_KEY, Vec::new());
        self.write(false, EXITS_KEY, Vec::new());
        vec![
            self.dirs
                .cache_dir
                .join(DIRECTORY_KEY)
                .display()
                .to_string(),
            self.dirs.state_dir.join(EXITS_KEY).display().to_string(),
        ]
    }
}
