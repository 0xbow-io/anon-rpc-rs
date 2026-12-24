#![expect(
    clippy::disallowed_types,
    reason = "the registry is the one place where workers that hosts start on their own threads, with no network loop in common, find the client for their directories; the client's state stays with its actor"
)]

use std::{
    collections::BTreeMap,
    sync::{Arc, Mutex, PoisonError, Weak},
};

use channel::mpsc;

use super::{ClientCommand, SharedClient};
use crate::{Error, ErrorCode};

pub(crate) const CLIENT_KEYS_MAX: usize = 64;

pub(crate) struct Registry<K>(Mutex<BTreeMap<K, Weak<mpsc::Sender<ClientCommand>>>>);

impl<K: Ord> Registry<K> {
    pub(crate) const fn new() -> Registry<K> {
        Registry(Mutex::new(BTreeMap::new()))
    }

    pub(crate) fn client(
        &self,
        key: K,
        start: impl FnOnce() -> Result<SharedClient, Error>,
    ) -> Result<SharedClient, Error> {
        let mut clients = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        let live = clients.get(&key).and_then(Weak::upgrade);
        if let Some(mailbox) = live
            && !sim_canary!("registry-ignores-a-live-client")
        {
            return Ok(SharedClient { mailbox });
        }
        clients.retain(|_, client| client.strong_count() > 0);
        if clients.len() >= CLIENT_KEYS_MAX && !clients.contains_key(&key) {
            return Err(Error::new(
                ErrorCode::QueueFull,
                "too many pairs of Tor directories are in use in this process",
            ));
        }
        let client = start()?;
        clients.insert(key, Arc::downgrade(&client.mailbox));
        Ok(client)
    }
}
