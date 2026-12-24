#![expect(
    clippy::disallowed_types,
    reason = "the registry is the one place where workers that hosts start on their own threads, with no network loop in common, find the client for their directories; the client's state stays with its actor"
)]

use std::{
    collections::BTreeMap,
    sync::{Arc, Mutex, PoisonError, Weak},
    task::Poll,
};

use channel::mpsc;

use super::{ClientCommand, SharedClient, obsolete_error};
use crate::{Error, ErrorCode};

pub(crate) const CLIENT_KEYS_MAX: usize = 64;

pub(crate) struct Registry<K>(Mutex<Table<K>>);

struct Table<K> {
    clients: BTreeMap<K, Weak<mpsc::Sender<ClientCommand>>>,
    obsolete: bool,
}

fn open(mailbox: &mpsc::Sender<ClientCommand>) -> bool {
    !matches!(mailbox.try_send(&mut None), Poll::Ready(Err(_)))
}

impl<K: Ord> Registry<K> {
    pub(crate) const fn new() -> Registry<K> {
        Registry(Mutex::new(Table {
            clients: BTreeMap::new(),
            obsolete: false,
        }))
    }

    pub(crate) fn is_obsolete(&self) -> bool {
        self.0
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .obsolete
    }

    pub(crate) fn obsolete(&self) {
        self.0
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .obsolete = true;
    }

    pub(crate) fn client(
        &self,
        key: K,
        start: impl FnOnce() -> Result<SharedClient, Error>,
    ) -> Result<SharedClient, Error> {
        let mut table = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        if table.obsolete && !sim_canary!("registry-forgets-the-obsolete-version") {
            return Err(obsolete_error());
        }
        let live = table
            .clients
            .get(&key)
            .and_then(Weak::upgrade)
            .filter(|mailbox| open(mailbox) || sim_canary!("registry-hands-out-an-ended-actor"));
        if let Some(mailbox) = live
            && !sim_canary!("registry-ignores-a-live-client")
        {
            return Ok(SharedClient { mailbox });
        }
        table
            .clients
            .retain(|_, client| client.upgrade().is_some_and(|mailbox| open(&mailbox)));
        if table.clients.len() >= CLIENT_KEYS_MAX && !table.clients.contains_key(&key) {
            return Err(Error::new(
                ErrorCode::QueueFull,
                "too many pairs of Tor directories are in use in this process",
            ));
        }
        let client = start()?;
        table.clients.insert(key, Arc::downgrade(&client.mailbox));
        Ok(client)
    }
}
