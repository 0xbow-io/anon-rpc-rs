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

use super::{ClientCommand, Name, SharedClient};
use crate::{Error, ErrorCode};

pub(crate) const CLIENT_KEYS_MAX: usize = 64;

pub(crate) struct Registry<K, A = ()> {
    name: Name,
    table: Mutex<Table<K, A>>,
}

struct Table<K, A> {
    clients: BTreeMap<K, Weak<mpsc::Sender<ClientCommand>>>,
    aliases: BTreeMap<A, K>,
    obsolete: bool,
}

impl<K: Ord, A> Table<K, A> {
    fn live(&self, key: &K) -> Option<Arc<mpsc::Sender<ClientCommand>>> {
        self.clients
            .get(key)
            .and_then(Weak::upgrade)
            .filter(|mailbox| open(mailbox) || sim_canary!("registry-hands-out-an-ended-actor"))
            .filter(|_| !sim_canary!("registry-ignores-a-live-client"))
    }
}

fn open(mailbox: &mpsc::Sender<ClientCommand>) -> bool {
    !matches!(mailbox.try_send(&mut None), Poll::Ready(Err(_)))
}

impl<K: Ord + Clone, A: Ord> Registry<K, A> {
    pub(crate) const fn new(name: Name) -> Registry<K, A> {
        Registry {
            name,
            table: Mutex::new(Table {
                clients: BTreeMap::new(),
                aliases: BTreeMap::new(),
                obsolete: false,
            }),
        }
    }

    pub(crate) fn aliased(
        &self,
        alias: &A,
        identity: impl FnOnce(&K) -> Option<A>,
    ) -> Result<Option<SharedClient>, Error> {
        let table = self.table.lock().unwrap_or_else(PoisonError::into_inner);
        if table.obsolete && !sim_canary!("registry-forgets-the-obsolete-version") {
            return Err(self.name.obsolete());
        }
        let Some(key) = table.aliases.get(alias).cloned() else {
            return Ok(None);
        };
        let Some(mailbox) = table.live(&key) else {
            return Ok(None);
        };
        drop(table);
        if identity(&key).as_ref() == Some(alias) || sim_canary!("registry-trusts-a-stale-alias") {
            return Ok(Some(self.shared(mailbox)));
        }
        let mut table = self.table.lock().unwrap_or_else(PoisonError::into_inner);
        if table.aliases.get(alias) == Some(&key) {
            table.aliases.remove(alias);
        }
        Ok(None)
    }

    fn shared(&self, mailbox: Arc<mpsc::Sender<ClientCommand>>) -> SharedClient {
        SharedClient {
            name: self.name,
            mailbox,
        }
    }

    #[cfg(any(feature = "tor", feature = "test-route"))]
    pub(crate) fn is_obsolete(&self) -> bool {
        self.table
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .obsolete
    }

    #[cfg(any(feature = "tor", feature = "test-route"))]
    pub(crate) fn obsolete(&self) {
        self.table
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .obsolete = true;
    }

    pub(crate) fn client(
        &self,
        key: K,
        alias: Option<A>,
        start: impl FnOnce() -> Result<SharedClient, Error>,
    ) -> Result<SharedClient, Error> {
        let mut table = self.table.lock().unwrap_or_else(PoisonError::into_inner);
        if table.obsolete && !sim_canary!("registry-forgets-the-obsolete-version") {
            return Err(self.name.obsolete());
        }
        if let Some(mailbox) = table.live(&key) {
            if let Some(alias) = alias {
                table.remember(alias, key);
            }
            return Ok(self.shared(mailbox));
        }
        table
            .clients
            .retain(|_, client| client.upgrade().is_some_and(|mailbox| open(&mailbox)));
        if table.clients.len() >= CLIENT_KEYS_MAX && !table.clients.contains_key(&key) {
            return Err(Error::new(
                ErrorCode::QueueFull,
                format!(
                    "too many pairs of {} directories are in use in this process",
                    self.name.label()
                ),
            ));
        }
        let client = start()?;
        table
            .clients
            .insert(key.clone(), Arc::downgrade(&client.mailbox));
        if let Some(alias) = alias {
            table.remember(alias, key);
        }
        Ok(client)
    }
}

impl<K: Ord, A: Ord> Table<K, A> {
    fn remember(&mut self, alias: A, key: K) {
        if self.aliases.len() >= CLIENT_KEYS_MAX && !self.aliases.contains_key(&alias) {
            let clients = &self.clients;
            self.aliases.retain(|_, key| clients.contains_key(key));
        }
        if self.aliases.len() < CLIENT_KEYS_MAX || self.aliases.contains_key(&alias) {
            self.aliases.insert(alias, key);
        }
    }
}
