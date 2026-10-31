//! Worker storage (§11): SQLite under the storage directory, one namespace
//! per specifier address or bundle hash.

use std::{
    path::PathBuf,
    sync::{Arc, Mutex},
    time::Duration,
};

use rusqlite::{Connection, OptionalExtension as _, params};

use crate::{Error, ErrorCode};

/// The most keys one `list` page returns.
const PAGE: usize = 256;

/// One worker's namespace, opened on first use.
pub(crate) struct Storage {
    path: PathBuf,
    namespace: String,
    connection: Mutex<Option<Connection>>,
}

/// One page of keys, and whether more follow.
pub(crate) struct Page {
    pub(crate) keys: Vec<String>,
    pub(crate) more: bool,
}

fn failure(error: impl std::fmt::Display) -> Error {
    Error::new(ErrorCode::InternalError, format!("storage: {error}"))
}

impl Storage {
    pub(crate) fn new(dir: PathBuf, namespace: String) -> Arc<Self> {
        Arc::new(Self {
            path: dir.join("storage.sqlite3"),
            namespace,
            connection: Mutex::new(None),
        })
    }

    /// Run `operation` on the namespace's connection, off the async runtime.
    pub(crate) async fn run<T, F>(self: &Arc<Self>, operation: F) -> Result<T, Error>
    where
        T: Send + 'static,
        F: FnOnce(&Connection, &str) -> rusqlite::Result<T> + Send + 'static,
    {
        let storage = self.clone();
        tokio::task::spawn_blocking(move || {
            let mut connection = storage.connection.lock().expect("storage lock");
            if connection.is_none() {
                *connection = Some(storage.open()?);
            }
            let connection = connection.as_ref().expect("opened above");
            operation(connection, &storage.namespace).map_err(failure)
        })
        .await
        .map_err(failure)?
    }

    fn open(&self) -> Result<Connection, Error> {
        if let Some(dir) = self.path.parent() {
            std::fs::create_dir_all(dir).map_err(|e| {
                Error::new(
                    ErrorCode::PermissionDenied,
                    format!("storage directory: {e}"),
                )
            })?;
        }
        let connection = Connection::open(&self.path).map_err(failure)?;
        connection
            .busy_timeout(Duration::from_secs(5))
            .map_err(failure)?;
        connection
            .execute_batch(
                "CREATE TABLE IF NOT EXISTS entries (
                     namespace TEXT NOT NULL,
                     key TEXT NOT NULL,
                     value BLOB NOT NULL,
                     PRIMARY KEY (namespace, key)
                 ) WITHOUT ROWID;",
            )
            .map_err(failure)?;
        Ok(connection)
    }

    pub(crate) async fn get(self: &Arc<Self>, key: String) -> Result<Option<Vec<u8>>, Error> {
        self.run(move |db, namespace| {
            db.query_row(
                "SELECT value FROM entries WHERE namespace = ?1 AND key = ?2",
                params![namespace, key],
                |row| row.get(0),
            )
            .optional()
        })
        .await
    }

    pub(crate) async fn set(self: &Arc<Self>, key: String, value: Vec<u8>) -> Result<(), Error> {
        self.run(move |db, namespace| {
            db.execute(
                "INSERT INTO entries (namespace, key, value) VALUES (?1, ?2, ?3)
                 ON CONFLICT (namespace, key) DO UPDATE SET value = excluded.value",
                params![namespace, key, value],
            )
            .map(drop)
        })
        .await
    }

    pub(crate) async fn delete(self: &Arc<Self>, key: String) -> Result<(), Error> {
        self.run(move |db, namespace| {
            db.execute(
                "DELETE FROM entries WHERE namespace = ?1 AND key = ?2",
                params![namespace, key],
            )
            .map(drop)
        })
        .await
    }

    pub(crate) async fn has(self: &Arc<Self>, key: String) -> Result<bool, Error> {
        self.run(move |db, namespace| {
            db.query_row(
                "SELECT EXISTS (SELECT 1 FROM entries WHERE namespace = ?1 AND key = ?2)",
                params![namespace, key],
                |row| row.get(0),
            )
        })
        .await
    }

    /// The keys after `after` that start with `prefix`, in key order.
    pub(crate) async fn list(
        self: &Arc<Self>,
        prefix: String,
        after: Option<String>,
    ) -> Result<Page, Error> {
        self.run(move |db, namespace| {
            let mut statement = db.prepare(
                "SELECT key FROM entries
                 WHERE namespace = ?1 AND substr(CAST(key AS BLOB), 1, length(CAST(?2 AS BLOB))) = CAST(?2 AS BLOB)
                   AND (?3 IS NULL OR key > ?3)
                 ORDER BY key LIMIT ?4",
            )?;
            let mut keys = statement
                .query_map(params![namespace, prefix, after, PAGE as i64 + 1], |row| {
                    row.get(0)
                })?
                .collect::<rusqlite::Result<Vec<String>>>()?;
            let more = keys.len() > PAGE;
            keys.truncate(PAGE);
            Ok(Page { keys, more })
        })
        .await
    }

    /// Remove the keys that start with `prefix`, and no others.
    pub(crate) async fn clear(self: &Arc<Self>, prefix: String) -> Result<(), Error> {
        self.run(move |db, namespace| {
            db.execute(
                // As blobs: SQLite's length() of text stops at a NUL.
                "DELETE FROM entries
                 WHERE namespace = ?1 AND substr(CAST(key AS BLOB), 1, length(CAST(?2 AS BLOB))) = CAST(?2 AS BLOB)",
                params![namespace, prefix],
            )
            .map(drop)
        })
        .await
    }
}
