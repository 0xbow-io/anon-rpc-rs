use std::{
    ffi::OsString,
    path::{Path, PathBuf},
    pin::Pin,
    sync::Arc,
    task::{Context, Poll},
};

use anon_rpc_tor_native::{Config, Dirs, Event, Failure};
use poll_loop::{BoxFuture, ByteStream, Net};

use super::{
    Events, Name, Network, NetworkError, Notes, SharedClient, Source, registry::Registry,
    retire_current,
};
use crate::{Error, ErrorCode, LogEntry, body::Stream};

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TorConfig {
    pub state_dir: PathBuf,
    pub cache_dir: PathBuf,
}

impl Default for TorConfig {
    fn default() -> TorConfig {
        TorConfig {
            state_dir: crate::paths::tor_state_dir(None),
            cache_dir: crate::paths::tor_cache_dir(None),
        }
    }
}

impl Network for anon_rpc_tor_native::Tor {
    fn name(&self) -> Name {
        Name::Tor
    }

    fn isolated(&self) -> Arc<dyn Network> {
        Arc::new(anon_rpc_tor_native::Tor::isolated(self))
    }

    fn bootstrap(&self) -> BoxFuture<Result<(), NetworkError>> {
        let bootstrap = anon_rpc_tor_native::Tor::bootstrap(self);
        Box::pin(async move { bootstrap.await.map_err(|failure| tor_error(&failure)) })
    }

    fn bootstrap_events(&self) -> Events {
        Box::pin(Statuses(self.events()))
    }

    fn connect(
        &self,
        host: String,
        port: u16,
    ) -> BoxFuture<Result<Box<dyn ByteStream>, NetworkError>> {
        let connect = anon_rpc_tor_native::Tor::connect(self, &host, port);
        Box::pin(async move {
            let stream = connect.await.map_err(|failure| tor_error(&failure))?;
            Ok(Box::new(stream) as Box<dyn ByteStream>)
        })
    }

    fn boot_waiting(&self) -> BoxFuture<Option<NetworkError>> {
        let waiting = anon_rpc_tor_native::Tor::boot_waiting(self);
        Box::pin(async move { waiting.await.map(|failure| tor_error(&failure)) })
    }

    fn notes(&self) -> Notes {
        Box::pin(Spans(self.events()))
    }

    fn close(&self) -> BoxFuture<()> {
        anon_rpc_tor_native::Tor::close(self)
    }

    fn ended(&self) -> bool {
        anon_rpc_tor_native::Tor::ended(self)
    }
}

struct Statuses(anon_rpc_tor_native::Events);

impl Stream for Statuses {
    type Item = Result<String, NetworkError>;

    fn poll_next(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Option<Self::Item>> {
        // Bound: each turn takes one queued event, and the queue holds EVENTS_QUEUE_MAX.
        loop {
            match self.0.poll_next(cx) {
                Poll::Ready(Some(Event::Progress(status))) => return Poll::Ready(Some(Ok(status))),
                Poll::Ready(Some(Event::Blocked(failure))) => {
                    return Poll::Ready(Some(Err(tor_error(&failure))));
                }
                Poll::Ready(Some(Event::Ready | Event::Span(_))) => {}
                Poll::Ready(None) => return Poll::Ready(None),
                Poll::Pending => return Poll::Pending,
            }
        }
    }
}

struct Spans(anon_rpc_tor_native::Events);

impl Stream for Spans {
    type Item = LogEntry;

    fn poll_next(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Option<Self::Item>> {
        // Bound: each turn takes one queued event, and the queue holds EVENTS_QUEUE_MAX.
        loop {
            match self.0.poll_next(cx) {
                Poll::Ready(Some(Event::Span(span))) => {
                    let name = format!("tor.{}.{}", span.component, span.event);
                    return Poll::Ready(Some(LogEntry::span_with(
                        name,
                        span.elapsed_ms,
                        &span.detail,
                    )));
                }
                Poll::Ready(Some(Event::Progress(_) | Event::Ready | Event::Blocked(_))) => {}
                Poll::Ready(None) => return Poll::Ready(None),
                Poll::Pending => return Poll::Pending,
            }
        }
    }
}

pub fn tor_error(failure: &Failure) -> NetworkError {
    let code = match failure {
        Failure::Closed => ErrorCode::Closed,
        Failure::Full(_) => ErrorCode::QueueFull,
        Failure::NoDirectory => ErrorCode::PermissionDenied,
        Failure::Tor { .. } if failure.is_storage() => ErrorCode::PermissionDenied,
        Failure::Tor { .. } | Failure::Net(_) => ErrorCode::NetworkError,
    };
    NetworkError {
        network: Name::Tor,
        code,
        message: failure.to_string(),
        obsolete: failure.is_obsolete(),
        kind: failure.tor_kind().map(str::to_owned),
    }
}

#[cfg(feature = "test-route")]
pub fn failure_error(failure: &Failure) -> Error {
    super::classify(tor_error(failure))
}

static CLIENTS: Registry<TorConfig, Identity> = Registry::new(Name::Tor);

type Identity = [(u64, u64); 2];

#[cfg(unix)]
fn identity(config: &TorConfig) -> Option<Identity> {
    use std::os::unix::fs::MetadataExt;
    let of = |dir: &Path| {
        std::fs::metadata(dir)
            .ok()
            .filter(std::fs::Metadata::is_dir)
            .map(|found| (found.dev(), found.ino()))
    };
    Some([of(&config.state_dir)?, of(&config.cache_dir)?])
}

#[cfg(not(unix))]
fn identity(_config: &TorConfig) -> Option<Identity> {
    None
}

impl TorConfig {
    fn key(&self) -> TorConfig {
        TorConfig {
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

struct NativeSource {
    net: Arc<dyn Net>,
    dirs: Dirs,
    base: Option<anon_rpc_tor_native::Tor>,
}

impl Source for NativeSource {
    fn create(&mut self) -> Result<Arc<dyn Network>, NetworkError> {
        if CLIENTS.is_obsolete() {
            return Err(super::obsolete_network_error(Name::Tor));
        }
        let tor = anon_rpc_tor_native::Tor::start(
            self.net.clone(),
            Config::tor_network(),
            self.dirs.clone(),
        )
        .map_err(|failure| tor_error(&failure))?;
        self.base = Some(tor.clone());
        Ok(Arc::new(tor))
    }

    fn recover(
        &mut self,
        _current: &mut Option<Arc<dyn Network>>,
    ) -> BoxFuture<Option<Vec<String>>> {
        match &self.base {
            Some(base) => base.recover(),
            None => Box::pin(std::future::ready(None)),
        }
    }

    fn retire(&mut self, current: &mut Option<Arc<dyn Network>>) -> BoxFuture<()> {
        self.base = None;
        retire_current(current)
    }

    fn obsolete(&mut self) {
        CLIENTS.obsolete();
    }
}

pub(crate) fn client(
    net: &Arc<dyn Net>,
    config: TorConfig,
) -> Result<(SharedClient, Vec<String>), Error> {
    crate::paths::check([config.state_dir.as_path(), config.cache_dir.as_path()])?;
    let named = identity(&config);
    if let Some(found) = named.as_ref()
        && let Some(shared) = CLIENTS.aliased(found, identity)?
    {
        return Ok((shared, Vec::new()));
    }
    let shared = CLIENTS.client(config.key(), named, || {
        let source = NativeSource {
            net: net.clone(),
            dirs: Dirs {
                state_dir: config.state_dir,
                cache_dir: config.cache_dir,
            },
            base: None,
        };
        SharedClient::spawned(Name::Tor, source, &**net)
    })?;
    Ok((shared, Vec::new()))
}

#[cfg(feature = "test-route")]
pub fn same_tor_client(first: TorConfig, second: TorConfig) -> Result<bool, Error> {
    let config = poll_loop::RuntimeConfig {
        name: "anon-rpc-client-vectors".to_owned(),
        storage_dir: None,
    };
    let runtime = poll_loop::Runtime::start(config)
        .map_err(|_| Error::new(ErrorCode::InternalError, "cannot start a network thread"))?;
    let net: Arc<dyn Net> = Arc::new(runtime);
    let (first, _) = client(&net, first)?;
    let (second, _) = client(&net, second)?;
    Ok(Arc::ptr_eq(&first.mailbox, &second.mailbox))
}
