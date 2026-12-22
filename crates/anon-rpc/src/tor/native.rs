use std::{
    path::PathBuf,
    pin::Pin,
    sync::Arc,
    task::{Context, Poll},
};

use anon_rpc_tor_native::{Config, Dirs, Event, Failure};
use poll_loop::{BoxFuture, ByteStream, Net};

use super::{Events, Notes, SharedClient, Source, Tor, TorError};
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

impl Tor for anon_rpc_tor_native::Tor {
    fn isolated(&self) -> Arc<dyn Tor> {
        Arc::new(anon_rpc_tor_native::Tor::isolated(self))
    }

    fn bootstrap(&self) -> BoxFuture<Result<(), TorError>> {
        let bootstrap = anon_rpc_tor_native::Tor::bootstrap(self);
        Box::pin(async move { bootstrap.await.map_err(|failure| tor_error(&failure)) })
    }

    fn bootstrap_events(&self) -> Events {
        Box::pin(Statuses(self.events()))
    }

    fn connect(&self, host: String, port: u16) -> BoxFuture<Result<Box<dyn ByteStream>, TorError>> {
        let connect = anon_rpc_tor_native::Tor::connect(self, &host, port);
        Box::pin(async move {
            let stream = connect.await.map_err(|failure| tor_error(&failure))?;
            Ok(Box::new(stream) as Box<dyn ByteStream>)
        })
    }

    fn boot_waiting(&self) -> BoxFuture<Option<TorError>> {
        let waiting = anon_rpc_tor_native::Tor::boot_waiting(self);
        Box::pin(async move { waiting.await.map(|failure| tor_error(&failure)) })
    }

    fn notes(&self) -> Notes {
        Box::pin(Spans(self.events()))
    }
}

struct Statuses(anon_rpc_tor_native::Events);

impl Stream for Statuses {
    type Item = Result<String, TorError>;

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

pub fn tor_error(failure: &Failure) -> TorError {
    let code = match failure {
        Failure::Closed => ErrorCode::Closed,
        Failure::Full(_) => ErrorCode::QueueFull,
        Failure::NoDirectory => ErrorCode::PermissionDenied,
        Failure::Tor { .. } if failure.is_storage() => ErrorCode::PermissionDenied,
        Failure::Tor { .. } | Failure::Net(_) => ErrorCode::NetworkError,
    };
    TorError {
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

struct NativeSource {
    net: Arc<dyn Net>,
    dirs: Dirs,
    base: Option<anon_rpc_tor_native::Tor>,
}

impl Source for NativeSource {
    fn create(&mut self) -> Result<Arc<dyn Tor>, TorError> {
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
        poisoned: Arc<dyn Tor>,
        current: &mut Option<Arc<dyn Tor>>,
    ) -> BoxFuture<Option<Vec<String>>> {
        let stale = current
            .as_ref()
            .is_some_and(|tor| !Arc::ptr_eq(tor, &poisoned));
        match (&self.base, stale) {
            (_, true) => Box::pin(std::future::ready(Some(Vec::new()))),
            (Some(base), false) => base.recover(),
            (None, false) => Box::pin(std::future::ready(None)),
        }
    }

    fn obsolete(&mut self) {}
}

pub(crate) fn client(
    net: &Arc<dyn Net>,
    config: TorConfig,
) -> Result<(SharedClient, Vec<String>), Error> {
    crate::paths::check([config.state_dir.as_path(), config.cache_dir.as_path()])?;
    let mut source = NativeSource {
        net: net.clone(),
        dirs: Dirs {
            state_dir: config.state_dir,
            cache_dir: config.cache_dir,
        },
        base: None,
    };
    let tor = source.create().map_err(super::classify)?;
    let (client, actor) = SharedClient::actor(Some(tor), source);
    net.spawn(actor)
        .map_err(|_| Error::new(ErrorCode::QueueFull, "the network loop is full"))?;
    Ok((client, Vec::new()))
}
