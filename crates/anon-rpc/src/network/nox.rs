use std::{
    path::PathBuf,
    pin::Pin,
    sync::Arc,
    task::{Context, Poll},
};

use anon_rpc_nox_native::{Config, Dirs, Event, Failure, Kind, Nox};
use poll_loop::{BoxFuture, ByteStream, Net};
use tls_stream::TlsConfig;

use super::{Events, Name, Network, NetworkError, SharedClient, Source, dirs, retire_current};
use crate::{Error, ErrorCode, body::Stream};

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct NoxConfig {
    pub state_dir: PathBuf,
    pub cache_dir: PathBuf,
    pub max_clients: usize,
}

impl Default for NoxConfig {
    fn default() -> NoxConfig {
        NoxConfig {
            state_dir: crate::paths::nox_state_dir(None),
            cache_dir: crate::paths::nox_cache_dir(None),
            max_clients: Config::default().clients_max,
        }
    }
}

impl Network for Nox {
    fn name(&self) -> Name {
        Name::Nox
    }

    fn isolated(&self) -> Arc<dyn Network> {
        Arc::new(Nox::isolated(self))
    }

    fn bootstrap(&self) -> BoxFuture<Result<(), NetworkError>> {
        let bootstrap = Nox::bootstrap(self);
        Box::pin(async move { bootstrap.await.map_err(|failure| nox_error(&failure)) })
    }

    fn bootstrap_events(&self) -> Events {
        Box::pin(Statuses(self.events()))
    }

    fn connect(
        &self,
        host: String,
        port: u16,
    ) -> BoxFuture<Result<Box<dyn ByteStream>, NetworkError>> {
        let connect = Nox::connect(self, &host, port);
        Box::pin(async move {
            let stream = connect.await.map_err(|failure| nox_error(&failure))?;
            Ok(Box::new(stream) as Box<dyn ByteStream>)
        })
    }

    fn boot_waiting(&self) -> BoxFuture<Option<NetworkError>> {
        let waiting = Nox::boot_waiting(self);
        Box::pin(async move { waiting.await.map(|failure| nox_error(&failure)) })
    }

    fn close(&self) -> BoxFuture<()> {
        Nox::close(self)
    }

    fn ended(&self) -> bool {
        Nox::ended(self)
    }
}

struct Statuses(anon_rpc_nox_native::Events);

impl Stream for Statuses {
    type Item = Result<String, NetworkError>;

    fn poll_next(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Option<Self::Item>> {
        // Bound: each turn takes one queued event, and the queue holds EVENTS_QUEUE_MAX.
        loop {
            match self.0.poll_next(cx) {
                Poll::Ready(Some(Event::Progress(status))) => return Poll::Ready(Some(Ok(status))),
                Poll::Ready(Some(Event::Blocked(failure))) => {
                    return Poll::Ready(Some(Err(nox_error(&failure))));
                }
                Poll::Ready(Some(Event::Ready | Event::Directory { .. })) => {}
                Poll::Ready(None) => return Poll::Ready(None),
                Poll::Pending => return Poll::Pending,
            }
        }
    }
}

pub fn nox_error(failure: &Failure) -> NetworkError {
    let code = match failure {
        Failure::Closed => ErrorCode::Closed,
        Failure::Full(_) => ErrorCode::QueueFull,
        Failure::NoDirectory => ErrorCode::PermissionDenied,
        Failure::ClientsOutOfRange => ErrorCode::Unsupported,
        Failure::Nox { kind, .. } => match kind {
            Kind::ClientLimit => ErrorCode::QueueFull,
            _ => ErrorCode::NetworkError,
        },
        Failure::Net(_) => ErrorCode::NetworkError,
    };
    NetworkError {
        kind: failure.nox_kind().map(str::to_owned),
        ..NetworkError::new(Name::Nox, code, failure.to_string())
    }
}

static CLIENTS: dirs::Clients<usize> = dirs::Clients::new(Name::Nox);

struct NoxSource {
    net: Arc<dyn Net>,
    tls: Arc<TlsConfig>,
    config: Config,
    dirs: Dirs,
    base: Option<Nox>,
}

impl Source for NoxSource {
    fn create(&mut self) -> Result<Arc<dyn Network>, NetworkError> {
        let nox = Nox::start(
            Arc::clone(&self.net),
            Arc::clone(&self.tls),
            self.config,
            self.dirs.clone(),
        )
        .map_err(|failure| nox_error(&failure))?;
        self.base = Some(nox.clone());
        Ok(Arc::new(nox))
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

    fn obsolete(&mut self) {}
}

pub(crate) fn client(
    net: &Arc<dyn Net>,
    tls: &Arc<TlsConfig>,
    config: NoxConfig,
) -> Result<(SharedClient, Vec<String>), Error> {
    let settings = Config {
        clients_max: config.max_clients,
        ..Config::default()
    };
    let dirs = dirs::Dirs {
        state_dir: config.state_dir,
        cache_dir: config.cache_dir,
    };
    let shared = dirs::shared(&CLIENTS, dirs, config.max_clients, |dirs| {
        let source = NoxSource {
            net: Arc::clone(net),
            tls: Arc::clone(tls),
            config: settings,
            dirs: Dirs {
                state_dir: dirs.state_dir,
                cache_dir: dirs.cache_dir,
            },
            base: None,
        };
        SharedClient::spawned(Name::Nox, source, &**net)
    })?;
    Ok((shared, Vec::new()))
}

#[cfg(feature = "test-route")]
pub fn same_nox_client(first: NoxConfig, second: NoxConfig) -> Result<bool, Error> {
    let net = super::vector_net()?;
    let tls = TlsConfig::mozilla()
        .map_err(|_| Error::new(ErrorCode::InternalError, "cannot load the TLS roots"))?;
    let (first, _) = client(&net, &tls, first)?;
    let (second, _) = client(&net, &tls, second)?;
    Ok(Arc::ptr_eq(&first.mailbox, &second.mailbox))
}
