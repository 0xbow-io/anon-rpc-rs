use std::{
    path::PathBuf,
    pin::Pin,
    sync::Arc,
    task::{Context, Poll},
};

use anon_rpc_nym_native::{Config, Cover, Dirs, Event, Failure, Kind, Nym};
use poll_loop::{BoxFuture, ByteStream, Net};
use tls_stream::TlsConfig;

use super::{Events, Name, Network, NetworkError, SharedClient, Source, dirs, retire_current};
use crate::{Error, ErrorCode, body::Stream};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum NymCover {
    #[default]
    Full,
    Reduced,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct NymConfig {
    pub state_dir: PathBuf,
    pub cache_dir: PathBuf,
    pub max_clients: usize,
    pub cover: NymCover,
}

impl Default for NymConfig {
    fn default() -> NymConfig {
        NymConfig {
            state_dir: crate::paths::nym_state_dir(None),
            cache_dir: crate::paths::nym_cache_dir(None),
            max_clients: Config::default().clients_max,
            cover: NymCover::Full,
        }
    }
}

impl Network for Nym {
    fn name(&self) -> Name {
        Name::Nym
    }

    fn isolated(&self) -> Arc<dyn Network> {
        Arc::new(Nym::isolated(self))
    }

    fn bootstrap(&self) -> BoxFuture<Result<(), NetworkError>> {
        let bootstrap = Nym::bootstrap(self);
        Box::pin(async move { bootstrap.await.map_err(|failure| nym_error(&failure)) })
    }

    fn bootstrap_events(&self) -> Events {
        Box::pin(Statuses(self.events()))
    }

    fn connect(
        &self,
        host: String,
        port: u16,
    ) -> BoxFuture<Result<Box<dyn ByteStream>, NetworkError>> {
        let connect = Nym::connect(self, &host, port);
        Box::pin(async move {
            let stream = connect.await.map_err(|failure| nym_error(&failure))?;
            Ok(Box::new(stream) as Box<dyn ByteStream>)
        })
    }

    fn expect(&self, host: &str) {
        Nym::expect(self, host);
    }

    fn boot_waiting(&self) -> BoxFuture<Option<NetworkError>> {
        let waiting = Nym::boot_waiting(self);
        Box::pin(async move { waiting.await.map(|failure| nym_error(&failure)) })
    }

    fn close(&self) -> BoxFuture<()> {
        Nym::close(self)
    }

    fn ended(&self) -> bool {
        Nym::ended(self)
    }
}

struct Statuses(anon_rpc_nym_native::Events);

impl Stream for Statuses {
    type Item = Result<String, NetworkError>;

    fn poll_next(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Option<Self::Item>> {
        // Bound: each turn takes one queued event, and the queue holds EVENTS_QUEUE_MAX.
        loop {
            match self.0.poll_next(cx) {
                Poll::Ready(Some(Event::Progress(status))) => return Poll::Ready(Some(Ok(status))),
                Poll::Ready(Some(Event::Blocked(failure))) => {
                    return Poll::Ready(Some(Err(nym_error(&failure))));
                }
                Poll::Ready(Some(Event::Ready)) => {}
                Poll::Ready(None) => return Poll::Ready(None),
                Poll::Pending => return Poll::Pending,
            }
        }
    }
}

pub fn nym_error(failure: &Failure) -> NetworkError {
    let code = match failure {
        Failure::Closed => ErrorCode::Closed,
        Failure::Full(_) => ErrorCode::QueueFull,
        Failure::NoDirectory => ErrorCode::PermissionDenied,
        Failure::ClientsOutOfRange => ErrorCode::Unsupported,
        Failure::Nym { kind, .. } => match kind {
            Kind::ClientLimit => ErrorCode::QueueFull,
            Kind::PersistentStateAccessFailed => ErrorCode::PermissionDenied,
            _ => ErrorCode::NetworkError,
        },
        Failure::Net(_) => ErrorCode::NetworkError,
    };
    NetworkError {
        kind: failure.nym_kind().map(str::to_owned),
        ..NetworkError::new(Name::Nym, code, failure.to_string())
    }
}

static CLIENTS: dirs::Clients<(usize, NymCover)> = dirs::Clients::new(Name::Nym);

struct NymSource {
    net: Arc<dyn Net>,
    tls: Arc<TlsConfig>,
    config: Config,
    dirs: Dirs,
}

impl Source for NymSource {
    fn create(&mut self) -> Result<Arc<dyn Network>, NetworkError> {
        let nym = Nym::start(
            Arc::clone(&self.net),
            Arc::clone(&self.tls),
            self.config,
            self.dirs.clone(),
        );
        Ok(Arc::new(nym.map_err(|failure| nym_error(&failure))?))
    }

    fn recover(
        &mut self,
        _current: &mut Option<Arc<dyn Network>>,
    ) -> BoxFuture<Option<Vec<String>>> {
        Box::pin(std::future::ready(None))
    }

    fn retire(&mut self, current: &mut Option<Arc<dyn Network>>) -> BoxFuture<()> {
        retire_current(current)
    }

    fn obsolete(&mut self) {}
}

pub(crate) fn client(
    net: &Arc<dyn Net>,
    tls: &Arc<TlsConfig>,
    config: NymConfig,
) -> Result<(SharedClient, Vec<String>), Error> {
    let settings = Config {
        clients_max: config.max_clients,
        cover: match config.cover {
            NymCover::Full => Cover::Full,
            NymCover::Reduced => Cover::Reduced,
        },
    };
    let dirs = dirs::Dirs {
        state_dir: config.state_dir,
        cache_dir: config.cache_dir,
    };
    let key = (config.max_clients, config.cover);
    let shared = dirs::shared(&CLIENTS, dirs, key, |dirs| {
        let source = NymSource {
            net: Arc::clone(net),
            tls: Arc::clone(tls),
            config: settings,
            dirs: Dirs {
                state_dir: dirs.state_dir,
                cache_dir: dirs.cache_dir,
            },
        };
        SharedClient::spawned(Name::Nym, source, &**net)
    })?;
    Ok((shared, Vec::new()))
}

#[cfg(feature = "test-route")]
pub fn same_nym_client(first: NymConfig, second: NymConfig) -> Result<bool, Error> {
    let net = super::vector_net()?;
    let tls = TlsConfig::mozilla()
        .map_err(|_| Error::new(ErrorCode::InternalError, "cannot load the TLS roots"))?;
    let (first, _) = client(&net, &tls, first)?;
    let (second, _) = client(&net, &tls, second)?;
    Ok(Arc::ptr_eq(&first.mailbox, &second.mailbox))
}
