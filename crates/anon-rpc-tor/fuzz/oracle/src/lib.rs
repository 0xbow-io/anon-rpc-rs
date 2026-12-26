// Oracle for the anon-rpc-tor congestion fuzz targets. The modules below
// `congestion`, `stream::flow_ctrl` and `util::notify` are copies of Arti 0.49
// `tor-proto` source files; `circmgr.rs` and `extender.rs` are extracts of
// `tor-circmgr` and `tor-proto` functions. Arti is Copyright (c) The Tor
// Project, Inc., licensed under MIT OR Apache-2.0. README.md lists every edit.
// This file and `driver.rs` stand in for the parts of tor-proto those files
// import.

#![expect(
    dead_code,
    reason = "the copies keep Arti's items the fuzz targets don't call"
)]

#[expect(
    clippy::disallowed_types,
    clippy::disallowed_methods,
    clippy::new_without_default,
    reason = "the benchmark clock stands in for Arti's real-time types"
)]
pub mod bench;
pub mod circmgr;
#[expect(
    clippy::disallowed_types,
    reason = "Arti's RTT estimator, kept as copied"
)]
pub(crate) mod congestion;
#[expect(
    clippy::disallowed_types,
    clippy::disallowed_methods,
    clippy::new_without_default,
    reason = "the driver clock stands in for Arti's real-time types"
)]
pub mod driver;
pub(crate) mod extender;

pub(crate) mod util {
    pub(crate) mod notify;
}

#[expect(
    clippy::collapsible_if,
    reason = "Arti's XON/XOFF state, kept as copied"
)]
pub(crate) mod stream {
    pub(crate) const RECV_WINDOW_INIT: u16 = 500;
    pub(crate) const STREAM_READER_BUFFER: usize = (2 * RECV_WINDOW_INIT) as usize;

    pub(crate) mod flow_ctrl {
        pub(crate) mod params;
        pub(crate) mod state;
        pub(crate) mod window {
            pub(crate) mod state;
        }
        pub(crate) mod xon_xoff {
            pub(crate) mod reader {
                #[derive(Debug)]
                pub(crate) struct DrainRateRequest;
            }
            pub(crate) mod state;
        }
    }
}

pub use congestion::params as ccparams;
pub use stream::flow_ctrl::params::{CellCount, FlowCtrlParameters};

#[derive(Debug, Clone, thiserror::Error)]
pub enum Error {
    #[error("circuit protocol violation: {0}")]
    CircProto(String),
    #[error("handshake protocol violation: {0}")]
    HandshakeProto(String),
    #[error("problem while parsing {object}: {err}")]
    BytesErr {
        err: tor_bytes::Error,
        object: &'static str,
    },
    #[error("internal error: {0}")]
    Bug(#[from] tor_error::Bug),
}

impl Error {
    pub(crate) fn from_bytes_err(err: tor_bytes::Error, object: &'static str) -> Error {
        Error::BytesErr { err, object }
    }
}

pub type Result<T> = std::result::Result<T, Error>;
