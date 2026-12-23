use x509_verify::DateTime;
use x509_verify::path::ReferenceId;

use crate::connection::Connection;
use crate::error::Error;
use crate::group::NamedGroup;
use crate::handshake::{Connected, Env};
use crate::provider::Provider;
use crate::schedule;
use crate::suite::CipherSuite;
use crate::verify::{self, Authenticator};

pub const MAX_ALPN_PROTOCOLS: usize = 8;

#[derive(Clone, Copy, Debug)]
pub enum ServerName<'a> {
    Dns(&'a [u8]),
    Ip(&'a [u8]),
}

#[derive(Clone, Copy)]
pub(crate) struct OwnedName {
    octets: [u8; crate::cache::MAX_NAME_LEN],
    len: usize,
    ip: bool,
}

impl OwnedName {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `owned_name_spec` proves every index in range"
    )]
    pub(crate) fn new(server: ServerName<'_>) -> Self {
        let src = server.octets();
        let mut octets = [0u8; crate::cache::MAX_NAME_LEN];
        octets[..src.len()].copy_from_slice(src);
        Self {
            octets,
            len: src.len(),
            ip: server.dns().is_none(),
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `owned_name_spec` proves every index in range"
    )]
    pub(crate) fn get(&self) -> ServerName<'_> {
        let n = &self.octets[..self.len];
        if self.ip {
            ServerName::Ip(n)
        } else {
            ServerName::Dns(n)
        }
    }
}

impl<'a> ServerName<'a> {
    pub(crate) fn dns(self) -> Option<&'a [u8]> {
        match self {
            Self::Dns(n) => Some(n),
            Self::Ip(_) => None,
        }
    }

    fn octets(self) -> &'a [u8] {
        match self {
            Self::Dns(n) => n,
            Self::Ip(a) => a,
        }
    }

    pub(crate) fn is_valid(self) -> bool {
        match self {
            Self::Dns(n) => !n.is_empty() && n.len() <= crate::cache::MAX_NAME_LEN,
            Self::Ip(a) => a.len() == 4 || a.len() == 16,
        }
    }

    pub(crate) fn reference(self) -> ReferenceId<'a> {
        match self {
            Self::Dns(n) => ReferenceId::Dns(n),
            Self::Ip(a) => ReferenceId::Ip(a),
        }
    }
}

#[derive(Clone)]
pub struct Config<'a, V> {
    pub cipher_suites: &'a [CipherSuite],
    pub groups: &'a [NamedGroup],
    pub key_shares: &'a [NamedGroup],
    pub alpn: &'a [&'a [u8]],
    pub verifier: V,
    pub time: DateTime,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Handshaking,
    Connected,
    Closed,
    Failed,
}

pub struct Client<'c, P: Provider, V> {
    provider: &'c P,
    config: Config<'c, V>,
    server: OwnedName,
    connection: Connection<P>,
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `protocols_spec` proves every index in range"
)]
pub(crate) fn protocols_are_valid<T: AsRef<[u8]>>(alpn: &[T]) -> bool {
    if alpn.len() > MAX_ALPN_PROTOCOLS {
        return false;
    }
    let mut i = 0;
    // Bound: one pass per protocol, at most MAX_ALPN_PROTOCOLS.
    while i < alpn.len() && !alpn[i].as_ref().is_empty() && alpn[i].as_ref().len() <= 255 {
        i += 1;
    }
    i == alpn.len()
}

impl<'c, P: Provider, V: Authenticator<P>> Client<'c, P, V> {
    pub fn new(
        provider: &'c P,
        config: Config<'c, V>,
        server: ServerName<'_>,
        cached: Option<NamedGroup>,
    ) -> Result<Self, Error> {
        if !protocols_are_valid(config.alpn) || !server.is_valid() {
            return Err(Error::Config);
        }
        let env = Env {
            p: provider,
            config: &config,
            server,
            schemes: &verify::OFFERED_SCHEMES,
        };
        let connection = Connection::start(&env, cached)?;
        Ok(Self {
            provider,
            config,
            server: OwnedName::new(server),
            connection,
        })
    }

    pub fn output(&self) -> &[u8] {
        self.connection.output()
    }

    pub fn consume_output(&mut self, n: usize) {
        self.connection.consume_output(n);
    }

    pub fn status(&self) -> Status {
        self.connection.status()
    }

    pub fn is_connected(&self) -> bool {
        self.connection.is_connected()
    }

    pub fn peer_closed(&self) -> bool {
        self.connection.peer_closed()
    }

    pub fn has_plaintext(&self) -> bool {
        self.connection.has_plaintext()
    }

    pub fn error(&self) -> Option<Error> {
        self.connection.error()
    }

    pub fn negotiated_group(&self) -> Option<NamedGroup> {
        Some(self.connection.connected()?.group)
    }

    pub fn cipher_suite(&self) -> Option<CipherSuite> {
        Some(self.connection.connected()?.suite)
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `connected_spec` proves every index in range"
    )]
    pub fn alpn_protocol(&self) -> Option<&'c [u8]> {
        match self.connection.connected() {
            Some(Connected { alpn: Some(i), .. }) => Some(self.config.alpn[*i]),
            _ => None,
        }
    }

    pub fn export(&self, label: &[u8], context: &[u8], out: &mut [u8]) -> Result<(), Error> {
        let Some(c) = self.connection.connected() else {
            return Err(Error::Closed);
        };
        let exported = schedule::exporter(
            self.provider,
            c.suite.hash(),
            &c.exporter,
            label,
            context,
            out,
        );
        match exported {
            Ok(()) => Ok(()),
            Err(schedule::LabelError) => Err(Error::Config),
        }
    }

    pub fn input(&mut self, data: &[u8]) -> Result<usize, Error> {
        let env = Env {
            p: self.provider,
            config: &self.config,
            server: self.server.get(),
            schemes: &verify::OFFERED_SCHEMES,
        };
        self.connection.input(&env, data)
    }

    pub fn read(&mut self, out: &mut [u8]) -> Result<usize, Error> {
        self.connection.read(out)
    }

    pub fn write(&mut self, data: &[u8]) -> Result<usize, Error> {
        self.connection.write(self.provider, data)
    }

    pub fn release_buffers(&mut self) {
        self.connection.release_buffers();
    }

    pub fn close(&mut self) {
        self.connection.close();
    }
}
