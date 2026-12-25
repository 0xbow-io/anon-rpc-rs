mod dual;
mod hello;

use crate::client::{self as proven, Config, ServerName, Status};
use crate::error::Error;
use crate::group::NamedGroup;
use crate::messages::TLS13;
use crate::prf::PrfProvider;
use crate::provider::Provider;
use crate::suite::CipherSuite;
use crate::verify::Authenticator;
use dual::Dual;

pub struct Client<'c, P: Provider, V> {
    mode: Mode<proven::Client<'c, P, V>, Dual<'c, P, V>>,
}

enum Mode<T, D> {
    Tls13(T),
    Dual(D),
}

trait View<'c> {
    fn output(&self) -> &[u8];
    fn status(&self) -> Status;
    fn is_connected(&self) -> bool;
    fn peer_closed(&self) -> bool;
    fn has_plaintext(&self) -> bool;
    fn failure(&self) -> Option<Error>;
    fn version(&self) -> Option<u16>;
    fn negotiated_group(&self) -> Option<NamedGroup>;
    fn cipher_suite(&self) -> Option<CipherSuite>;
    fn suite_code(&self) -> Option<u16>;
    fn alpn_protocol(&self) -> Option<&'c [u8]>;
    fn export(&self, label: &[u8], context: &[u8], out: &mut [u8]) -> Result<(), Error>;
}

impl<'c, P: Provider, V: Authenticator<P>> View<'c> for proven::Client<'c, P, V> {
    fn output(&self) -> &[u8] {
        proven::Client::output(self)
    }

    fn status(&self) -> Status {
        proven::Client::status(self)
    }

    fn is_connected(&self) -> bool {
        proven::Client::is_connected(self)
    }

    fn peer_closed(&self) -> bool {
        proven::Client::peer_closed(self)
    }

    fn has_plaintext(&self) -> bool {
        proven::Client::has_plaintext(self)
    }

    fn failure(&self) -> Option<Error> {
        proven::Client::error(self)
    }

    fn version(&self) -> Option<u16> {
        proven::Client::is_connected(self).then_some(TLS13)
    }

    fn negotiated_group(&self) -> Option<NamedGroup> {
        proven::Client::negotiated_group(self)
    }

    fn cipher_suite(&self) -> Option<CipherSuite> {
        proven::Client::cipher_suite(self)
    }

    fn suite_code(&self) -> Option<u16> {
        let suite = proven::Client::cipher_suite(self)?;
        Some(suite.code())
    }

    fn alpn_protocol(&self) -> Option<&'c [u8]> {
        proven::Client::alpn_protocol(self)
    }

    fn export(&self, label: &[u8], context: &[u8], out: &mut [u8]) -> Result<(), Error> {
        proven::Client::export(self, label, context, out)
    }
}

impl<'c, P: Provider, V: Authenticator<P>> View<'c> for Dual<'c, P, V> {
    fn output(&self) -> &[u8] {
        self.core.output()
    }

    fn status(&self) -> Status {
        self.core.status()
    }

    fn is_connected(&self) -> bool {
        self.core.status() == Status::Connected
    }

    fn peer_closed(&self) -> bool {
        self.core.peer_closed()
    }

    fn has_plaintext(&self) -> bool {
        self.core.has_plaintext()
    }

    fn failure(&self) -> Option<Error> {
        self.core.error()
    }

    fn version(&self) -> Option<u16> {
        self.core.version()
    }

    fn negotiated_group(&self) -> Option<NamedGroup> {
        self.core.negotiated_group()
    }

    fn cipher_suite(&self) -> Option<CipherSuite> {
        self.core.cipher_suite()
    }

    fn suite_code(&self) -> Option<u16> {
        self.core.suite_code()
    }

    fn alpn_protocol(&self) -> Option<&'c [u8]> {
        self.core.alpn_protocol()
    }

    fn export(&self, label: &[u8], context: &[u8], out: &mut [u8]) -> Result<(), Error> {
        self.core.export(label, context, out)
    }
}

impl<'c, T: View<'c>, D: View<'c>> View<'c> for Mode<T, D> {
    fn output(&self) -> &[u8] {
        match self {
            Mode::Tls13(c) => c.output(),
            Mode::Dual(d) => d.output(),
        }
    }

    fn status(&self) -> Status {
        match self {
            Mode::Tls13(c) => c.status(),
            Mode::Dual(d) => d.status(),
        }
    }

    fn is_connected(&self) -> bool {
        match self {
            Mode::Tls13(c) => c.is_connected(),
            Mode::Dual(d) => d.is_connected(),
        }
    }

    fn peer_closed(&self) -> bool {
        match self {
            Mode::Tls13(c) => c.peer_closed(),
            Mode::Dual(d) => d.peer_closed(),
        }
    }

    fn has_plaintext(&self) -> bool {
        match self {
            Mode::Tls13(c) => c.has_plaintext(),
            Mode::Dual(d) => d.has_plaintext(),
        }
    }

    fn failure(&self) -> Option<Error> {
        match self {
            Mode::Tls13(c) => c.failure(),
            Mode::Dual(d) => d.failure(),
        }
    }

    fn version(&self) -> Option<u16> {
        match self {
            Mode::Tls13(c) => c.version(),
            Mode::Dual(d) => d.version(),
        }
    }

    fn negotiated_group(&self) -> Option<NamedGroup> {
        match self {
            Mode::Tls13(c) => c.negotiated_group(),
            Mode::Dual(d) => d.negotiated_group(),
        }
    }

    fn cipher_suite(&self) -> Option<CipherSuite> {
        match self {
            Mode::Tls13(c) => c.cipher_suite(),
            Mode::Dual(d) => d.cipher_suite(),
        }
    }

    fn suite_code(&self) -> Option<u16> {
        match self {
            Mode::Tls13(c) => c.suite_code(),
            Mode::Dual(d) => d.suite_code(),
        }
    }

    fn alpn_protocol(&self) -> Option<&'c [u8]> {
        match self {
            Mode::Tls13(c) => c.alpn_protocol(),
            Mode::Dual(d) => d.alpn_protocol(),
        }
    }

    fn export(&self, label: &[u8], context: &[u8], out: &mut [u8]) -> Result<(), Error> {
        match self {
            Mode::Tls13(c) => c.export(label, context, out),
            Mode::Dual(d) => d.export(label, context, out),
        }
    }
}

impl<'c, P: PrfProvider, V: Authenticator<P>> Client<'c, P, V> {
    pub fn with_tls12(
        provider: &'c P,
        config: Config<'c, V>,
        server: ServerName<'_>,
        cached: Option<NamedGroup>,
    ) -> Result<Self, Error> {
        let _dit = ecc_field::dit::Guard::set();
        Ok(Self {
            mode: Mode::Dual(Dual::new(provider, config, server, cached)?),
        })
    }
}

impl<'c, P: Provider, V: Authenticator<P>> Client<'c, P, V> {
    pub fn new(
        provider: &'c P,
        config: Config<'c, V>,
        server: ServerName<'_>,
        cached: Option<NamedGroup>,
    ) -> Result<Self, Error> {
        let _dit = ecc_field::dit::Guard::set();
        Ok(Self {
            mode: Mode::Tls13(proven::Client::new(provider, config, server, cached)?),
        })
    }

    pub fn output(&self) -> &[u8] {
        self.mode.output()
    }

    pub fn consume_output(&mut self, n: usize) {
        match &mut self.mode {
            Mode::Tls13(c) => c.consume_output(n),
            Mode::Dual(d) => d.core.consume_output(n),
        }
    }

    pub fn status(&self) -> Status {
        self.mode.status()
    }

    pub fn is_connected(&self) -> bool {
        self.mode.is_connected()
    }

    pub fn peer_closed(&self) -> bool {
        self.mode.peer_closed()
    }

    pub fn has_plaintext(&self) -> bool {
        self.mode.has_plaintext()
    }

    pub fn error(&self) -> Option<Error> {
        self.mode.failure()
    }

    pub fn version(&self) -> Option<u16> {
        self.mode.version()
    }

    pub fn negotiated_group(&self) -> Option<NamedGroup> {
        self.mode.negotiated_group()
    }

    pub fn cipher_suite(&self) -> Option<CipherSuite> {
        self.mode.cipher_suite()
    }

    pub fn suite_code(&self) -> Option<u16> {
        self.mode.suite_code()
    }

    pub fn alpn_protocol(&self) -> Option<&'c [u8]> {
        self.mode.alpn_protocol()
    }

    pub fn export(&self, label: &[u8], context: &[u8], out: &mut [u8]) -> Result<(), Error> {
        let _dit = ecc_field::dit::Guard::set();
        self.mode.export(label, context, out)
    }

    pub fn input(&mut self, data: &[u8]) -> Result<usize, Error> {
        let _dit = ecc_field::dit::Guard::set();
        match &mut self.mode {
            Mode::Tls13(c) => c.input(data),
            Mode::Dual(d) => d.input(data),
        }
    }

    pub fn read(&mut self, out: &mut [u8]) -> Result<usize, Error> {
        let _dit = ecc_field::dit::Guard::set();
        match &mut self.mode {
            Mode::Tls13(c) => c.read(out),
            Mode::Dual(d) => d.core.read(out),
        }
    }

    pub fn write(&mut self, data: &[u8]) -> Result<usize, Error> {
        let _dit = ecc_field::dit::Guard::set();
        match &mut self.mode {
            Mode::Tls13(c) => c.write(data),
            Mode::Dual(d) => d.core.write(data),
        }
    }

    pub fn release_buffers(&mut self) {
        let _dit = ecc_field::dit::Guard::set();
        match &mut self.mode {
            Mode::Tls13(c) => c.release_buffers(),
            Mode::Dual(d) => d.core.release_buffers(),
        }
    }

    pub fn close(&mut self) {
        let _dit = ecc_field::dit::Guard::set();
        match &mut self.mode {
            Mode::Tls13(c) => c.close(),
            Mode::Dual(d) => d.core.close(),
        }
    }
}
