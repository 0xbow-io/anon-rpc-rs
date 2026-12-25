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
    mode: Mode<'c, P, V>,
}

enum Mode<'c, P: Provider, V> {
    Tls13(proven::Client<'c, P, V>),
    Dual(Dual<'c, P, V>),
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
        match &self.mode {
            Mode::Tls13(c) => c.output(),
            Mode::Dual(d) => d.output(),
        }
    }

    pub fn consume_output(&mut self, n: usize) {
        match &mut self.mode {
            Mode::Tls13(c) => c.consume_output(n),
            Mode::Dual(d) => d.consume_output(n),
        }
    }

    pub fn status(&self) -> Status {
        match &self.mode {
            Mode::Tls13(c) => c.status(),
            Mode::Dual(d) => d.status(),
        }
    }

    pub fn is_connected(&self) -> bool {
        match &self.mode {
            Mode::Tls13(c) => c.is_connected(),
            Mode::Dual(d) => d.status() == Status::Connected,
        }
    }

    pub fn peer_closed(&self) -> bool {
        match &self.mode {
            Mode::Tls13(c) => c.peer_closed(),
            Mode::Dual(d) => d.peer_closed(),
        }
    }

    pub fn has_plaintext(&self) -> bool {
        match &self.mode {
            Mode::Tls13(c) => c.has_plaintext(),
            Mode::Dual(d) => d.has_plaintext(),
        }
    }

    pub fn error(&self) -> Option<Error> {
        match &self.mode {
            Mode::Tls13(c) => c.error(),
            Mode::Dual(d) => d.error(),
        }
    }

    pub fn version(&self) -> Option<u16> {
        match &self.mode {
            Mode::Tls13(c) => c.is_connected().then_some(TLS13),
            Mode::Dual(d) => d.version(),
        }
    }

    pub fn negotiated_group(&self) -> Option<NamedGroup> {
        match &self.mode {
            Mode::Tls13(c) => c.negotiated_group(),
            Mode::Dual(d) => d.negotiated_group(),
        }
    }

    pub fn cipher_suite(&self) -> Option<CipherSuite> {
        match &self.mode {
            Mode::Tls13(c) => c.cipher_suite(),
            Mode::Dual(d) => d.cipher_suite(),
        }
    }

    pub fn suite_code(&self) -> Option<u16> {
        match &self.mode {
            Mode::Tls13(c) => c.cipher_suite().map(CipherSuite::code),
            Mode::Dual(d) => d.suite_code(),
        }
    }

    pub fn alpn_protocol(&self) -> Option<&'c [u8]> {
        match &self.mode {
            Mode::Tls13(c) => c.alpn_protocol(),
            Mode::Dual(d) => d.alpn_protocol(),
        }
    }

    pub fn export(&self, label: &[u8], context: &[u8], out: &mut [u8]) -> Result<(), Error> {
        let _dit = ecc_field::dit::Guard::set();
        match &self.mode {
            Mode::Tls13(c) => c.export(label, context, out),
            Mode::Dual(d) => d.export(label, context, out),
        }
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
            Mode::Dual(d) => d.read(out),
        }
    }

    pub fn write(&mut self, data: &[u8]) -> Result<usize, Error> {
        let _dit = ecc_field::dit::Guard::set();
        match &mut self.mode {
            Mode::Tls13(c) => c.write(data),
            Mode::Dual(d) => d.write(data),
        }
    }

    pub fn release_buffers(&mut self) {
        let _dit = ecc_field::dit::Guard::set();
        match &mut self.mode {
            Mode::Tls13(c) => c.release_buffers(),
            Mode::Dual(d) => d.release_buffers(),
        }
    }

    pub fn close(&mut self) {
        let _dit = ecc_field::dit::Guard::set();
        match &mut self.mode {
            Mode::Tls13(c) => c.close(),
            Mode::Dual(d) => d.close(),
        }
    }
}
