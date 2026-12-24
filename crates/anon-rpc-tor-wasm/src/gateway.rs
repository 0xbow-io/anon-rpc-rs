use alloc::string::String;
use alloc::vec::Vec;

use crate::bootstrap::ARCHIVE_PACKED_LEN_MAX;
use crate::head::{self, HEAD_LEN_MAX, Head, HeadError, Parsed};
use crate::metadata::METADATA_LEN_MAX;

pub const GATEWAYS_MAX: usize = 16;
pub const ADDRESS_LEN_MAX: usize = 256;
pub const STATUS_OK: u16 = 200;

const _: () = assert!(GATEWAYS_MAX <= u16::MAX as usize);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConfigError {
    NoGateways,
    TooManyGateways,
    AddressTooLong,
    Address,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Gateway {
    certhash: String,
}

fn certhash_byte(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'-' || byte == b'_'
}

impl Gateway {
    pub fn parse(address: &str) -> Result<Self, ConfigError> {
        if address.len() > ADDRESS_LEN_MAX {
            return Err(ConfigError::AddressTooLong);
        }
        let (endpoint, certhash) = address.rsplit_once(':').ok_or(ConfigError::Address)?;
        let (host, port) = endpoint.rsplit_once(':').ok_or(ConfigError::Address)?;
        if host.is_empty() || port.parse::<u16>().is_err() {
            return Err(ConfigError::Address);
        }
        if certhash.is_empty() || !certhash.bytes().all(certhash_byte) {
            return Err(ConfigError::Address);
        }
        Ok(Self {
            certhash: String::from(certhash),
        })
    }

    pub fn list(addresses: &[&str]) -> Result<Vec<Self>, ConfigError> {
        if addresses.is_empty() {
            return Err(ConfigError::NoGateways);
        }
        if addresses.len() > GATEWAYS_MAX {
            return Err(ConfigError::TooManyGateways);
        }
        addresses
            .iter()
            .map(|address| Self::parse(address))
            .collect()
    }

    pub(crate) fn request(&self, route: Route) -> Vec<u8> {
        let mut request = Vec::new();
        request.extend_from_slice(b"GET ");
        request.extend_from_slice(route.path().as_bytes());
        request.extend_from_slice(b" HTTP/1.1\r\nHost: ");
        request.extend_from_slice(self.certhash.as_bytes());
        request.extend_from_slice(b"\r\n\r\n");
        request
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Route {
    Metadata,
    Archive,
}

impl Route {
    pub const fn path(self) -> &'static str {
        match self {
            Self::Metadata => "/metadata.json",
            Self::Archive => "/bootstrap.zip.zst",
        }
    }

    pub const fn body_len_max(self) -> usize {
        match self {
            Self::Metadata => METADATA_LEN_MAX,
            Self::Archive => ARCHIVE_PACKED_LEN_MAX,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExchangeError {
    Head(HeadError),
    Status(u16),
    TooLarge,
    Truncated,
}

#[derive(Debug)]
pub(crate) struct Response {
    pub(crate) head: Head,
    received: Vec<u8>,
    body_at: usize,
}

impl Response {
    pub(crate) fn body(&self) -> &[u8] {
        self.received.get(self.body_at..).unwrap_or_default()
    }
}

#[derive(Debug)]
pub(crate) struct Reading {
    route: Route,
    received: Vec<u8>,
    head_checked: bool,
}

impl Reading {
    pub(crate) fn new(route: Route) -> Self {
        Self {
            route,
            received: Vec::new(),
            head_checked: false,
        }
    }

    pub(crate) fn route(&self) -> Route {
        self.route
    }

    pub(crate) fn receive(&mut self, bytes: &[u8]) -> Result<(), ExchangeError> {
        let len_max = HEAD_LEN_MAX + self.route.body_len_max();
        if self.received.len() + bytes.len() > len_max {
            return Err(ExchangeError::TooLarge);
        }
        self.received.extend_from_slice(bytes);
        if self.head_checked {
            return Ok(());
        }
        if let Parsed::Complete { head, .. } =
            head::parse(&self.received).map_err(ExchangeError::Head)?
        {
            if head.status != STATUS_OK {
                return Err(ExchangeError::Status(head.status));
            }
            self.head_checked = true;
        }
        Ok(())
    }

    pub(crate) fn finish(self) -> Result<Response, ExchangeError> {
        let Parsed::Complete { head, head_len } =
            head::parse(&self.received).map_err(ExchangeError::Head)?
        else {
            return Err(ExchangeError::Truncated);
        };
        if head.status != STATUS_OK {
            return Err(ExchangeError::Status(head.status));
        }
        let body_at = usize::from(head_len);
        assert!(
            body_at <= self.received.len(),
            "a parsed head lies within the bytes read"
        );
        let body_len = self.received.len() - body_at;
        if body_len > self.route.body_len_max() {
            return Err(ExchangeError::TooLarge);
        }
        if head.content_len.is_some_and(|len| (body_len as u64) < len) {
            return Err(ExchangeError::Truncated);
        }
        Ok(Response {
            head,
            received: self.received,
            body_at,
        })
    }
}
