use std::net::IpAddr;

use tls_client::ServerName;
use x509_verify::names::reference_dns_name;

use crate::error::TlsError;

pub(crate) enum Name {
    Dns(Vec<u8>),
    V4([u8; 4]),
    V6([u8; 16]),
}

impl Name {
    pub(crate) fn parse(server_name: &str) -> Result<Self, TlsError> {
        match server_name.parse::<IpAddr>() {
            Ok(IpAddr::V4(address)) => Ok(Self::V4(address.octets())),
            Ok(IpAddr::V6(address)) => Ok(Self::V6(address.octets())),
            Err(_) => reference_dns_name(server_name.as_bytes())
                .map(|name| Self::Dns(name.to_vec()))
                .ok_or(TlsError::ServerName),
        }
    }

    pub(crate) fn server_name(&self) -> ServerName<'_> {
        match self {
            Self::Dns(name) => ServerName::Dns(name),
            Self::V4(octets) => ServerName::Ip(octets),
            Self::V6(octets) => ServerName::Ip(octets),
        }
    }
}
