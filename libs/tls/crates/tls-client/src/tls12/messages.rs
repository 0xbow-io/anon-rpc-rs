use alloc::vec::Vec;

use crate::codec::Reader;
use crate::error::{AlertDescription, Bound, Error, Reason};
use crate::link::hello::OCSP;
use crate::messages::{MAX_CERTIFICATES, MAX_EXTENSIONS, extension_type as E};

pub mod handshake_type {
    pub const HELLO_REQUEST: u8 = 0;
    pub const SERVER_KEY_EXCHANGE: u8 = 12;
    pub const SERVER_HELLO_DONE: u8 = 14;
    pub const CLIENT_KEY_EXCHANGE: u8 = 16;
    pub const CERTIFICATE_STATUS: u8 = 22;
}

pub const EC_POINT_FORMATS: u16 = 11;
pub const EXTENDED_MASTER_SECRET: u16 = 23;
pub const RENEGOTIATION_INFO: u16 = 0xff01;
pub const NAMED_CURVE: u8 = 3;
pub const UNCOMPRESSED: u8 = 0;
pub(crate) const HANDSHAKE_HEADER_LEN: usize = 4;

#[derive(Clone, Copy, Debug, Default)]
pub struct ServerHelloExtensions<'a> {
    pub extended_master_secret: bool,
    pub status_request: bool,
    pub server_name: bool,
    pub alpn: Option<&'a [u8]>,
    pub renegotiation_info: Option<&'a [u8]>,
    pub ec_point_formats: Option<&'a [u8]>,
}

#[derive(Clone, Copy, Debug)]
pub struct ServerHello12<'a> {
    pub legacy_version: u16,
    pub random: &'a [u8],
    pub cipher_suite: u16,
    pub compression: u8,
    pub extensions: ServerHelloExtensions<'a>,
}

pub(crate) fn unsupported() -> Error {
    Error::Local(
        AlertDescription::UnsupportedExtension,
        Reason::UnofferedExtension,
    )
}

fn empty(data: &[u8]) -> Result<(), Error> {
    if data.is_empty() {
        Ok(())
    } else {
        Err(Error::decode())
    }
}

fn record_extension<'a>(
    out: &mut ServerHelloExtensions<'a>,
    t: u16,
    data: &'a [u8],
) -> Result<(), Error> {
    match t {
        EXTENDED_MASTER_SECRET => {
            empty(data)?;
            out.extended_master_secret = true;
        }
        E::STATUS_REQUEST => {
            empty(data)?;
            out.status_request = true;
        }
        E::SERVER_NAME => {
            empty(data)?;
            out.server_name = true;
        }
        E::ALPN => out.alpn = Some(data),
        RENEGOTIATION_INFO => out.renegotiation_info = Some(data),
        EC_POINT_FORMATS => out.ec_point_formats = Some(data),
        _ => return Err(unsupported()),
    }
    Ok(())
}

fn decode_extensions(block: &[u8]) -> Result<ServerHelloExtensions<'_>, Error> {
    let mut r = Reader::new(block);
    let mut out = ServerHelloExtensions::default();
    let mut seen = [0u16; MAX_EXTENSIONS];
    let mut n = 0;
    // Bound: each pass consumes at least four octets of a block of at most 65535.
    while !r.is_empty() {
        let t = r.u16()?;
        let data = r.vector(2, 0, 0xffff)?;
        let earlier = seen.get(..n).unwrap_or_default();
        if earlier.contains(&t) {
            return Err(Error::illegal(Reason::DuplicateExtension));
        }
        let Some(slot) = seen.get_mut(n) else {
            return Err(Error::Bound(
                AlertDescription::UnsupportedExtension,
                Bound::Extensions,
            ));
        };
        *slot = t;
        n += 1;
        record_extension(&mut out, t, data)?;
    }
    Ok(out)
}

pub fn decode_server_hello(body: &[u8]) -> Result<ServerHello12<'_>, Error> {
    let mut r = Reader::new(body);
    let legacy_version = r.u16()?;
    let random = r.take(32)?;
    r.vector(1, 0, 32)?;
    let cipher_suite = r.u16()?;
    let compression = r.u8()?;
    let extensions = if r.is_empty() {
        ServerHelloExtensions::default()
    } else {
        decode_extensions(r.vector(2, 0, 0xffff)?)?
    };
    r.finish()?;
    Ok(ServerHello12 {
        legacy_version,
        random,
        cipher_suite,
        compression,
        extensions,
    })
}

pub fn to_tls13_certificate(body: &[u8]) -> Result<Vec<u8>, Error> {
    let mut r = Reader::new(body);
    let list = r.vector(3, 0, 0x00ff_ffff)?;
    r.finish()?;
    let mut lr = Reader::new(list);
    let mut out = Vec::new();
    out.extend_from_slice(&[0, 0, 0, 0]);
    let mut count = 0;
    let mut fault = None;
    // Bound: each pass consumes at least four octets of a list of at most 2^24 - 1, or ends the
    // loop.
    while fault.is_none() && !lr.is_empty() {
        match lr.vector(3, 1, 0x00ff_ffff) {
            Ok(cert) => {
                count += 1;
                if count > MAX_CERTIFICATES {
                    fault = Some(Error::Bound(
                        AlertDescription::BadCertificate,
                        Bound::Certificates,
                    ));
                } else {
                    out.extend_from_slice(u24(cert.len()).as_slice());
                    out.extend_from_slice(cert);
                    out.extend_from_slice(&[0, 0]);
                }
            }
            Err(e) => fault = Some(e),
        }
    }
    if let Some(e) = fault {
        return Err(e);
    }
    let list_len = u24(out.len() - 4);
    let Some(head) = out.get_mut(1..4) else {
        return Err(Error::decode());
    };
    head.copy_from_slice(&list_len);
    Ok(out)
}

fn u24(n: usize) -> [u8; 3] {
    assert!(n <= 0x00ff_ffff, "a 24-bit length");
    let [_, a, b, c] = u32::try_from(n).unwrap_or_default().to_be_bytes();
    [a, b, c]
}

#[derive(Clone, Copy, Debug)]
pub struct ServerKeyExchange<'a> {
    pub params: &'a [u8],
    pub group: u16,
    pub point: &'a [u8],
    pub scheme: u16,
    pub signature: &'a [u8],
}

pub fn decode_server_key_exchange(body: &[u8]) -> Result<ServerKeyExchange<'_>, Error> {
    let mut r = Reader::new(body);
    let curve_type = r.u8()?;
    if curve_type != NAMED_CURVE {
        return Err(Error::illegal(Reason::KeyShareGroup));
    }
    let group = r.u16()?;
    let point = r.vector(1, 1, 255)?;
    let Some(params) = body.get(..r.position()) else {
        return Err(Error::decode());
    };
    let scheme = r.u16()?;
    let signature = r.vector(2, 0, 0xffff)?;
    r.finish()?;
    Ok(ServerKeyExchange {
        params,
        group,
        point,
        scheme,
        signature,
    })
}

pub fn decode_certificate_request(body: &[u8]) -> Result<(), Error> {
    let mut r = Reader::new(body);
    r.vector(1, 1, 255)?;
    let schemes = r.vector(2, 2, 0xfffe)?;
    if schemes.len() % 2 != 0 {
        return Err(Error::decode());
    }
    distinguished_names(r.vector(2, 0, 0xffff)?)?;
    r.finish()
}

fn distinguished_names(list: &[u8]) -> Result<(), Error> {
    let mut names = Reader::new(list);
    // Bound: each pass consumes at least three octets of a list of at most 65535.
    while !names.is_empty() {
        names.vector(2, 1, 0xffff)?;
    }
    Ok(())
}

pub fn decode_certificate_status(body: &[u8]) -> Result<(), Error> {
    let mut r = Reader::new(body);
    if r.u8()? != OCSP {
        return Err(Error::decode());
    }
    r.vector(3, 1, 0x00ff_ffff)?;
    r.finish()
}
