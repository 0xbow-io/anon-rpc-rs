use alloc::vec;
use alloc::vec::Vec;

use crate::codec::{Overflow, Writer};
use crate::error::Error;
use crate::link::hello::EMPTY_RENEGOTIATION_INFO_SCSV;
use crate::messages::{
    self, ClientHelloFields, TLS12, TLS13, extension_type as E, handshake_type as ht,
};
use crate::tls12::handshake::MAX_SUITES_12;
use crate::tls12::messages::{EC_POINT_FORMATS, EXTENDED_MASTER_SECRET, UNCOMPRESSED};

const EXTRA_VERSION: usize = 2;
const EXTRA_SUITES: usize = 2 * MAX_SUITES_12 + 2;
const EXTRA_EXTENSIONS: usize = 6 + 4;
const EXTRA: usize = EXTRA_VERSION + EXTRA_SUITES + EXTRA_EXTENSIONS;

fn extension(
    w: &mut Writer<'_>,
    t: u16,
    body: impl FnOnce(&mut Writer<'_>) -> Result<(), Overflow>,
) -> Result<(), Overflow> {
    w.u16(t)?;
    let at = w.start_vector(2)?;
    body(w)?;
    w.end_vector(at, 2)
}

fn list16(w: &mut Writer<'_>, items: &[u16]) -> Result<(), Overflow> {
    let at = w.start_vector(2)?;
    items.iter().try_for_each(|i| w.u16(*i))?;
    w.end_vector(at, 2)
}

fn extensions(w: &mut Writer<'_>, f: &ClientHelloFields<'_>) -> Result<(), Overflow> {
    if let Some(name) = f.server_name {
        extension(w, E::SERVER_NAME, |w| {
            let list = w.start_vector(2)?;
            w.u8(0)?;
            w.vector(2, name)?;
            w.end_vector(list, 2)
        })?;
    }
    extension(w, E::SUPPORTED_VERSIONS, |w| {
        w.u8(4)?;
        w.u16(TLS13)?;
        w.u16(TLS12)
    })?;
    extension(w, E::SUPPORTED_GROUPS, |w| list16(w, f.groups))?;
    extension(w, E::KEY_SHARE, |w| {
        let list = w.start_vector(2)?;
        f.key_shares.iter().try_for_each(|e| {
            w.u16(e.group)?;
            w.vector(2, e.key_exchange)
        })?;
        w.end_vector(list, 2)
    })?;
    extension(w, E::SIGNATURE_ALGORITHMS, |w| {
        list16(w, f.signature_schemes)
    })?;
    if !f.alpn.is_empty() {
        extension(w, E::ALPN, |w| {
            let list = w.start_vector(2)?;
            f.alpn.iter().try_for_each(|p| w.vector(1, p))?;
            w.end_vector(list, 2)
        })?;
    }
    extension(w, EC_POINT_FORMATS, |w| w.bytes(&[1, UNCOMPRESSED]))?;
    extension(w, EXTENDED_MASTER_SECRET, |_| Ok(()))?;
    if let Some(cookie) = f.cookie {
        extension(w, E::COOKIE, |w| w.vector(2, cookie))?;
    }
    Ok(())
}

fn write_hello(
    w: &mut Writer<'_>,
    f: &ClientHelloFields<'_>,
    suites_12: &[u16],
) -> Result<(), Overflow> {
    w.u8(ht::CLIENT_HELLO)?;
    let body = w.start_vector(3)?;
    w.u16(TLS12)?;
    w.bytes(f.random)?;
    w.vector(1, f.session_id)?;
    let suites = w.start_vector(2)?;
    f.cipher_suites
        .iter()
        .chain(suites_12)
        .try_for_each(|s| w.u16(*s))?;
    w.u16(EMPTY_RENEGOTIATION_INFO_SCSV)?;
    w.end_vector(suites, 2)?;
    w.vector(1, &[0])?;
    let exts = w.start_vector(2)?;
    extensions(w, f)?;
    w.end_vector(exts, 2)?;
    w.end_vector(body, 3)
}

pub(crate) fn encode(f: &ClientHelloFields<'_>, suites_12: &[u16]) -> Result<Vec<u8>, Error> {
    assert!(suites_12.len() <= MAX_SUITES_12, "the suites fit the room");
    let mut buf = vec![0u8; messages::client_hello_room(f) + EXTRA];
    let mut w = Writer::new(&mut buf);
    write_hello(&mut w, f, suites_12).map_err(|_| Error::Config)?;
    let n = w.len();
    buf.truncate(n);
    Ok(buf)
}
