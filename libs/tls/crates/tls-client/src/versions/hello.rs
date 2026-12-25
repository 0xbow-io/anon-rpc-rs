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

fn extensions(w: &mut Writer<'_>, f: &ClientHelloFields<'_>) -> Result<(), Overflow> {
    messages::write_server_name(w, f.server_name)?;
    w.u16(E::SUPPORTED_VERSIONS)?;
    w.u16(5)?;
    w.u8(4)?;
    w.u16(TLS13)?;
    w.u16(TLS12)?;
    messages::write_list_extension(w, E::SUPPORTED_GROUPS, f.groups)?;
    messages::write_list_extension(w, E::KEY_SHARE, f.key_shares)?;
    messages::write_list_extension(w, E::SIGNATURE_ALGORITHMS, f.signature_schemes)?;
    if !f.alpn.is_empty() {
        messages::write_list_extension(w, E::ALPN, f.alpn)?;
    }
    w.u16(EC_POINT_FORMATS)?;
    w.u16(2)?;
    w.bytes(&[1, UNCOMPRESSED])?;
    w.u16(EXTENDED_MASTER_SECRET)?;
    w.u16(0)?;
    messages::write_cookie(w, f.cookie)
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
    messages::write_entries(w, f.cipher_suites)?;
    messages::write_entries(w, suites_12)?;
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
    if write_hello(&mut w, f, suites_12).is_err() {
        return Err(Error::Config);
    }
    let n = w.len();
    buf.truncate(n);
    Ok(buf)
}
