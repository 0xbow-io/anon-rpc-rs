use alloc::vec;
use alloc::vec::Vec;

use crate::cache::MAX_NAME_LEN;
use crate::codec::{Overflow, Writer, copy_prefix};
use crate::messages::{self, TLS12, TLS13, extension_type as E, handshake_type as ht};
use crate::tls12::messages::{EC_POINT_FORMATS, EXTENDED_MASTER_SECRET};
use crate::verify::scheme as S;

pub const SUITES_13: [u16; 3] = [0x1302, 0x1301, 0x1303];
pub(crate) const SUITES_12: [u16; 6] = [0xc02c, 0xc02b, 0xcca9, 0xc030, 0xc02f, 0xcca8];
pub(crate) const EMPTY_RENEGOTIATION_INFO_SCSV: u16 = 0x00ff;
pub const GROUPS: [u16; 3] = [0x001d, 0x0017, 0x0018];
pub(crate) const SCHEMES: [u16; 9] = [
    S::ECDSA_SECP384R1_SHA384,
    S::ECDSA_SECP256R1_SHA256,
    S::ED25519,
    S::RSA_PSS_RSAE_SHA512,
    S::RSA_PSS_RSAE_SHA384,
    S::RSA_PSS_RSAE_SHA256,
    S::RSA_PKCS1_SHA512,
    S::RSA_PKCS1_SHA384,
    S::RSA_PKCS1_SHA256,
];
pub(crate) const PSK_DHE_KE: u8 = 1;
pub const OCSP: u8 = 1;

pub(crate) const EXTENSIONS: [u16; 9] = [
    E::SERVER_NAME,
    E::STATUS_REQUEST,
    E::SUPPORTED_GROUPS,
    EC_POINT_FORMATS,
    E::SIGNATURE_ALGORITHMS,
    EXTENDED_MASTER_SECRET,
    E::SUPPORTED_VERSIONS,
    E::PSK_KEY_EXCHANGE_MODES,
    E::KEY_SHARE,
];
pub(crate) const MAX_LINK_EXTENSIONS: usize = EXTENSIONS.len() + 1;
pub(crate) const MAX_COOKIE: usize = 0xffff;
pub(crate) const MAX_SHARE: usize = 97;
pub(crate) const MAX_LINK_HELLO: usize = 512 + MAX_NAME_LEN + MAX_COOKIE;

#[derive(Clone, Copy, Debug)]
pub(crate) struct LinkHello<'a> {
    pub random: &'a [u8; 32],
    pub session_id: &'a [u8; 32],
    pub(crate) order_seed: u16,
    pub server_name: &'a [u8],
    pub(crate) share_group: u16,
    pub share: &'a [u8],
    pub cookie: Option<&'a [u8]>,
}

pub(crate) fn order_hash(mut x: u32) -> u32 {
    x = x.wrapping_add(0x7ed5_5d16).wrapping_add(x << 12);
    x = (x ^ 0xc761_c23c) ^ (x >> 19);
    x = x.wrapping_add(0x1656_67b1).wrapping_add(x << 5);
    x = x.wrapping_add(0xd3a2_646c) ^ (x << 9);
    x = x.wrapping_add(0xfd70_46c5).wrapping_add(x << 3);
    (x ^ 0xb55a_4f09) ^ (x >> 16)
}

fn order_key(seed: u16, t: u16) -> u32 {
    order_hash((u32::from(seed) << 16) | u32::from(t))
}

pub fn extension_order(seed: u16, cookie: bool) -> ([u16; MAX_LINK_EXTENSIONS], usize) {
    let mut order = [0u16; MAX_LINK_EXTENSIONS];
    copy_prefix(&mut order, &EXTENSIONS);
    let n = if cookie {
        if let Some(last) = order.get_mut(EXTENSIONS.len()) {
            *last = E::COOKIE;
        }
        MAX_LINK_EXTENSIONS
    } else {
        EXTENSIONS.len()
    };
    sort_by_key(&mut order, n, seed);
    (order, n)
}

fn sort_by_key(order: &mut [u16; MAX_LINK_EXTENSIONS], n: usize, seed: u16) {
    let mut keys = [0u32; MAX_LINK_EXTENSIONS];
    let mut i = 0;
    // Bound: one pass per extension.
    while i < n {
        if let (Some(k), Some(t)) = (keys.get_mut(i), order.get(i)) {
            *k = order_key(seed, *t);
        }
        i += 1;
    }
    let mut i = 1;
    // Bound: one pass per extension after the first.
    while i < n {
        let mut j = i;
        // Bound: at most i passes, each moving one extension down by one place.
        while j > 0 && descending(&keys, j) {
            keys.swap(j - 1, j);
            order.swap(j - 1, j);
            j -= 1;
        }
        i += 1;
    }
}

fn descending(keys: &[u32; MAX_LINK_EXTENSIONS], j: usize) -> bool {
    match (keys.get(j - 1), keys.get(j)) {
        (Some(a), Some(b)) => a > b,
        _ => false,
    }
}

fn list16(w: &mut Writer<'_>, items: &[u16]) -> Result<(), Overflow> {
    let at = w.start_vector(2)?;
    messages::write_entries(w, items)?;
    w.end_vector(at, 2)
}

fn extension_body(w: &mut Writer<'_>, t: u16, h: &LinkHello<'_>) -> Result<(), Overflow> {
    match t {
        E::SERVER_NAME => {
            let list = w.start_vector(2)?;
            w.u8(0)?;
            w.vector(2, h.server_name)?;
            w.end_vector(list, 2)
        }
        E::STATUS_REQUEST => w.bytes(&[OCSP, 0, 0, 0, 0]),
        E::SUPPORTED_GROUPS => list16(w, &GROUPS),
        EC_POINT_FORMATS => w.bytes(&[1, 0]),
        E::SIGNATURE_ALGORITHMS => list16(w, &SCHEMES),
        E::SUPPORTED_VERSIONS => {
            w.u8(4)?;
            w.u16(TLS13)?;
            w.u16(TLS12)
        }
        E::PSK_KEY_EXCHANGE_MODES => w.bytes(&[1, PSK_DHE_KE]),
        E::KEY_SHARE => {
            let list = w.start_vector(2)?;
            w.u16(h.share_group)?;
            w.vector(2, h.share)?;
            w.end_vector(list, 2)
        }
        E::COOKIE => w.vector(2, h.cookie.unwrap_or_default()),
        _ => Ok(()),
    }
}

trait Extensions {
    fn extension(&self, w: &mut Writer<'_>, t: u16) -> Result<(), Overflow>;
}

impl Extensions for LinkHello<'_> {
    fn extension(&self, w: &mut Writer<'_>, t: u16) -> Result<(), Overflow> {
        w.u16(t)?;
        let ext = w.start_vector(2)?;
        extension_body(w, t, self)?;
        w.end_vector(ext, 2)
    }
}

fn write_extensions<X: Extensions + Copy>(
    w: &mut Writer<'_>,
    x: X,
    order: &[u16],
) -> Result<(), Overflow> {
    let mut i = 0;
    let mut res = Ok(());
    // Bound: one pass per extension.
    while res.is_ok() && i < order.len() {
        res = x.extension(w, order.get(i).copied().unwrap_or_default());
        i += 1;
    }
    res
}

fn write_hello(w: &mut Writer<'_>, h: &LinkHello<'_>) -> Result<(), Overflow> {
    w.u8(ht::CLIENT_HELLO)?;
    let body = w.start_vector(3)?;
    w.u16(TLS12)?;
    w.bytes(h.random)?;
    w.vector(1, h.session_id)?;
    let suites = w.start_vector(2)?;
    messages::write_entries(w, &SUITES_13)?;
    messages::write_entries(w, &SUITES_12)?;
    w.u16(EMPTY_RENEGOTIATION_INFO_SCSV)?;
    w.end_vector(suites, 2)?;
    w.vector(1, &[0])?;
    let exts = w.start_vector(2)?;
    let (order, n) = extension_order(h.order_seed, h.cookie.is_some());
    write_extensions(w, *h, order.get(..n).unwrap_or_default())?;
    w.end_vector(exts, 2)?;
    w.end_vector(body, 3)
}

pub(crate) fn encode_link_hello(h: &LinkHello<'_>) -> Result<Vec<u8>, Overflow> {
    if h.server_name.len() > MAX_NAME_LEN || h.share.len() > MAX_SHARE {
        return Err(Overflow);
    }
    let cookie = h.cookie;
    let capacity = match cookie {
        Some(_) => MAX_LINK_HELLO,
        None => MAX_LINK_HELLO - MAX_COOKIE,
    };
    let mut buf = vec![0u8; capacity];
    let mut w = Writer::new(&mut buf);
    write_hello(&mut w, h)?;
    let n = w.len();
    buf.truncate(n);
    Ok(buf)
}
