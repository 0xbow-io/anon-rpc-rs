use crate::codec::Reader;
use crate::error::{AlertDescription, Error, Reason};
use crate::messages::{Extensions, ServerHello, TLS13, extension_type as E};

#[derive(Clone, Copy, Debug)]
pub struct Offer<'a> {
    pub session_id: &'a [u8],
    pub cipher_suites: &'a [u16],
    pub versions: &'a [u16],
    pub groups: &'a [u16],
    pub key_share_groups: &'a [u16],
    pub psk_count: usize,
    pub psk_modes: &'a [u8],
    pub extensions: &'a [u16],
}

pub const DOWNGRADE_SENTINELS: [[u8; 8]; 2] = [
    [0x44, 0x4f, 0x57, 0x4e, 0x47, 0x52, 0x44, 0x01],
    [0x44, 0x4f, 0x57, 0x4e, 0x47, 0x52, 0x44, 0x00],
];

fn ensure(c: bool, a: AlertDescription, r: Reason) -> Result<(), Error> {
    if c { Ok(()) } else { Err(Error::Local(a, r)) }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `u16_of_spec` proves every index in range"
)]
fn u16_of(data: &[u8]) -> u16 {
    assert!(data.len() >= 2, "the extension was decoded with its field");
    u16::from_be_bytes([data[0], data[1]])
}

#[expect(
    clippy::large_types_passed_by_value,
    reason = "the methods of Extensions take it by value, for extraction"
)]
#[expect(
    clippy::manual_map,
    reason = "Aeneas extracts no function passed to Option::map"
)]
fn find_u16(exts: Extensions<'_>, t: u16) -> Option<u16> {
    match exts.find(t) {
        Some(d) => Some(u16_of(d)),
        None => None,
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `check_server_hello_common_spec` proves every index in range"
)]
pub fn check_server_hello_common(
    o: &Offer<'_>,
    sh: &ServerHello<'_>,
    retry: bool,
) -> Result<u16, Error> {
    let ip = AlertDescription::IllegalParameter;
    ensure(
        sh.session_id_echo == o.session_id,
        ip,
        Reason::SessionIdEcho,
    )?;
    ensure(
        o.cipher_suites.contains(&sh.cipher_suite),
        ip,
        Reason::CipherSuite,
    )?;
    ensure(sh.compression == 0, ip, Reason::Compression)?;
    let Some(v) = sh.extensions.find(E::SUPPORTED_VERSIONS) else {
        let tail = &sh.random[24..32];
        let sentinel = tail == DOWNGRADE_SENTINELS[0] || tail == DOWNGRADE_SENTINELS[1];
        ensure(!sentinel, ip, Reason::Version)?;
        return Err(Error::Local(
            AlertDescription::ProtocolVersion,
            Reason::Version,
        ));
    };
    let v = u16_of(v);
    ensure(
        o.versions.contains(&v) && v >= TLS13,
        ip,
        Reason::SelectedVersion,
    )?;
    ensure(
        all_offered(o.extensions, sh.extensions, retry),
        AlertDescription::UnsupportedExtension,
        Reason::UnofferedExtension,
    )?;
    Ok(v)
}

#[expect(
    clippy::large_types_passed_by_value,
    reason = "Aeneas extracts no loop over a borrow of a value that holds borrows"
)]
pub(crate) fn all_offered(offered: &[u16], exts: Extensions<'_>, retry: bool) -> bool {
    let mut i = 0;
    // Bound: one pass per extension in the block.
    while i < exts.len() && is_offered(offered, exts.kind(i), retry) {
        i += 1;
    }
    i == exts.len()
}

fn is_offered(offered: &[u16], t: u16, retry: bool) -> bool {
    offered.contains(&t) || (retry && t == E::COOKIE)
}

#[derive(Clone, Copy, Debug)]
pub struct RetryRequest<'a> {
    pub cipher_suite: u16,
    pub version: u16,
    pub group: Option<u16>,
    pub cookie: Option<&'a [u8]>,
}

pub fn check_hello_retry_request<'a>(
    o: &Offer<'_>,
    hrr: &ServerHello<'a>,
) -> Result<RetryRequest<'a>, Error> {
    let version = check_server_hello_common(o, hrr, true)?;
    let ip = AlertDescription::IllegalParameter;
    let asked = find_u16(hrr.extensions, E::KEY_SHARE);
    ensure(
        is_new_share(o.groups, o.key_share_groups, asked),
        ip,
        Reason::RetryGroup,
    )?;
    let cookie = cookie_to_echo(hrr.extensions)?;
    ensure(
        asked.is_some() || cookie.is_some(),
        ip,
        Reason::RetryNoChange,
    )?;
    Ok(RetryRequest {
        cipher_suite: hrr.cipher_suite,
        version,
        group: asked,
        cookie,
    })
}

#[expect(
    clippy::large_types_passed_by_value,
    reason = "the methods of Extensions take it by value, for extraction"
)]
fn cookie_to_echo(exts: Extensions<'_>) -> Result<Option<&[u8]>, Error> {
    let Some(d) = exts.find(E::COOKIE) else {
        return Ok(None);
    };
    Ok(Some(Reader::new(d).vector(2, 1, 0xffff)?))
}

fn is_new_share(groups: &[u16], shared: &[u16], asked: Option<u16>) -> bool {
    match asked {
        Some(g) => groups.contains(&g) && !shared.contains(&g),
        None => true,
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Selection<'a> {
    pub cipher_suite: u16,
    pub key_share: Option<(u16, &'a [u8])>,
    pub psk: Option<u16>,
}

pub fn check_server_hello<'a>(
    o: &Offer<'_>,
    retry: Option<RetryRequest<'_>>,
    sh: &ServerHello<'a>,
) -> Result<Selection<'a>, Error> {
    let version = check_server_hello_common(o, sh, false)?;
    let key_share = selected_key_share(sh.extensions)?;
    let psk = find_u16(sh.extensions, E::PRE_SHARED_KEY);
    if let Some(hrr) = retry {
        let same = sh.cipher_suite == hrr.cipher_suite && version == hrr.version;
        ensure(
            same && keeps_group(hrr.group, key_share),
            AlertDescription::IllegalParameter,
            Reason::RetryMismatch,
        )?;
    }
    check_keys(o, key_share, psk)?;
    Ok(Selection {
        cipher_suite: sh.cipher_suite,
        key_share,
        psk,
    })
}

#[expect(
    clippy::large_types_passed_by_value,
    reason = "the methods of Extensions take it by value, for extraction"
)]
fn selected_key_share(exts: Extensions<'_>) -> Result<Option<(u16, &[u8])>, Error> {
    let Some(d) = exts.find(E::KEY_SHARE) else {
        return Ok(None);
    };
    let mut r = Reader::new(d);
    let code = r.u16()?;
    Ok(Some((code, r.vector(2, 1, 0xffff)?)))
}

fn keeps_group(asked: Option<u16>, key_share: Option<(u16, &[u8])>) -> bool {
    match (asked, key_share) {
        (Some(asked), Some((chosen, _))) => chosen == asked,
        _ => true,
    }
}

fn check_keys(
    o: &Offer<'_>,
    key_share: Option<(u16, &[u8])>,
    psk: Option<u16>,
) -> Result<(), Error> {
    let ip = AlertDescription::IllegalParameter;
    let shared = key_share.is_some();
    if let Some((chosen, _)) = key_share {
        ensure(
            o.key_share_groups.contains(&chosen),
            ip,
            Reason::KeyShareGroup,
        )?;
    }
    let Some(i) = psk else {
        return ensure(
            shared,
            AlertDescription::MissingExtension,
            Reason::MissingKeyShare,
        );
    };
    ensure(usize::from(i) < o.psk_count, ip, Reason::PreSharedKey)?;
    ensure(shared || o.psk_modes.contains(&0), ip, Reason::PreSharedKey)
}

pub fn check_encrypted_extensions<'a>(
    o: &Offer<'_>,
    selected_psk: Option<u16>,
    ee: Extensions<'a>,
) -> Result<Option<&'a [u8]>, Error> {
    ensure(
        all_offered(o.extensions, ee, false),
        AlertDescription::UnsupportedExtension,
        Reason::UnofferedExtension,
    )?;
    if ee.find(E::EARLY_DATA).is_some() {
        ensure(
            selected_psk == Some(0),
            AlertDescription::IllegalParameter,
            Reason::PreSharedKey,
        )?;
    }
    let Some(alpn) = ee.find(E::ALPN) else {
        return Ok(None);
    };
    let mut r = Reader::new(alpn);
    let mut list = Reader::new(r.vector(2, 2, 0xffff)?);
    Ok(Some(list.vector(1, 1, 255)?))
}
