pub mod json;
pub mod sqlite;

use alloc::string::String;
use alloc::vec::Vec;

use crate::dir::RELAYS_MAX as MICRODESCS_IMPORT_MAX;
use crate::path::cbt::{BUCKET_WIDTH_MS, Cbt, TIME_HISTORY_LEN};
use crate::path::guard::{Guard, GuardSet, GuardSetError, OrAddrs};
use crate::path::relay::RelayIds;
use crate::path::state;
use json::{JsonError, Tok};
use sqlite::{Db, DbError, PageSource, Value};

pub const ARTI_GUARDS: &str = "state/guards.json";
pub const ARTI_TIMEOUTS: &str = "state/circuit_timeouts.json";
pub const ARTI_DIR_DB: &str = "dir.sqlite3";
pub const ARTI_DIR_JOURNAL: &str = "dir.sqlite3-journal";
pub const ARTI_DIR_LOCK: &str = "dir.lock";
pub const ARTI_BLOB_DIR: &str = "dir_blobs/";
pub const ARTI_SCHEMA_VERSION: i64 = 3;
pub const BLOBS_MAX: usize = 16;
pub const CERTS_MAX: usize = 64;
pub const ORPORTS_MAX: usize = 8;
const BLOB_PREFIX: &str = "con_microdesc_sha3-256-";
const DIGEST_PREFIX: &str = "sha3-256-";
const SHA3_HEX_LEN: usize = 64;
const ED25519_B64_LEN: usize = 43;
const RSA_HEX_LEN: usize = 40;
const MICRODESC_START: &[u8] = b"onion-key";
const CERT_START: &[u8] = b"dir-key-certificate-version";
const TIMEOUTS_VERSION: &[u8] = b"1";
const FIELD_BYTES_MAX: usize = 128;
pub const MICRODESCS_BYTES_MAX: usize = crate::dir::DOCUMENTS_LEN_MAX;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ImportError {
    Json(JsonError),
    Db(DbError),
    BadGuards,
    BadTimeouts,
    Guards(GuardSetError),
    Schema,
    NoConsensus,
    BadBlobName,
    TooManyRows,
}

impl From<JsonError> for ImportError {
    fn from(error: JsonError) -> Self {
        ImportError::Json(error)
    }
}

impl From<DbError> for ImportError {
    fn from(error: DbError) -> Self {
        ImportError::Db(error)
    }
}

fn text<'a>(tokens: &[Tok<'a>], at: Option<usize>) -> Option<&'a [u8]> {
    match tokens.get(at?) {
        Some(Tok::Str(bytes)) => Some(bytes),
        _ => None,
    }
}

fn is_null(tokens: &[Tok<'_>], at: Option<usize>) -> bool {
    at.is_none_or(|at| tokens.get(at) == Some(&Tok::Scalar(b"null")))
}

fn hex_nibble(byte: u8) -> Option<u8> {
    char::from(byte)
        .to_digit(16)
        .and_then(|value| u8::try_from(value).ok())
}

fn hex<const N: usize>(field: &[u8]) -> Option<[u8; N]> {
    if field.len() != 2 * N {
        return None;
    }
    let mut out = [0u8; N];
    let (pairs, _) = field.as_chunks::<2>();
    for (byte, [high, low]) in out.iter_mut().zip(pairs) {
        *byte = (hex_nibble(*high)? << 4) | hex_nibble(*low)?;
    }
    Some(out)
}

fn ed25519(field: &[u8]) -> Option<[u8; 32]> {
    if field.len() != ED25519_B64_LEN {
        return None;
    }
    let bytes = ct_base64::decode(field, ct_base64::Alphabet::StandardUnpadded).ok()?;
    bytes.try_into().ok()
}

fn unix_s(field: &[u8]) -> Option<u64> {
    let body = field.strip_suffix(b"Z")?;
    let whole = match body.iter().position(|byte| *byte == b'.') {
        Some(dot) => {
            let (whole, fraction) = body.split_at(dot);
            let digits = fraction.get(1..)?;
            if digits.is_empty() || !digits.iter().all(u8::is_ascii_digit) {
                return None;
            }
            whole
        }
        None => body,
    };
    let text = core::str::from_utf8(whole).ok()?;
    u64::try_from(crate::dir::parse_time(text, b'T').ok()?).ok()
}

fn optional_s(tokens: &[Tok<'_>], at: Option<usize>) -> Result<Option<u64>, ImportError> {
    if is_null(tokens, at) {
        return Ok(None);
    }
    let field = text(tokens, at).ok_or(ImportError::BadGuards)?;
    unix_s(field).map(Some).ok_or(ImportError::BadGuards)
}

fn ipv4(field: &[u8]) -> Option<([u8; 4], u16)> {
    let colon = field.iter().position(|b| *b == b':')?;
    let (host, port) = field.split_at(colon);
    let mut octets = [0u8; 4];
    let mut parts = host.split(|b| *b == b'.');
    for octet in &mut octets {
        *octet = decimal(parts.next()?).and_then(|v| u8::try_from(v).ok())?;
    }
    if parts.next().is_some() {
        return None;
    }
    Some((
        octets,
        decimal(port.get(1..)?).and_then(|v| u16::try_from(v).ok())?,
    ))
}

fn decimal(field: &[u8]) -> Option<u32> {
    if field.is_empty() || field.len() > 5 || (field.len() > 1 && field.first() == Some(&b'0')) {
        return None;
    }
    field.iter().try_fold(0u32, |value, digit| {
        digit
            .is_ascii_digit()
            .then(|| value * 10 + u32::from(digit - b'0'))
    })
}

fn relay_ids(tokens: &[Tok<'_>], at: usize) -> Result<RelayIds, ImportError> {
    let fields = json::fields(tokens, at)?;
    let ed = text(tokens, json::field(&fields, "ed25519")).and_then(ed25519);
    let rsa = text(tokens, json::field(&fields, "rsa"))
        .filter(|rsa| rsa.len() == RSA_HEX_LEN)
        .and_then(hex::<20>);
    match (ed, rsa) {
        (Some(ed25519), Some(rsa)) => Ok(RelayIds { ed25519, rsa }),
        _ => Err(ImportError::BadGuards),
    }
}

fn first_ipv4(
    tokens: &[Tok<'_>],
    at: Option<usize>,
) -> Result<Option<([u8; 4], u16)>, ImportError> {
    let Some(at) = at else {
        return Ok(None);
    };
    let ports = json::elements(tokens, at)?;
    if ports.len() > ORPORTS_MAX {
        return Err(ImportError::BadGuards);
    }
    for port in ports {
        if let Some(found) = text(tokens, Some(port)).and_then(ipv4) {
            return Ok(Some(found));
        }
    }
    Ok(None)
}

fn guard(tokens: &[Tok<'_>], at: usize) -> Result<Option<Guard>, ImportError> {
    let fields = json::fields(tokens, at)?;
    let id = json::field(&fields, "id").ok_or(ImportError::BadGuards)?;
    let ids = relay_ids(tokens, id)?;
    let added = text(tokens, json::field(&fields, "added_at")).ok_or(ImportError::BadGuards)?;
    let added_at_s = unix_s(added).ok_or(ImportError::BadGuards)?;
    let confirmed_at_s = optional_s(tokens, json::field(&fields, "confirmed_at"))?;
    let unlisted_since_s = optional_s(tokens, json::field(&fields, "unlisted_since"))?;
    let disabled = !is_null(tokens, json::field(&fields, "disabled"));
    let transports = match json::field(&fields, "pt_targets") {
        Some(at) => !json::elements(tokens, at)?.is_empty(),
        None => false,
    };
    let ipv4 = first_ipv4(tokens, json::field(&fields, "orports"))?;
    let Some(ipv4) = ipv4.filter(|_| !disabled && !transports) else {
        return Ok(None);
    };
    let mut guard = Guard::new(ids, OrAddrs { ipv4, ipv6: None }, added_at_s);
    guard.confirmed_at_s = confirmed_at_s;
    guard.unlisted_since_s = unlisted_since_s;
    Ok(Some(guard))
}

pub fn guard_set(input: &[u8]) -> Result<GuardSet, ImportError> {
    let tokens = json::tokens(input)?;
    let top = json::fields(&tokens, 0)?;
    let default = json::field(&top, "default").ok_or(ImportError::BadGuards)?;
    let set = json::fields(&tokens, default)?;
    let listed = json::field(&set, "guards").ok_or(ImportError::BadGuards)?;
    let mut sample = Vec::new();
    for at in json::elements(&tokens, listed)? {
        if let Some(guard) = guard(&tokens, at)? {
            sample.push(guard);
        }
    }
    let mut confirmed = Vec::new();
    if let Some(at) = json::field(&set, "confirmed") {
        for at in json::elements(&tokens, at)? {
            confirmed.push(relay_ids(&tokens, at)?);
        }
    }
    GuardSet::from_parts(sample, confirmed).map_err(ImportError::Guards)
}

pub fn guards(input: &[u8]) -> Result<Vec<u8>, ImportError> {
    let set = guard_set(input)?;
    Ok(state::encode_guards(&set).into_bytes())
}

fn bin(tokens: &[Tok<'_>], at: usize) -> Result<(u32, u32), ImportError> {
    let pair = json::elements(tokens, at)?;
    let number = |at: Option<&usize>| match at.and_then(|at| tokens.get(*at)) {
        Some(Tok::Scalar(digits)) => decimal_u32(digits),
        _ => None,
    };
    match (pair.len(), number(pair.first()), number(pair.get(1))) {
        (2, Some(time_ms), Some(count)) => Ok((time_ms, count)),
        _ => Err(ImportError::BadTimeouts),
    }
}

fn decimal_u32(digits: &[u8]) -> Option<u32> {
    if digits.is_empty() || digits.len() > 10 || (digits.len() > 1 && digits.first() == Some(&b'0'))
    {
        return None;
    }
    let value = digits.iter().try_fold(0u64, |value, digit| {
        digit
            .is_ascii_digit()
            .then(|| value * 10 + u64::from(digit - b'0'))
    })?;
    u32::try_from(value).ok()
}

pub fn build_time_list(input: &[u8]) -> Result<Vec<u32>, ImportError> {
    let tokens = json::tokens(input)?;
    let top = json::fields(&tokens, 0)?;
    let version = json::field(&top, "version").and_then(|at| tokens.get(at));
    if version != Some(&Tok::Scalar(TIMEOUTS_VERSION)) {
        return Err(ImportError::BadTimeouts);
    }
    let histogram = json::field(&top, "histogram").ok_or(ImportError::BadTimeouts)?;
    let mut times = Vec::new();
    for at in json::elements(&tokens, histogram)? {
        let (time_ms, count) = bin(&tokens, at)?;
        if time_ms % BUCKET_WIDTH_MS != BUCKET_WIDTH_MS / 2 {
            return Err(ImportError::BadTimeouts);
        }
        let room = TIME_HISTORY_LEN - times.len();
        let take = usize::try_from(count).map_or(room, |count| count.min(room));
        times.resize(times.len() + take, time_ms);
    }
    Ok(times)
}

pub fn build_times(input: &[u8]) -> Result<Vec<u8>, ImportError> {
    let times = build_time_list(input)?;
    let cbt = Cbt::from_times(&times).map_err(|_| ImportError::BadTimeouts)?;
    Ok(state::encode_cbt(&cbt).into_bytes())
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DirCache {
    pub consensus_blob: String,
    pub blobs: Vec<String>,
    pub certs: Vec<u8>,
    pub microdescs: Vec<u8>,
    pub microdescs_count: usize,
}

fn check_schema<S: PageSource>(db: &mut Db<S>) -> Result<(), ImportError> {
    let root = db.table_root("TorSchemaMeta")?;
    let mut version = None;
    db.scan(root, |row| {
        let [name, row_version, ..] = row.columns::<3>()?;
        if name.bytes() == Some(b"TorDirStorage") {
            version = row_version.int();
        }
        Ok(())
    })?;
    if version == Some(ARTI_SCHEMA_VERSION) {
        Ok(())
    } else {
        Err(ImportError::Schema)
    }
}

fn blob_name(digest: &[u8]) -> Option<String> {
    let hex = digest.strip_prefix(DIGEST_PREFIX.as_bytes())?;
    if hex.len() != SHA3_HEX_LEN || !hex.iter().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return None;
    }
    let mut name = String::from(ARTI_BLOB_DIR);
    name.push_str(BLOB_PREFIX);
    name.push_str(core::str::from_utf8(hex).ok()?);
    Some(name)
}

fn latest_consensus<S: PageSource>(db: &mut Db<S>) -> Result<Vec<u8>, ImportError> {
    let root = db.table_root("Consensuses")?;
    let mut best: Option<(Vec<u8>, Vec<u8>)> = None;
    db.scan(root, |row| {
        let [_, _, valid_until, flavor, pending, _, digest] = row.columns::<7>()?;
        let (Some(valid_until), Some(digest)) = (valid_until.bytes(), digest.bytes()) else {
            return Err(DbError::BadRecord);
        };
        if flavor.bytes() != Some(b"microdesc") || pending != Value::Int(0) {
            return Ok(());
        }
        if valid_until.len() > FIELD_BYTES_MAX || digest.len() > FIELD_BYTES_MAX {
            return Err(DbError::BadRecord);
        }
        if best
            .as_ref()
            .is_none_or(|(until, _)| valid_until > until.as_slice())
        {
            best = Some((valid_until.to_vec(), digest.to_vec()));
        }
        Ok(())
    })?;
    best.map(|(_, digest)| digest)
        .ok_or(ImportError::NoConsensus)
}

fn blobs<S: PageSource>(
    db: &mut Db<S>,
    wanted: &[u8],
) -> Result<(String, Vec<String>), ImportError> {
    let root = db.table_root("ExtDocs")?;
    let mut found = None;
    let mut all = Vec::new();
    db.scan(root, |row| {
        let [digest, _, _, kind, filename] = row.columns::<5>()?;
        let (Some(digest), Some(filename)) = (digest.bytes(), filename.bytes()) else {
            return Err(DbError::BadRecord);
        };
        if kind.bytes() != Some(b"con_microdesc") {
            return Ok(());
        }
        let Some(name) = blob_name(digest) else {
            return Err(DbError::BadRecord);
        };
        if name.as_bytes().get(ARTI_BLOB_DIR.len()..) != Some(filename) {
            return Err(DbError::BadRecord);
        }
        if all.len() >= BLOBS_MAX {
            return Err(DbError::TooManyRows);
        }
        if digest == wanted {
            found = Some(name.clone());
        }
        all.push(name);
        Ok(())
    })?;
    let found = found.ok_or(ImportError::BadBlobName)?;
    Ok((found, all))
}

fn document_ok(bytes: &[u8], start: &[u8]) -> bool {
    bytes.starts_with(start)
        && bytes
            .get(start.len())
            .is_some_and(|b| matches!(b, b' ' | b'\n'))
        && bytes.ends_with(b"\n")
        && core::str::from_utf8(bytes).is_ok()
}

fn certs<S: PageSource>(db: &mut Db<S>) -> Result<Vec<u8>, ImportError> {
    let root = db.table_root("Authcerts")?;
    let mut out = Vec::new();
    let mut count = 0usize;
    db.scan(root, |row| {
        let [_, _, _, _, contents] = row.columns::<5>()?;
        let contents = contents.bytes().ok_or(DbError::BadRecord)?;
        count += 1;
        if count > CERTS_MAX {
            return Err(DbError::TooManyRows);
        }
        if document_ok(contents, CERT_START) {
            out.extend_from_slice(contents);
        }
        Ok(())
    })?;
    Ok(out)
}

struct Survey {
    rows: usize,
    total: usize,
    newest: Vec<u8>,
}

type Listed<'a> = (&'a [u8], &'a [u8]);

fn microdesc<'a>(row: &sqlite::Row<'a>) -> Result<Option<Listed<'a>>, DbError> {
    let [_, last_listed, contents] = row.columns::<3>()?;
    let (Some(last_listed), Some(contents)) = (last_listed.bytes(), contents.bytes()) else {
        return Err(DbError::BadRecord);
    };
    if last_listed.len() > FIELD_BYTES_MAX {
        return Err(DbError::BadRecord);
    }
    Ok(document_ok(contents, MICRODESC_START).then_some((last_listed, contents)))
}

fn survey<S: PageSource>(db: &mut Db<S>, root: u32) -> Result<Survey, ImportError> {
    let mut survey = Survey {
        rows: 0,
        total: 0,
        newest: Vec::new(),
    };
    db.scan(root, |row| {
        if let Some((last_listed, contents)) = microdesc(&row)? {
            survey.rows += 1;
            survey.total = survey.total.saturating_add(contents.len());
            if last_listed > survey.newest.as_slice() {
                survey.newest.clear();
                survey.newest.extend_from_slice(last_listed);
            }
        }
        Ok(())
    })?;
    Ok(survey)
}

fn microdescs<S: PageSource>(db: &mut Db<S>) -> Result<(Vec<u8>, usize), ImportError> {
    let root = db.table_root("Microdescs")?;
    let survey = survey(db, root)?;
    let newest_only = survey.rows > MICRODESCS_IMPORT_MAX;
    let keep = |last_listed: &[u8]| !newest_only || last_listed == survey.newest.as_slice();
    let (mut total, mut count) = (survey.total, survey.rows);
    if newest_only {
        (total, count) = (0, 0);
        db.scan(root, |row| {
            if let Some((last_listed, contents)) = microdesc(&row)?
                && keep(last_listed)
            {
                total = total.saturating_add(contents.len());
                count += 1;
            }
            Ok(())
        })?;
    }
    if count > MICRODESCS_IMPORT_MAX || total > MICRODESCS_BYTES_MAX {
        return Err(ImportError::TooManyRows);
    }
    let mut out = Vec::new();
    out.try_reserve_exact(total)
        .map_err(|_| ImportError::TooManyRows)?;
    db.scan(root, |row| {
        if let Some((last_listed, contents)) = microdesc(&row)?
            && keep(last_listed)
            && out.len() + contents.len() <= total
        {
            out.extend_from_slice(contents);
        }
        Ok(())
    })?;
    if out.len() != total {
        return Err(ImportError::TooManyRows);
    }
    Ok((out, count))
}

pub fn dir_cache<S: PageSource>(source: S) -> Result<DirCache, ImportError> {
    let mut db = Db::open(source)?;
    check_schema(&mut db)?;
    let digest = latest_consensus(&mut db)?;
    let (consensus_blob, blobs) = blobs(&mut db, &digest)?;
    let certs = certs(&mut db)?;
    let (microdescs, microdescs_count) = microdescs(&mut db)?;
    Ok(DirCache {
        consensus_blob,
        blobs,
        certs,
        microdescs,
        microdescs_count,
    })
}
