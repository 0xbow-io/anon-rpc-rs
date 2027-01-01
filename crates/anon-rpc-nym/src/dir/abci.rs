use alloc::string::String;
use alloc::vec::Vec;

use super::config::Network;
use super::error::{DirError, Part, ProvenKey};
use super::ics23::verify_wasm_membership;
use super::json::{Cursor, Malformed, quoted_u64};
use super::text::hex_lower;

pub const PROOF_BODY_BYTES_MAX: usize = 64 * 1024;

pub const PROVEN_VALUE_BYTES_MAX: usize = 32 * 1024;

const ABCI_MEMBERS_MAX: usize = 16;

const PROOF_OPS: usize = 2;

pub const ROLES: usize = 5;

pub fn wasm_key(network: &Network, key: ProvenKey, bucket: u8) -> Vec<u8> {
    let mut out = Vec::new();
    out.push(3);
    out.extend_from_slice(&network.mixnet.raw);
    let (namespace, middle, last): (&[u8], &[u8], &[u8]) = match key {
        ProvenKey::ActiveRoles => (b"", b"", b"active_roles"),
        ProvenKey::KeyRotation => (b"", b"", b"key_rot_state"),
        ProvenKey::Interval => (b"", b"", b"ci"),
        ProvenKey::RolesMetadata => (b"roles_metadata", b"", &[bucket]),
        ProvenKey::Role(_) => (b"roles", &[bucket], b""),
    };
    for part in [namespace, middle] {
        if !part.is_empty() {
            let len = u16::try_from(part.len()).unwrap_or(u16::MAX);
            out.extend_from_slice(&len.to_be_bytes());
            out.extend_from_slice(part);
        }
    }
    out.extend_from_slice(last);
    if let ProvenKey::Role(role) = key {
        out.push(role);
    }
    out
}

pub fn query_path(network: &Network, key: &[u8], height: u64) -> String {
    let mut path = String::new();
    path.push_str(network.rpc_base);
    path.push_str("/abci_query?path=%22%2Fstore%2Fwasm%2Fkey%22&data=0x");
    hex_lower(key, &mut path);
    path.push_str("&height=");
    push_decimal(&mut path, height);
    path.push_str("&prove=true");
    path
}

pub fn push_decimal(out: &mut String, value: u64) {
    let mut digits = [0u8; 20];
    let mut at = digits.len();
    let mut rest = value;
    // Bound: a u64 has at most 20 decimal digits.
    loop {
        at -= 1;
        if let Some(slot) = digits.get_mut(at) {
            *slot = b'0' + u8::try_from(rest % 10).unwrap_or(0);
        }
        rest /= 10;
        if rest == 0 || at == 0 {
            break;
        }
    }
    for &digit in digits.get(at..).unwrap_or(&[]) {
        out.push(char::from(digit));
    }
}

#[derive(Default)]
struct Response {
    code: Option<u64>,
    key: Vec<u8>,
    value: Vec<u8>,
    height: Option<u64>,
    ops: Vec<Op>,
}

fn b64(text: &[u8], out: &mut Vec<u8>) -> Result<(), Malformed> {
    if text.len() > PROOF_BODY_BYTES_MAX {
        return Err(Malformed);
    }
    *out = ct_base64::vartime_decode_in_place(text.to_vec(), ct_base64::Alphabet::Standard)
        .map_err(|_| Malformed)?;
    Ok(())
}

struct Op {
    kind: Vec<u8>,
    key: Vec<u8>,
    data: Vec<u8>,
}

fn op(cursor: &mut Cursor<'_>) -> Result<Op, Malformed> {
    let (mut kind, mut key, mut data) = (Vec::new(), Vec::new(), Vec::new());
    cursor.members(ABCI_MEMBERS_MAX, |name, cursor| {
        match name.plain()? {
            b"type" => cursor.string()?.unescape_into(&mut kind)?,
            b"key" => b64(cursor.string()?.plain()?, &mut key)?,
            b"data" => b64(cursor.string()?.plain()?, &mut data)?,
            _ => cursor.skip()?,
        }
        Ok(())
    })?;
    Ok(Op { kind, key, data })
}

fn response(cursor: &mut Cursor<'_>, out: &mut Response) -> Result<(), Malformed> {
    cursor.members(ABCI_MEMBERS_MAX, |name, cursor| {
        match name.plain()? {
            b"code" => out.code = Some(cursor.u64()?),
            b"key" => b64(cursor.string()?.plain()?, &mut out.key)?,
            b"value" => b64(cursor.string()?.plain()?, &mut out.value)?,
            b"height" => out.height = Some(quoted_u64(cursor)?),
            b"proofOps" => {
                cursor.members(ABCI_MEMBERS_MAX, |name, cursor| {
                    if name.plain()? != b"ops" {
                        return cursor.skip();
                    }
                    cursor.elements(PROOF_OPS, |cursor| {
                        out.ops.push(op(cursor)?);
                        Ok(())
                    })?;
                    Ok(())
                })?;
            }
            _ => cursor.skip()?,
        }
        Ok(())
    })?;
    Ok(())
}

fn parse(body: &[u8]) -> Result<Response, Malformed> {
    let mut out = Response::default();
    let mut cursor = Cursor::new(body);
    cursor.members(ABCI_MEMBERS_MAX, |name, cursor| {
        if name.plain()? != b"result" {
            return cursor.skip();
        }
        cursor.members(ABCI_MEMBERS_MAX, |name, cursor| {
            if name.plain()? == b"response" {
                response(cursor, &mut out)
            } else {
                cursor.skip()
            }
        })?;
        Ok(())
    })?;
    cursor.end()?;
    Ok(out)
}

pub fn proven_value(
    body: &[u8],
    which: ProvenKey,
    key: &[u8],
    height: u64,
    app_hash: &[u8; 32],
) -> Result<Vec<u8>, DirError> {
    let part = Part::Proof;
    if body.len() > PROOF_BODY_BYTES_MAX {
        return Err(DirError::TooLarge(part));
    }
    let response = parse(body).map_err(|_| DirError::Malformed(part))?;
    if response.code != Some(0) || response.value.is_empty() {
        return Err(DirError::Incomplete(part));
    }
    if response.height != Some(height) {
        return Err(DirError::HeightMismatch(part));
    }
    if response.value.len() > PROVEN_VALUE_BYTES_MAX {
        return Err(DirError::TooLarge(part));
    }
    let [
        Op {
            kind: iavl_type,
            key: iavl_key,
            data: iavl,
        },
        Op {
            kind: store_type,
            key: store_key,
            data: store,
        },
    ] = response.ops.as_slice()
    else {
        return Err(DirError::Malformed(part));
    };
    let shape = iavl_type == b"ics23:iavl"
        && store_type == b"ics23:simple"
        && iavl_key == key
        && store_key == super::ics23::WASM_STORE_KEY
        && response.key == key;
    if !shape {
        return Err(DirError::Malformed(part));
    }
    verify_wasm_membership(iavl, store, app_hash, key, &response.value)
        .map_err(|fault| DirError::Proof { key: which, fault })?;
    Ok(response.value)
}
