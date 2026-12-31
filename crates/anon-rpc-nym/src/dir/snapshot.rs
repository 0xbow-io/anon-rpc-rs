use alloc::boxed::Box;
use alloc::vec::Vec;

use super::config::{Contract, Network};
use super::error::DirError;
use super::hash::LTHASH_BYTES;
use super::json::{Cursor, Malformed, Str, quoted_u64};
use super::text::{base58_32, base58_64, hex_32};

pub const SNAPSHOT_DOMAIN_TAG: &[u8] = b"nym-directory-digest-snapshot-v1";

pub const SNAPSHOT_BODY_BYTES_MAX: usize = 16 * 1024;

const SNAPSHOT_MEMBERS_MAX: usize = 16;

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Snapshot {
    pub height: u64,
    pub app_hash: [u8; 32],
    pub accumulator: Box<[u8; LTHASH_BYTES]>,
    pub node_identities_hash: [u8; 32],
}

#[derive(Debug)]
pub struct Signed {
    pub snapshot: Snapshot,
    pub signer: [u8; 32],
    pub signature: [u8; 64],
}

#[derive(Default)]
struct Fields<'a> {
    chain_id: Option<Str<'a>>,
    contract: Option<Str<'a>>,
    height: Option<u64>,
    app_hash: Option<[u8; 32]>,
    accumulator: Option<Box<[u8; LTHASH_BYTES]>>,
    node_identities_hash: Option<[u8; 32]>,
}

fn accumulator(text: &[u8]) -> Result<Box<[u8; LTHASH_BYTES]>, Malformed> {
    let bytes = ct_base64::vartime_decode_in_place(text.to_vec(), ct_base64::Alphabet::Standard)
        .map_err(|_| Malformed)?;
    let fixed: Box<[u8; LTHASH_BYTES]> =
        bytes.into_boxed_slice().try_into().map_err(|_| Malformed)?;
    Ok(fixed)
}

fn snapshot_fields<'a>(cursor: &mut Cursor<'a>) -> Result<Fields<'a>, Malformed> {
    let mut fields = Fields::default();
    cursor.members(SNAPSHOT_MEMBERS_MAX, |key, cursor| {
        match key.plain()? {
            b"chain_id" => fields.chain_id = Some(cursor.string()?),
            b"contract" => fields.contract = Some(cursor.string()?),
            b"height" => fields.height = Some(quoted_u64(cursor)?),
            b"app_hash" => {
                fields.app_hash = Some(hex_32(cursor.string()?.plain()?).ok_or(Malformed)?);
            }
            b"accumulator" => fields.accumulator = Some(accumulator(cursor.string()?.plain()?)?),
            b"node_identities_hash" => {
                fields.node_identities_hash =
                    Some(hex_32(cursor.string()?.plain()?).ok_or(Malformed)?);
            }
            _ => cursor.skip()?,
        }
        Ok(())
    })?;
    Ok(fields)
}

pub fn parse_signed(
    body: &[u8],
    network: &Network,
    contract: &Contract,
) -> Result<Signed, DirError> {
    let part = contract.part;
    if body.len() > SNAPSHOT_BODY_BYTES_MAX {
        return Err(DirError::TooLarge(part));
    }
    let mut cursor = Cursor::new(body);
    let mut fields = None;
    let (mut signer, mut signature) = (None, None);
    cursor
        .members(SNAPSHOT_MEMBERS_MAX, |key, cursor| {
            match key.plain()? {
                b"snapshot" => fields = Some(snapshot_fields(cursor)?),
                b"signer" => signer = base58_32(cursor.string()?.plain()?),
                b"signature" => signature = base58_64(cursor.string()?.plain()?),
                _ => cursor.skip()?,
            }
            Ok(())
        })
        .and_then(|_| cursor.end())
        .map_err(|_| DirError::Malformed(part))?;
    let fields = fields.ok_or(DirError::Malformed(part))?;
    let in_scope = fields
        .chain_id
        .is_some_and(|c| c.eq_plain(network.chain_id.as_bytes()))
        && fields
            .contract
            .is_some_and(|c| c.eq_plain(contract.address.as_bytes()));
    if !in_scope {
        return Err(DirError::OutOfScope);
    }
    let snapshot = Snapshot {
        height: fields.height.ok_or(DirError::Malformed(part))?,
        app_hash: fields.app_hash.ok_or(DirError::Malformed(part))?,
        accumulator: fields.accumulator.ok_or(DirError::Malformed(part))?,
        node_identities_hash: fields
            .node_identities_hash
            .ok_or(DirError::Malformed(part))?,
    };
    Ok(Signed {
        snapshot,
        signer: signer.ok_or(DirError::Malformed(part))?,
        signature: signature.ok_or(DirError::Malformed(part))?,
    })
}

fn push_len_prefixed(buf: &mut Vec<u8>, bytes: &[u8]) {
    let len = u32::try_from(bytes.len()).unwrap_or(u32::MAX);
    buf.extend_from_slice(&len.to_le_bytes());
    buf.extend_from_slice(bytes);
}

pub fn signing_payload(snapshot: &Snapshot, network: &Network, contract: &Contract) -> Vec<u8> {
    let mut buf = Vec::new();
    buf.reserve_exact(SNAPSHOT_DOMAIN_TAG.len() + 64 + 32 + 32 + LTHASH_BYTES + 32);
    buf.extend_from_slice(SNAPSHOT_DOMAIN_TAG);
    push_len_prefixed(&mut buf, network.chain_id.as_bytes());
    push_len_prefixed(&mut buf, &contract.raw);
    buf.extend_from_slice(&snapshot.height.to_le_bytes());
    push_len_prefixed(&mut buf, &snapshot.app_hash);
    push_len_prefixed(&mut buf, snapshot.accumulator.as_slice());
    buf.extend_from_slice(&snapshot.node_identities_hash);
    buf
}

pub fn signature_verifies(signed: &Signed, network: &Network, contract: &Contract) -> bool {
    let payload = signing_payload(&signed.snapshot, network, contract);
    ed25519::verify_strict(&signed.signer, &payload, &signed.signature).is_ok()
}
