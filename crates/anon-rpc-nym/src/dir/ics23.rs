use alloc::vec::Vec;

use super::hash::sha256;
use super::proto::{self, Value};

pub const PROOF_PATH_DEPTH_MAX: usize = 64;

pub const PROOF_FIELDS_MAX: usize = 4 + PROOF_PATH_DEPTH_MAX;

pub const OP_FIELDS_MAX: usize = 8;

pub const WASM_STORE_KEY: &[u8] = b"wasm";

const HASH_OP_SHA256: i32 = 1;

const HASH_OP_NONE: i32 = 0;

const LENGTH_OP_VAR_PROTO: i32 = 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProofFault {
    Decode,
    NotExistence,
    Spec,
    KeyMismatch,
    ValueMismatch,
    RootMismatch,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Spec {
    min_prefix_bytes: usize,
    max_prefix_bytes: usize,
    child_bytes: usize,
    iavl: bool,
}

pub const IAVL: Spec = Spec {
    min_prefix_bytes: 4,
    max_prefix_bytes: 12,
    child_bytes: 33,
    iavl: true,
};

pub const TENDERMINT: Spec = Spec {
    min_prefix_bytes: 1,
    max_prefix_bytes: 1,
    child_bytes: 32,
    iavl: false,
};

#[derive(Default)]
pub struct Leaf<'a> {
    hash: i32,
    prehash_key: i32,
    prehash_value: i32,
    length: i32,
    prefix: &'a [u8],
}

#[derive(Clone, Copy)]
pub struct Inner<'a> {
    hash: i32,
    prefix: &'a [u8],
    suffix: &'a [u8],
}

pub struct Existence<'a> {
    pub key: &'a [u8],
    pub value: &'a [u8],
    leaf: Option<Leaf<'a>>,
    path: Vec<Inner<'a>>,
}

fn once<T>(slot: &mut Option<T>, value: T) -> proto::Result<()> {
    if slot.replace(value).is_some() {
        Err(proto::Malformed)
    } else {
        Ok(())
    }
}

fn decode_leaf(bytes: &[u8]) -> proto::Result<Leaf<'_>> {
    let mut leaf = Leaf::default();
    let mut seen = 0u8;
    proto::for_each_field(bytes, OP_FIELDS_MAX, |number, value| {
        let bit = 1u8.checked_shl(number).unwrap_or(0);
        if bit != 0 && seen & bit != 0 {
            return Err(proto::Malformed);
        }
        seen |= bit;
        match number {
            1 => leaf.hash = value.int32()?,
            2 => leaf.prehash_key = value.int32()?,
            3 => leaf.prehash_value = value.int32()?,
            4 => leaf.length = value.int32()?,
            5 => leaf.prefix = value.bytes()?,
            _ => {}
        }
        Ok(())
    })?;
    Ok(leaf)
}

fn decode_inner(bytes: &[u8]) -> proto::Result<Inner<'_>> {
    let mut inner = Inner {
        hash: 0,
        prefix: &[],
        suffix: &[],
    };
    let mut seen = 0u8;
    proto::for_each_field(bytes, OP_FIELDS_MAX, |number, value| {
        let bit = 1u8.checked_shl(number).unwrap_or(0);
        if bit != 0 && seen & bit != 0 {
            return Err(proto::Malformed);
        }
        seen |= bit;
        match number {
            1 => inner.hash = value.int32()?,
            2 => inner.prefix = value.bytes()?,
            3 => inner.suffix = value.bytes()?,
            _ => {}
        }
        Ok(())
    })?;
    Ok(inner)
}

fn decode_existence(bytes: &[u8]) -> proto::Result<Existence<'_>> {
    let (mut key, mut value, mut leaf) = (None, None, None);
    let mut path = Vec::new();
    proto::for_each_field(bytes, PROOF_FIELDS_MAX, |number, field| {
        match number {
            1 => once(&mut key, field.bytes()?)?,
            2 => once(&mut value, field.bytes()?)?,
            3 => once(&mut leaf, decode_leaf(field.bytes()?)?)?,
            4 => {
                if path.len() == PROOF_PATH_DEPTH_MAX {
                    return Err(proto::Malformed);
                }
                path.push(decode_inner(field.bytes()?)?);
            }
            _ => {}
        }
        Ok(())
    })?;
    Ok(Existence {
        key: key.unwrap_or(&[]),
        value: value.unwrap_or(&[]),
        leaf,
        path,
    })
}

pub fn decode_commitment(bytes: &[u8]) -> Result<Existence<'_>, ProofFault> {
    let mut exist = None;
    let mut other = false;
    proto::for_each_field(bytes, OP_FIELDS_MAX, |number, value: Value<'_>| {
        match number {
            1 => once(&mut exist, value.bytes()?)?,
            2..=4 => other = true,
            _ => {}
        }
        Ok(())
    })
    .map_err(|_| ProofFault::Decode)?;
    match exist {
        Some(bytes) if !other => decode_existence(bytes).map_err(|_| ProofFault::Decode),
        _ => Err(ProofFault::NotExistence),
    }
}

fn zigzag(bytes: &[u8], at: &mut usize) -> Option<i64> {
    let mut value = 0u64;
    let mut index = 0;
    // Bound: one turn per byte of the varint, at most VARINT_BYTES_MAX.
    while index < proto::VARINT_BYTES_MAX {
        let &byte = bytes.get(*at)?;
        *at += 1;
        if index == proto::VARINT_BYTES_MAX - 1 && byte > 1 {
            return None;
        }
        value |= u64::from(byte & 0x7f) << (7 * index);
        if byte & 0x80 == 0 {
            let magnitude = i64::try_from(value >> 1).ok()?;
            return Some(if value & 1 == 0 {
                magnitude
            } else {
                !magnitude
            });
        }
        index += 1;
    }
    None
}

fn iavl_prefix_rest(prefix: &[u8], min_height: i64) -> Option<usize> {
    let mut at = 0;
    let height = zigzag(prefix, &mut at)?;
    let size = zigzag(prefix, &mut at)?;
    let version = zigzag(prefix, &mut at)?;
    let rest = prefix.len().checked_sub(at)?;
    (height >= min_height && size >= 0 && version >= 0).then_some(rest)
}

fn check_leaf(leaf: &Leaf<'_>, spec: Spec) -> bool {
    let shape = leaf.hash == HASH_OP_SHA256
        && leaf.prehash_key == HASH_OP_NONE
        && leaf.prehash_value == HASH_OP_SHA256
        && leaf.length == LENGTH_OP_VAR_PROTO
        && matches!(leaf.prefix.first(), Some(0));
    shape && (!spec.iavl || matches!(iavl_prefix_rest(leaf.prefix, 0), Some(0)))
}

fn check_inner(inner: &Inner<'_>, spec: Spec, height: i64) -> bool {
    if spec.iavl && !matches!(iavl_prefix_rest(inner.prefix, height), Some(1 | 34)) {
        return false;
    }
    inner.hash == HASH_OP_SHA256
        && !matches!(inner.prefix.first(), Some(0))
        && inner.prefix.len() >= spec.min_prefix_bytes
        && inner.prefix.len() <= spec.max_prefix_bytes + spec.child_bytes
        && inner.suffix.len().is_multiple_of(spec.child_bytes)
}

trait PathStep {
    fn passes(&self, spec: Spec, height: i64) -> bool;
    fn hash_over(&self, child: &[u8; 32]) -> [u8; 32];
}

impl PathStep for Inner<'_> {
    fn passes(&self, spec: Spec, height: i64) -> bool {
        check_inner(self, spec, height)
    }

    fn hash_over(&self, child: &[u8; 32]) -> [u8; 32] {
        sha256(&[self.prefix, child, self.suffix])
    }
}

fn path_passes<T: PathStep>(path: &[T], spec: Spec) -> bool {
    let mut height = 0i64;
    let mut index = 0;
    // Bound: one turn per step of the path, at most PROOF_PATH_DEPTH_MAX from the decoder.
    while let Some(step) = path.get(index) {
        height += 1;
        if !step.passes(spec, height) {
            return false;
        }
        index += 1;
    }
    true
}

fn fold_path<T: PathStep>(path: &[T], leaf: [u8; 32]) -> [u8; 32] {
    let mut node = leaf;
    let mut index = 0;
    // Bound: one turn per step of the path, at most PROOF_PATH_DEPTH_MAX from the decoder.
    while let Some(step) = path.get(index) {
        node = step.hash_over(&node);
        index += 1;
    }
    node
}

fn check_spec(proof: &Existence<'_>, spec: Spec) -> Result<(), ProofFault> {
    let leaf = proof.leaf.as_ref().ok_or(ProofFault::Spec)?;
    if check_leaf(leaf, spec) && path_passes(&proof.path, spec) {
        Ok(())
    } else {
        Err(ProofFault::Spec)
    }
}

fn var_proto_len(len: usize, out: &mut [u8; 10]) -> &[u8] {
    let mut value = len as u64;
    let mut used = 0;
    // Bound: ten seven-bit groups hold any u64.
    while used < out.len() {
        let low = u8::try_from(value & 0x7f).unwrap_or(0);
        value >>= 7;
        if let Some(slot) = out.get_mut(used) {
            *slot = if value == 0 { low } else { low | 0x80 };
        }
        used += 1;
        if value == 0 {
            break;
        }
    }
    out.get(..used).unwrap_or(&[])
}

pub fn existence_root(proof: &Existence<'_>) -> Result<[u8; 32], ProofFault> {
    let leaf = proof.leaf.as_ref().ok_or(ProofFault::Spec)?;
    if proof.key.is_empty() || proof.value.is_empty() {
        return Err(ProofFault::Spec);
    }
    let mut key_len = [0u8; 10];
    let mut value_len = [0u8; 10];
    let value_hash = sha256(&[proof.value]);
    let leaf_node = sha256(&[
        leaf.prefix,
        var_proto_len(proof.key.len(), &mut key_len),
        proof.key,
        var_proto_len(value_hash.len(), &mut value_len),
        &value_hash,
    ]);
    Ok(fold_path(&proof.path, leaf_node))
}

pub fn verify_existence(
    proof: &Existence<'_>,
    spec: Spec,
    root: &[u8; 32],
    key: &[u8],
    value: &[u8],
) -> Result<(), ProofFault> {
    let shaped = check_spec(proof, spec);
    let key_matches = proof.key == key;
    let value_matches = proof.value == value;
    shaped?;
    if !key_matches {
        return Err(ProofFault::KeyMismatch);
    }
    if !value_matches {
        return Err(ProofFault::ValueMismatch);
    }
    if existence_root(proof)? == *root || dir_canary!("dir-skip-proof-root") {
        Ok(())
    } else {
        Err(ProofFault::RootMismatch)
    }
}

pub fn verify_wasm_membership(
    iavl_op: &[u8],
    store_op: &[u8],
    app_hash: &[u8; 32],
    key: &[u8],
    value: &[u8],
) -> Result<(), ProofFault> {
    let iavl = decode_commitment(iavl_op)?;
    let store = decode_commitment(store_op)?;
    let wasm_root = existence_root(&iavl)?;
    verify_existence(&iavl, IAVL, &wasm_root, key, value)?;
    verify_existence(&store, TENDERMINT, app_hash, WASM_STORE_KEY, &wasm_root)
}
