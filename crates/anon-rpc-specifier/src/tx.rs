use ecc_k256::{SecretKey, ecdsa};

use crate::{address::Address, rlp};

pub const EIP1559_TYPE: u8 = 0x02;
const EIP155_V_OFFSET: u128 = 35;
const EMPTY_LIST_BYTES: usize = 1;
const SIGNATURE_FIELDS_BYTES_MAX: usize = 1 + 2 * 33 + 17;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fees {
    Eip1559 {
        max_fee_per_gas: u128,
        max_priority_fee_per_gas: u128,
    },
    Legacy {
        gas_price: u128,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Transaction<'a> {
    pub chain_id: u64,
    pub nonce: u64,
    pub gas_limit: u64,
    pub fees: Fees,
    pub to: Option<Address>,
    pub input: &'a [u8],
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Signed {
    pub raw: Vec<u8>,
    pub hash: [u8; 32],
}

struct Signature {
    y_odd: bool,
    r: [u8; 32],
    s: [u8; 32],
}

impl Transaction<'_> {
    fn recipient(&self) -> &[u8] {
        self.to.as_ref().map_or(&[], |to| to.0.as_slice())
    }

    fn body_len(&self) -> usize {
        let common = rlp::u128_len(u128::from(self.nonce))
            + rlp::u128_len(u128::from(self.gas_limit))
            + rlp::bytes_len(self.recipient())
            + rlp::u128_len(0)
            + rlp::bytes_len(self.input);
        match self.fees {
            Fees::Eip1559 {
                max_fee_per_gas,
                max_priority_fee_per_gas,
            } => {
                common
                    + rlp::u128_len(u128::from(self.chain_id))
                    + rlp::u128_len(max_priority_fee_per_gas)
                    + rlp::u128_len(max_fee_per_gas)
                    + EMPTY_LIST_BYTES
            }
            Fees::Legacy { gas_price } => common + rlp::u128_len(gas_price),
        }
    }

    fn push_body(&self, out: &mut Vec<u8>) {
        match self.fees {
            Fees::Eip1559 {
                max_fee_per_gas,
                max_priority_fee_per_gas,
            } => {
                rlp::push_u128(out, u128::from(self.chain_id));
                rlp::push_u128(out, u128::from(self.nonce));
                rlp::push_u128(out, max_priority_fee_per_gas);
                rlp::push_u128(out, max_fee_per_gas);
                self.push_call(out);
                rlp::push_list_header(out, 0);
            }
            Fees::Legacy { gas_price } => {
                rlp::push_u128(out, u128::from(self.nonce));
                rlp::push_u128(out, gas_price);
                self.push_call(out);
            }
        }
    }

    fn push_call(&self, out: &mut Vec<u8>) {
        rlp::push_u128(out, u128::from(self.gas_limit));
        rlp::push_bytes(out, self.recipient());
        rlp::push_u128(out, 0);
        rlp::push_bytes(out, self.input);
    }

    fn is_typed(&self) -> bool {
        matches!(self.fees, Fees::Eip1559 { .. })
    }

    fn legacy_chain_tail_len(&self) -> usize {
        rlp::u128_len(u128::from(self.chain_id)) + 2 * rlp::u128_len(0)
    }

    pub fn signing_payload(&self) -> Vec<u8> {
        let body_len = self.body_len();
        let payload_len = if self.is_typed() {
            body_len
        } else {
            body_len + self.legacy_chain_tail_len()
        };
        let total = usize::from(self.is_typed()) + rlp::list_len(payload_len);
        let mut out = Vec::with_capacity(total);
        if self.is_typed() {
            out.push(EIP1559_TYPE);
        }
        rlp::push_list_header(&mut out, payload_len);
        self.push_body(&mut out);
        if !self.is_typed() {
            rlp::push_u128(&mut out, u128::from(self.chain_id));
            rlp::push_u128(&mut out, 0);
            rlp::push_u128(&mut out, 0);
        }
        assert_eq!(
            out.len(),
            total,
            "the payload is as long as its header says"
        );
        out
    }

    pub fn signing_hash(&self) -> [u8; 32] {
        crate::keccak256(&self.signing_payload())
    }

    pub fn sign(&self, key: &SecretKey) -> Result<Signed, ecc_k256::Error> {
        let digest = self.signing_hash();
        let (signature, recovery) = ecdsa::sign_prehash_unhardened(key, &digest)?;
        let bytes = signature.to_bytes();
        let mut r = [0_u8; 32];
        let mut s = [0_u8; 32];
        r.copy_from_slice(bytes.get(..32).unwrap_or_default());
        s.copy_from_slice(bytes.get(32..).unwrap_or_default());
        let raw = self.encode_signed(&Signature {
            y_odd: recovery.is_y_odd(),
            r,
            s,
        });
        let hash = crate::keccak256(&raw);
        Ok(Signed { raw, hash })
    }

    fn v(&self, y_odd: bool) -> u128 {
        if self.is_typed() {
            u128::from(y_odd)
        } else {
            u128::from(self.chain_id) * 2 + EIP155_V_OFFSET + u128::from(y_odd)
        }
    }

    fn encode_signed(&self, signature: &Signature) -> Vec<u8> {
        let v = self.v(signature.y_odd);
        let tail_len = rlp::u128_len(v) + rlp::uint_len(&signature.r) + rlp::uint_len(&signature.s);
        assert!(
            tail_len <= SIGNATURE_FIELDS_BYTES_MAX,
            "v, r and s fit their bound"
        );
        let payload_len = self.body_len() + tail_len;
        let total = usize::from(self.is_typed()) + rlp::list_len(payload_len);
        let mut out = Vec::with_capacity(total);
        if self.is_typed() {
            out.push(EIP1559_TYPE);
        }
        rlp::push_list_header(&mut out, payload_len);
        self.push_body(&mut out);
        rlp::push_u128(&mut out, v);
        rlp::push_uint(&mut out, &signature.r);
        rlp::push_uint(&mut out, &signature.s);
        assert_eq!(
            out.len(),
            total,
            "the transaction is as long as its header says"
        );
        out
    }
}

pub fn parse_private_key(text: &str) -> Option<SecretKey> {
    let bytes: [u8; 32] = crate::hex::decode_array(text)?;
    SecretKey::from_bytes(&bytes).ok()
}

pub fn address_of(key: &SecretKey) -> Address {
    Address::from_public_key(&key.public_key().point().to_uncompressed())
}
