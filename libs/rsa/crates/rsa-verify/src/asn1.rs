use crate::integer::{less_than, strip_leading_zeros};
use crate::oids;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Oid<'a>(pub &'a [u8]);

impl Oid<'_> {
    pub(crate) fn is(self, known: &[u8]) -> bool {
        self.0 == known
    }
}

pub const RSA_ENCRYPTION: Oid<'static> = Oid(&oids::RSA_ENCRYPTION);
pub const ID_MGF1: Oid<'static> = Oid(&oids::ID_MGF1);
pub const ID_RSASSA_PSS: Oid<'static> = Oid(&oids::ID_RSASSA_PSS);
pub const ID_SHA1: Oid<'static> = Oid(&oids::ID_SHA1);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Integer<'a>(pub &'a [u8]);

impl Integer<'_> {
    #[must_use]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `is_negative_spec` proves every index in range"
    )]
    pub const fn is_negative(self) -> bool {
        !self.0.is_empty() && self.0[0] & 0x80 != 0
    }

    #[must_use]
    pub fn less_than(self, other: Integer<'_>) -> bool {
        assert!(
            !self.is_negative() && !other.is_negative(),
            "comparing nonnegative integers"
        );
        less_than(strip_leading_zeros(self.0), strip_leading_zeros(other.0))
    }

    #[must_use]
    pub fn equals(self, other: Integer<'_>) -> bool {
        minimal(self.0) == minimal(other.0)
    }

    #[must_use]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `to_usize_saturating_spec` proves every index in range"
    )]
    pub fn to_usize_saturating(self) -> usize {
        assert!(!self.is_negative(), "a length is nonnegative");
        let magnitude = strip_leading_zeros(self.0);
        let mut value: usize = 0;
        let mut i = 0;
        // Bound: `i` rises by one to `magnitude.len()`, and the first octet is nonzero, so the value
        // outgrows `usize` and the loop returns after nine octets at most.
        while i < magnitude.len() {
            if value > usize::MAX / 256 {
                return usize::MAX;
            }
            value = value * 256 + magnitude[i] as usize;
            i += 1;
        }
        value
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `minimal_spec` proves every index in range"
)]
fn minimal(octets: &[u8]) -> &[u8] {
    if octets.is_empty() {
        return &[0];
    }
    let mut start = 0;
    // Bound: `start` rises by one to the last octet.
    while start + 1 < octets.len() {
        let (first, second) = (octets[start], octets[start + 1]);
        if first != sign_octet(second) {
            break;
        }
        start += 1;
    }
    &octets[start..]
}

const fn sign_octet(octet: u8) -> u8 {
    if octet & 0x80 == 0 { 0x00 } else { 0xff }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SimpleParameters<'a> {
    Absent,
    Null,
    Other(&'a [u8]),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HashAlgorithm<'a> {
    pub algorithm: Oid<'a>,
    pub parameters: SimpleParameters<'a>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MaskGenParameters<'a> {
    Absent,
    HashAlgorithm(HashAlgorithm<'a>),
    Other(&'a [u8]),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MaskGenAlgorithm<'a> {
    pub algorithm: Oid<'a>,
    pub parameters: MaskGenParameters<'a>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RsassaPssParams<'a> {
    pub hash_algorithm: Option<HashAlgorithm<'a>>,
    pub mask_gen_algorithm: Option<MaskGenAlgorithm<'a>>,
    pub salt_length: Option<Integer<'a>>,
    pub trailer_field: Option<Integer<'a>>,
}

pub const SHA1: HashAlgorithm<'static> = HashAlgorithm {
    algorithm: Oid(&oids::ID_SHA1),
    parameters: SimpleParameters::Null,
};

pub(crate) const DEFAULT_SALT_LENGTH: [u8; 1] = [20];

pub(crate) const TRAILER_FIELD_BC: [u8; 1] = [1];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AlgorithmParameters<'a> {
    Absent,
    Null,
    RsassaPss(RsassaPssParams<'a>),
    Other(&'a [u8]),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AlgorithmIdentifier<'a> {
    pub algorithm: Oid<'a>,
    pub parameters: AlgorithmParameters<'a>,
}
