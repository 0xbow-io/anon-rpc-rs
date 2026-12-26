use ecc_field::{Modulus, limbs_from_be_bytes, limbs_to_be_bytes};

const FIXTURE: &str = include_str!("../fixtures/rsa-keys.txt");

const DER_SEQUENCE: u8 = 0x30;
const DER_INTEGER: u8 = 0x02;
const DER_LONG_LENGTH: u8 = 0x80;
const DER_LENGTH_OCTETS_MAX: usize = 2;
const PKCS1_PRIVATE_FIELDS: usize = 9;
const PKCS1_MODULUS: usize = 1;
const PKCS1_PUBLIC_EXPONENT: usize = 2;
const PKCS1_PRIME_P: usize = 4;
const PKCS1_PRIME_Q: usize = 5;
const PKCS1_EXPONENT_P: usize = 6;
const PKCS1_EXPONENT_Q: usize = 7;
const PKCS1_COEFFICIENT: usize = 8;
const PKCS1_SEPARATOR_OCTETS: usize = 3;

pub struct RsaKey {
    modulus: Vec<u8>,
    primes: [Vec<u8>; 2],
    exponents: [Vec<u8>; 2],
    coefficient: Vec<u64>,
    pub public_der: Vec<u8>,
    pub bits: u32,
}

impl RsaKey {
    pub fn sign_unprefixed(&self, digest: &[u8]) -> Vec<u8> {
        let len = self.modulus.len();
        assert!(
            digest.len() + PKCS1_SEPARATOR_OCTETS < len,
            "an RSA key from the fixture signs a digest shorter than its modulus"
        );
        let mut encoded = vec![0xff; len];
        encoded[0] = 0x00;
        encoded[1] = 0x01;
        encoded[len - digest.len() - 1] = 0x00;
        encoded[len - digest.len()..].copy_from_slice(digest);
        let message = limbs(&encoded);
        let [p, q] = &self.primes;
        let [dp, dq] = &self.exponents;
        let (sp, sq) = match self.bits {
            1024 => (
                power::<8>(&rem(&message, &limbs(p)), dp, p),
                power::<8>(&rem(&message, &limbs(q)), dq, q),
            ),
            2048 => (
                power::<16>(&rem(&message, &limbs(p)), dp, p),
                power::<16>(&rem(&message, &limbs(q)), dq, q),
            ),
            bits => panic!("the fixture holds 1024-bit and 2048-bit keys, not {bits}-bit"),
        };
        let (p, q) = (limbs(p), limbs(q));
        let difference = sub_mod(&sp, &rem(&sq, &p), &p);
        let h = rem(&mul(&self.coefficient, &difference), &p);
        let signature = add(&sq, &mul(&h, &q));
        be_bytes(&signature, len)
    }

    pub fn rsa_id(&self) -> [u8; 20] {
        sha1::sha1(&self.public_der)
    }
}

fn power<const N: usize>(base: &[u64], exponent: &[u8], modulus: &[u8]) -> Vec<u64> {
    let fixed = |bytes: &[u8]| limbs_from_be_bytes::<N>(&be_bytes(&limbs(bytes), 8 * N));
    let modulus = Modulus::<N>::new_public(&fixed(modulus)).expect("an RSA prime is odd");
    let power = modulus
        .pow_public(&fixed(&be_bytes(base, 8 * N)), &fixed(exponent))
        .expect("a residue is below its prime");
    let mut out = vec![0; 8 * N];
    limbs_to_be_bytes(&power, &mut out);
    limbs(&out)
}

fn limbs(bytes: &[u8]) -> Vec<u64> {
    bytes
        .rchunks(8)
        .map(|chunk| chunk.iter().fold(0, |acc, &b| acc << 8 | u64::from(b)))
        .collect()
}

fn be_bytes(value: &[u64], len: usize) -> Vec<u8> {
    let bytes: Vec<u8> = value
        .iter()
        .rev()
        .flat_map(|limb| limb.to_be_bytes())
        .collect();
    let extra = bytes.len().saturating_sub(len);
    assert!(
        bytes[..extra].iter().all(|&b| b == 0),
        "a value fits its length"
    );
    let mut out = vec![0; len.saturating_sub(bytes.len())];
    out.extend_from_slice(&bytes[extra..]);
    out
}

fn bit(value: &[u64], at: usize) -> bool {
    value
        .get(at / 64)
        .is_some_and(|limb| limb >> (at % 64) & 1 == 1)
}

fn at_least(a: &[u64], b: &[u64]) -> bool {
    let len = a.len().max(b.len());
    (0..len)
        .rev()
        .map(|i| {
            (
                a.get(i).copied().unwrap_or(0),
                b.get(i).copied().unwrap_or(0),
            )
        })
        .find(|(x, y)| x != y)
        .is_none_or(|(x, y)| x > y)
}

fn sub_in_place(a: &mut [u64], b: &[u64]) {
    let mut borrow = false;
    for (i, limb) in a.iter_mut().enumerate() {
        let (d, b1) = limb.overflowing_sub(b.get(i).copied().unwrap_or(0));
        let (d, b2) = d.overflowing_sub(u64::from(borrow));
        *limb = d;
        borrow = b1 || b2;
    }
    assert!(!borrow, "the subtrahend is at most the minuend");
}

fn rem(value: &[u64], modulus: &[u64]) -> Vec<u64> {
    let mut out = vec![0; modulus.len() + 1];
    for at in (0..64 * value.len()).rev() {
        let mut carry = u64::from(bit(value, at));
        for limb in &mut out {
            let next = *limb >> 63;
            *limb = *limb << 1 | carry;
            carry = next;
        }
        if at_least(&out, modulus) {
            sub_in_place(&mut out, modulus);
        }
    }
    out.truncate(modulus.len());
    out
}

fn sub_mod(a: &[u64], b: &[u64], modulus: &[u64]) -> Vec<u64> {
    let mut out = a.to_vec();
    out.push(0);
    if !at_least(a, b) {
        out = add(&out, modulus);
    }
    sub_in_place(&mut out, b);
    out
}

fn add(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = vec![0; a.len().max(b.len()) + 1];
    let mut carry = 0u128;
    for (i, limb) in out.iter_mut().enumerate() {
        let sum = u128::from(a.get(i).copied().unwrap_or(0))
            + u128::from(b.get(i).copied().unwrap_or(0))
            + carry;
        (*limb, carry) = split(sum);
    }
    out
}

fn split(wide: u128) -> (u64, u128) {
    let low = u64::try_from(wide & u128::from(u64::MAX)).expect("masked to 64 bits");
    (low, wide >> 64)
}

fn mul(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = vec![0u64; a.len() + b.len()];
    for (i, &x) in a.iter().enumerate() {
        let mut carry = 0u128;
        for (j, &y) in b.iter().enumerate() {
            let product = u128::from(x) * u128::from(y) + u128::from(out[i + j]) + carry;
            (out[i + j], carry) = split(product);
        }
        out[i + b.len()] = split(carry).0;
    }
    out
}

pub fn pool(bits: u32) -> Vec<RsaKey> {
    FIXTURE
        .lines()
        .filter(|line| !line.starts_with('#'))
        .filter_map(|line| {
            let mut fields = line.split(' ').skip(1);
            let key_bits: u32 = fields.next()?.strip_prefix("bits=")?.parse().ok()?;
            let der = hex(fields.next()?.strip_prefix("der=")?);
            (key_bits == bits).then(|| key(&der, bits))
        })
        .collect()
}

fn key(der: &[u8], bits: u32) -> RsaKey {
    let fields = integers(der);
    assert_eq!(
        fields.len(),
        PKCS1_PRIVATE_FIELDS,
        "fixture keys are PKCS#1 DER"
    );
    let modulus = unsigned(fields[PKCS1_MODULUS]).to_vec();
    assert_eq!(
        modulus.len() * 8,
        bits as usize,
        "a fixture key has its stated size"
    );
    let public = [
        integer(fields[PKCS1_MODULUS]),
        integer(fields[PKCS1_PUBLIC_EXPONENT]),
    ]
    .concat();
    let field = |index: usize| unsigned(fields[index]).to_vec();
    RsaKey {
        primes: [field(PKCS1_PRIME_P), field(PKCS1_PRIME_Q)],
        exponents: [field(PKCS1_EXPONENT_P), field(PKCS1_EXPONENT_Q)],
        coefficient: limbs(&field(PKCS1_COEFFICIENT)),
        modulus,
        public_der: element(DER_SEQUENCE, &public),
        bits,
    }
}

fn integers(der: &[u8]) -> Vec<&[u8]> {
    let (tag, mut rest, after) = read(der);
    assert!(
        tag == DER_SEQUENCE && after.is_empty(),
        "fixture keys are PKCS#1 DER"
    );
    let mut fields = Vec::with_capacity(PKCS1_PRIVATE_FIELDS);
    while !rest.is_empty() && fields.len() < PKCS1_PRIVATE_FIELDS {
        let (tag, value, after) = read(rest);
        assert_eq!(tag, DER_INTEGER, "a PKCS#1 field is an INTEGER");
        fields.push(value);
        rest = after;
    }
    fields
}

fn read(der: &[u8]) -> (u8, &[u8], &[u8]) {
    let (&tag, rest) = der.split_first().expect("a DER element has a tag");
    let (&first, rest) = rest.split_first().expect("a DER element has a length");
    let (len, rest) = if first < DER_LONG_LENGTH {
        (usize::from(first), rest)
    } else {
        let octets = usize::from(first - DER_LONG_LENGTH);
        assert!(
            octets <= DER_LENGTH_OCTETS_MAX,
            "a fixture length fits two octets"
        );
        let (len, rest) = rest.split_at(octets);
        let len = len.iter().fold(0, |acc, &b| acc << 8 | usize::from(b));
        (len, rest)
    };
    let (value, after) = rest.split_at(len);
    (tag, value, after)
}

fn unsigned(value: &[u8]) -> &[u8] {
    value.strip_prefix(&[0]).unwrap_or(value)
}

fn integer(value: &[u8]) -> Vec<u8> {
    element(DER_INTEGER, value)
}

fn element(tag: u8, value: &[u8]) -> Vec<u8> {
    let len = value.len();
    let mut out = vec![tag];
    if len < usize::from(DER_LONG_LENGTH) {
        out.push(u8::try_from(len).expect("a short length fits an octet"));
    } else {
        let octets = len.to_be_bytes();
        let used = &octets[octets.iter().take_while(|&&b| b == 0).count()..];
        assert!(
            used.len() <= DER_LENGTH_OCTETS_MAX,
            "a key's DER fits two length octets"
        );
        out.push(DER_LONG_LENGTH | u8::try_from(used.len()).expect("two octets"));
        out.extend_from_slice(used);
    }
    out.extend_from_slice(value);
    out
}

pub fn hex(text: &str) -> Vec<u8> {
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).expect("fixture hex"))
        .collect()
}
