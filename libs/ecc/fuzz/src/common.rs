#[derive(Debug)]
pub struct Names {
    pub checks: &'static [&'static str],
    pub canaries: &'static [&'static str],
    pub expected: &'static [&'static str],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counts {
    pub evaluated: Vec<u64>,
    pub armed: Vec<u64>,
    pub fired: Vec<u64>,
    pub expected: Vec<u64>,
    pub inputs: u64,
    pub digest: u64,
    names: &'static Names,
}

impl PartialEq for Names {
    fn eq(&self, other: &Self) -> bool {
        core::ptr::eq(self, other)
    }
}

impl Eq for Names {}

const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

impl Counts {
    pub fn new(names: &'static Names) -> Self {
        Self {
            evaluated: vec![0; names.checks.len()],
            armed: vec![0; names.canaries.len()],
            fired: vec![0; names.canaries.len()],
            expected: vec![0; names.expected.len()],
            inputs: 0,
            digest: FNV_OFFSET,
            names,
        }
    }

    pub const fn names(&self) -> &'static Names {
        self.names
    }

    pub fn evaluate(&mut self, check: usize) {
        self.evaluated[check] += 1;
    }

    pub fn absorb(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.digest = (self.digest ^ u64::from(byte)).wrapping_mul(FNV_PRIME);
        }
    }

    pub fn expect(&mut self, class: usize) {
        self.expected[class] += 1;
    }

    pub fn canary(&mut self, index: usize, armed: bool, planted: &[u8], oracle: &[u8]) {
        if !armed {
            return;
        }
        self.armed[index] += 1;
        if !same(planted, oracle) {
            self.fired[index] += 1;
        }
        assert_eq!(
            self.armed[index], self.fired[index],
            "canary {} was armed and the comparison passed its bug",
            self.names.canaries[index]
        );
    }

    pub fn agree(&mut self, check: usize, oracle: &str, ours: &[u8], theirs: &[u8]) {
        assert!(
            same(ours, theirs),
            "{} differs from {oracle}: ours {ours:02x?}, theirs {theirs:02x?}",
            self.names.checks[check]
        );
        self.absorb(ours);
    }
}

pub fn same(ours: &[u8], theirs: &[u8]) -> bool {
    ours == theirs
}

pub fn outcome<T: AsRef<[u8]>>(result: Option<T>) -> Vec<u8> {
    result.map_or_else(Vec::new, |bytes| [&[1u8][..], bytes.as_ref()].concat())
}

pub fn comparator_self_test(sample: &[u8]) {
    let mut flipped = sample.to_vec();
    flipped.push(0);
    flipped[0] ^= 1;
    assert!(
        same(&flipped, &flipped.clone()),
        "the comparator accepts equal bytes"
    );
    let mut other = flipped.clone();
    other[0] ^= 1;
    assert!(
        !same(&flipped, &other),
        "the comparator refuses bytes one bit apart"
    );
    assert!(
        !same(&flipped, &flipped[1..]),
        "the comparator refuses a shorter output"
    );
    assert!(
        !same(&outcome(None::<&[u8]>), &outcome(Some(&[]))),
        "a refusal differs from an empty output"
    );
}

pub fn offset<const W: usize>(edge: &[u8; W], small: u8) -> [u8; W] {
    let mut out = *edge;
    let mut delta = i32::from(small) - 128;
    let mut index = W;
    while delta != 0 && index > 0 {
        index -= 1;
        let sum = i32::from(out[index]) + delta;
        out[index] = sum.rem_euclid(256).to_le_bytes()[0];
        delta = sum.div_euclid(256);
    }
    out
}

pub fn corrupt(bytes: &mut Vec<u8>, position: u8, how: u8) {
    if bytes.is_empty() {
        return;
    }
    let index = usize::from(position) % bytes.len();
    match how % 4 {
        2 => bytes[index] ^= how | 1,
        3 if position.is_multiple_of(2) => {
            bytes.pop();
        }
        3 => bytes.push(how),
        _ => {}
    }
}

pub const fn hex<const W: usize>(text: &[u8]) -> [u8; W] {
    const fn nibble(c: u8) -> u8 {
        match ct_hex::nibble_in(c, ct_hex::Alphabet::Lower) {
            Some(value) => value,
            None => panic!("a hex digit"),
        }
    }
    assert!(text.len() == 2 * W, "two digits per octet");
    let mut out = [0u8; W];
    let mut i = 0;
    while i < W {
        out[i] = nibble(text[2 * i]) << 4 | nibble(text[2 * i + 1]);
        i += 1;
    }
    out
}
