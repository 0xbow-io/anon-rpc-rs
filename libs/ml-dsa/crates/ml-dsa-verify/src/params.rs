pub(crate) const N: usize = 256;

pub(crate) const Q: i32 = 8_380_417;

pub(crate) const D: u32 = 13;

pub(crate) const K_MAX: usize = 8;

pub(crate) const L_MAX: usize = 7;

pub(crate) const RHO_BYTES: usize = 32;

pub(crate) const TR_BYTES: usize = 64;

pub(crate) const T1_POLY_BYTES: usize = 320;

pub(crate) const C_TILDE_MAX_BYTES: usize = 64;

pub const CONTEXT_MAX_BYTES: usize = 255;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ParameterSet {
    MlDsa44,
    MlDsa65,
    MlDsa87,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Gamma2 {
    QMinusOneOver88,
    QMinusOneOver32,
}

impl Gamma2 {
    pub(crate) const fn value(self) -> i32 {
        match self {
            Self::QMinusOneOver88 => (Q - 1) / 88,
            Self::QMinusOneOver32 => (Q - 1) / 32,
        }
    }

    pub(crate) const fn high_bits_count(self) -> i32 {
        match self {
            Self::QMinusOneOver88 => 44,
            Self::QMinusOneOver32 => 16,
        }
    }

    pub(crate) const fn w1_bits(self) -> u32 {
        match self {
            Self::QMinusOneOver88 => 6,
            Self::QMinusOneOver32 => 4,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Params {
    pub(crate) k: usize,
    pub(crate) l: usize,
    pub(crate) tau: usize,
    pub(crate) c_tilde_bytes: usize,
    pub(crate) gamma1_log2: u32,
    pub(crate) gamma2: Gamma2,
    pub(crate) omega: usize,
    pub(crate) beta: i32,
}

const ML_DSA_44: Params = Params {
    k: 4,
    l: 4,
    tau: 39,
    c_tilde_bytes: 32,
    gamma1_log2: 17,
    gamma2: Gamma2::QMinusOneOver88,
    omega: 80,
    beta: 78,
};

const ML_DSA_65: Params = Params {
    k: 6,
    l: 5,
    tau: 49,
    c_tilde_bytes: 48,
    gamma1_log2: 19,
    gamma2: Gamma2::QMinusOneOver32,
    omega: 55,
    beta: 196,
};

const ML_DSA_87: Params = Params {
    k: 8,
    l: 7,
    tau: 60,
    c_tilde_bytes: 64,
    gamma1_log2: 19,
    gamma2: Gamma2::QMinusOneOver32,
    omega: 75,
    beta: 120,
};

#[expect(
    clippy::indexing_slicing,
    reason = "evaluated at compile time, where an index out of range fails the build"
)]
const _: () = {
    let sets = [ML_DSA_44, ML_DSA_65, ML_DSA_87];
    let mut i = 0;
    // Bound: `i` rises by one to the three parameter sets.
    while i < sets.len() {
        let p = sets[i];
        assert!(p.k <= K_MAX && p.l <= L_MAX && p.c_tilde_bytes <= C_TILDE_MAX_BYTES);
        assert!(p.omega < 256 && p.tau < N);
        i += 1;
    }
};

impl Params {
    pub(crate) const fn gamma1(&self) -> i32 {
        1 << self.gamma1_log2
    }

    pub(crate) const fn z_bits(&self) -> u32 {
        1 + self.gamma1_log2
    }

    pub(crate) const fn z_poly_bytes(&self) -> usize {
        32 * self.z_bits() as usize
    }

    pub(crate) const fn w1_poly_bytes(&self) -> usize {
        32 * self.gamma2.w1_bits() as usize
    }

    pub(crate) const fn public_key_bytes(&self) -> usize {
        RHO_BYTES + self.k * T1_POLY_BYTES
    }

    pub(crate) const fn signature_bytes(&self) -> usize {
        self.c_tilde_bytes + self.l * self.z_poly_bytes() + self.omega + self.k
    }
}

impl ParameterSet {
    pub(crate) const fn params(self) -> Params {
        match self {
            Self::MlDsa44 => ML_DSA_44,
            Self::MlDsa65 => ML_DSA_65,
            Self::MlDsa87 => ML_DSA_87,
        }
    }

    pub const fn public_key_len(self) -> usize {
        self.params().public_key_bytes()
    }

    pub const fn signature_len(self) -> usize {
        self.params().signature_bytes()
    }

    pub const fn oid(self) -> [u8; 11] {
        let arc = match self {
            Self::MlDsa44 => 17,
            Self::MlDsa65 => 18,
            Self::MlDsa87 => 19,
        };
        [
            0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, arc,
        ]
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `from_oid_spec` proves every index in range"
    )]
    pub fn from_oid(der: &[u8]) -> Option<Self> {
        let sets = [Self::MlDsa44, Self::MlDsa65, Self::MlDsa87];
        let mut i = 0;
        // Bound: `i` rises by one to the three parameter sets, or the loop returns.
        while i < sets.len() {
            if sets[i].oid().as_slice() == der {
                return Some(sets[i]);
            }
            i += 1;
        }
        None
    }
}
