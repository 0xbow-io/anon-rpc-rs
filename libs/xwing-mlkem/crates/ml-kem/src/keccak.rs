pub use keccak_kmac::{
    SHAKE128_RATE, SHAKE256_RATE, Sha3_256, Sha3_512, Shake128, Shake128Reader, Shake256,
    Shake256Reader, keccak_f1600, keccak_f1600_portable, sha3_256, sha3_512, shake128, shake256,
};

pub mod x2 {
    pub use keccak_kmac::x2::keccak_f1600_x2;

    pub(crate) use keccak_kmac::x2::SpongeX2;
}

pub(crate) const SHAKE_DS: keccak_kmac::Domain = keccak_kmac::Domain::SHAKE;
