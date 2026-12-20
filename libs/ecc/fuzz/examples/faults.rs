use std::panic::{self, AssertUnwindSafe};

use ecc_field::fault;

const BITS: [usize; 12] = [0, 1, 40, 63, 64, 100, 127, 128, 170, 191, 192, 255];

const KEY_BITS: [usize; 8] = [0, 7, 8, 100, 263, 264, 400, 519];

const KEY_POINTS: [(&str, &[usize]); 2] = [("keys.d", &BITS), ("keys.q", &KEY_BITS)];

const HITS: usize = 1;

#[derive(Default)]
struct Outcomes {
    benign: u64,
    detected: u64,
    panicked: u64,
}

impl Outcomes {
    fn report(&self, curve: &str) {
        println!(
            "{curve}: {} faults: {} benign, {} refused with FaultDetected, {} panicked, none escaped",
            self.benign + self.detected + self.panicked,
            self.benign,
            self.detected,
            self.panicked
        );
    }
}

fn octets(text: &str) -> [u8; 32] {
    ct_hex::decode_array(text.as_bytes(), ct_hex::Alphabet::Either).expect("hex")
}

fn faulted<T>(run: impl Fn() -> T, (point, hit, bit): (&'static str, usize, usize)) -> Option<T> {
    fault::arm(point, hit, bit);
    let quiet = panic::take_hook();
    panic::set_hook(Box::new(|_| {}));
    let result = panic::catch_unwind(AssertUnwindSafe(run));
    panic::set_hook(quiet);
    let fired = fault::fired();
    fault::disarm(point);
    assert!(fired, "{point} hit {hit} bit {bit}: the fault lands");
    result.ok()
}

fn sweep<S: PartialEq + Clone>(
    point: &'static str,
    hardened: impl Fn() -> Result<S, bool>,
    unhardened: impl Fn() -> Result<S, bool>,
    seen: &mut Outcomes,
) -> u64 {
    fault::disarm(point);
    let clean = hardened().expect("signs");
    assert_eq!(fault::hits(), HITS, "{point}: hits per signature");
    let mut changed = 0;
    for hit in 0..HITS {
        for bit in BITS {
            let at = (point, hit, bit);
            let benign = faulted(&unhardened, at) == Some(Ok(clean.clone()));
            match faulted(&hardened, at) {
                Some(Ok(signed)) => {
                    assert!(
                        benign && signed == clean,
                        "{at:?}: a faulted signature escaped"
                    );
                    seen.benign += 1;
                }
                Some(Err(detected)) => {
                    assert!(detected, "{at:?}: an error other than FaultDetected");
                    seen.detected += 1;
                }
                None => seen.panicked += 1,
            }
            changed += u64::from(!benign);
        }
    }
    changed
}

fn key_sweep(curve: &str, keys: &[&str], make: impl Fn(&[u8; 32]) -> Result<(), bool>) {
    let mut refused = 0_u64;
    for key in keys {
        let octets = octets(key);
        for (point, bits) in KEY_POINTS {
            fault::disarm(point);
            make(&octets).expect("a key");
            assert_eq!(fault::hits(), 1, "{point}: hits per key");
            for &bit in bits {
                if let Some(made) = faulted(|| make(&octets), (point, 0, bit)) {
                    assert_eq!(
                        made,
                        Err(true),
                        "{curve} {point} bit {bit}: a faulted key escaped"
                    );
                }
                refused += 1;
            }
        }
    }
    println!("{curve}: {refused} key faults, none escaped");
}

mod k256 {
    use ecc_k256::ecdsa::{self, RecoveryId};
    use ecc_k256::{Error, SecretKey};

    use super::{Outcomes, key_sweep, octets, sweep};

    const POINTS: [&str; 10] = [
        "ecdsa.e",
        "ecdsa.k",
        "ecdsa.x_r",
        "ecdsa.r",
        "ecdsa.d",
        "ecdsa.rd",
        "ecdsa.sum",
        "ecdsa.k_inv",
        "ecdsa.s",
        "ecdsa.y_r",
    ];

    const CASES: [(&str, &str); 4] = [
        (
            "0000000000000000000000000000000000000000000000000000000000000001",
            "af2bdbe1aa9b6ec1e2ade1d694f41fc71a831d0268e9891562113d8a62add1bf",
        ),
        (
            "fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364140",
            "0000000000000000000000000000000000000000000000000000000000000000",
        ),
        (
            "c9afa9d845ba75166b5c215767b1d6934e50c3db36e89b127b8a622b120f6721",
            "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
        ),
        (
            "4c0883a69102937d6231471b5dbb6204fe5129617082792ae468d01a3f362318",
            "9c22ff5f21f0b81b113e63f7db6da94fedef11b2119b4088b89664fb9a3cb658",
        ),
    ];

    type Signed = Result<([u8; 64], RecoveryId), bool>;

    fn released(result: Result<(ecdsa::Signature, RecoveryId), Error>) -> Signed {
        result
            .map(|(signature, id)| (signature.to_bytes(), id))
            .map_err(|err| err == Error::FaultDetected)
    }

    pub(super) fn run() {
        let keys = CASES.map(|(key, _)| key);
        key_sweep("ecc-k256", &keys, |octets| {
            SecretKey::from_bytes(octets)
                .map(drop)
                .map_err(|err| err == Error::FaultDetected)
        });
        let mut seen = Outcomes::default();
        for point in POINTS {
            let mut changed = 0;
            for (key, digest) in CASES {
                let key = SecretKey::from_bytes(&octets(key)).expect("a key");
                let digest = octets(digest);
                changed += sweep(
                    point,
                    || released(ecdsa::sign_prehash(&key, &digest)),
                    || released(ecdsa::sign_prehash_unhardened(&key, &digest)),
                    &mut seen,
                );
            }
            assert!(
                changed > 0,
                "{point}: no fault changes the unhardened signature"
            );
        }
        seen.report("ecc-k256");
    }
}

mod p256 {
    use ecc_p256::ecdsa;
    use ecc_p256::{Error, SecretKey};

    use super::{Outcomes, key_sweep, octets, sweep};

    const POINTS: [&str; 9] = [
        "ecdsa.e",
        "ecdsa.k",
        "ecdsa.x_r",
        "ecdsa.r",
        "ecdsa.d",
        "ecdsa.rd",
        "ecdsa.sum",
        "ecdsa.k_inv",
        "ecdsa.s",
    ];

    const CASES: [(&str, &str); 4] = [
        (
            "0000000000000000000000000000000000000000000000000000000000000001",
            "af2bdbe1aa9b6ec1e2ade1d694f41fc71a831d0268e9891562113d8a62add1bf",
        ),
        (
            "ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632550",
            "0000000000000000000000000000000000000000000000000000000000000000",
        ),
        (
            "c9afa9d845ba75166b5c215767b1d6934e50c3db36e89b127b8a622b120f6721",
            "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
        ),
        (
            "4c0883a69102937d6231471b5dbb6204fe5129617082792ae468d01a3f362318",
            "9c22ff5f21f0b81b113e63f7db6da94fedef11b2119b4088b89664fb9a3cb658",
        ),
    ];

    type Signed = Result<[u8; 64], bool>;

    fn released(result: Result<ecdsa::Signature, Error>) -> Signed {
        result
            .map(|signature| signature.to_bytes())
            .map_err(|err| err == Error::FaultDetected)
    }

    pub(super) fn run() {
        let keys = CASES.map(|(key, _)| key);
        key_sweep("ecc-p256", &keys, |octets| {
            SecretKey::from_bytes(octets)
                .map(drop)
                .map_err(|err| err == Error::FaultDetected)
        });
        let mut seen = Outcomes::default();
        for point in POINTS {
            let mut changed = 0;
            for (key, digest) in CASES {
                let key = SecretKey::from_bytes(&octets(key)).expect("a key");
                let digest = octets(digest);
                changed += sweep(
                    point,
                    || released(ecdsa::sign_prehash(&key, &digest)),
                    || released(ecdsa::sign_prehash_unhardened(&key, &digest)),
                    &mut seen,
                );
            }
            assert!(
                changed > 0,
                "{point}: no fault changes the unhardened signature"
            );
        }
        seen.report("ecc-p256");
    }
}

mod c25519 {
    use ed25519::{Error, SigningKey};

    use super::{Outcomes, sweep};

    const POINTS: [&str; 6] = [
        "ed25519.r",
        "ed25519.big_r",
        "ed25519.k",
        "ed25519.a",
        "ed25519.ka",
        "ed25519.s",
    ];

    const CASES: [([u8; 32], &[u8]); 4] = [
        ([0; 32], b""),
        ([0xff; 32], b"\x72"),
        ([0x5a; 32], b"fault-hardened signing"),
        ([0x01; 32], &[0xa5; 200]),
    ];

    pub(super) fn run() {
        let mut seen = Outcomes::default();
        for point in POINTS {
            let mut changed = 0;
            for (seed, message) in CASES {
                let key = SigningKey::from_seed(&seed);
                changed += sweep(
                    point,
                    || key.sign(message).map_err(|err| err == Error::FaultDetected),
                    || Ok(key.sign_unhardened(message)),
                    &mut seen,
                );
            }
            assert!(
                changed > 0,
                "{point}: no fault changes the unhardened signature"
            );
        }
        seen.report("ed25519");
    }
}

fn main() {
    k256::run();
    p256::run();
    c25519::run();
}
