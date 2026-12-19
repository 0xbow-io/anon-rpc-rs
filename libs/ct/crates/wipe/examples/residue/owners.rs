use core::hint::black_box;
use core::mem::ManuallyDrop;

use crate::{Library, Place, SECRET, key_octets};

trait Owner {
    type Value;
    fn make(key: &[u64; 8]) -> Self::Value;
}

fn words_of<T>(value: *const ManuallyDrop<T>) -> Vec<u64> {
    let base = value.cast::<u8>();
    (0..size_of::<T>() / 8)
        .map(|word| {
            #[expect(unsafe_code, reason = "reading an owner's memory, padding included")]
            // SAFETY: the 8 octets lie inside the live `ManuallyDrop` at `value`. Padding, and a
            // value after its drop, have no value in Rust, so this is outside its contract; a
            // volatile load reads the memory in every build the checks run, as the frames reads
            // do.
            let octets = unsafe { base.add(8 * word).cast::<[u8; 8]>().read_volatile() };
            u64::from_ne_bytes(octets)
        })
        .collect()
}

fn cleared_pieces<O: Owner>() -> Vec<u64> {
    let mut owner = ManuallyDrop::new(O::make(&[SECRET; 8]));
    let before = words_of(&raw const owner);
    #[expect(
        unsafe_code,
        reason = "dropping the owner in place to read what its drop clears"
    )]
    // SAFETY: `owner` is dropped once and not used as a value again: only its memory is read.
    unsafe {
        ManuallyDrop::drop(&mut owner);
    }
    let after = words_of(&raw const owner);
    let pieces: Vec<u64> = before
        .into_iter()
        .zip(after)
        .filter(|&(before, after)| before != 0 && after == 0)
        .map(|(before, _)| before)
        .collect();
    assert!(!pieces.is_empty(), "the owner's drop clears a word");
    pieces
}

#[inline(never)]
fn owned<O: Owner>(key: &[u64; 8]) -> u64 {
    black_box(&Box::new(O::make(key)));
    0
}

#[inline(never)]
fn owned_kept<O: Owner>(key: &[u64; 8]) -> u64 {
    black_box(&Box::new(ManuallyDrop::new(O::make(key))));
    0
}

macro_rules! owners {
    ($($name:literal => $owner:ident: $value:ty = |$key:ident| $make:expr;)*) => {
        $(
            struct $owner;

            impl Owner for $owner {
                type Value = $value;
                fn make($key: &[u64; 8]) -> $value {
                    $make
                }
            }
        )*

        pub(crate) const LIBRARIES: &[Library] = &[$(
            Library {
                name: $name,
                place: Place::Heap,
                pieces: cleared_pieces::<$owner>,
                wiped: owned::<$owner>,
                kept: Some(owned_kept::<$owner>),
                unreached: 0,
            },
        )*];
    };
}

owners! {
    "tls_ecdh_x25519_key" => TlsX25519: tls_client_floor::EcdhKey = |key| {
        tls_client_floor::EcdhKey::from_private(
            tls_client::group::Ecdh::X25519,
            &key_octets::<32>(key),
        )
        .expect("an X25519 scalar string")
    };
    "tls_ecdh_p256_key" => TlsP256: tls_client_floor::EcdhKey = |key| {
        tls_client_floor::EcdhKey::from_private(
            tls_client::group::Ecdh::P256,
            &key_octets::<32>(key),
        )
        .expect("the secret is below the group order")
    };
    "tls_schedule_secret" => TlsSecret: tls_client::schedule::Secret = |key| {
        tls_client::schedule::Secret::from_slice(&key_octets::<48>(key))
    };
    "tls_traffic_keys" => TlsTrafficKeys: tls_client::schedule::TrafficKeys = |key| {
        let octets = key_octets::<44>(key);
        let mut keys = tls_client::schedule::TrafficKeys {
            key: [0; tls_client::suite::MAX_KEY_LEN],
            key_len: tls_client::suite::MAX_KEY_LEN,
            iv: [0; tls_client::suite::IV_LEN],
        };
        let (k, iv) = octets.split_at(tls_client::suite::MAX_KEY_LEN);
        keys.key.copy_from_slice(k);
        keys.iv.copy_from_slice(iv);
        keys
    };
    "k256_secret_key" => K256Key: ecc_k256::SecretKey = |key| {
        ecc_k256::SecretKey::from_bytes(&key_octets::<32>(key)).expect("below the group order")
    };
    "p256_secret_key" => P256Key: ecc_p256::SecretKey = |key| {
        ecc_p256::SecretKey::from_bytes(&key_octets::<32>(key)).expect("below the group order")
    };
    "p256_shared_secret" => P256Shared: ecc_p256::SharedSecret = |key| {
        let secret =
            ecc_p256::SecretKey::from_bytes(&key_octets::<32>(key)).expect("below the group order");
        secret
            .diffie_hellman(&secret.public_key())
            .expect("a point of the group")
    };
    "p384_secret_key" => P384Key: ecc_p384::SecretKey = |key| {
        ecc_p384::SecretKey::from_bytes(&key_octets::<48>(key)).expect("below the group order")
    };
    "p384_shared_secret" => P384Shared: ecc_p384::SharedSecret = |key| {
        let secret =
            ecc_p384::SecretKey::from_bytes(&key_octets::<48>(key)).expect("below the group order");
        secret
            .diffie_hellman(&secret.public_key())
            .expect("a point of the group")
    };
    "ed25519_signing_key" => Ed25519Key: ed25519::SigningKey = |key| {
        ed25519::SigningKey::from_seed(&key_octets::<32>(key))
    };
    "ml_kem_768_decapsulation_key" => MlKem768Key: ml_kem::mlkem768::DecapsulationKey = |key| {
        ml_kem::mlkem768::DecapsulationKey::from_seed(&key_octets::<64>(key))
    };
    "ml_kem_shared_secret" => MlKemShared: ml_kem::SharedSecret = |key| {
        ml_kem::SharedSecret::new(key_octets::<32>(key))
    };
    "xwing_decapsulation_key" => XWingKey: xwing_mlkem::xwing::DecapsulationKey = |key| {
        xwing_mlkem::xwing::DecapsulationKey::from_seed(&key_octets::<32>(key))
    };
    "mlkem1024_p384_decapsulation_key" => HybridKey: xwing_mlkem::mlkem1024_p384::DecapsulationKey =
        |key| {
            xwing_mlkem::mlkem1024_p384::DecapsulationKey::from_seed(&key_octets::<32>(key))
                .expect("a P-384 scalar")
        };
}
