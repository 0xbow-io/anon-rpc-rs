mod counting;
mod stack;

use std::hint::black_box;
use std::time::Instant;

use ml_dsa::{EncodedSignature, EncodedVerifyingKey, MlDsaParams, Signature};
use ml_dsa_verify::ParameterSet;

const USAGE: &str = "usage: ops <ours|rustcrypto|libcrux|fips204> verify-<44|65|87> <iterations>
       ops ours decode-<44|65|87> <iterations>
       ops vector <44|65|87>
       ops stack <ours|rustcrypto|libcrux|fips204> verify-<44|65|87>
       ops stack ours decode-<44|65|87>";
const STACK_RUNS: usize = 3;
const SEED: [u8; 32] = [7; 32];
const MESSAGE_BYTES: usize = 130;

fn message() -> Vec<u8> {
    (0..MESSAGE_BYTES)
        .map(|i| u8::try_from(i % 251).expect("below 256"))
        .collect()
}

fn signed<P: MlDsaParams>() -> Signed {
    let key = ml_dsa::SigningKey::<P>::from_seed(&ml_dsa::B32::from(SEED));
    let signature = key
        .expanded_key()
        .sign_deterministic(&message(), &[])
        .expect("an empty context");
    let public_key = ml_dsa::Keypair::verifying_key(&key).encode().to_vec();
    (public_key, signature.encode().to_vec())
}

fn rustcrypto<P: MlDsaParams>(public_key: &[u8], message: &[u8], signature: &[u8]) -> bool {
    let key = ml_dsa::VerifyingKey::<P>::decode(
        &EncodedVerifyingKey::<P>::try_from(public_key).expect("the key's length"),
    );
    EncodedSignature::<P>::try_from(signature)
        .ok()
        .and_then(|encoded| Signature::<P>::decode(&encoded))
        .is_some_and(|sigma| key.verify_with_context(message, &[], &sigma))
}

macro_rules! libcrux {
    ($name:ident, $module:ident) => {
        fn $name(public_key: &[u8], message: &[u8], signature: &[u8]) -> bool {
            use libcrux_ml_dsa::$module as m;
            let key =
                libcrux_ml_dsa::MLDSAVerificationKey::new(public_key.try_into().expect("the key"));
            let sig =
                libcrux_ml_dsa::MLDSASignature::new(signature.try_into().expect("the signature"));
            m::verify(&key, message, &[], &sig).is_ok()
        }
    };
}

libcrux!(libcrux_44, ml_dsa_44);
libcrux!(libcrux_65, ml_dsa_65);
libcrux!(libcrux_87, ml_dsa_87);

macro_rules! fips204 {
    ($name:ident, $module:ident) => {
        fn $name(public_key: &[u8], message: &[u8], signature: &[u8]) -> bool {
            use fips204::traits::{SerDes as _, Verifier as _};
            use fips204::$module as m;
            let key = m::PublicKey::try_from_bytes(public_key.try_into().expect("the key"))
                .expect("a valid key");
            key.verify(message, signature.try_into().expect("the signature"), &[])
        }
    };
}

fips204!(fips204_44, ml_dsa_44);
fips204!(fips204_65, ml_dsa_65);
fips204!(fips204_87, ml_dsa_87);

fn ours(set: ParameterSet, public_key: &[u8], message: &[u8], signature: &[u8]) -> bool {
    ml_dsa_verify::VerifyingKey::decode(set, public_key)
        .is_ok_and(|key| key.verify(message, &[], signature).is_ok())
}

type Verify = fn(&[u8], &[u8], &[u8]) -> bool;

type Signed = (Vec<u8>, Vec<u8>);

fn setup(imp: &str, op: &str) -> Option<(Verify, Signed)> {
    match op.split_once('-')? {
        ("verify", set) => verifier(imp, set),
        ("decode", set) if imp == "ours" => decoder(set),
        _ => None,
    }
}

fn decoder(set: &str) -> Option<(Verify, Signed)> {
    fn decodes(set: ParameterSet, public_key: &[u8]) -> bool {
        black_box(ml_dsa_verify::VerifyingKey::decode(set, public_key)).is_ok()
    }
    let decode: Verify = match set {
        "44" => |k, _, _| decodes(ParameterSet::MlDsa44, k),
        "65" => |k, _, _| decodes(ParameterSet::MlDsa65, k),
        "87" => |k, _, _| decodes(ParameterSet::MlDsa87, k),
        _ => return None,
    };
    Some((decode, verifier("ours", set)?.1))
}

fn verifier(imp: &str, set: &str) -> Option<(Verify, Signed)> {
    let (verify, keys): (Verify, _) = match (imp, set) {
        ("ours", "44") => (
            |k, m, s| ours(ParameterSet::MlDsa44, k, m, s),
            signed::<ml_dsa::MlDsa44>(),
        ),
        ("ours", "65") => (
            |k, m, s| ours(ParameterSet::MlDsa65, k, m, s),
            signed::<ml_dsa::MlDsa65>(),
        ),
        ("ours", "87") => (
            |k, m, s| ours(ParameterSet::MlDsa87, k, m, s),
            signed::<ml_dsa::MlDsa87>(),
        ),
        ("rustcrypto", "44") => (rustcrypto::<ml_dsa::MlDsa44>, signed::<ml_dsa::MlDsa44>()),
        ("rustcrypto", "65") => (rustcrypto::<ml_dsa::MlDsa65>, signed::<ml_dsa::MlDsa65>()),
        ("rustcrypto", "87") => (rustcrypto::<ml_dsa::MlDsa87>, signed::<ml_dsa::MlDsa87>()),
        ("libcrux", "44") => (libcrux_44, signed::<ml_dsa::MlDsa44>()),
        ("libcrux", "65") => (libcrux_65, signed::<ml_dsa::MlDsa65>()),
        ("libcrux", "87") => (libcrux_87, signed::<ml_dsa::MlDsa87>()),
        ("fips204", "44") => (fips204_44, signed::<ml_dsa::MlDsa44>()),
        ("fips204", "65") => (fips204_65, signed::<ml_dsa::MlDsa65>()),
        ("fips204", "87") => (fips204_87, signed::<ml_dsa::MlDsa87>()),
        _ => return None,
    };
    Some((verify, keys))
}

fn run(imp: &str, op: &str, iterations: u64) -> Option<()> {
    let (verify, (public_key, signature)) = setup(imp, op)?;
    let message = message();
    assert!(
        verify(&public_key, &message, &signature),
        "the signature verifies"
    );
    for _ in 0..iterations {
        let verified = verify(
            black_box(&public_key),
            black_box(&message),
            black_box(&signature),
        );
        assert!(verified, "the signature verifies");
    }
    Some(())
}

fn stack_of(imp: &str, op: &str) -> Option<usize> {
    let (verify, (public_key, signature)) = setup(imp, op)?;
    let message = message();
    assert!(
        verify(&public_key, &message, &signature),
        "the signature verifies"
    );
    let mut most = 0;
    let mut run = 0;
    while run < STACK_RUNS {
        most = most.max(stack::written(&mut || {
            let verified = verify(
                black_box(&public_key),
                black_box(&message),
                black_box(&signature),
            );
            assert!(verified, "the signature verifies");
        }));
        run += 1;
    }
    Some(most)
}

fn hex(bytes: &[u8]) -> String {
    ct_hex::encode(bytes, ct_hex::Case::Lower)
}

fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if let [mode, set] = args.as_slice()
        && mode == "vector"
    {
        let Some((_, (public_key, signature))) = verifier("ours", set) else {
            eprintln!("{USAGE}");
            return std::process::ExitCode::FAILURE;
        };
        println!(
            "{}\n{}\n{}",
            hex(&public_key),
            hex(&message()),
            hex(&signature)
        );
        return std::process::ExitCode::SUCCESS;
    }
    if let [mode, imp, op] = args.as_slice()
        && mode == "stack"
    {
        let Some(bytes) = stack_of(imp, op) else {
            eprintln!("{USAGE}");
            return std::process::ExitCode::FAILURE;
        };
        println!("stack_bytes {bytes}");
        println!("stack_margin {}", stack::MARGIN);
        return std::process::ExitCode::SUCCESS;
    }
    let [imp, op, iterations] = args.as_slice() else {
        eprintln!("{USAGE}");
        return std::process::ExitCode::FAILURE;
    };
    let Ok(iterations) = iterations.parse::<u64>() else {
        eprintln!("{USAGE}");
        return std::process::ExitCode::FAILURE;
    };
    #[expect(clippy::disallowed_methods, reason = "the bench times the operation")]
    let start = Instant::now();
    let (ran, allocations, bytes) = counting::count(|| run(imp, op, iterations));
    let elapsed = start.elapsed().as_nanos();
    if ran.is_none() {
        eprintln!("ops: {imp} has no operation {op}");
        return std::process::ExitCode::FAILURE;
    }
    let per_op = |total: u128| total / u128::from(iterations.max(1));
    println!("wall_ns_per_op {}", per_op(elapsed));
    println!("heap_allocations {allocations}");
    println!("heap_bytes {bytes}");
    std::process::ExitCode::SUCCESS
}
