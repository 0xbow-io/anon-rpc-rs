use ml_dsa_verify::{ParameterSet, PreHash, VerifyingKey, kat};

use crate::signer::{self, Message, Table1};
use crate::{Case, Check, Interface, hex, set_of, sha3, verdict};

pub fn all() -> Vec<(String, (usize, Check))> {
    let mut suites: Vec<(String, (usize, Check))> = vec![
        ("fips204-zetas.txt".into(), (255, zetas)),
        ("rounding-boundaries.txt".into(), (8972, rounding)),
        ("rounding-exhaustive.txt".into(), (5, exhaustive)),
        ("hint-unpack.txt".into(), (354, hint)),
        ("acvp-sigver.txt".into(), (45, acvp_sigver)),
        ("rfc9881-examples.txt".into(), (3, rfc9881)),
        ("acvp-keygen-a.txt".into(), (75, acvp_keygen)),
        ("acvp-keygen-b.txt".into(), (75, acvp_keygen)),
    ];
    for set in ["44", "65", "87"] {
        suites.push((format!("oracle-verify-{set}.txt"), (25, oracle_verify)));
        suites.push((format!("acvp-siggen-{set}.txt"), (20, acvp_siggen)));
        suites.push((format!("oracle-sign-{set}.txt"), (10, oracle_sign)));
        suites.push((format!("libcrux-pure-{set}.txt"), (100, libcrux_pure)));
        suites.push((format!("libcrux-prehash-{set}.txt"), (100, libcrux_prehash)));
    }
    suites
}

fn num(text: &str) -> i64 {
    text.parse().expect("a decimal field")
}

fn small(text: &str) -> i32 {
    i32::try_from(num(text)).expect("a 32-bit field")
}

fn zq(x: i64) -> i32 {
    i32::try_from(x.rem_euclid(i64::from(kat::MODULUS))).expect("below q")
}

fn mismatch(ok: bool, why: impl FnOnce() -> String) -> Option<String> {
    if ok { None } else { Some(why()) }
}

fn zetas(c: &Case) -> Option<String> {
    let k = usize::try_from(num(&c.f[0])).expect("an index");
    let got = kat::zeta(k);
    mismatch(i64::from(got) == num(&c.f[1]), || format!("got {got}"))
}

fn rounding(c: &Case) -> Option<String> {
    match c.f[0].as_str() {
        "decompose" => {
            let divisor = small(&c.f[1]);
            let r = zq(num(&c.f[2]));
            let (r1, r0) = (small(&c.f[3]), small(&c.f[4]));
            let got = kat::decompose(divisor, r);
            let ok = got == (r1, r0)
                && kat::use_hint(divisor, true, r) == small(&c.f[5])
                && kat::use_hint(divisor, false, r) == r1;
            mismatch(ok, || format!("decompose {divisor} {r}: got {got:?}"))
        }
        "power2round" => {
            let r = zq(num(&c.f[1]));
            let got = signer::power2round(r);
            mismatch(got == (small(&c.f[2]), small(&c.f[3])), || {
                format!("power2round {r}: got {got:?}")
            })
        }
        other => Some(format!("unknown record {other}")),
    }
}

fn fingerprint(v: impl Fn(i32) -> i64) -> u128 {
    let m: u128 = (1 << 61) - 1;
    let mut acc: u128 = 0;
    for r in 0..kat::MODULUS {
        let value = u128::try_from(v(r)).expect("every fingerprinted value is nonnegative");
        acc = (acc * 1_000_003 + value) % m;
    }
    acc
}

fn exhaustive(c: &Case) -> Option<String> {
    let got = match c.f[0].as_str() {
        "decompose" => {
            let divisor = small(&c.f[1]);
            fingerprint(|r| {
                let (r1, r0) = kat::decompose(divisor, r);
                (i64::from(r1) + 64) * (1 << 24) + (i64::from(r0) + (1 << 23))
            })
        }
        "usehint1" => {
            let divisor = small(&c.f[1]);
            fingerprint(|r| i64::from(kat::use_hint(divisor, true, r)))
        }
        _ => fingerprint(|r| {
            let (r1, r0) = signer::power2round(r);
            i64::from(r1) * (1 << 24) + (i64::from(r0) + (1 << 23))
        }),
    };
    mismatch(got.to_string() == c.f[2], || {
        format!("{}: got {got}", c.f[0])
    })
}

fn positions(h: &[[bool; 256]]) -> String {
    let all: Vec<String> = h
        .iter()
        .enumerate()
        .flat_map(|(i, row)| {
            row.iter()
                .enumerate()
                .filter(|(_, one)| **one)
                .map(move |(j, _)| format!("{i}.{j}"))
        })
        .collect();
    if all.is_empty() {
        "-".into()
    } else {
        all.join(",")
    }
}

fn hint(c: &Case) -> Option<String> {
    let set = set_of(&c.f[0]);
    let y = hex(&c.f[1]);
    match (kat::hint_bit_unpack(set, &y), c.f[2].as_str()) {
        (None, "reject") => None,
        (Some(h), "ok") => mismatch(
            positions(&h) == c.f[3] && signer::hint_bit_pack_rows(set, &h) == y,
            || format!("decoded {}", positions(&h)),
        ),
        (got, want) => Some(format!("{want} expected, decoded {}", got.is_some())),
    }
}

fn acvp_sigver(c: &Case) -> Option<String> {
    let set = set_of(&c.f[1]);
    let got = verdict(
        set,
        &c.hex(4),
        Interface::Internal,
        &c.hex(5),
        &[],
        &c.hex(6),
    );
    mismatch(got == Some(c.f[2] == "1"), || {
        format!("({}) got {got:?}", c.f[3])
    })
}

fn pre_hash(kind: &str) -> Option<PreHash> {
    match kind {
        "sha256" => Some(PreHash::Sha256),
        "sha512" => Some(PreHash::Sha512),
        "shake128" => Some(PreHash::Shake128),
        _ => None,
    }
}

fn digest_matches(pre_hash: Option<PreHash>, digest: &str, message: &[u8]) -> bool {
    match pre_hash {
        Some(ph) => digest == "-" || ph.digest(message)[..ph.digest_len()] == hex(digest)[..],
        None => digest == "-",
    }
}

fn oracle_verify(c: &Case) -> Option<String> {
    let pk = if c.f[3] == "=" {
        c.key.clone().expect("the file's key")
    } else {
        c.hex(3)
    };
    let (message, ctx, signature) = (c.hex(4), c.hex(5), c.hex(6));
    let ph = pre_hash(&c.f[1]);
    let interface = ph.map_or(Interface::Pure, Interface::PreHash);
    let got = verdict(c.set(), &pk, interface, &message, &ctx, &signature);
    let want = match c.f[7].as_str() {
        "1" => Some(true),
        "0" => Some(false),
        _ => None,
    };
    if !digest_matches(ph, &c.f[2], &message) {
        return Some("digest".into());
    }
    mismatch(got == want, || format!("{} got {got:?}", c.f[8]))
}

fn rfc9881(c: &Case) -> Option<String> {
    let set = set_of(&c.f[0]);
    let private = c.hex(2);
    let decode_seed = |octets: &[u8]| match octets {
        [0x80, 0x20, xi @ ..] if xi.len() == 32 => Some(xi.to_vec()),
        _ => None,
    };
    let Some(xi) = decode_seed(&private) else {
        return Some("not a seed-format key".into());
    };
    let malformed = [
        [&[0x04, 0x20][..], &xi].concat(),
        [&[0x80, 0x1f][..], &xi[..31]].concat(),
        [&[0x80, 0x21][..], &xi, &[0]].concat(),
        [&private[..], &[0]].concat(),
        private[..33].to_vec(),
    ];
    let pk = signer::keygen_internal(&Table1::of(set), &xi).map(|(pk, _)| pk);
    let ok = set.oid().to_vec() == c.hex(1)
        && ParameterSet::from_oid(&c.hex(1)) == Some(set)
        && [&[0x80, 0x20][..], &xi].concat() == private
        && malformed.iter().all(|m| decode_seed(m).is_none())
        && pk.as_deref() == Some(&c.hex(3)[..])
        && VerifyingKey::decode(set, &c.hex(3)).is_ok();
    mismatch(ok, || "seed, OID or public key".into())
}

fn acvp_keygen(c: &Case) -> Option<String> {
    let set = set_of(&c.f[1]);
    let Some((pk, sk)) = signer::keygen_internal(&Table1::of(set), &c.hex(2)) else {
        return Some("no key".into());
    };
    mismatch(
        sha3(&pk) == c.hex(3) && sha3(&sk) == c.hex(4) && VerifyingKey::decode(set, &pk).is_ok(),
        || "keys".into(),
    )
}

fn acvp_siggen(c: &Case) -> Option<String> {
    let p = Table1::of(c.set());
    let (sk, message) = (c.hex(1), c.hex(2));
    let rnd = rnd_field(&c.f[3]);
    let Some(sigma) = signer::sign_internal(&p, &sk, Message::Formatted(&message), &rnd) else {
        return Some("no signature".into());
    };
    if sha3(&sigma) != c.hex(4) {
        return Some("signature".into());
    }
    let pk = signer::pk_from_sk(&p, &sk);
    let got = verdict(p.set, &pk, Interface::Internal, &message, &[], &sigma);
    mismatch(got == Some(true), || format!("verification {got:?}"))
}

pub fn rnd_field(text: &str) -> Vec<u8> {
    if text == "-" { vec![0; 32] } else { hex(text) }
}

fn sign_and_verify(
    c: &Case,
    (seed, message, ctx, rnd): (&[u8], &[u8], &[u8], &[u8]),
    ph: Option<PreHash>,
    (pk_sha3, sk_sha3, sig_sha3): (usize, usize, usize),
) -> Option<String> {
    let p = Table1::of(c.set());
    let Some((pk, sk)) = signer::keygen_internal(&p, seed) else {
        return Some("no key".into());
    };
    if sha3(&pk) != c.hex(pk_sha3) || sha3(&sk) != c.hex(sk_sha3) {
        return Some("keys".into());
    }
    let Some(sigma) = signer::sign(&p, &sk, message, ctx, ph, rnd) else {
        return Some("no signature".into());
    };
    if sha3(&sigma) != c.hex(sig_sha3) {
        return Some("signature".into());
    }
    let interface = ph.map_or(Interface::Pure, Interface::PreHash);
    let got = verdict(p.set, &pk, interface, message, ctx, &sigma);
    mismatch(got == Some(true), || format!("verification {got:?}"))
}

fn oracle_sign(c: &Case) -> Option<String> {
    let ph = pre_hash(&c.f[1]);
    let message = c.hex(4);
    if !digest_matches(ph, &c.f[2], &message) {
        return Some("digest".into());
    }
    let inputs = (
        &c.hex(3)[..],
        &message[..],
        &c.hex(5)[..],
        &rnd_field(&c.f[6])[..],
    );
    sign_and_verify(c, inputs, ph, (8, 9, 7))
}

fn libcrux_pure(c: &Case) -> Option<String> {
    let inputs = (&c.hex(1)[..], &c.hex(4)[..], &[][..], &c.hex(5)[..]);
    sign_and_verify(c, inputs, None, (2, 3, 6))
}

fn libcrux_prehash(c: &Case) -> Option<String> {
    let inputs = (&c.hex(1)[..], &c.hex(4)[..], &[][..], &c.hex(5)[..]);
    sign_and_verify(c, inputs, Some(PreHash::Shake128), (2, 3, 6))
}
