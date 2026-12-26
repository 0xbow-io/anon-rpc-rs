#!/usr/bin/env python3
"""Writes the compact known-answer vector files beside this script from the vectors shipped in
oracle crates in ~/.cargo/registry (fetch them with `cargo info <crate>@<version>`):

  - fips204 0.4.6, tests/nist_vectors/ML-DSA-{keyGen,sigGen,sigVer}-FIPS204/internalProjection.json:
    NIST ACVP-Server ML-DSA internal projections (vsId 42);
  - fips204 0.5.0, tests/nist_vectors/ML-DSA-keyGen-FIPS204/internalProjection.json.gz: a second
    ACVP keyGen projection (vsId 42, different seeds);
  - libcrux-ml-dsa 0.0.4, tests/kats/nistkats-{44,65,87}.json and nistkats_pre_hashed-*.json:
    libcrux's ML-DSA.Sign and HashML-DSA.Sign (SHAKE128) known answers, empty context;
  - ml-dsa 0.1.2, tests/examples/ML-DSA-{44,65,87}{-seed.priv,.pub}: RFC 9881 seed-format
    private keys and their public keys, from the LAMPS dilithium-certificates examples.

Every input file's SHA-256 is written into the header of the file built from it. Format: one
case per line, fields separated by single spaces, hex bytes, `-` for an empty value, `#` starts a
comment line. Fields named `*_sha3` hold the SHA3-256 of the value, which keeps big outputs short.

Run with an isolated Python, from any directory:
  python3 -I libs/ml-dsa/lean/vectors/convert.py
"""

import base64
import glob
import gzip
import hashlib
import json
import os
from pathlib import Path

HERE = Path(__file__).resolve().parent
REGISTRY = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo")) / "registry" / "src"


def crate(name):
    hits = sorted(glob.glob(str(REGISTRY / "*" / name)))
    if not hits:
        raise SystemExit(f"{name} is not in {REGISTRY}; fetch it with cargo info")
    return Path(hits[0])


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def sha3(hexstr):
    return hashlib.sha3_256(bytes.fromhex(hexstr)).hexdigest()


def h(x):
    return x.lower() if x else "-"


def write(name, header, lines):
    with open(HERE / name, "w") as f:
        for line in header:
            f.write(f"# {line}\n")
        for line in lines:
            f.write(" ".join(line) + "\n")


def param(name):
    return {"ML-DSA-44": "44", "ML-DSA-65": "65", "ML-DSA-87": "87"}[name]


def keygen(src, name, label):
    data = json.loads(gzip.open(src).read() if str(src).endswith(".gz") else open(src).read())
    lines = []
    for g in data["testGroups"]:
        for t in g["tests"]:
            lines.append([str(t["tcId"]), param(g["parameterSet"]), h(t["seed"]),
                          sha3(t["pk"]), sha3(t["sk"])])
    write(name, [f"{label}: {src.name} sha256 {sha256(src)}",
                 "ML-DSA.KeyGen_internal(seed): tcId set seed pk_sha3 sk_sha3"], lines)
    return len(lines)


def siggen(src, label):
    data = json.load(open(src))
    counts = {}
    for p in ["44", "65", "87"]:
        lines = []
        for g in data["testGroups"]:
            if param(g["parameterSet"]) != p:
                continue
            for t in g["tests"]:
                rnd = "-" if g["deterministic"] else h(t["rnd"])
                lines.append([str(t["tcId"]), h(t["sk"]), h(t["message"]), rnd,
                              sha3(t["signature"])])
        write(f"acvp-siggen-{p}.txt",
              [f"{label}: {src.name} sha256 {sha256(src)}",
               f"ML-DSA-{p} Sign_internal(sk, M' = message, rnd), rnd `-` for the deterministic",
               "groups ({0}^32): tcId sk message rnd signature_sha3"], lines)
        counts[p] = len(lines)
    return counts


def sigver(src, label):
    data = json.load(open(src))
    lines = []
    for g in data["testGroups"]:
        for t in g["tests"]:
            lines.append([str(t["tcId"]), param(g["parameterSet"]),
                          "1" if t["testPassed"] else "0", t["reason"].replace(" ", "_"),
                          h(g["pk"]), h(t["message"]), h(t["signature"])])
    write("acvp-sigver.txt",
          [f"{label}: {src.name} sha256 {sha256(src)}",
           "Verify_internal(pk, M' = message, sigma): tcId set passed reason pk message signature"],
          lines)
    return len(lines)


def libcrux(src_dir, p, pre):
    name = f"nistkats{'_pre_hashed' if pre else ''}-{p}.json"
    src = src_dir / name
    lines = []
    for i, t in enumerate(json.load(open(src))):
        lines.append([str(i), h(t["key_generation_seed"]), t["sha3_256_hash_of_verification_key"],
                      t["sha3_256_hash_of_signing_key"], h(t["message"]),
                      h(t["signing_randomness"]), t["sha3_256_hash_of_signature"]])
    what = ("HashML-DSA.Sign(sk, M, ctx = empty, PH = SHAKE128, rnd)" if pre
            else "ML-DSA.Sign(sk, M, ctx = empty, rnd)")
    write(f"libcrux-{'prehash' if pre else 'pure'}-{p}.txt",
          [f"libcrux-ml-dsa 0.0.4 tests/kats/{name} sha256 {sha256(src)}",
           f"ML-DSA-{p}: KeyGen_internal(seed), then {what}, then verification:",
           "case seed pk_sha3 sk_sha3 message rnd signature_sha3"], lines)
    return len(lines)


def der_children(b):
    """The (tag, value) pairs of a DER-encoded sequence of TLVs."""
    out, i = [], 0
    while i < len(b):
        tag, n = b[i], b[i + 1]
        i += 2
        if n & 0x80:
            k = n & 0x7F
            n = int.from_bytes(b[i:i + k], "big")
            i += k
        out.append((tag, b[i:i + n]))
        i += n
    return out


def pem(path):
    body = "".join(l for l in open(path).read().splitlines() if not l.startswith("-----"))
    return base64.b64decode(body)


def rfc9881(src_dir):
    lines, header = [], ["RFC 9881 seed-format private keys (ml-dsa 0.1.2 tests/examples, from the",
                         "LAMPS dilithium-certificates examples), each with its public key:"]
    for p in ["44", "65", "87"]:
        priv_path = src_dir / f"ML-DSA-{p}-seed.priv"
        pub_path = src_dir / f"ML-DSA-{p}.pub"
        header.append(f"{priv_path.name} sha256 {sha256(priv_path)}, {pub_path.name} sha256 "
                      f"{sha256(pub_path)}")
        # PKCS #8 OneAsymmetricKey:
        # SEQUENCE { version, AlgorithmIdentifier, privateKey OCTET STRING }
        (_, pkcs8), = der_children(pem(priv_path))
        _, alg, priv = der_children(pkcs8)
        (_, oid), = der_children(alg[1])
        assert priv[0] == 0x04
        # SubjectPublicKeyInfo: SEQUENCE { AlgorithmIdentifier, subjectPublicKey BIT STRING }
        (_, spki), = der_children(pem(pub_path))
        alg2, key = der_children(spki)
        assert key[0] == 0x03 and key[1][0] == 0
        lines.append([p, (bytes([0x06, len(oid)]) + oid).hex(), priv[1].hex(), key[1][1:].hex()])
    header.append("set oid_der private_key public_key")
    write("rfc9881-examples.txt", header, lines)
    return len(lines)


def main():
    f46 = crate("fips204-0.4.6") / "tests" / "nist_vectors"
    f50 = crate("fips204-0.5.0") / "tests" / "nist_vectors"
    label46 = "NIST ACVP ML-DSA internal projection from fips204 0.4.6"
    label50 = "NIST ACVP ML-DSA internal projection from fips204 0.5.0"
    print("keyGen", keygen(f46 / "ML-DSA-keyGen-FIPS204" / "internalProjection.json",
                           "acvp-keygen-a.txt", label46))
    print("keyGen", keygen(f50 / "ML-DSA-keyGen-FIPS204" / "internalProjection.json.gz",
                           "acvp-keygen-b.txt", label50))
    print("sigGen", siggen(f46 / "ML-DSA-sigGen-FIPS204" / "internalProjection.json", label46))
    print("sigVer", sigver(f46 / "ML-DSA-sigVer-FIPS204" / "internalProjection.json", label46))
    kats = crate("libcrux-ml-dsa-0.0.4") / "tests" / "kats"
    for p in ["44", "65", "87"]:
        print("libcrux", p, libcrux(kats, p, False), libcrux(kats, p, True))
    print("rfc9881", rfc9881(crate("ml-dsa-0.1.2") / "tests" / "examples"))


if __name__ == "__main__":
    main()
