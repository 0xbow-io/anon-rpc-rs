#!/usr/bin/env python3
"""Writes the official bulk vector sets for ML-KEM and X-Wing beside this script
(vectors-official/) and, with --full, into ../vectors-full/. `xwing-mlkem-vectors vectors-official`
(or `vectors-full`) runs them.

Sources, read from a download directory given as the only argument and checked against the
SHA-256 digests in SOURCES before anything is written:
  - NIST ACVP-Server's gen-val/json-files (internalProjection.json) for ML-KEM-keyGen-FIPS203,
    ML-KEM-encapDecap-FIPS203, ML-KEM-encapDecap-FIPS203-tr1, X-WING-keyGen-1.0 and
    X-WING-encapDecap-1.0, under acvp-server/;
  - C2SP Wycheproof's testvectors_v1 mlkem_512_{test,encaps_test,keygen_seed_test,
    semi_expanded_decaps_test}.json, under wycheproof/.

Kept: every case of these files, for ML-KEM-512, ML-KEM-768 and ML-KEM-1024. Wycheproof's
ML-KEM-768 and ML-KEM-1024 files are left out because they are byte-identical (same SHA-256) to
the ones crates/xwing-mlkem/tests/data/convert.py read into crates/ml-kem/tests/data, and
`xwing-mlkem-vectors` already runs every case of them. The tests/data ACVP files come from ACVP-Server 975de31e, ML-KEM-768 and
ML-KEM-1024 only; the ACVP files here are a later generation with other cases.

Line kinds (space-separated, hex octets, `-` for an empty value):
  keygen SET ID D Z EK DK            KeyGen_internal(d, z) gives (ek, dk).
  encaps SET ID EK M C K RESULT      ML-KEM.Encaps with m as input: `valid` needs (K, c);
                                     `invalid` needs the section 7.2 check to refuse ek.
  decaps SET ID DK C K RESULT        ML-KEM.Decaps: `valid` needs K (an implicit rejection
                                     included); `invalid` needs the section 7.3 checks to refuse.
  decaps-seed SET ID D Z EK DK C K   KeyGen_internal(d, z) gives (ek, dk), then ML-KEM.Decaps
                                     gives K (ACVP tr1's seed-format keys).
  mlkem SET ID SEED EK C K RESULT    Wycheproof's mlkem_test: keys from the 64-byte seed d || z,
                                     ek as listed, then decapsulation of c; `invalid` needs a
                                     seed or ciphertext that the type checks refuse.
  ekcheck SET ID EK RESULT           The section 7.2 encapsulation key check.
  dkcheck SET ID DK RESULT           The section 7.3 type and hash checks on dk.
  xwing-keygen ID SK PK              GenerateKeyPairDerand(sk) gives (sk, pk).
  xwing-encaps ID SK PK ESEED CT SS  EncapsulateDerand(pk, eseed) gives (ss, ct), and
                                     Decapsulate(ct, sk) gives ss. No source here uses it (see
                                     ACVP X-Wing below).
  xwing-decaps ID SK CT SS           Decapsulate(ct, sk) gives ss.

ACVP X-Wing. Two defects in X-WING-encapDecap-1.0 make part of it uncheckable, so the script
asserts each defect and keeps what still has a stated answer:
  - Encapsulation: the first 32 octets of every eseed (the ML-KEM randomness) are zero, and
    ct_M follows from neither half of eseed, while ct_X is X25519(eseed[32:64], 9) as draft-11
    orders it. The script asserts both, then keeps each case as `xwing-decaps` of the listed
    (ct, ss) under dk, which the listed values satisfy.
  - Decapsulation: the 10 `modified ctM` and `modified ctX` cases list a key that neither the
    Lean spec nor pycryptodome 4.7's X-Wing derives (masked or unmasked X25519, and ML-KEM
    implicit rejection with z from each 32-octet part of the expanded key). They are left out
    and counted; the `valid decapsulation` cases are kept.

Verdicts. ACVP's decapsulation cases list the key the IUT must return, an implicit rejection
included, so they are all `valid`; testPassed is ACVP's verdict for the key checks. Wycheproof's
`valid` and `invalid` are used as written; its ML-KEM files have no `acceptable` case.

Sampling. A committed file holds, per source file, the first case of each kind (parameter set,
function and ACVP's reason, or Wycheproof's result and flags), every line of at most
SAMPLE_LINE_BYTES characters, and the first others up to SAMPLE_LONG_BYTES per output file;
--full writes the rest to ../vectors-full/, which git ignores.

Run with an isolated Homebrew Python, from any directory:
  /opt/homebrew/bin/python3 -I libs/xwing-mlkem/lean/vectors-official/official.py <download directory> [--full]
"""

import hashlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
MAX_FILE_BYTES = 900_000
SAMPLE_LINE_BYTES = 300
SAMPLE_LONG_BYTES = 100_000
ACVP_COMMIT = "c719d09ba78c58c8a2083f0967c23fafb2e088bc"
WYCHEPROOF_COMMIT = "c0cfeee0654850a5f407628a00381e6e685227cd"

SOURCES = {
    "acvp-server/gen-val/json-files/ML-KEM-encapDecap-FIPS203-tr1/internalProjection.json": "d27b2713e9080430de259dc7dead23cdbec7debf392f09c0d032d444fe94c87f",
    "acvp-server/gen-val/json-files/ML-KEM-encapDecap-FIPS203/internalProjection.json": "42d4cf0816c9998fd43259ffd28773944be096a94dff2140346fa3f6de75f055",
    "acvp-server/gen-val/json-files/ML-KEM-keyGen-FIPS203/internalProjection.json": "1708c2d54d17a53577cd56694c002ef7a6687baaf05d567a077fee770a56d713",
    "acvp-server/gen-val/json-files/X-WING-encapDecap-1.0/internalProjection.json": "36bc3d0ade80cdeb79c1f40837d078f50d74fbd822b7e27fb5b0d030e3f7ae55",
    "acvp-server/gen-val/json-files/X-WING-keyGen-1.0/internalProjection.json": "d9f110671dc82c358dca3105d23b9859f7486abc142e120d505f534dd85b982d",
    "wycheproof/testvectors_v1/mlkem_512_encaps_test.json": "85a69664f2e8243f5085f01fb22f9635b100b16a8935cf2b2ac94c127511a20c",
    "wycheproof/testvectors_v1/mlkem_512_keygen_seed_test.json": "877ae6f5550d0e802086e5812bdbd23c16afa31cd3bff9669cd9661d3fbf2d85",
    "wycheproof/testvectors_v1/mlkem_512_semi_expanded_decaps_test.json": "bb90c7997dc3695e52882608b7c79675a012c031dd50dc08e76c4775a762ad14",
    "wycheproof/testvectors_v1/mlkem_512_test.json": "18bc5455d5bf8226b3ab1d1deb51f3ed7c44b3d90039eb25416d40fa77e76f20",
}

SETS = {"ML-KEM-512": "512", "ML-KEM-768": "768", "ML-KEM-1024": "1024"}


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_sources(root, used):
    bad = []
    for rel in sorted(used):
        got = sha256(root / rel)
        if SOURCES.get(rel) != got:
            bad.append(f'    "{rel}": "{got}",')
    if bad:
        sys.exit("official: these sources are missing from SOURCES or differ:\n" + "\n".join(bad))


def count(counts, key, n=1):
    counts[key] = counts.get(key, 0) + n


class Writer:
    def __init__(self, full):
        self.full = full
        self.files, self.texts, self.stems = {}, {}, set()

    def emit(self, stem, header, cases):
        """cases: (kind, line) pairs in source order; the first line of each kind is kept."""
        self.stems.add(stem)
        seen, sample, rest, long_bytes = set(), [], [], 0
        for kind, l in cases:
            if kind not in seen or len(l) <= SAMPLE_LINE_BYTES:
                seen.add(kind)
                sample.append(l)
            elif long_bytes + len(l) <= SAMPLE_LONG_BYTES:
                sample.append(l)
                long_bytes += len(l)
            else:
                rest.append(l)
        note = ([] if not rest else [
            f"This file holds {len(sample)} cases: the first of each kind, those of at most {SAMPLE_LINE_BYTES} characters",
            f"and the first others up to {SAMPLE_LONG_BYTES:,} bytes; official.py --full writes the other {len(rest)}",
            "to vectors-full/."])
        self.split(HERE, stem, header + note, sample)
        if self.full and rest:
            self.split(HERE.parent / "vectors-full", stem, header + [
                f"The {len(rest)} cases left out of vectors-official/{stem}*.txt (official.py)."], rest)

    def split(self, where, stem, header, lines):
        parts, cur, size = [], [], 0
        for line in lines:
            if cur and size + len(line) + 1 > MAX_FILE_BYTES:
                parts.append(cur)
                cur, size = [], 0
            cur.append(line)
            size += len(line) + 1
        parts.append(cur)
        for i, part in enumerate(parts):
            name = f"{stem}.txt" if len(parts) == 1 else f"{stem}-{i + 1}.txt"
            self.texts[where / name] = "".join(f"# {h}\n" for h in header) + "".join(l + "\n" for l in part)
            self.files[where / name] = len(part)

    def flush(self):
        for where in {p.parent for p in self.texts}:
            for stem in self.stems:
                for old in list(where.glob(f"{stem}.txt")) + list(where.glob(f"{stem}-*.txt")):
                    old.unlink()
        for path, text in self.texts.items():
            path.parent.mkdir(exist_ok=True)
            path.write_text(text)


def octets(s):
    """Lowercase hex of an octet string, `-` when empty."""
    if len(s) % 2:
        raise ValueError(f"odd-length octet string {s[:40]}")
    bytes.fromhex(s)
    return s.lower() if s else "-"


def acvp(root, used, name):
    rel = f"acvp-server/gen-val/json-files/{name}/internalProjection.json"
    used.add(rel)
    return rel, json.loads((root / rel).read_text())


def acvp_mlkem(root, w, used, counts):
    rel, j = acvp(root, used, "ML-KEM-keyGen-FIPS203")
    cases = []
    for g in j["testGroups"]:
        s = SETS[g["parameterSet"]]
        for t in g["tests"]:
            cases.append((s, f"keygen {s} {t['tcId']} {octets(t['d'])} {octets(t['z'])} "
                             f"{octets(t['ek'])} {octets(t['dk'])}"))
            count(counts, f"acvp keyGen {s}")
    w.emit("acvp-mlkem-keygen", [f"NIST ACVP-Server {ACVP_COMMIT} {rel}"], cases)

    for name, stem in [("ML-KEM-encapDecap-FIPS203", "acvp-mlkem-encapdecap"),
                       ("ML-KEM-encapDecap-FIPS203-tr1", "acvp-mlkem-encapdecap-tr1")]:
        rel, j = acvp(root, used, name)
        cases = []
        for g in j["testGroups"]:
            s, fn, fmt = SETS[g["parameterSet"]], g["function"], g.get("keyFormat", "none")
            for t in g["tests"]:
                kind = (s, fn, fmt, t.get("reason"), t.get("testPassed"))
                if fn == "encapsulation":
                    l = (f"encaps {s} {t['tcId']} {octets(t['ek'])} {octets(t['m'])} "
                         f"{octets(t['c'])} {octets(t['k'])} valid")
                elif fn == "decapsulation" and fmt == "seed":
                    l = (f"decaps-seed {s} {t['tcId']} {octets(t['d'])} {octets(t['z'])} "
                         f"{octets(t['ek'])} {octets(t['dk'])} {octets(t['c'])} {octets(t['k'])}")
                elif fn == "decapsulation":
                    l = f"decaps {s} {t['tcId']} {octets(t['dk'])} {octets(t['c'])} {octets(t['k'])} valid"
                elif fn == "encapsulationKeyCheck":
                    l = f"ekcheck {s} {t['tcId']} {octets(t['ek'])} {'valid' if t['testPassed'] else 'invalid'}"
                elif fn == "decapsulationKeyCheck":
                    l = f"dkcheck {s} {t['tcId']} {octets(t['dk'])} {'valid' if t['testPassed'] else 'invalid'}"
                else:
                    raise ValueError(f"unknown function {fn}")
                cases.append((kind, l))
                count(counts, f"acvp {name} {s} {fn} {fmt}")
        w.emit(stem, [f"NIST ACVP-Server {ACVP_COMMIT} {rel}"], cases)


def acvp_xwing(root, w, used, counts):
    rel_k, j = acvp(root, used, "X-WING-keyGen-1.0")
    cases = []
    for g in j["testGroups"]:
        for t in g["tests"]:
            if t["seed"] != t["dk"]:
                raise ValueError(f"X-Wing keyGen seed and dk differ: tcId {t['tcId']}")
            cases.append(("keygen", f"xwing-keygen {t['tcId']} {octets(t['dk'])} {octets(t['pk'])}"))
            count(counts, "acvp X-Wing keyGen")
    rel_e, j = acvp(root, used, "X-WING-encapDecap-1.0")
    for g in j["testGroups"]:
        for t in g["tests"]:
            fn, reason = g["function"], t.get("reason")
            if fn == "encapsulation":
                eseed, ct = bytes.fromhex(t["eseed"]), bytes.fromhex(t["ct"])
                if eseed[:32] != bytes(32) or ct[1088:] != x25519_base(eseed[32:]):
                    raise ValueError(f"X-Wing encapsulation tcId {t['tcId']} no longer has the known defect")
            elif fn == "decapsulation":
                if reason in ("modified ctM", "modified ctX"):
                    count(counts, f"skipped acvp X-Wing decapsulation {reason}")
                    continue
                if reason != "valid decapsulation":
                    raise ValueError(f"unknown X-Wing decapsulation reason {reason}")
            else:
                raise ValueError(f"unknown function {fn}")
            l = f"xwing-decaps {t['tcId']} {octets(t['dk'])} {octets(t['ct'])} {octets(t['ss'])}"
            cases.append(((fn, reason), l))
            count(counts, f"acvp X-Wing {fn} {reason}")
    w.emit("acvp-xwing", [f"NIST ACVP-Server {ACVP_COMMIT} {rel_k}",
                          f"NIST ACVP-Server {ACVP_COMMIT} {rel_e}"], cases)


def x25519_base(k):
    """RFC 7748 X25519(k, 9), for the encapsulation defect check."""
    p = 2**255 - 19
    k = bytearray(k)
    k[0] &= 248
    k[31] = (k[31] & 127) | 64
    n = int.from_bytes(k, "little")
    x2, z2, x3, z3, swap = 1, 0, 9, 1, 0
    for i in reversed(range(255)):
        b = (n >> i) & 1
        if swap ^ b:
            x2, x3, z2, z3 = x3, x2, z3, z2
        swap = b
        a, bb = (x2 + z2) % p, (x2 - z2) % p
        aa, b2 = a * a % p, bb * bb % p
        e = (aa - b2) % p
        c, d = (x3 + z3) % p, (x3 - z3) % p
        da, cb = d * a % p, c * bb % p
        x3, z3 = (da + cb) ** 2 % p, 9 * (da - cb) ** 2 % p
        x2, z2 = aa * b2 % p, e * (aa + 121665 * e) % p
    if swap:
        x2, z2 = x3, z3
    return (x2 * pow(z2, p - 2, p) % p).to_bytes(32, "little")


def wycheproof(root, used, name):
    rel = f"wycheproof/testvectors_v1/{name}"
    used.add(rel)
    return rel, json.loads((root / rel).read_text())


def wy_result(t):
    if t["result"] not in ("valid", "invalid"):
        raise ValueError(f"unexpected Wycheproof result {t['result']} in tcId {t['tcId']}")
    return t["result"]


def wycheproof_mlkem(root, w, used, counts):
    cases, rels = [], []
    for variant in ("keygen_seed_test", "test", "encaps_test", "semi_expanded_decaps_test"):
        rel, j = wycheproof(root, used, f"mlkem_512_{variant}.json")
        rels.append(rel)
        for g in j["testGroups"]:
            s = SETS[g["parameterSet"]]
            for t in g["tests"]:
                r = wy_result(t)
                kind = (variant, r, tuple(sorted(t.get("flags", []))))
                tc = f"{variant}:{t['tcId']}"
                if variant == "keygen_seed_test":
                    seed = t["seed"]
                    if r != "valid" or len(seed) != 128:
                        raise ValueError(f"unexpected keygen_seed_test case {t['tcId']}")
                    l = (f"keygen {s} {tc} {octets(seed[:64])} {octets(seed[64:])} "
                         f"{octets(t.get('ek', ''))} {octets(t.get('dk', ''))}")
                elif variant == "test":
                    l = (f"mlkem {s} {tc} {octets(t['seed'])} {octets(t.get('ek', ''))} {octets(t.get('c', ''))} "
                         f"{octets(t.get('K', ''))} {r}")
                elif variant == "encaps_test":
                    l = (f"encaps {s} {tc} {octets(t.get('ek', ''))} {octets(t.get('m', ''))} {octets(t.get('c', ''))} "
                         f"{octets(t.get('K', ''))} {r}")
                else:
                    l = f"decaps {s} {tc} {octets(t.get('dk', ''))} {octets(t.get('c', ''))} {octets(t.get('K', ''))} {r}"
                cases.append((kind, l))
                count(counts, f"Wycheproof mlkem_512 {variant} {r}")
    w.emit("wycheproof-mlkem-512", [f"C2SP Wycheproof {WYCHEPROOF_COMMIT} {r}" for r in rels], cases)


def main():
    args = [a for a in sys.argv[1:] if a != "--full"]
    if len(args) != 1:
        sys.exit(__doc__)
    root = Path(args[0]).resolve()
    w, used, counts = Writer("--full" in sys.argv), set(), {}
    acvp_mlkem(root, w, used, counts)
    acvp_xwing(root, w, used, counts)
    wycheproof_mlkem(root, w, used, counts)
    check_sources(root, used)
    w.flush()
    for k, n in sorted(counts.items()):
        print(f"source {k}: {n}")
    for path, n in sorted(w.files.items()):
        print(f'("{path.parent.name}", "{path.name}", {n}),')


if __name__ == "__main__":
    main()
