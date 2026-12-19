#!/usr/bin/env python3
"""Writes NIST's and Wycheproof's full ML-DSA sets into ../vectors-full/, which git ignores.
`ml-dsa-vectors vectors-full` runs them.

Sources, read from a download directory given as the only argument and checked against the
SHA-256 digests in SOURCES before anything is written:
  - NIST ACVP-Server's gen-val/json-files (internalProjection.json) for ML-DSA-keyGen-FIPS204,
    ML-DSA-sigGen-FIPS204, ML-DSA-sigGen-FIPS204-tr1 and ML-DSA-sigVer-FIPS204, under
    acvp-server/;
  - C2SP Wycheproof's testvectors_v1 mldsa_{44,65,87}_{sign_noseed,sign_seed,verify}_test.json,
    under wycheproof/.

Every case is written; nothing is committed, because one ML-DSA-87 line holds a private key, a
public key and a signature (about 24 KB of hex) and the committed vectors/ already hold ACVP
cases of each kind. Left out, each counted in the script's output: Wycheproof's sign cases
flagged InvalidPrivateKey (an expanded private key whose s1 or s2 lies outside [-eta, eta]).
FIPS 204 section 7.2 says skDecode can return such values and "should only be run on inputs
that come from trusted sources"; it defines no check, so neither verdict follows from it.

Line kinds (space-separated, hex octets, `-` for an empty value):
  keygen SET ID SEED PK SK
      KeyGen_internal(SEED) gives exactly (PK, SK).
  sign SET ID IFACE HASH CTX RND SEED SK PK MSG SIG RESULT
      IFACE is `pure` (ML-DSA.Sign with CTX), `prehash` (HashML-DSA.Sign with CTX and HASH),
      `internal` (Sign_internal with M' = MSG) or `mu` (Sign_internal with line 6's message
      representative given as MSG, the option FIPS 204 Algorithm 7 allows). RND `-` is the
      deterministic variant's {0}^32. When SEED is not `-`, KeyGen_internal(SEED) must give PK
      and SK where they are not `-`, and its private key signs. RESULT `valid` needs the
      signature SIG; `invalid` needs key generation or signing to return nothing.
  verify SET ID IFACE HASH CTX PK MSG SIG RESULT
      IFACE as above with ML-DSA.Verify, HashML-DSA.Verify, Verify_internal or Verify_internal
      with line 7's message representative given. RESULT `valid` needs `true`; `invalid` needs
      `false` or nothing (Algorithm 3 returns nothing for a context over 255 bytes).

HASH names the pre-hash function by ACVP's name (SHA2-224 to SHA2-512/256, SHA3-224 to
SHA3-512, SHAKE-128, SHAKE-256); `-` outside `prehash`. Wycheproof's ML-DSA files use no
pre-hash.

Run with an isolated Homebrew Python, from any directory:
  /opt/homebrew/bin/python3 -I libs/ml-dsa/lean/vectors-official/official.py <download directory> [--full]
"""

import hashlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
FULL = HERE.parent / "vectors-full"
ACVP_COMMIT = "c719d09ba78c58c8a2083f0967c23fafb2e088bc"
WYCHEPROOF_COMMIT = "c0cfeee0654850a5f407628a00381e6e685227cd"

SOURCES = {
    "acvp-server/gen-val/json-files/ML-DSA-keyGen-FIPS204/internalProjection.json": "d4f2771fcb883f8cb77503b6e10416b0e2d4f7c20f5cd4998fa387a3b8ac9c8c",
    "acvp-server/gen-val/json-files/ML-DSA-sigGen-FIPS204-tr1/internalProjection.json": "b2dc5c6a0659c5550385be95a711fbf324e42707dfc9dd7e048c0c322ad5421e",
    "acvp-server/gen-val/json-files/ML-DSA-sigGen-FIPS204/internalProjection.json": "ba88872cab864233a00a440bd8702fc6592ab28c46f556d608c82e36a6b0d3b6",
    "acvp-server/gen-val/json-files/ML-DSA-sigVer-FIPS204/internalProjection.json": "4854f7925098fab1a5d934ad9d18c7173588257fded326749977630d5fe9173a",
    "wycheproof/testvectors_v1/mldsa_44_sign_noseed_test.json": "82191a3caf22c00a2c0686ca7e29dbf45b91b6d1c361bdd5687fb228d423d442",
    "wycheproof/testvectors_v1/mldsa_44_sign_seed_test.json": "cc12df1c6c7dd5591195151ed2ae98708bf5de2df24bb06dc00b031f7c60b8cd",
    "wycheproof/testvectors_v1/mldsa_44_verify_test.json": "f70759c95146ff3057ae9708438f6e8d25ba822e3af11d2e87bb20d9a9c39d0e",
    "wycheproof/testvectors_v1/mldsa_65_sign_noseed_test.json": "a83aa58a50bad259d34e0ad626e7eacd095ee7ae80d9717c4cbe1c765edd7223",
    "wycheproof/testvectors_v1/mldsa_65_sign_seed_test.json": "e26b2bb9ab8d45ed570ba6828c7e40b6fa3e1545bb8bc2c449c77531760133e0",
    "wycheproof/testvectors_v1/mldsa_65_verify_test.json": "1ca235f61928421a173a171780beb00264ae9155dc33c52a11e1766cc7979034",
    "wycheproof/testvectors_v1/mldsa_87_sign_noseed_test.json": "911e90bfc5a40e1ebed21580c079bb5e7233e6bd87a35fa285af5870ecfb79ad",
    "wycheproof/testvectors_v1/mldsa_87_sign_seed_test.json": "6e801c2916fee64e71cd845928513726cdbfe688ef41be4544e472e4d8742c8e",
    "wycheproof/testvectors_v1/mldsa_87_verify_test.json": "54adffe10f6dad7941ffd97f77ad4e5c85cb3a54d44cf5ce1c95cb1757b9ba14",
}

SETS = {"ML-DSA-44": "44", "ML-DSA-65": "65", "ML-DSA-87": "87"}
HASHES = {"SHA2-224", "SHA2-256", "SHA2-384", "SHA2-512", "SHA2-512/224", "SHA2-512/256",
          "SHA3-224", "SHA3-256", "SHA3-384", "SHA3-512", "SHAKE-128", "SHAKE-256"}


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


def octets(s):
    """Lowercase hex of an octet string, `-` when empty."""
    if len(s) % 2:
        raise ValueError(f"odd-length octet string {s[:40]}")
    bytes.fromhex(s)
    return s.lower() if s else "-"


def write(stem, header, lines, files, texts):
    texts[FULL / f"{stem}.txt"] = "".join(f"# {h}\n" for h in header) + "".join(l + "\n" for l in lines)
    files[FULL / f"{stem}.txt"] = len(lines)


def acvp(root, used, name):
    rel = f"acvp-server/gen-val/json-files/{name}/internalProjection.json"
    used.add(rel)
    return rel, json.loads((root / rel).read_text())


def iface(g):
    if g["signatureInterface"] == "external":
        return {"pure": "pure", "preHash": "prehash"}[g["preHash"]]
    if g["signatureInterface"] != "internal" or g["preHash"] != "none":
        raise ValueError(f"unknown interface {g}")
    return "mu" if g["externalMu"] else "internal"


def hash_field(kind, t):
    if kind != "prehash":
        if t.get("hashAlg", "none") != "none":
            raise ValueError(f"hash outside prehash: {t['tcId']}")
        return "-"
    if t["hashAlg"] not in HASHES:
        raise ValueError(f"unknown hash {t['hashAlg']}")
    return t["hashAlg"]


def message_field(kind, t):
    return octets(t["mu"] if kind == "mu" else t["message"])


def ctx_field(kind, t):
    return octets(t["context"]) if kind in ("pure", "prehash") else "-"


def acvp_ml_dsa(root, used, counts, out):
    rel, j = acvp(root, used, "ML-DSA-keyGen-FIPS204")
    lines = []
    for g in j["testGroups"]:
        s = SETS[g["parameterSet"]]
        for t in g["tests"]:
            lines.append(f"keygen {s} {t['tcId']} {octets(t['seed'])} {octets(t['pk'])} {octets(t['sk'])}")
            count(counts, "acvp keyGen")
    out["acvp-keygen"] = ([f"NIST ACVP-Server {ACVP_COMMIT} {rel}"], lines)

    for name, stem in [("ML-DSA-sigGen-FIPS204", "acvp-siggen"),
                       ("ML-DSA-sigGen-FIPS204-tr1", "acvp-siggen-tr1")]:
        rel, j = acvp(root, used, name)
        lines = []
        for g in j["testGroups"]:
            s, kind = SETS[g["parameterSet"]], iface(g)
            if g.get("cornerCase", "none") != "none":
                raise ValueError(f"unknown corner case {g['cornerCase']}")
            for t in g["tests"]:
                rnd = "-" if g["deterministic"] else octets(t["rnd"])
                seed = octets(t["seed"]) if "seed" in t else "-"
                lines.append(" ".join(["sign", s, str(t["tcId"]), kind, hash_field(kind, t),
                                       ctx_field(kind, t), rnd, seed, octets(t["sk"]),
                                       octets(t["pk"]), message_field(kind, t),
                                       octets(t["signature"]), "valid"]))
                count(counts, f"acvp {name} {kind}")
        out[stem] = ([f"NIST ACVP-Server {ACVP_COMMIT} {rel}"], lines)

    rel, j = acvp(root, used, "ML-DSA-sigVer-FIPS204")
    lines = []
    for g in j["testGroups"]:
        s, kind = SETS[g["parameterSet"]], iface(g)
        for t in g["tests"]:
            lines.append(" ".join(["verify", s, str(t["tcId"]), kind, hash_field(kind, t),
                                   ctx_field(kind, t), octets(t["pk"]), message_field(kind, t),
                                   octets(t["signature"]),
                                   "valid" if t["testPassed"] else "invalid"]))
            count(counts, f"acvp sigVer {kind} {t['testPassed']}")
    out["acvp-sigver"] = ([f"NIST ACVP-Server {ACVP_COMMIT} {rel}"], lines)


def wycheproof(root, used, name):
    rel = f"wycheproof/testvectors_v1/{name}"
    used.add(rel)
    return rel, json.loads((root / rel).read_text())


def wy_result(t):
    if t["result"] not in ("valid", "invalid"):
        raise ValueError(f"unexpected Wycheproof result {t['result']} in tcId {t['tcId']}")
    return t["result"]


def wy_kind(t):
    """`mu` for the Internal cases, which carry the message representative and no message."""
    if "msg" in t:
        return "pure"
    if "Internal" not in t["flags"] or "mu" not in t:
        raise ValueError(f"case without a message: {t['tcId']}")
    return "mu"


def wy_message(kind, t):
    return octets(t["mu"] if kind == "mu" else t["msg"])


def wy_ctx(kind, t):
    return octets(t.get("ctx", "")) if kind == "pure" else "-"


def wycheproof_ml_dsa(root, used, counts, out):
    for s in ("44", "65", "87"):
        lines = []
        rels = []
        for variant in ("sign_noseed", "sign_seed"):
            rel, j = wycheproof(root, used, f"mldsa_{s}_{variant}_test.json")
            rels.append(rel)
            for g in j["testGroups"]:
                for t in g["tests"]:
                    if "InvalidPrivateKey" in t["flags"]:
                        count(counts, f"skipped Wycheproof {variant} InvalidPrivateKey")
                        continue
                    kind = wy_kind(t)
                    seed = octets(g["privateSeed"]) if variant == "sign_seed" else "-"
                    sk = octets(g["privateKey"]) if variant == "sign_noseed" else "-"
                    pk = octets(g.get("publicKey") or "")
                    rnd = octets(t["rnd"]) if "rnd" in t else "-"
                    result = wy_result(t)
                    sig = octets(t["sig"])
                    if (result == "valid") != (sig != "-"):
                        raise ValueError(f"signature and verdict disagree: tcId {t['tcId']}")
                    lines.append(" ".join(["sign", s, f"{variant}:{t['tcId']}", kind, "-",
                                           wy_ctx(kind, t), rnd, seed, sk, pk,
                                           wy_message(kind, t), sig, result]))
                    count(counts, f"Wycheproof {variant} {kind} {result}")
        out[f"wycheproof-sign-{s}"] = ([f"C2SP Wycheproof {WYCHEPROOF_COMMIT} {r}" for r in rels],
                                       lines)

        rel, j = wycheproof(root, used, f"mldsa_{s}_verify_test.json")
        lines = []
        for g in j["testGroups"]:
            for t in g["tests"]:
                kind = wy_kind(t)
                lines.append(" ".join(["verify", s, str(t["tcId"]), kind, "-", wy_ctx(kind, t),
                                       octets(g["publicKey"]), wy_message(kind, t),
                                       octets(t["sig"]), wy_result(t)]))
                count(counts, f"Wycheproof verify {kind} {t['result']}")
        out[f"wycheproof-verify-{s}"] = ([f"C2SP Wycheproof {WYCHEPROOF_COMMIT} {rel}"], lines)


def main():
    # `--full` is what the Lean harness passes every package's generator; the full sets are all
    # this one writes.
    args = [a for a in sys.argv[1:] if a != "--full"]
    if len(args) != 1:
        sys.exit(__doc__)
    root = Path(args[0]).resolve()
    used, counts, out = set(), {}, {}
    acvp_ml_dsa(root, used, counts, out)
    wycheproof_ml_dsa(root, used, counts, out)
    check_sources(root, used)
    files, texts = {}, {}
    for stem, (header, lines) in sorted(out.items()):
        write(stem, header + ["Written by libs/ml-dsa/lean/vectors-official/official.py."], lines,
              files, texts)
    FULL.mkdir(exist_ok=True)
    for old in FULL.glob("*.txt"):
        old.unlink()
    for path, text in texts.items():
        path.write_text(text)
    for k, n in sorted(counts.items()):
        print(f"source {k}: {n}")
    for path, n in sorted(files.items()):
        print(f'("{path.name}", {n}),')


if __name__ == "__main__":
    main()
