#!/usr/bin/env python3
"""Writes the official bulk vector sets for ECDSA, ECDH, X25519 and Ed25519 beside this script
(vectors-official/) and, with --full, into ../vectors-full/. `ecc-curves-vectors
../vectors-official` (or `../vectors-full`), run from `../curves-vectors`, runs them.

Sources, read from a download directory given as the only argument and checked against the
SHA-256 digests in SOURCES before anything is written:
  - NIST CAVP's ECDSA response files (186-4ecdsatestvectors.zip: KeyPair, PKV, SigGen.txt,
    SigVer and the truncated-SHA files; 186-3ecdsatestvectors.zip: its own, larger,
    truncated-SHA files) and ECC CDH primitive file (ecccdhtestvectors.zip), read from the zips
    under cavp/;
  - NIST ACVP-Server's gen-val/json-files (internalProjection.json) for ECDSA-KeyGen-FIPS186-5,
    ECDSA-KeyVer-1.0 and -FIPS186-5, ECDSA-SigGen-FIPS186-5, DetECDSA-SigGen-FIPS186-5,
    ECDSA-SigVer-1.0 and -FIPS186-5, EDDSA-KeyGen-1.0, EDDSA-KeyVer-1.0, EDDSA-SigGen-1.0,
    EDDSA-SigVer-1.0, XECDH-SSC-RFC7748 and XECDH-keyGen-RFC7748, under acvp-server/;
  - C2SP Wycheproof's testvectors_v1 ECDSA files (DER, IEEE P1363 and Bitcoin), ECDH files with
    SEC 1 points (ecpoint) and with JWK coordinates (webcrypto), x25519_test.json and
    ed25519_test.json, under wycheproof/.

Kept: the curves the spec defines (P-256, P-384, secp256k1, Curve25519, Edwards25519) and SHA-2
hashes. Left out, each counted in the script's output: other curves (P-192, P-224, P-521, the
K-, B-, brainpool and secp160/192/224 curves, Curve448, Ed448); SHA-1, SHA-3 and SHAKE; ACVP's
SP 800-106 groups, which sign a randomized message; HashEdDSA (EDDSA preHash) and contexts;
Wycheproof's ECDH files whose public keys are X.509 or PEM structures, and webcrypto cases whose
JWK names another curve, which the spec does not parse; ACVP's XECDH key verification, which
RFC 7748 does not define.

Verdicts. CAVP's `Result = P` and ACVP's `testPassed` true are `valid`, failures `invalid`;
signatures and keys a generation test lists must be reproduced exactly. Wycheproof's `valid` is
`valid` and `invalid` is `invalid`. Wycheproof's `acceptable` leaves the verdict to the library;
here it is settled by the primary texts, and the script stops on any other flag:
  - CompressedPublic (ECDH with a compressed point): `valid`, because SEC 1 v2.0 section 2.3.4
    decodes compressed points;
  - X25519, every acceptable flag (twist points, low-order and non-canonical public values, a
    zero shared secret): the listed shared secret, because RFC 7748 section 5 defines X25519 on
    every 32-octet input and section 6.1 leaves the all-zero check to the protocol;
  - SmallOrderPublicKey and MixedOrderPublicKey (Ed25519): `valid`, because RFC 8032 section
    5.1.7 rejects no public key for its order and checks the cofactored equation.

Hex. ACVP writes integers in hex padded to the field length, CAVP without leading zeros; the
runner reads integers as numbers and octet strings (messages, SEC 1 points, X25519 and Ed25519
values) as written. A CAVP SigGen or SigVer message is an octet string of even length.

Sampling. A committed file holds, per source file, the first case of each kind (curve, hash,
verdict and Wycheproof's flags or NIST's reason), every line of at most SAMPLE_LINE_BYTES
characters, and the first others up to SAMPLE_LONG_BYTES per output file; --full writes the rest
to ../vectors-full/, which git ignores.

Run with an isolated Homebrew Python, from any directory:
  /opt/homebrew/bin/python3 -I libs/ecc/lean/vectors-official/official.py <download directory> [--full]
"""

import base64
import hashlib
import json
import sys
import zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
MAX_FILE_BYTES = 900_000
SAMPLE_LINE_BYTES = 300
SAMPLE_LONG_BYTES = 100_000
ACVP_COMMIT = "c719d09ba78c58c8a2083f0967c23fafb2e088bc"
WYCHEPROOF_COMMIT = "c0cfeee0654850a5f407628a00381e6e685227cd"

SOURCES = {
    "acvp-server/gen-val/json-files/DetECDSA-SigGen-FIPS186-5/internalProjection.json": "161813f3e67428d2ec656ef63a179efa95cf649d321fa7f7ae9333c8f57cc59e",
    "acvp-server/gen-val/json-files/ECDSA-KeyGen-FIPS186-5/internalProjection.json": "92ecd4c54e50dfb8f3f5a8e820d0380408727261d16e3035c2f6b5fee01827ca",
    "acvp-server/gen-val/json-files/ECDSA-KeyVer-1.0/internalProjection.json": "18ebfc8416c63dcc7c2d1f2655f6444ef7dcdddfc01f4e5a8b046a565a68b605",
    "acvp-server/gen-val/json-files/ECDSA-KeyVer-FIPS186-5/internalProjection.json": "b8c47508838e8fb9f57eac1fbfda75a4f0b7d340e3a685bc667a19fc8c8c4aaa",
    "acvp-server/gen-val/json-files/ECDSA-SigGen-FIPS186-5/internalProjection.json": "025a8ae9906d49e387d7c12fc8b721661797faf8ab39cef16ec8809d788a8a3d",
    "acvp-server/gen-val/json-files/ECDSA-SigVer-1.0/internalProjection.json": "b987739127a54ff86c1018771390b8124b440d0d6011610f21eccfd74754e430",
    "acvp-server/gen-val/json-files/ECDSA-SigVer-FIPS186-5/internalProjection.json": "45f9e9425e68b099d9c029e0e75ec04e9cc5943b60fa24cdb4d5af778f350b63",
    "acvp-server/gen-val/json-files/EDDSA-KeyGen-1.0/internalProjection.json": "8847fbe4a18c980dab179c5dce182ebd0f9f990f409fa359665a8e67bee33fea",
    "acvp-server/gen-val/json-files/EDDSA-KeyVer-1.0/internalProjection.json": "46bc373003ed7c5ee2780587ea7518ea6952b0be1cb467f8632163debf591fc8",
    "acvp-server/gen-val/json-files/EDDSA-SigGen-1.0/internalProjection.json": "794d58fb39f08de4f852d63cb98b95c39bcc38ea42c7d42d09e92c15dadd5d81",
    "acvp-server/gen-val/json-files/EDDSA-SigVer-1.0/internalProjection.json": "8556b9c48ef7ff209a9f866ed83e3c3881cfdd3c4c1ee1abe2602da69c1e97b0",
    "acvp-server/gen-val/json-files/XECDH-SSC-RFC7748/internalProjection.json": "8cb5804c341c48caada3a2d37da13b7a37ff2930a77efa9afd2736e708debd37",
    "acvp-server/gen-val/json-files/XECDH-keyGen-RFC7748/internalProjection.json": "c01625bbb98b6aeba3eb5c2191fc271ade7c47ad5bf6780232d3c864603cd9b7",
    "cavp/186-3ecdsatestvectors.zip": "e0d9bee3f760ca3fabb82bd43dd04c13ee64ca9e0b719c6ea64fd52c9f0dd929",
    "cavp/186-4ecdsatestvectors.zip": "fe47cc92b4cee418236125c9ffbcd9bb01c8c34e74a4ba195d954bcb72824752",
    "cavp/ecccdhtestvectors.zip": "5fff092551f2d72e89a3d9362711878708f9a14b502f0dfae819649105b0ea39",
    "wycheproof/testvectors_v1/ecdh_secp256k1_webcrypto_test.json": "e68d019c7db56dc48cc69abb1d018ebf1cf12621689834fd658baf66c36f5268",
    "wycheproof/testvectors_v1/ecdh_secp256r1_ecpoint_test.json": "648f16d077caf2400d02331ca51f44744c72c799830c8d0595d0b18b6dd9f886",
    "wycheproof/testvectors_v1/ecdh_secp256r1_webcrypto_test.json": "578ddbae7cba6ba89583ed539b15cb601fcbd78c9614480895b577199bc8c985",
    "wycheproof/testvectors_v1/ecdh_secp384r1_ecpoint_test.json": "ffa7835fe1de359dff762c8f1272b98acebd5578e2f855d969051ff956c6dca3",
    "wycheproof/testvectors_v1/ecdh_secp384r1_webcrypto_test.json": "4eff6afc6923dcf01a21ceb42eeb4bcca9512ad9f7135e775bd7b56eac042cfc",
    "wycheproof/testvectors_v1/ecdsa_secp256k1_sha256_bitcoin_test.json": "d3729ce83ff9740c45e74921009a4061eff6c09185b8dd1225ccd06ac57048a4",
    "wycheproof/testvectors_v1/ecdsa_secp256k1_sha256_p1363_test.json": "7a339efc7134fb2495cd32afdbd692e0f86427d3c24e9073f6a7d858bb8788d2",
    "wycheproof/testvectors_v1/ecdsa_secp256k1_sha256_test.json": "43db761c0a2eae71fb0755d355d5130e28ce64a5b07846cf27e7072082597a81",
    "wycheproof/testvectors_v1/ecdsa_secp256k1_sha512_p1363_test.json": "7e12bee4519587d2b31fe7a03a617fad771f352b505edb41d063c35a4023dbc7",
    "wycheproof/testvectors_v1/ecdsa_secp256k1_sha512_test.json": "b614f432e4110bcdd3d792180a195e5ba33da7704db3d1298d42312cc64acd40",
    "wycheproof/testvectors_v1/ecdsa_secp256r1_sha256_p1363_test.json": "c60de693930e386c3a5472d08081623ef8504decc54b38ac01ec6b2a2575c986",
    "wycheproof/testvectors_v1/ecdsa_secp256r1_sha256_test.json": "182db4f3e230f6f9fa9f800d2a614dede30284b8e8438bbfe1171905402e9332",
    "wycheproof/testvectors_v1/ecdsa_secp256r1_sha512_p1363_test.json": "95c41daca2101540641cc13ccab128d67ad665eaf8349896434e1e6a0c5c68fc",
    "wycheproof/testvectors_v1/ecdsa_secp256r1_sha512_test.json": "8e940baad7c6172c58c8f354b10366d307be43a3cb82a5880cb46686c3e8f858",
    "wycheproof/testvectors_v1/ecdsa_secp384r1_sha256_test.json": "660c948e5433279ecdf966e8a1386b69ecec618efc1ff00269e85aa9dc84f0a6",
    "wycheproof/testvectors_v1/ecdsa_secp384r1_sha384_p1363_test.json": "e27344bf6daae75fa19663620883809f91c79fc4b4420eff9eae8036b34476be",
    "wycheproof/testvectors_v1/ecdsa_secp384r1_sha384_test.json": "8a5b3ae1760975143414811f13588c24d951d9d8c904195087ba327591dfe9cc",
    "wycheproof/testvectors_v1/ecdsa_secp384r1_sha512_p1363_test.json": "d994c43b997760ce51c4bbae4a974bf9f9c61db2c4b0e454c3999179de7aae46",
    "wycheproof/testvectors_v1/ecdsa_secp384r1_sha512_test.json": "f44bae32e419fc75c5b5af751cff4e35145cfbcc24944e378d5f30889d310513",
    "wycheproof/testvectors_v1/ed25519_test.json": "ea80ffebac085e21cb9d3e903e7fa2b448d96702da5b31f061d0b83b430b74b3",
    "wycheproof/testvectors_v1/x25519_test.json": "35c3f5231cf25cc640b524d403461deee9e49441d5d915a3a25b2c8ff5adbe7d",
}

# Every source spelling of a curve the spec defines, to the runner's name.
CURVES = {"P-256": "P-256", "secp256r1": "P-256", "P-384": "P-384", "secp384r1": "P-384",
          "secp256k1": "secp256k1", "P-256K": "secp256k1"}
FIELD_BYTES = {"P-256": 32, "P-384": 48, "secp256k1": 32}
HASHES = {
    "SHA-224": "sha224", "SHA-256": "sha256", "SHA-384": "sha384", "SHA-512": "sha512",
    "SHA-512224": "sha512-224", "SHA-512256": "sha512-256",
    "SHA-512/224": "sha512-224", "SHA-512/256": "sha512-256",
    "SHA2-224": "sha224", "SHA2-256": "sha256", "SHA2-384": "sha384", "SHA2-512": "sha512",
    "SHA2-512/224": "sha512-224", "SHA2-512/256": "sha512-256",
}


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
    """An octet-string field: lowercase hex, `-` for the empty string."""
    s = s.lower()
    bytes.fromhex(s)
    return s if s else "-"


def number(s):
    """An integer field: hex without leading zeros (`0` for zero)."""
    return format(int(s, 16), "x") if s else "0"


def line(kind, **fields):
    return " ".join([kind] + [f"{k.replace('_', '-')}={v}" for k, v in fields.items()])


# --- CAVP ---------------------------------------------------------------------------------------

def cavp_text(root, zipname, member):
    with zipfile.ZipFile(root / "cavp" / f"{zipname}.zip") as z:
        return z.read(member).decode("ascii").replace("\r", "")


def cavp_records(text, last):
    """(section, fields) per record; a record ends at its `last` field."""
    section, cur, out = None, {}, []
    for raw in text.split("\n"):
        l = raw.strip()
        if l.startswith("#") or not l:
            continue
        if l.startswith("[") and l.endswith("]"):
            if not l.startswith("[B.4"):
                section = l[1:-1]
            continue
        if " = " in l:
            k, v = l.split(" = ", 1)
            cur[k.strip()] = v.strip()
            if k.strip() == last:
                out.append((section, cur))
                cur = {}
    return out


def curve_hash(section, counts, src):
    """The runner's curve and hash for a `[curve,hash]` or `[curve]` section, or None."""
    c, _, h = section.partition(",")
    if c not in CURVES or (h and h not in HASHES):
        count(counts, f"left out: {src} [{section}]")
        return None
    return CURVES[c], HASHES.get(h)


# Oracle defect, 186-3ecdsatestvectors.zip SigGen_TruncatedSHAs.txt (2015-05-05; the
# 186-4ecdsatestvectors.zip of 2020-01-14 replaces it): in the sections headed SHA-512224 and
# SHA-512256, s = k^-1 (e + r d) mod n holds with e from SHA-224 and SHA-256 of Msg, which FIPS
# 180-4 section 5.3.6 distinguishes from SHA-512/224 and SHA-512/256 by their initial hash values.
# The script recovers e = s k - r d mod n from each case and stops unless it is the SHA-224 or
# SHA-256 value and not the SHA-512/t one.
TRUNCATED_186_3 = {"sha512-224": "sha224", "sha512-256": "sha256"}
ORDERS = {
    "P-256": 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551,
    "P-384": 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973,
}
HASHLIB = {"sha224": "sha224", "sha256": "sha256", "sha512-224": "sha512_224", "sha512-256": "sha512_256"}


def bits2int(n, H):
    e, hl = int.from_bytes(H, "big"), 8 * len(H)
    return e >> (hl - n.bit_length()) if hl > n.bit_length() else e


def truncated_186_3_hash(c, h, r):
    n, msg = ORDERS[c], bytes.fromhex(r["Msg"])
    e = (int(r["S"], 16) * int(r["k"], 16) - int(r["R"], 16) * int(r["d"], 16)) % n
    alt = TRUNCATED_186_3[h]
    assert e == bits2int(n, hashlib.new(HASHLIB[alt], msg).digest()) % n, (c, h, r["Msg"])
    assert e != bits2int(n, hashlib.new(HASHLIB[h], msg).digest()) % n, (c, h, r["Msg"])
    return alt


def cavp(root, w, used, counts):
    four = ("186-4ecdsatestvectors", "186-4ecdsatestvectors/")
    three = ("186-3ecdsatestvectors", "")
    out = {"cavp-ecdsa": [], "cavp-keys": [], "cavp-ecdh": []}
    out["cavp-ecdsa-186-3-truncated"] = []
    for (zipname, prefix), member in [(four, "SigGen.txt"), (four, "SigGen_TruncatedSHAs.txt"),
                                      (three, "SigGen_TruncatedSHAs.txt")]:
        used.add(f"cavp/{zipname}.zip")
        src = f"{zipname[:5]}/{member}"
        for section, r in cavp_records(cavp_text(root, zipname, prefix + member), "S"):
            ch = curve_hash(section, counts, src)
            if ch is None:
                continue
            c, h = ch
            stem = "cavp-ecdsa"
            if zipname == three[0]:
                # See TRUNCATED_186_3: the signature is over SHA-224 or SHA-256 of the message.
                h = truncated_186_3_hash(c, h, r)
                stem = "cavp-ecdsa-186-3-truncated"
            count(counts, f"kept: {src}")
            out[stem].append(((src, section), line(
                "ecdsa-sign", curve=c, hash=h, d=number(r["d"]), k=number(r["k"]), msg=octets(r["Msg"]),
                r=number(r["R"]), s=number(r["S"]), qx=number(r["Qx"]), qy=number(r["Qy"]))))
    for (zipname, prefix), member in [(four, "SigVer.rsp"), (four, "SigVer_TruncatedSHAs.rsp"),
                                      (three, "SigVer_TruncatedSHAs.rsp")]:
        used.add(f"cavp/{zipname}.zip")
        src = f"{zipname[:5]}/{member}"
        for section, r in cavp_records(cavp_text(root, zipname, prefix + member), "Result"):
            ch = curve_hash(section, counts, src)
            if ch is None:
                continue
            c, h = ch
            count(counts, f"kept: {src}")
            result = {"P": "valid", "F": "invalid"}[r["Result"][0]]
            out["cavp-ecdsa"].append(((src, section, r["Result"][:4]), line(
                "ecdsa-rs", curve=c, hash=h, qx=number(r["Qx"]), qy=number(r["Qy"]), msg=octets(r["Msg"]),
                r=number(r["R"]), s=number(r["S"]), result=result)))
    used.add("cavp/186-4ecdsatestvectors.zip")
    src = "186-4/KeyPair.rsp"
    for section, r in cavp_records(cavp_text(root, four[0], four[1] + "KeyPair.rsp"), "Qy"):
        ch = curve_hash(section, counts, src)
        if ch is None:
            continue
        count(counts, f"kept: {src}")
        out["cavp-keys"].append(((src, section), line(
            "keypair", curve=ch[0], d=number(r["d"]), qx=number(r["Qx"]), qy=number(r["Qy"]))))
    src = "186-4/PKV.rsp"
    for section, r in cavp_records(cavp_text(root, four[0], four[1] + "PKV.rsp"), "Result"):
        ch = curve_hash(section, counts, src)
        if ch is None:
            continue
        count(counts, f"kept: {src}")
        result = {"P": "valid", "F": "invalid"}[r["Result"][0]]
        out["cavp-keys"].append(((src, section, r["Result"]), line(
            "pkv", curve=ch[0], qx=number(r["Qx"]), qy=number(r["Qy"]), result=result)))
    used.add("cavp/ecccdhtestvectors.zip")
    src = "ecccdh/KAS_ECC_CDH_PrimitiveTest.txt"
    for section, r in cavp_records(cavp_text(root, "ecccdhtestvectors", "KAS_ECC_CDH_PrimitiveTest.txt"), "ZIUT"):
        ch = curve_hash(section, counts, src)
        if ch is None:
            continue
        count(counts, f"kept: {src}")
        c = ch[0]
        out["cavp-ecdh"].append(((src, section), line(
            "keypair", curve=c, d=number(r["dIUT"]), qx=number(r["QIUTx"]), qy=number(r["QIUTy"]))))
        out["cavp-ecdh"].append(((src, section, "z"), line(
            "ecdh-xy", curve=c, d=number(r["dIUT"]), qx=number(r["QCAVSx"]), qy=number(r["QCAVSy"]),
            shared=octets(r["ZIUT"]), result="valid")))
    zips = (f"186-4ecdsatestvectors.zip SHA-256 {SOURCES['cavp/186-4ecdsatestvectors.zip']},",
            f"186-3ecdsatestvectors.zip SHA-256 {SOURCES['cavp/186-3ecdsatestvectors.zip']}.")
    w.emit("cavp-ecdsa", [
        "NIST CAVP FIPS 186-4 ECDSA, P-256 and P-384 with SHA-2: SigGen.txt (ecdsa-sign: d, k and",
        "NIST's (R, S)), SigVer.rsp (ecdsa-rs: P is valid, F invalid), and both archives'",
        "truncated-SHA files.", *zips], out["cavp-ecdsa"])
    w.emit("cavp-ecdsa-186-3-truncated", [
        "NIST CAVP 186-3ecdsatestvectors.zip SigGen_TruncatedSHAs.txt, P-256 and P-384: sections",
        "headed SHA-512224 and SHA-512256, whose (R, S) are signatures over SHA-224 and SHA-256 of",
        "the message (official.py, TRUNCATED_186_3). Each runs as ecdsa-sign with the hash NIST",
        "used, which shows the hash is the only difference.", zips[1]], out["cavp-ecdsa-186-3-truncated"])
    w.emit("cavp-keys", [
        "NIST CAVP FIPS 186-4 ECDSA KeyPair.rsp (keypair: Q = dG) and PKV.rsp (pkv: full public-key",
        "validation, P is valid, F invalid), P-256 and P-384.", zips[0]], out["cavp-keys"])
    w.emit("cavp-ecdh", [
        "NIST CAVP KAS_ECC_CDH_PrimitiveTest.txt, P-256 and P-384: per case QIUT = dIUT G (keypair)",
        "and Z from dIUT and the validated QCAVS (ecdh-xy).",
        f"ecccdhtestvectors.zip SHA-256 {SOURCES['cavp/ecccdhtestvectors.zip']}."], out["cavp-ecdh"])


# --- ACVP ---------------------------------------------------------------------------------------

def acvp(root, used, name):
    rel = f"acvp-server/gen-val/json-files/{name}/internalProjection.json"
    used.add(rel)
    return json.loads((root / rel).read_text())


def passed(t):
    return {"True": "valid", "False": "invalid", True: "valid", False: "invalid"}[t["testPassed"]]


def acvp_ecc(root, w, used, counts):
    cases = []

    def groups(name, curve_key="curve"):
        for g in acvp(root, used, name)["testGroups"]:
            what = f"{name} {g.get(curve_key)} {g.get('hashAlg', '')}".strip()
            conf = g.get("conformance", "")
            assert conf in ("", "SP800-106"), conf
            if (g.get(curve_key) not in CURVES or ("hashAlg" in g and g["hashAlg"] not in HASHES)
                    or conf == "SP800-106"):
                count(counts, f"left out: {what}{' SP800-106' if conf else ''}", len(g["tests"]))
                continue
            assert g.get("componentTest") in (None, False, "False"), g.get("componentTest")
            count(counts, f"kept: {what}", len(g["tests"]))
            yield g, CURVES[g[curve_key]], HASHES.get(g.get("hashAlg"))

    for g, c, _ in groups("ECDSA-KeyGen-FIPS186-5"):
        for t in g["tests"]:
            cases.append((("keygen", c), line("keypair", curve=c, d=number(t["d"]), qx=number(t["qx"]),
                                              qy=number(t["qy"]))))
    for name in ["ECDSA-KeyVer-1.0", "ECDSA-KeyVer-FIPS186-5"]:
        for g, c, _ in groups(name):
            for t in g["tests"]:
                cases.append(((name, c, t["reason"]), line("pkv", curve=c, qx=number(t["qx"]),
                                                           qy=number(t["qy"]), result=passed(t))))
    for name in ["ECDSA-SigGen-FIPS186-5", "DetECDSA-SigGen-FIPS186-5"]:
        for g, c, h in groups(name):
            kind = "ecdsa-det" if name.startswith("Det") else "ecdsa-sign"
            for t in g["tests"]:
                cases.append(((name, c, h), line(
                    kind, curve=c, hash=h, d=number(g["d"]), k=number(t["k"]), msg=octets(t["message"]),
                    r=number(t["r"]), s=number(t["s"]), qx=number(g["qx"]), qy=number(g["qy"]))))
    for name in ["ECDSA-SigVer-1.0", "ECDSA-SigVer-FIPS186-5"]:
        for g, c, h in groups(name):
            for t in g["tests"]:
                cases.append(((name, c, h, t["reason"]), line(
                    "ecdsa-rs", curve=c, hash=h, qx=number(t["qx"]), qy=number(t["qy"]),
                    msg=octets(t["message"]), r=number(t["r"]), s=number(t["s"]), result=passed(t))))
    w.emit("acvp-ecdsa", [
        f"NIST ACVP-Server {ACVP_COMMIT} ECDSA-KeyGen-FIPS186-5 (keypair), ECDSA-KeyVer-1.0 and",
        "-FIPS186-5 (pkv), ECDSA-SigGen-FIPS186-5 (ecdsa-sign with the test's k), DetECDSA-SigGen-",
        "FIPS186-5 (ecdsa-det: RFC 6979's k and signature) and ECDSA-SigVer-1.0 and -FIPS186-5",
        "(ecdsa-rs), P-256 and P-384 with SHA-2. testPassed true is valid, false invalid.",
    ], cases)

    cases = []
    ed = lambda g: g["curve"] == "ED-25519"
    for name, kind in [("EDDSA-KeyGen-1.0", "keygen"), ("EDDSA-KeyVer-1.0", "keyver"),
                       ("EDDSA-SigGen-1.0", "siggen"), ("EDDSA-SigVer-1.0", "sigver")]:
        for g in acvp(root, used, name)["testGroups"]:
            pre = g.get("preHash") in (True, "True")
            what = f"{name} {g['curve']}{' preHash' if pre else ''}"
            if not ed(g) or pre:
                count(counts, f"left out: {what}", len(g["tests"]))
                continue
            for t in g["tests"]:
                if t.get("context", ""):
                    count(counts, f"left out: {what} context")
                    continue
                count(counts, f"kept: {what}")
                if kind == "keygen":
                    cases.append(((name,), line("ed25519-key", sk=octets(t["d"]), pk=octets(t["q"]))))
                elif kind == "keyver":
                    cases.append(((name, t["reason"]), line("ed25519-point", pk=octets(t["q"]), result=passed(t))))
                elif kind == "siggen":
                    cases.append(((name, g["testType"]), line(
                        "ed25519-sign", sk=octets(g["d"]), pk=octets(g["q"]), msg=octets(t["message"]),
                        sig=octets(t["signature"]))))
                else:
                    cases.append(((name, t["reason"]), line(
                        "ed25519", pk=octets(t["q"]), msg=octets(t["message"]), sig=octets(t["signature"]),
                        result=passed(t))))
    for name in ["XECDH-SSC-RFC7748", "XECDH-keyGen-RFC7748"]:
        for g in acvp(root, used, name)["testGroups"]:
            what = f"{name} {g['curve']}"
            if g["curve"] != "Curve25519":
                count(counts, f"left out: {what}", len(g["tests"]))
                continue
            count(counts, f"kept: {what}", len(g["tests"]))
            for t in g["tests"]:
                if name.startswith("XECDH-SSC"):
                    assert passed(t) == "valid", t
                    cases.append(((name,), line("x25519", priv=octets(t["privateIut"]),
                                                pub=octets(t["publicServer"]), shared=octets(t["z"]))))
                    cases.append(((name, "server"), line("x25519", priv=octets(t["privateServer"]),
                                                         pub=octets(t["publicIut"]), shared=octets(t["z"]))))
                else:
                    cases.append(((name,), line("x25519-base", priv=octets(t["privateKey"]),
                                                pub=octets(t["publicKey"]))))
    w.emit("acvp-25519", [
        f"NIST ACVP-Server {ACVP_COMMIT} EDDSA-KeyGen-1.0 (ed25519-key), EDDSA-KeyVer-1.0",
        "(ed25519-point: RFC 8032 section 5.1.3 decoding), EDDSA-SigGen-1.0 (ed25519-sign) and",
        "EDDSA-SigVer-1.0 (ed25519), ED-25519 without preHash or context; XECDH-SSC-RFC7748 (x25519,",
        "each side's shared secret) and XECDH-keyGen-RFC7748 (x25519-base), Curve25519.",
    ], cases)


# --- Wycheproof ---------------------------------------------------------------------------------

def wycheproof(root, used, name):
    rel = f"wycheproof/testvectors_v1/{name}"
    used.add(rel)
    return json.loads((root / rel).read_text())


def b64(s):
    return base64.urlsafe_b64decode(s + "=" * (-len(s) % 4))


ECDH_ACCEPTABLE = {("CompressedPublic", "CompressedPoint"): "valid"}
ED_ACCEPTABLE = {("SmallOrderPublicKey",): "valid", ("MixedOrderPublicKey",): "valid"}


def wy_result(t, acceptable):
    if t["result"] == "acceptable":
        return acceptable[tuple(t["flags"])]
    return {"valid": "valid", "invalid": "invalid"}[t["result"]]


def wycheproof_ecdsa(root, w, used, counts):
    base = root / "wycheproof/testvectors_v1"
    cases = []
    for path in sorted(base.glob("ecdsa_*_test.json")):
        stem = path.name[len("ecdsa_"):-len("_test.json")]
        enc = "p1363" if stem.endswith("_p1363") else "der-lows" if stem.endswith("_bitcoin") else "der"
        j = json.loads(path.read_text())
        g0 = j["testGroups"][0]
        curve, sha = g0["publicKey"]["curve"], g0["sha"]
        if curve not in CURVES or sha not in HASHES:
            count(counts, f"left out: {path.name}", j["numberOfTests"])
            continue
        used.add(f"wycheproof/testvectors_v1/{path.name}")
        for g in j["testGroups"]:
            c, h = CURVES[g["publicKey"]["curve"]], HASHES[g["sha"]]
            pk = g["publicKey"]
            for t in g["tests"]:
                assert t["result"] in ("valid", "invalid"), (path.name, t["tcId"])
                count(counts, f"kept: {path.name}")
                cases.append(((path.name, tuple(t["flags"]), t["result"]), line(
                    "ecdsa", curve=c, hash=h, qx=number(pk["wx"]), qy=number(pk["wy"]), msg=octets(t["msg"]),
                    enc=enc, sig=octets(t["sig"]), result=t["result"])))
    w.emit("wycheproof-ecdsa", [
        f"C2SP Wycheproof {WYCHEPROOF_COMMIT} ecdsa_*_test.json for secp256r1, secp384r1 and",
        "secp256k1 with SHA-2: DER (enc=der), IEEE P1363 (enc=p1363) and Bitcoin (enc=der-lows: DER",
        "with s <= n/2). Wycheproof's valid is valid, invalid invalid.",
    ], cases)


def wycheproof_ecdh(root, w, used, counts):
    base = root / "wycheproof/testvectors_v1"
    cases = []
    for path in sorted(base.glob("ecdh_*_test.json")):
        name = path.name
        if not (name.endswith("_ecpoint_test.json") or name.endswith("_webcrypto_test.json")):
            count(counts, f"left out: {name} (X.509 or PEM keys)")
            continue
        j = json.loads(path.read_text())
        curve = j["testGroups"][0]["curve"]
        if curve not in CURVES:
            count(counts, f"left out: {name}", j["numberOfTests"])
            continue
        used.add(f"wycheproof/testvectors_v1/{name}")
        for g in j["testGroups"]:
            c = CURVES[g["curve"]]
            for t in g["tests"]:
                count(counts, f"kept: {name}")
                result = wy_result(t, ECDH_ACCEPTABLE)
                kind = (name, tuple(t["flags"]), t["result"])
                if name.endswith("_ecpoint_test.json"):
                    cases.append((kind, line("ecdh", curve=c, d=number(t["private"]), pub=octets(t["public"]),
                                             shared=octets(t["shared"]), result=result)))
                else:
                    pub, priv = t["public"], t["private"]
                    if pub["crv"] != g["curve"] or priv["crv"] != g["curve"]:
                        count(counts, f"left out: {name} (the JWK names another curve)")
                        continue
                    cases.append((kind, line(
                        "ecdh-xy", curve=c, d=b64(priv["d"]).hex() or "0", qx=b64(pub["x"]).hex() or "0",
                        qy=b64(pub["y"]).hex() or "0", shared=octets(t["shared"]), result=result)))
    w.emit("wycheproof-ecdh", [
        f"C2SP Wycheproof {WYCHEPROOF_COMMIT} ecdh_*_ecpoint_test.json (ecdh: SEC 1 public point) and",
        "ecdh_*_webcrypto_test.json (ecdh-xy: the JWK's coordinates, full public-key validation) for",
        "secp256r1, secp384r1 and secp256k1. acceptable (CompressedPublic) is valid: SEC 1 v2.0",
        "section 2.3.4 decodes compressed points.",
    ], cases)


def wycheproof_25519(root, w, used, counts):
    cases = []
    j = wycheproof(root, used, "x25519_test.json")
    for g in j["testGroups"]:
        assert g["curve"] == "curve25519", g["curve"]
        for t in g["tests"]:
            assert t["result"] in ("valid", "acceptable"), t["tcId"]
            count(counts, "kept: x25519_test.json")
            cases.append((("x25519", tuple(t["flags"]), t["result"]), line(
                "x25519", priv=octets(t["private"]), pub=octets(t["public"]), shared=octets(t["shared"]))))
    j = wycheproof(root, used, "ed25519_test.json")
    for g in j["testGroups"]:
        pk = g["publicKey"]["pk"]
        for t in g["tests"]:
            count(counts, "kept: ed25519_test.json")
            cases.append((("ed25519", tuple(t["flags"]), t["result"]), line(
                "ed25519", pk=octets(pk), msg=octets(t["msg"]), sig=octets(t["sig"]),
                result=wy_result(t, ED_ACCEPTABLE))))
    w.emit("wycheproof-25519", [
        f"C2SP Wycheproof {WYCHEPROOF_COMMIT} x25519_test.json (x25519: every case, valid or",
        "acceptable, must give the listed shared secret; RFC 7748 section 5 defines X25519 on every",
        "input) and ed25519_test.json (ed25519: RFC 8032 section 5.1.7 verification; acceptable",
        "SmallOrderPublicKey and MixedOrderPublicKey are valid, as section 5.1.7 rejects no key for",
        "its order).",
    ], cases)


def main():
    args = [a for a in sys.argv[1:] if a != "--full"]
    if len(args) != 1:
        sys.exit(__doc__)
    root = Path(args[0]).resolve()
    w, used, counts = Writer("--full" in sys.argv), set(), {}
    cavp(root, w, used, counts)
    acvp_ecc(root, w, used, counts)
    wycheproof_ecdsa(root, w, used, counts)
    wycheproof_ecdh(root, w, used, counts)
    wycheproof_25519(root, w, used, counts)
    check_sources(root, used)
    w.flush()
    for k, n in sorted(counts.items()):
        print(f"source {k}: {n}")
    for path, n in sorted(w.files.items()):
        print(f'("{path.parent.name}", "{path.name}", {n}),')


if __name__ == "__main__":
    main()
