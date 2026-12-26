#!/usr/bin/env python3
"""Writes the official bulk vector sets for RSASSA-PSS and RSASSA-PKCS1-v1_5 verification beside
this script (vectors-official/) and, with --full, into ../vectors-full/.

Sources, read from a download directory given as the only argument and checked against the
SHA-256 digests in SOURCES before anything is written:
  - NIST CAVP's FIPS 186-2 and 186-3 RSA response files (186-2rsatestvectors.zip and
    186-3rsatestvectors.zip from csrc.nist.gov), read from the zips under cavp/: SigVer15 and
    SigVerPSS (verification with NIST's pass or fail verdict) and SigGen15 and SigGenPSS (NIST's
    signatures, each of which verifies);
  - NIST ACVP-Server's gen-val/json-files (internalProjection.json) for RSA-SigVer-FIPS186-4,
    RSA-SigVer-FIPS186-5 and RSA-SigGen-FIPS186-5, under acvp-server/;
  - C2SP Wycheproof's testvectors_v1 rsa_signature_*, rsa_pkcs1_*_sig_gen and rsa_pss_* files,
    under wycheproof/.

Left out, each counted in the script's output: ANSI X9.31 signatures (SigGen931, SigVer931,
SigGenRSA, SigVerRSA, ACVP's ansx9.31 groups), which RFC 8017 does not define; SHA-3 and SHAKE
hashes and SHAKE mask functions (RFC 8702), which the spec does not name; ACVP's SP 800-106 groups, which
sign a randomized message (the message RFC 8017 hashes is not the one the group lists); key
generation and the signature primitive with a private key, which verification does not use.

Verdicts. CAVP's `Result = P` and ACVP's `testPassed` true are `valid`, their failures `reject`
(any refusal); a SigGen signature is `valid`. Wycheproof's `valid` is `valid` and `invalid` is
`reject`. Wycheproof's `acceptable` leaves the verdict to the library; here it is settled by
RFC 8017 and the script stops on any other flag:
  - MissingNull (a DigestInfo without the NULL parameters): `reject`, because section 8.2.2
    step 3 re-encodes with EMSA-PKCS1-v1_5-ENCODE, whose T (section 9.2 note 1) carries NULL,
    and step 4 outputs "invalid signature" when the encodings differ;
  - SmallModulus, SmallPublicKey, WeakHash (a modulus under 2048 bits, a small public exponent,
    SHA-1): `valid`, because section 3.1 asks only 3 <= e <= n - 1 of the public values and
    section 9.2 note 1 lists SHA-1.

CAVP's hex. The response files write values as integers, without leading zero digits: in
186-3's SigVer15, 17 messages, 18 signatures and 24 exponents are short of whole octets. A
signature is written as I2OSP(S, k) for the k octets of the modulus (RFC 8017 section 8.2.2 step
1 compares its length with k), a message and an exponent with one leading zero digit when their
count is odd; the script prints how many fields it padded.

PSS salt lengths. CAVP states them in each file's header, per modulus size and hash or once for
the file; a SigVerPSS record's SaltVal (00 for the empty salt) must agree.

Sampling. Every line holds a modulus and a signature, so none is short. A committed file holds,
per source file, the first case of each kind (Wycheproof: flags and result; CAVP: modulus,
hash and result; ACVP: test group and result) and the first others up to SAMPLE_LONG_BYTES per
output file; --full writes the rest to ../vectors-full/, which git ignores.

Run with an isolated Homebrew Python, from any directory:
  /opt/homebrew/bin/python3 -I libs/rsa/lean/vectors-official/official.py <download directory> [--full]
"""

import hashlib
import json
import re
import sys
import zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
MAX_FILE_BYTES = 900_000
SAMPLE_LONG_BYTES = 100_000
ACVP_COMMIT = "c719d09ba78c58c8a2083f0967c23fafb2e088bc"
WYCHEPROOF_COMMIT = "c0cfeee0654850a5f407628a00381e6e685227cd"

SOURCES = {
    "acvp-server/gen-val/json-files/RSA-SigGen-FIPS186-5/internalProjection.json": "cce5b78db9c68a543c482a4c9a8f7336fcd1c625629322c81b7c8888ba67564b",
    "acvp-server/gen-val/json-files/RSA-SigVer-FIPS186-4/internalProjection.json": "c068433da8ab4f7a7e47932fdf61fd92c8325e0899a8a38d50deac6ab45186a4",
    "acvp-server/gen-val/json-files/RSA-SigVer-FIPS186-5/internalProjection.json": "86088be5f46b3b10794357495c6d914af4a4c03b97bd3d185482f2d47d338578",
    "cavp/186-2rsatestvectors.zip": "65ea8af4bf3d4ecd09222cf24458b997d6b393d4cd49be32114116f32f42c0df",
    "cavp/186-3rsatestvectors.zip": "8405aeb3572a4f98ed4b1a3ccb3f2f49e725462dd28ec4759d6a15d88855d19c",
    "wycheproof/testvectors_v1/rsa_pkcs1_1024_sig_gen_test.json": "d29bb1d43016e8932937554291e997dc509455373b0d3cfe89ebffaee80ec9cd",
    "wycheproof/testvectors_v1/rsa_pkcs1_1536_sig_gen_test.json": "251da3f00f11cba07f8e89c94363e25ea16ef4b35aaa270063e4f763c283a8bd",
    "wycheproof/testvectors_v1/rsa_pkcs1_2048_sig_gen_test.json": "587b3d27d3429f2118cb02818da4d08eb3f36f50c747939eb550fae4337ccbf0",
    "wycheproof/testvectors_v1/rsa_pkcs1_3072_sig_gen_test.json": "45153219d486fd135d35aa968a957a0c015c7829e8dc59bea5f87e6c30912677",
    "wycheproof/testvectors_v1/rsa_pkcs1_4096_sig_gen_test.json": "f13eadbec6c45291cb33e6b2fa0a0c2b862d0bd2eaec29f930d3b78067cd48c7",
    "wycheproof/testvectors_v1/rsa_pss_2048_sha1_mgf1_20_params_test.json": "94876cebcf1841e6848034a9b6ac6b6354d9ff233d6e3e64ac2a6258dba1773d",
    "wycheproof/testvectors_v1/rsa_pss_2048_sha1_mgf1_20_test.json": "96d13ecdc356a24aec01dcbef7c5a15458b78373283113c294a60f8ddf717b29",
    "wycheproof/testvectors_v1/rsa_pss_2048_sha256_mgf1_0_params_test.json": "3c3cc9f83b8fc16d6234468cbef249b118728e5763ce92eb43e5b7f1b50991d9",
    "wycheproof/testvectors_v1/rsa_pss_2048_sha256_mgf1_0_test.json": "b22a8d9a2e7e47f681d0ff1d1a55455daaf325d989c64ad005f848bd50b9b4c0",
    "wycheproof/testvectors_v1/rsa_pss_2048_sha256_mgf1_32_params_test.json": "d22d10a3ac770f8318a590a0ef1e41dd9b00538f57f6c446ce658e99528f89c9",
    "wycheproof/testvectors_v1/rsa_pss_2048_sha256_mgf1_32_test.json": "7f6efafc160f4816b96cbf1c12188a31051d7e3f001e27505d9edb5f2a0e325c",
    "wycheproof/testvectors_v1/rsa_pss_2048_sha256_mgf1sha1_20_test.json": "8099d28e300c86cf1cac2ab09cd777186b5ecc0f555d7c178c665b4ff3c08307",
    "wycheproof/testvectors_v1/rsa_pss_2048_sha384_mgf1_48_test.json": "66d464778b0b2f683a1d1a20e94f77e9472b8cc393b45f423fa08a48e677063c",
    "wycheproof/testvectors_v1/rsa_pss_2048_sha512_224_mgf1_28_test.json": "5634bcc6fde231f2572e251c03c1d548a0c9ee5813c7343b9dc26b9068ab61ec",
    "wycheproof/testvectors_v1/rsa_pss_2048_sha512_256_mgf1_32_test.json": "5682afaef4c4013dbd5c89d73b234f5a10e2eaaa6c3b54927d711cd893214e58",
    "wycheproof/testvectors_v1/rsa_pss_2048_sha512_mgf1sha256_32_params_test.json": "842aeb908eeb6c2a9c384cbc2d9179aa6e8d31052ba3e5835795e512693e9929",
    "wycheproof/testvectors_v1/rsa_pss_3072_sha256_mgf1_32_params_test.json": "29680dac6b482c0aaaae9829ef62c4a28a659266ab7be7e858e2b6f1496ba01b",
    "wycheproof/testvectors_v1/rsa_pss_3072_sha256_mgf1_32_test.json": "cca48433e6d1accb57f65b3396c4f4dd93c776467101c3f0948e74c283fd4749",
    "wycheproof/testvectors_v1/rsa_pss_4096_sha256_mgf1_32_test.json": "e627cbf5139a01e0a446c4fe15911f6268224fdd3ef4a1eb714b3942b5686410",
    "wycheproof/testvectors_v1/rsa_pss_4096_sha384_mgf1_48_test.json": "d632649a7630f7c267eda576714ca11cf0ff068d6622f576b8701f923c112577",
    "wycheproof/testvectors_v1/rsa_pss_4096_sha512_mgf1_32_params_test.json": "441cb394da0dd37998758014de859644db276611992f057423ac7a1c90013f06",
    "wycheproof/testvectors_v1/rsa_pss_4096_sha512_mgf1_32_test.json": "af1e1c1c593edf91be3e9880927231d57f9df082f2d8caec2a61d9874ade101f",
    "wycheproof/testvectors_v1/rsa_pss_4096_sha512_mgf1_64_params_test.json": "bcac95454269a5599ae9de4e5f595a985b59471a1a32ec7fdfc50b8b129eb2cc",
    "wycheproof/testvectors_v1/rsa_pss_4096_sha512_mgf1_64_test.json": "c93ceaa56a190c9fd4707441c5c6a75839f108202d88aec891697f9623042547",
    "wycheproof/testvectors_v1/rsa_pss_misc_params_test.json": "02c876f0170b5fc1251a9221b290667b87673f6ae75c8dfd6878158107f537ef",
    "wycheproof/testvectors_v1/rsa_pss_misc_test.json": "1fac515f67fea8ccbf44ea08fde2de00cd76169f774a54ce2994c9963c31e84f",
    "wycheproof/testvectors_v1/rsa_signature_2048_sha224_test.json": "81b9da6e58f8a55ccc02b96f64a1d84d93100b9767dddbc906cee52d4c7daeac",
    "wycheproof/testvectors_v1/rsa_signature_2048_sha256_test.json": "94a917b01ff50fb874cfc05bf29b4af44868d944a6558201cf18380da93fb393",
    "wycheproof/testvectors_v1/rsa_signature_2048_sha384_test.json": "c571c105d261c0ff588a2888a529f152563fb3b77894b7620d4e4f8f934f2c1d",
    "wycheproof/testvectors_v1/rsa_signature_2048_sha512_224_test.json": "de2c6acf85f8480618e6289f78c9f613c0482467cf48c1cf5a57628401e6d680",
    "wycheproof/testvectors_v1/rsa_signature_2048_sha512_256_test.json": "960e49a9e15e70c362d5f496aaf907ece2d423372e67bf3c179d28d15dc33b90",
    "wycheproof/testvectors_v1/rsa_signature_2048_sha512_test.json": "16ea24b039905d054bdb6004f5fd179374e150b7b6d73a7ba654b6d00eab12ef",
    "wycheproof/testvectors_v1/rsa_signature_3072_sha256_test.json": "0f5f18cabfaad3e2792e82f7e9882f8999049b456714de924b8a5e202f61ca43",
    "wycheproof/testvectors_v1/rsa_signature_3072_sha384_test.json": "73499ee649d8fb703b3f0f455fa36f7682fde677c590a736958ebce05ab27dae",
    "wycheproof/testvectors_v1/rsa_signature_3072_sha512_256_test.json": "8949ba90bf911bbe4ce8c81ad817c4f030a8f2652de5516f65f9ec45cabb2fda",
    "wycheproof/testvectors_v1/rsa_signature_3072_sha512_test.json": "09aa3336fdb7be216180ce944ca7b2a052e1de38c210435c19506327d4a36ebd",
    "wycheproof/testvectors_v1/rsa_signature_4096_sha256_test.json": "957aca128e30bd02c8982f8ca482d6521d16683f4bbc3f193cdfd4c8f04bc667",
    "wycheproof/testvectors_v1/rsa_signature_4096_sha384_test.json": "bc26f16b9fc9a90628864d3d1111ef48a4bd00b9d4870bfab88ff326e309e073",
    "wycheproof/testvectors_v1/rsa_signature_4096_sha512_256_test.json": "f9cede09927f809d4cfa063d0c0fb06ea6424ff88c783ee29d0443aab4224857",
    "wycheproof/testvectors_v1/rsa_signature_4096_sha512_test.json": "9d6e67b1eb0d7040db411835238efd20e9302399a258bdff82de3f38e0f2855a",
    "wycheproof/testvectors_v1/rsa_signature_8192_sha256_test.json": "86df4075b4ce5954726abfa00cc19ebe8b608d6d99094d5e123d6a3a86568bd9",
    "wycheproof/testvectors_v1/rsa_signature_8192_sha384_test.json": "382c2795790021798099bc8e94d0f078ef1f78787f5c7a87aaa25b5556efacff",
    "wycheproof/testvectors_v1/rsa_signature_8192_sha512_test.json": "c9e5463742d192b5ff1108538841d4d302fd799604a051d09db5f496f2f851f7",
}

# Every source spelling of a hash the spec names, to the runner's name.
HASHES = {
    "SHA1": "sha1", "SHA224": "sha224", "SHA256": "sha256", "SHA384": "sha384", "SHA512": "sha512",
    "SHA512224": "sha512-224", "SHA512256": "sha512-256",
    "SHA-1": "sha1", "SHA-224": "sha224", "SHA-256": "sha256", "SHA-384": "sha384",
    "SHA-512": "sha512", "SHA-512/224": "sha512-224", "SHA-512/256": "sha512-256",
    "SHA2-224": "sha224", "SHA2-256": "sha256", "SHA2-384": "sha384", "SHA2-512": "sha512",
    "SHA2-512/224": "sha512-224", "SHA2-512/256": "sha512-256",
}
UNNAMED_HASH = re.compile(r"^(SHA3-\d+|SHAKE-?\d+)$")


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


class Writer:
    def __init__(self, full):
        self.full = full
        self.files, self.texts, self.stems = {}, {}, set()

    def emit(self, stem, header, cases):
        """cases: (kind, line) pairs in source order; the first line of each kind is kept."""
        self.stems.add(stem)
        seen, sample, rest, long_bytes = set(), [], [], 0
        for kind, l in cases:
            if kind not in seen:
                seen.add(kind)
                sample.append(l)
            elif long_bytes + len(l) <= SAMPLE_LONG_BYTES:
                sample.append(l)
                long_bytes += len(l)
            else:
                rest.append(l)
        note = ([] if not rest else [
            f"This file holds {len(sample)} cases: the first of each kind and the first others up to",
            f"{SAMPLE_LONG_BYTES:,} bytes; official.py --full writes the other {len(rest)} to vectors-full/."])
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


def hexf(s):
    """A hex field: lowercase, `-` for the empty string."""
    s = s.lower()
    bytes.fromhex(s)
    return s if s else "-"


def pss_line(h, mgf, slen, n, e, msg, sig, result):
    return (f"pss hash={h} mgf={mgf} slen={slen} n={hexf(n)} e={hexf(e)} msg={hexf(msg)} "
            f"sig={hexf(sig)} result={result}")


def pkcs1_line(h, n, e, msg, sig, result):
    return f"pkcs1 hash={h} n={hexf(n)} e={hexf(e)} msg={hexf(msg)} sig={hexf(sig)} result={result}"


# --- CAVP ---------------------------------------------------------------------------------------

def cavp_text(path):
    """A CAVP response file named cavp/x/<zip name>/<member>, read from the pinned zip itself so
    the digest in SOURCES covers what is parsed."""
    i = path.parts.index("x")
    zpath = Path(*path.parts[:i]) / f"{path.parts[i + 1]}.zip"
    member = "/".join(path.parts[i + 2:])
    with zipfile.ZipFile(zpath) as z:
        return z.read(member).decode("ascii")


def rsp(root, used, zipname, member):
    """The comment text and the records of a response file. Keys (n, e) and SHAAlg carry over
    from earlier records, as the files state them once per key or group."""
    used.add(f"cavp/{zipname}.zip")
    text = cavp_text(root / "cavp/x" / zipname / member).replace("\r", "")
    comments, records, sections, cur, carry = [], [], {}, {}, {}

    def close():
        nonlocal cur
        if "S" in cur:
            assert "Result" in cur or not member.startswith("SigVer"), (member, cur)
            records.append({**sections, **carry, **cur})
        cur = {}

    for raw in text.split("\n"):
        line = raw.strip()
        if line.startswith("#"):
            comments.append(line[1:].strip())
            continue
        if line.startswith("[") and line.endswith("]"):
            close()
            k, v = line[1:-1].split("=", 1)
            sections[k.strip()] = v.strip()
            continue
        if "=" in line:
            k, v = line.split("=", 1)
            k, v = k.strip(), v.strip()
            # A record runs from its first field to its signature, its SaltVal and its Result; a
            # key, hash or message field after a signature starts the next one.
            if k in ("n", "e", "SHAAlg", "Msg") and "S" in cur:
                close()
            if k in ("n", "e", "SHAAlg"):
                carry[k] = v
            cur[k] = v
    close()
    return " ".join(comments), records


def salt_lengths(comment):
    """(modulus bits, hash) -> salt length from a PSS file's header, or None -> length when the
    file states one length."""
    out = {}
    if "Mod Size" not in comment:
        (only,) = re.findall(r"Salt len: (\d+)", comment)
        out[None] = int(only)
    for mod, body in re.findall(r"Mod Size (\d+) with (.*?)(?:;;|$)", comment):
        for h, s in re.findall(r"(SHA-[0-9/]+)\(Salt len: (\d+)\)", body):
            out[(int(mod), HASHES[h])] = int(s)
    assert out, comment
    return out


CAVP_FILES = [
    ("186-2rsatestvectors", "SigGen15_186-2.rsp"), ("186-2rsatestvectors", "SigGen15_186-3.rsp"),
    ("186-2rsatestvectors", "SigGenPSS_186-2.rsp"), ("186-2rsatestvectors", "SigGenPSS_186-3.rsp"),
    ("186-2rsatestvectors", "SigVer15_186-3.rsp"), ("186-2rsatestvectors", "SigVerPSS_186-3.rsp"),
    ("186-3rsatestvectors", "SigGen15_186-3.rsp"),
    ("186-3rsatestvectors", "SigGen15_186-3_TruncatedSHAs.rsp"),
    ("186-3rsatestvectors", "SigGenPSS_186-3.rsp"),
    ("186-3rsatestvectors", "SigGenPSS_186-3_TruncatedSHAs.rsp"),
    ("186-3rsatestvectors", "SigVer15_186-3.rsp"),
    ("186-3rsatestvectors", "SigVer15_186-3_TruncatedSHAs.rsp"),
    ("186-3rsatestvectors", "SigVerPSS_186-3.rsp"),
    ("186-3rsatestvectors", "SigVerPSS_186-3_TruncatedSHAs.rsp"),
]


def cavp(root, w, used, counts):
    out = {"cavp-pkcs1": [], "cavp-pss": []}
    for zipname, member in CAVP_FILES:
        comment, records = rsp(root, used, zipname, member)
        pss = "PSS" in member
        salts = salt_lengths(comment) if pss else None
        src = f"{zipname[:5]}/{member}"
        for r in records:
            h = HASHES[r["SHAAlg"]]
            mod = int(r["mod"])
            assert len(r["n"]) * 4 >= mod and int(r["n"], 16).bit_length() == mod, (src, mod)
            if "Result" in r:
                code = r["Result"].split()[0]
                result = {"P": "valid", "F": "reject"}[code]
                reason = r["Result"][len(code):].strip()
            else:
                result, reason = "valid", ""
            k = (mod + 7) // 8
            sig = r["S"].rjust(2 * k, "0")
            msg = r["Msg"].rjust(len(r["Msg"]) + len(r["Msg"]) % 2, "0")
            e = r["e"].rjust(len(r["e"]) + len(r["e"]) % 2, "0")
            assert len(sig) == 2 * k, (src, r["S"])
            for field, old, new in [("S", r["S"], sig), ("Msg", r["Msg"], msg), ("e", r["e"], e)]:
                if old != new:
                    counts[f"padded: {src} {field}"] = counts.get(f"padded: {src} {field}", 0) + 1
            if pss:
                slen = salts.get((mod, h), salts.get(None))
                assert slen is not None, (src, mod, h)
                if "SaltVal" in r:
                    salt = bytes.fromhex(r["SaltVal"])
                    assert len(salt) == slen or (slen == 0 and salt == b"\x00"), (src, r["SaltVal"], slen)
                line = pss_line(h, h, slen, r["n"], e, msg, sig, result)
            else:
                line = pkcs1_line(h, r["n"], e, msg, sig, result)
            out["cavp-pss" if pss else "cavp-pkcs1"].append(((src, mod, h, result, reason[:4]), line))
        counts[src] = len(records)
    w.emit("cavp-pkcs1", [
        "NIST CAVP FIPS 186-2 and 186-3 RSA, PKCS#1 v1.5: SigVer15 (NIST's P or F verdict: valid or",
        "reject) and SigGen15 (NIST's signatures: valid), 186-2rsatestvectors.zip SHA-256",
        SOURCES["cavp/186-2rsatestvectors.zip"] + ",",
        "186-3rsatestvectors.zip SHA-256 " + SOURCES["cavp/186-3rsatestvectors.zip"] + ".",
    ], out["cavp-pkcs1"])
    w.emit("cavp-pss", [
        "NIST CAVP FIPS 186-2 and 186-3 RSA, RSASSA-PSS with MGF1 on the message's hash: SigVerPSS",
        "(valid or reject) and SigGenPSS (valid); salt lengths from each file's header. Zips as in",
        "cavp-pkcs1.txt.",
    ], out["cavp-pss"])


# --- ACVP ---------------------------------------------------------------------------------------

def acvp(root, used, name):
    rel = f"acvp-server/gen-val/json-files/{name}/internalProjection.json"
    used.add(rel)
    return json.loads((root / rel).read_text())


def acvp_rsa(root, w, used, counts):
    cases = []
    for name in ["RSA-SigVer-FIPS186-4", "RSA-SigVer-FIPS186-5", "RSA-SigGen-FIPS186-5"]:
        j = acvp(root, used, name)
        for g in j["testGroups"]:
            randomized = g.get("conformance", "") == "SP800-106"
            assert g.get("conformance", "") in ("", "SP800-106"), g.get("conformance")
            what = f"{name} {g['sigType']} {g['hashAlg']} {g.get('maskFunction', '-')}"
            what += " SP800-106" if randomized else ""
            mgf = g.get("maskFunction", "mgf1")
            if (g["sigType"] == "ansx9.31" or UNNAMED_HASH.match(g["hashAlg"])
                    or mgf not in ("mgf1", "none") or randomized):
                counts[f"left out: {what}"] = counts.get(f"left out: {what}", 0) + len(g["tests"])
                continue
            h = HASHES[g["hashAlg"]]
            counts[f"kept: {what}"] = counts.get(f"kept: {what}", 0) + len(g["tests"])
            for t in g["tests"]:
                if "testPassed" in t:
                    result = {"True": "valid", "False": "reject", True: "valid", False: "reject"}[t["testPassed"]]
                else:
                    result = "valid"
                if g["sigType"] == "pss":
                    line = pss_line(h, h, int(g["saltLen"]), g["n"], g["e"], t["message"], t["signature"], result)
                else:
                    assert g["sigType"] == "pkcs1v1.5", g["sigType"]
                    line = pkcs1_line(h, g["n"], g["e"], t["message"], t["signature"], result)
                cases.append(((name, g["tgId"], result, t.get("reason", "")), line))
    w.emit("acvp-rsa", [
        f"NIST ACVP-Server {ACVP_COMMIT} RSA-SigVer-FIPS186-4, RSA-SigVer-FIPS186-5 and",
        "RSA-SigGen-FIPS186-5 (internalProjection.json): the PKCS#1 v1.5 and PSS groups with SHA-1",
        "or SHA-2 and MGF1. testPassed true is valid, false is reject; a SigGen signature is valid.",
    ], cases)


# --- Wycheproof ---------------------------------------------------------------------------------

ACCEPTABLE = {"MissingNull": "reject", "SmallModulus": "valid", "SmallPublicKey": "valid",
              "WeakHash": "valid"}


def wycheproof_result(t):
    if t["result"] != "acceptable":
        return {"valid": "valid", "invalid": "reject"}[t["result"]]
    verdicts = {ACCEPTABLE[f] for f in t["flags"]}
    assert len(verdicts) == 1, t
    return verdicts.pop()


def wycheproof(root, w, used, counts):
    base = root / "wycheproof/testvectors_v1"
    pkcs1, gen, pss = [], [], []
    for path in sorted(base.glob("rsa_*_test.json")):
        name = path.name
        kind = ("pkcs1" if name.startswith("rsa_signature_") else
                "gen" if name.endswith("_sig_gen_test.json") else
                "pss" if name.startswith("rsa_pss_") else None)
        if kind is None:
            continue
        rel = f"wycheproof/testvectors_v1/{name}"
        j = json.loads(path.read_text())
        for g in j["testGroups"]:
            mgf1 = kind != "pss" or g["mgf"] == "MGF1"
            hashes = [g["sha"]] + ([g["mgfSha"]] if kind == "pss" and mgf1 else [])
            if any(x not in HASHES for x in hashes) or not mgf1:
                assert all(x in HASHES or UNNAMED_HASH.match(x) for x in hashes), (name, hashes)
                assert mgf1 or UNNAMED_HASH.match(g["mgf"]), (name, g["mgf"])
                counts[f"left out: {name}"] = counts.get(f"left out: {name}", 0) + len(g["tests"])
                continue
            used.add(rel)
            counts[f"kept: {name}"] = counts.get(f"kept: {name}", 0) + len(g["tests"])
            if kind == "gen":
                n, e = g["privateKey"]["modulus"], g["privateKey"]["publicExponent"]
            else:
                n, e = g["publicKey"]["modulus"], g["publicKey"]["publicExponent"]
            for t in g["tests"]:
                result = wycheproof_result(t)
                key = (name, tuple(t["flags"]), t["result"])
                if kind == "pss":
                    pss.append((key, pss_line(HASHES[g["sha"]], HASHES[g["mgfSha"]], g["sLen"], n, e,
                                             t["msg"], t["sig"], result)))
                else:
                    (pkcs1 if kind == "pkcs1" else gen).append(
                        (key, pkcs1_line(HASHES[g["sha"]], n, e, t["msg"], t["sig"], result)))
    common = [f"C2SP Wycheproof {WYCHEPROOF_COMMIT}: valid is valid, invalid is reject;",
              "acceptable is settled by RFC 8017 (official.py): MissingNull reject; SmallModulus,",
              "SmallPublicKey and WeakHash valid."]
    w.emit("wycheproof-pkcs1", ["rsa_signature_*_test.json with SHA-1 or SHA-2 (the SHA-3 files are",
                                "left out)."] + common, pkcs1)
    w.emit("wycheproof-pkcs1-gen", ["rsa_pkcs1_*_sig_gen_test.json: each signature, verified under the",
                                    "key's public half."] + common, gen)
    w.emit("wycheproof-pss", ["rsa_pss_*_test.json with SHA-1 or SHA-2 and MGF1 (the SHAKE files are",
                              "left out)."] + common, pss)


def main():
    args = [a for a in sys.argv[1:] if a != "--full"]
    if len(args) != 1:
        sys.exit(__doc__)
    root = Path(args[0]).resolve()
    w, used, counts = Writer("--full" in sys.argv), set(), {}
    cavp(root, w, used, counts)
    acvp_rsa(root, w, used, counts)
    wycheproof(root, w, used, counts)
    check_sources(root, used)
    w.flush()
    for k, n in sorted(counts.items()):
        print(f"source {k}: {n}")
    for path, n in sorted(w.files.items()):
        print(f'("{path.parent.name}", "{path.name}", {n}),')


if __name__ == "__main__":
    main()
