#!/usr/bin/env python3
"""Writes the official bulk vector sets for SHA-2, HMAC and HKDF beside this script.

Sources, read from a download directory given as the only argument and checked against the
SHA-256 digests in SOURCES before anything is written:
  - NIST CAVP's SHAVS response files (shabytetestvectors.zip, shabittestvectors.zip) and HMAC
    response file (hmactestvectors.zip) from csrc.nist.gov, read from the zips under cavp/;
  - NIST ACVP-Server's gen-val/json-files (internalProjection.json) for SHA2-*-1.0,
    HMAC-SHA2-*-1.0 and -2.0, and KDA-HKDF-Sp800-56Cr1 and -Sp800-56Cr2, under acvp-server/;
  - C2SP Wycheproof's hmac_sha{224,256,384,512,512_224,512_256}_test.json and
    hkdf_sha{256,384,512}_test.json, under wycheproof/testvectors_v1/.

Every case is checked against Python's hashlib and hmac (OpenSSL) as it is read, except the
bit-oriented hashes, which neither covers, so a parse error stops here rather than in the run.

Bit strings: both NIST sets write a message of n bits as its leftmost n bits, most significant
bit first (FIPS 180-4 section 3.1), which `bits=` selects.

Monte Carlo tests: each checkpoint chains 1,000 hashes. This script replays every chain with
hashlib and stops unless it reproduces every published checkpoint; the files hold each
checkpoint's first and last hash, the last one's expected value being NIST's checkpoint.

KDA-HKDF: the fixed info is SP 800-56C's concatenation of uPartyInfo (partyId, then ephemeral
data if any), vPartyInfo and L as a 32-bit big-endian bit count; Rev. 2's hybrid shared secret
is Z || T. Only the HMAC-SHA2 groups are read: the SHA-3 ones need HMAC-SHA3, which no package
here specifies. Multi-expansion groups give one extraction and several expansions.

Left out: SHA-1 (outside the package), ACVP's large-data tests (1 to 8 GiB messages).

Run with an isolated Homebrew Python, from any directory:
  /opt/homebrew/bin/python3 -I libs/sha2/lean/vectors-official/official.py <download directory> [--full]
"""

import hashlib
import hmac
import json
import sys
import zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
MAX_FILE_BYTES = 900_000
ACVP_COMMIT = "c719d09ba78c58c8a2083f0967c23fafb2e088bc"
WYCHEPROOF_COMMIT = "c0cfeee0654850a5f407628a00381e6e685227cd"

SOURCES = {
    "acvp-server/gen-val/json-files/HMAC-SHA2-224-1.0/internalProjection.json": "71e85e571da7d30e8125c719799012991167b04b29d04ffe3a956b69b377ae0a",
    "acvp-server/gen-val/json-files/HMAC-SHA2-224-2.0/internalProjection.json": "d67857c153e8005418171e06a32e10c28432f76d70ab291eb4a60b3bb39c3b79",
    "acvp-server/gen-val/json-files/HMAC-SHA2-256-1.0/internalProjection.json": "6823ea87534e3d1317acaebb29110a0535fcc3a6d2621ca5ec6e14563bbbdbd4",
    "acvp-server/gen-val/json-files/HMAC-SHA2-256-2.0/internalProjection.json": "a9d0734b93aee71bc6f30b47daab782fd96b39688afe4fbddb009e99402ec989",
    "acvp-server/gen-val/json-files/HMAC-SHA2-384-1.0/internalProjection.json": "47a2937d640dd0bc06770c6f42ccf34b5c66d3ee14de788166e5858992c2ff11",
    "acvp-server/gen-val/json-files/HMAC-SHA2-384-2.0/internalProjection.json": "0ffa9332b9430ae94cfac0f23b3843293903fa34a3ac9c11a8af2bfdf7276ed3",
    "acvp-server/gen-val/json-files/HMAC-SHA2-512-1.0/internalProjection.json": "7ec25d51a11b12531c92e8b8e21bc5317546e1ce931e2a670db2573bd5664fbf",
    "acvp-server/gen-val/json-files/HMAC-SHA2-512-2.0/internalProjection.json": "ea6e03f012d5237b95421b7d50c504f8ab010c4f7f18cd46fe61d8912d3442a0",
    "acvp-server/gen-val/json-files/HMAC-SHA2-512-224-1.0/internalProjection.json": "9456856d4249cfb6f290b4079ed616233c806bfcc337564dc8295e7f068cd614",
    "acvp-server/gen-val/json-files/HMAC-SHA2-512-224-2.0/internalProjection.json": "9b7a5d1c950183c3c5fc34c98ec696213468a012a57412b5439adccb39e97a49",
    "acvp-server/gen-val/json-files/HMAC-SHA2-512-256-1.0/internalProjection.json": "abd3619187e988fa72f9ef3e49ae59a10dcf2f26f072b10b72bf34460d429f98",
    "acvp-server/gen-val/json-files/HMAC-SHA2-512-256-2.0/internalProjection.json": "1e18e04d48d8b82c9bba86a451f8a4243c4101ca8b54102906e64e3c8000f0db",
    "acvp-server/gen-val/json-files/KDA-HKDF-Sp800-56Cr1/internalProjection.json": "8c26944649f8bee126f4ab3b33d33f5a801eb3d0156ee29f949e5e4905677926",
    "acvp-server/gen-val/json-files/KDA-HKDF-Sp800-56Cr2/internalProjection.json": "8a31c66049aa816d93f7e200898a4bb484c0814ce5bc2bc9e7249c86e79ded50",
    "acvp-server/gen-val/json-files/SHA2-224-1.0/internalProjection.json": "288d0a4dbec49759c63462ca9e4bd82b794e27f50605c8fca7fad0a415649ca9",
    "acvp-server/gen-val/json-files/SHA2-256-1.0/internalProjection.json": "a7e0bf4f5c661f1787b343bf3ae1a809b1e62f8fb2c8a627791510d03a570a6c",
    "acvp-server/gen-val/json-files/SHA2-384-1.0/internalProjection.json": "b22d80da99444af78feecaaae49493ee6189f1e6675e49db8764fb77bf16e847",
    "acvp-server/gen-val/json-files/SHA2-512-1.0/internalProjection.json": "2b514c517a2ef150d240efc52fdb2c4127925f0b4291b5a5b9153515e0ec7478",
    "acvp-server/gen-val/json-files/SHA2-512-224-1.0/internalProjection.json": "b596a90659713c52091ea9946e80145aae016ef730c956e5ee4850cf112709a9",
    "acvp-server/gen-val/json-files/SHA2-512-256-1.0/internalProjection.json": "fb813c4f42c748931978c4b5e6192d52ea156ff4e0797cbbebdf95458c816e5b",
    "cavp/hmactestvectors.zip": "418c3837d38f249d6668146bd0090db24dd3c02d2e6797e3de33860a387ae4bd",
    "cavp/shabittestvectors.zip": "cd7b9f11680c6e0ccdbe13b28403f2017b5ff48789152162461e0a24fb4c5d45",
    "cavp/shabytetestvectors.zip": "929ef80b7b3418aca026643f6f248815913b60e01741a44bba9e118067f4c9b8",
    "wycheproof/testvectors_v1/hkdf_sha256_test.json": "bb2b462a38b251cb52a2aede706d6d4b62b26864f4e80c95497507ddb07c5f1e",
    "wycheproof/testvectors_v1/hkdf_sha384_test.json": "69ff6ea3657bb9c1b8cdffbbb4e7832353d08fd15c0d9997b03f7a6b180e3678",
    "wycheproof/testvectors_v1/hkdf_sha512_test.json": "bb9a21f4e86041caf5d7792b030349f8ff289087f195b2fbc0fc0afc39deca6f",
    "wycheproof/testvectors_v1/hmac_sha224_test.json": "9b3a2470fe5bc8aa2d3e55f19772dc1f88fda897863ed4eaa4d8536c244c320b",
    "wycheproof/testvectors_v1/hmac_sha256_test.json": "2d201cfa61d1bf95e6f5d07d96634b4a348b31e8eaa277ad7c8d09677b7a743f",
    "wycheproof/testvectors_v1/hmac_sha384_test.json": "28b9776e979dd755d852ca471043ea6cedce8b15f7a28abdf6ea9efd982b43c0",
    "wycheproof/testvectors_v1/hmac_sha512_224_test.json": "b7d3d3e5b71307a2ef3f667137ca62b03b9f1dc069fc0cd995078d061cc57e78",
    "wycheproof/testvectors_v1/hmac_sha512_256_test.json": "6b279a036899a0b6f9e4796a353a20a505655f12037d13bbee48bb9ac6d205cb",
    "wycheproof/testvectors_v1/hmac_sha512_test.json": "b6c90477bdb4a6fc8ee3d1f7b2c0b69a8dfffab34718abaa6cabd71cc2ba1207",
}

# name in the vector files: (hashlib name, digest bytes, CAVP file stem, ACVP name)
HASHES = {
    "sha224": ("sha224", 28, "SHA224", "SHA2-224"),
    "sha256": ("sha256", 32, "SHA256", "SHA2-256"),
    "sha384": ("sha384", 48, "SHA384", "SHA2-384"),
    "sha512": ("sha512", 64, "SHA512", "SHA2-512"),
    "sha512-224": ("sha512_224", 28, "SHA512_224", "SHA2-512/224"),
    "sha512-256": ("sha512_256", 32, "SHA512_256", "SHA2-512/256"),
}
BY_ACVP = {v[3]: k for k, v in HASHES.items()}
BY_LEN = {28: "sha224", 32: "sha256", 48: "sha384", 64: "sha512"}


def H(name, data):
    return hashlib.new(HASHES[name][0], data).digest()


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


# A committed file holds the cases whose line is at most SAMPLE_LINE_BYTES long, every Monte
# Carlo line, every Wycheproof case and the first longer lines up to SAMPLE_LONG_BYTES per source;
# `--full` writes the rest to ../vectors-full/, which git ignores (the long messages would add
# tens of megabytes to the repository).
SAMPLE_LINE_BYTES = 300
SAMPLE_LONG_BYTES = 100_000


class Writer:
    def __init__(self, full):
        self.full = full
        self.files, self.texts, self.always, self.stems = {}, {}, set(), set()

    def keep(self, lines):
        """Marks lines that every run evaluates, whatever their length."""
        self.always.update(lines)
        return lines

    def emit(self, stem, header, lines, every=False):
        self.stems.add(stem)
        sample, rest, long_bytes = [], [], 0
        for l in lines:
            if every or len(l) <= SAMPLE_LINE_BYTES or l in self.always:
                sample.append(l)
            elif long_bytes + len(l) <= SAMPLE_LONG_BYTES:
                sample.append(l)
                long_bytes += len(l)
            else:
                rest.append(l)
        note = ([] if not rest else [
            f"This file holds {len(sample)} cases: those whose line is at most {SAMPLE_LINE_BYTES} characters,",
            f"the Monte Carlo lines and the first longer ones up to {SAMPLE_LONG_BYTES:,} bytes;",
            f"official.py --full writes the other {len(rest)} to vectors-full/."])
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


def cavp_text(path):
    """A CAVP response file named cavp/x/<zip name>/<member>, read from the pinned zip itself so
    the digest in SOURCES covers what is parsed."""
    i = path.parts.index("x")
    zpath = Path(*path.parts[:i]) / f"{path.parts[i + 1]}.zip"
    member = "/".join(path.parts[i + 2:])
    with zipfile.ZipFile(zpath) as z:
        return z.read(member).decode("ascii")


def rsp_records(path):
    sections, records, cur = {}, [], {}
    for raw in cavp_text(path).replace("\r", "").split("\n"):
        line = raw.strip()
        if line.startswith("#"):
            continue
        if line.startswith("[") and line.endswith("]"):
            body = line[1:-1]
            if "=" in body:
                k, v = body.split("=", 1)
                sections[k.strip()] = v.strip()
            continue
        if not line:
            if cur:
                records.append((dict(sections), cur))
                cur = {}
            continue
        if "=" in line:
            k, v = line.split("=", 1)
            cur[k.strip()] = v.strip()
    if cur:
        records.append((dict(sections), cur))
    return records


def hash_line(name, msg, n, md):
    fs = [name, f"msg={msg.hex()}"]
    if n != 8 * len(msg):
        fs.append(f"bits={n}")
    return " ".join(fs + [f"md={md.hex()}"])


def leftmost(msg, n):
    """The leftmost n bits of msg, with the rest of the last byte cleared."""
    data = bytearray(msg[: (n + 7) // 8])
    if n % 8:
        data[-1] &= 0xFF << (8 - n % 8) & 0xFF
    return bytes(data)


def monte_standard(name, seed, checkpoints, what):
    """SHAVS section 6.4 and ACVP's standard MCT: M_i = MD_{i-3} || MD_{i-2} || MD_{i-1}."""
    out = []
    for want in checkpoints:
        md = [seed, seed, seed]
        for i in range(1000):
            m = md[-3] + md[-2] + md[-1]
            d = H(name, m)
            if i == 0:
                first = (m, d)
            md.append(d)
        if d != want:
            sys.exit(f"official: {what} Monte Carlo replay differs")
        out.append(hash_line(name, first[0], 8 * len(first[0]), first[1]))
        out.append(hash_line(name, m, 8 * len(m), want))
        seed = d
    return out


def monte_alternate(name, seed, checkpoints, what):
    """ACVP-Server AlternateSizeShaMct: as the standard test, with each message cut or zero-padded
    to the seed's length."""
    out = []
    n = len(seed)
    for want in checkpoints:
        md = [seed, seed, seed]
        for i in range(1000):
            m = (md[-3] + md[-2] + md[-1] + bytes(n))[:n]
            d = H(name, m)
            if i == 0:
                first = (m, d)
            md.append(d)
        if d != want:
            sys.exit(f"official: {what} alternate Monte Carlo replay differs")
        out.append(hash_line(name, first[0], 8 * len(first[0]), first[1]))
        out.append(hash_line(name, m, 8 * len(m), want))
        seed = d
    return out


# --- CAVP ---------------------------------------------------------------------------------------

def cavp_sha(root, w, used):
    for kind in ["byte", "bit"]:
        zipname = f"sha{kind}testvectors"
        used.add(f"cavp/{zipname}.zip")
        base = root / f"cavp/x/{zipname}/{zipname}"
        for name, (_, _, stem, _) in HASHES.items():
            lines = []
            for test in ["ShortMsg", "LongMsg"]:
                for _, r in rsp_records(base / f"{stem}{test}.rsp"):
                    n = int(r["Len"])
                    msg = leftmost(bytes.fromhex(r["Msg"]), n) if n else b""
                    md = bytes.fromhex(r["MD"])
                    if n % 8 == 0:
                        assert H(name, msg) == md, (stem, test, n)
                    lines.append(hash_line(name, msg, n, md))
            recs = rsp_records(base / f"{stem}Monte.rsp")
            seed = bytes.fromhex(next(r["Seed"] for _, r in recs if "Seed" in r))
            lines += w.keep(monte_standard(name, seed, [bytes.fromhex(r["MD"]) for _, r in recs if "MD" in r],
                                    f"CAVP {stem}"))
            w.emit(f"cavp-{kind}-{name}", [
                f"NIST CAVP SHAVS {kind}-oriented response files ({zipname}.zip, SHA-256",
                f"{SOURCES.get(f'cavp/{zipname}.zip')}): {stem}ShortMsg and LongMsg, every case;",
                f"{stem}Monte, each checkpoint's first and last hash (see official.py).",
            ], lines)


def cavp_hmac(root, w, used):
    used.add("cavp/hmactestvectors.zip")
    lines = []
    for sec, r in rsp_records(root / "cavp/x/hmactestvectors/HMAC.rsp"):
        L = int(sec["L"])
        if L == 20:
            continue
        name = BY_LEN[L]
        key, msg, mac = bytes.fromhex(r["Key"]), bytes.fromhex(r["Msg"]), bytes.fromhex(r["Mac"])
        assert len(key) == int(r["Klen"]) and len(mac) == int(r["Tlen"])
        assert hmac.new(key, msg, HASHES[name][0]).digest()[: len(mac)] == mac
        fn = "hmac" if len(mac) == L else "hmac-trunc"
        lines.append(f"{fn} hash={name} key={key.hex()} msg={msg.hex()} mac={mac.hex()}")
    w.emit("cavp-hmac", [
        f"NIST CAVP HMAC response file (hmactestvectors.zip, SHA-256",
        f"{SOURCES.get('cavp/hmactestvectors.zip')}): every case for L = 28, 32, 48 and 64",
        "(SHA-224, SHA-256, SHA-384, SHA-512); L = 20 is SHA-1, outside the package.",
    ], lines)


# --- ACVP ---------------------------------------------------------------------------------------

def acvp(root, used, name):
    rel = f"acvp-server/gen-val/json-files/{name}/internalProjection.json"
    used.add(rel)
    return json.loads((root / rel).read_text())


def acvp_sha(root, w, used):
    for name, (_, _, _, aname) in HASHES.items():
        lines = []
        j = acvp(root, used, f"{aname.replace('/', '-')}-1.0")
        for g in j["testGroups"]:
            if g["testType"] == "AFT":
                for t in g["tests"]:
                    n = int(t["len"])
                    msg = leftmost(bytes.fromhex(t["msg"]), n) if n else b""
                    md = bytes.fromhex(t["md"])
                    if n % 8 == 0:
                        assert H(name, msg) == md
                    lines.append(hash_line(name, msg, n, md))
            elif g["testType"] == "MCT":
                (t,) = g["tests"]
                seed = bytes.fromhex(t["msg"])
                assert int(t["len"]) == 8 * len(seed)
                cps = [bytes.fromhex(r["md"]) for r in t["resultsArray"]]
                f = monte_alternate if g["mctVersion"] == "alternate" else monte_standard
                lines += w.keep(f(name, seed, cps, f"ACVP {aname}"))
            elif g["testType"] != "LDT":
                sys.exit(f"official: {aname} test type {g['testType']}")
        w.emit(f"acvp-{name}", [
            f"NIST ACVP-Server {ACVP_COMMIT} {aname}-1.0 internalProjection.json: every AFT",
            "case and each MCT checkpoint's first and last hash (see official.py); the large-data",
            "tests (LDT) are left out.",
        ], lines)


def acvp_hmac(root, w, used):
    lines = []
    for name, (_, L, _, aname) in HASHES.items():
        for rev in ["1.0", "2.0"]:
            j = acvp(root, used, f"HMAC-{aname.replace('/', '-')}-{rev}")
            for g in j["testGroups"]:
                assert g["testType"] == "AFT"
                for t in g["tests"]:
                    key, msg, mac = (bytes.fromhex(t[k]) for k in ("key", "msg", "mac"))
                    if rev == "1.0":
                        kn, mn, tn = g["keyLen"], g["msgLen"], g["macLen"]
                    else:
                        kn, mn, tn = int(t["keyLen"]), int(t["msgLen"]), int(t["macLen"])
                    assert (kn, mn, tn) == (8 * len(key), 8 * len(msg), 8 * len(mac)), (aname, t["tcId"])
                    assert hmac.new(key, msg, HASHES[name][0]).digest()[: len(mac)] == mac
                    fn = "hmac" if len(mac) == L else "hmac-trunc"
                    lines.append(f"{fn} hash={name} key={key.hex()} msg={msg.hex()} mac={mac.hex()}")
    w.emit("acvp-hmac", [
        f"NIST ACVP-Server {ACVP_COMMIT} HMAC-SHA2-*-1.0 and -2.0 internalProjection.json: every",
        "case (all AFT, all whole bytes).",
    ], lines)


def party_info(p):
    return bytes.fromhex(p["partyId"]) + bytes.fromhex(p.get("ephemeralData", ""))


def hkdf_py(name, salt, ikm, info, L):
    prk = hmac.new(salt, ikm, HASHES[name][0]).digest()
    okm, t, i = b"", b"", 1
    while len(okm) < L:
        t = hmac.new(prk, t + info + bytes([i]), HASHES[name][0]).digest()
        okm += t
        i += 1
    return okm[:L]


def acvp_hkdf(root, w, used):
    lines, multi = [], 0
    for rev in ["Sp800-56Cr1", "Sp800-56Cr2"]:
        j = acvp(root, used, f"KDA-HKDF-{rev}")
        for g in j["testGroups"]:
            cfg = g.get("kdfConfiguration") or g["kdfMultiExpansionConfiguration"]
            if cfg["hmacAlg"] not in BY_ACVP:
                continue
            name = BY_ACVP[cfg["hmacAlg"]]
            for t in g["tests"]:
                if "kdfMultiExpansionParameter" in t:
                    p = t["kdfMultiExpansionParameter"]
                    salt = bytes.fromhex(p["salt"])
                    z = bytes.fromhex(p["z"]) + bytes.fromhex(p.get("t", ""))
                    infos = [(bytes.fromhex(ip["fixedInfo"]), ip["l"]) for ip in p["iterationParameters"]]
                    dkms = [bytes.fromhex(d) for d in t["dkms"]]
                    multi += 1
                else:
                    p = t["kdfParameter"]
                    assert cfg["fixedInfoPattern"] == "uPartyInfo||vPartyInfo||l"
                    assert cfg["fixedInfoEncoding"] == "concatenation"
                    salt = bytes.fromhex(p["salt"])
                    z = bytes.fromhex(p["z"]) + bytes.fromhex(p.get("t", ""))
                    info = (party_info(t["fixedInfoPartyU"]) + party_info(t["fixedInfoPartyV"]) +
                            p["l"].to_bytes(4, "big"))
                    infos, dkms = [(info, p["l"])], [bytes.fromhex(t["dkm"])]
                valid = t.get("testPassed")
                oks = [hkdf_py(name, salt, z, info, len(dkm)) == dkm for (info, _), dkm in zip(infos, dkms)]
                if valid is None:
                    assert all(oks), (rev, t["tcId"])
                else:
                    # A VAL case's testPassed covers all of its expansions; a failing case has
                    # one altered DKM, which the replay locates.
                    assert all(oks) == (valid in (True, "True")), (rev, t["tcId"])
                for (info, lbits), dkm, ok in zip(infos, dkms, oks):
                    assert lbits % 8 == 0 and len(dkm) == lbits // 8
                    fs = [f"hkdf hash={name} salt={salt.hex()} ikm={z.hex()} info={info.hex()}",
                          f"len={len(dkm)} okm={dkm.hex()}"]
                    if valid is not None:
                        fs.append(f"valid={1 if ok else 0}")
                    lines.append(" ".join(fs))
    w.emit("acvp-hkdf", [
        f"NIST ACVP-Server {ACVP_COMMIT} KDA-HKDF-Sp800-56Cr1 and -Sp800-56Cr2",
        "internalProjection.json: every HMAC-SHA2 case (AFT, and VAL with testPassed as valid=),",
        "the fixed info built as official.py says. RFC 5869 HKDF is SP 800-56C's two-step KDF",
        "with HMAC. The SHA-3 groups are left out (official.py).",
    ], lines)


# --- Wycheproof ---------------------------------------------------------------------------------

def wycheproof(root, used, name):
    rel = f"wycheproof/testvectors_v1/{name}_test.json"
    used.add(rel)
    return json.loads((root / rel).read_text())


def wycheproof_hmac(root, w, used):
    lines = []
    for name, (hn, L, _, _) in HASHES.items():
        j = wycheproof(root, used, "hmac_" + hn)
        for g in j["testGroups"]:
            for t in g["tests"]:
                key, msg, tag = (bytes.fromhex(t[k]) for k in ("key", "msg", "tag"))
                valid = {"valid": 1, "invalid": 0}[t["result"]]
                assert (hmac.new(key, msg, hn).digest()[: len(tag)] == tag) == bool(valid)
                fn = "hmac" if len(tag) == L else "hmac-trunc"
                lines.append(f"{fn} hash={name} key={key.hex()} msg={msg.hex()} mac={tag.hex()} valid={valid}")
    w.emit("wycheproof-hmac", [
        f"C2SP Wycheproof {WYCHEPROOF_COMMIT} hmac_sha{{224,256,384,512,512_224,512_256}}_test.json:",
        "every case; valid= is Wycheproof's result (valid or invalid).",
    ], lines, every=True)


def wycheproof_hkdf(root, w, used):
    lines = []
    for name in ["sha256", "sha384", "sha512"]:
        j = wycheproof(root, used, "hkdf_" + name)
        for g in j["testGroups"]:
            for t in g["tests"]:
                ikm, salt, info, okm = (bytes.fromhex(t[k]) for k in ("ikm", "salt", "info", "okm"))
                size = t["size"]
                if t["result"] == "valid":
                    assert hkdf_py(name, salt or bytes(HASHES[name][1]), ikm, info, size) == okm
                    out = okm.hex()
                else:
                    assert size > 255 * HASHES[name][1] and not okm, t["tcId"]
                    out = "error"
                s = salt.hex()
                lines.append(f"hkdf hash={name} salt={s} ikm={ikm.hex()} info={info.hex()} len={size} okm={out}")
    w.emit("wycheproof-hkdf", [
        f"C2SP Wycheproof {WYCHEPROOF_COMMIT} hkdf_sha{{256,384,512}}_test.json: every case. An",
        "invalid case asks for more than 255 * HashLen bytes, which RFC 5869 section 2.3 refuses",
        "(okm=error).",
    ], lines, every=True)


def main():
    args = [a for a in sys.argv[1:] if a != "--full"]
    if len(args) != 1:
        sys.exit(__doc__)
    root = Path(args[0]).resolve()
    w, used = Writer("--full" in sys.argv), set()
    for f in [cavp_sha, cavp_hmac, acvp_sha, acvp_hmac, acvp_hkdf, wycheproof_hmac, wycheproof_hkdf]:
        f(root, w, used)
    check_sources(root, used)
    w.flush()
    for path, n in sorted(w.files.items()):
        print(f"{path.parent.name}/{path.name}: {n} vectors")


if __name__ == "__main__":
    main()
