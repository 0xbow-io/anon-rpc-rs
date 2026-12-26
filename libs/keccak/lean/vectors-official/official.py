#!/usr/bin/env python3
"""Writes the official bulk vector sets for SHA-3, SHAKE, cSHAKE and KMAC beside this script.

Sources, read from a download directory given as the only argument and checked against the
SHA-256 digests in SOURCES before anything is written:
  - NIST CAVP's SHA-3 and SHAKE response files (sha-3bytetestvectors.zip, sha-3bittestvectors.zip,
    shakebytetestvectors.zip, shakebittestvectors.zip from csrc.nist.gov), read from the zips
    under cavp/;
  - NIST ACVP-Server's gen-val/json-files (internalProjection.json, which holds the prompts and
    the expected results) for SHA3-*-2.0, SHAKE-*-1.0, SHAKE-*-FIPS202, cSHAKE-*-1.0 and
    KMAC-*-1.0, under acvp-server/;
  - C2SP Wycheproof's kmac128_no_customization_test.json and kmac256_no_customization_test.json,
    under wycheproof/testvectors_v1/.

Bit strings. CAVP writes a message of n bits as FIPS 202 Algorithm 10 (h2b) does: the last
byte's low n mod 8 bits. ACVP-Server writes bit strings most significant bit first, and its
Keccak (KeccakInternals.ConvertEndianness, NativeFastSha3.Update) feeds the high n mod 8 bits of
the last byte as the message's last bits, low to high; an output's bits come back the same way
(KeccakInternals.LittleEndianSubstring). So an ACVP value's last byte is shifted right by
8 - n mod 8, which gives the h2b form, and `bits=`, `outbits=` and `keybits=` carry n. The
exception is the SHAKE-*-1.0 digest: ACVP-Server's NativeFastSha3 writes the output bytes
untruncated, so their first n bits are already h2b's (the bits past n are cleared here).
SHAKE-*-FIPS202 digests are MSB-justified like the rest.

Monte Carlo tests. Each checkpoint chains 1,000 calls, about 5.5 ms per Keccak-f on the bit-level
spec. This script replays every chain with Python's hashlib (OpenSSL) and stops unless the
replay reproduces every published checkpoint, which fixes every intermediate value; the files
then hold each checkpoint's first and last call, the last one's expected value being NIST's
published checkpoint. The 998 calls between them are covered only by the replay.

Left out: ACVP's large-data tests (LDT, messages of 1 to 8 GiB: about 8 million Keccak-f calls
each, roughly 12 hours apiece on the bit-level spec), and the cSHAKE Monte Carlo test, whose
bit-length outputs and derived customization strings hashlib cannot replay.

Run with an isolated Homebrew Python, from any directory:
  /opt/homebrew/bin/python3 -I libs/keccak/lean/vectors-official/official.py <download directory> [--full]
"""

import hashlib
import json
import sys
import zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent

# Files above about 900 KB are split, since the repository refuses tracked files over 1 MiB.
MAX_FILE_BYTES = 900_000

ACVP_COMMIT = "c719d09ba78c58c8a2083f0967c23fafb2e088bc"
WYCHEPROOF_COMMIT = "c0cfeee0654850a5f407628a00381e6e685227cd"

SOURCES = {
    "acvp-server/gen-val/json-files/KMAC-128-1.0/internalProjection.json": "43ee39f587abbf5c4ada9236ba0d55fd9f6ea4f03b6e73598846c5920515f476",
    "acvp-server/gen-val/json-files/KMAC-256-1.0/internalProjection.json": "3c64e79297096cca5e69162be42af8d54e51681001335ee4ecfd10c6f05cf922",
    "acvp-server/gen-val/json-files/SHA3-224-2.0/internalProjection.json": "9ae4b1480d15526b29498d442125dfcfe80d74fe74c1b56fa840b1fae702ae34",
    "acvp-server/gen-val/json-files/SHA3-256-2.0/internalProjection.json": "dba4689436c7e440e61dc517210def3e8e09e50c0e9eff29ea66d89bdd0f2c63",
    "acvp-server/gen-val/json-files/SHA3-384-2.0/internalProjection.json": "e9eae46bd676dc82e911dcc3af92ef0093e0118615b62ab431086fce47574396",
    "acvp-server/gen-val/json-files/SHA3-512-2.0/internalProjection.json": "b0521468a178f7fd362d63319aa69b708885d08f0c71cee99ac70729f5bdf64b",
    "acvp-server/gen-val/json-files/SHAKE-128-1.0/internalProjection.json": "ec2f9da6b146ae58fde2b73e552d3b29753fdfce7e05fbbb66329a075fa5d103",
    "acvp-server/gen-val/json-files/SHAKE-128-FIPS202/internalProjection.json": "1cbebb33db1f7e86ca265f89705dfac95cf90e8e0807b378e088af42cd0ae5db",
    "acvp-server/gen-val/json-files/SHAKE-256-1.0/internalProjection.json": "94d0992ed2acbebe45f359cb1ffaceaf881a170339935ba9d2d36c8388005d26",
    "acvp-server/gen-val/json-files/SHAKE-256-FIPS202/internalProjection.json": "a9348d17e009cad62a2baa70160353f5bca936a27116f60dd5811f39b91c6991",
    "acvp-server/gen-val/json-files/cSHAKE-128-1.0/internalProjection.json": "a5fc118dce746aa678a44db39e47609af8f95e087e8c9b49f2cfe6fe2c3120ad",
    "acvp-server/gen-val/json-files/cSHAKE-256-1.0/internalProjection.json": "a9c56eb3d40221b5515a42acc04d8c2adac6cf03846ad5b3a8bb7ec37790d24d",
    "cavp/sha-3bittestvectors.zip": "339454bb4b96e299fefcad403797523f1952462a28d2418c108aea30263643ae",
    "cavp/sha-3bytetestvectors.zip": "cd07701af2e47f5cc889d642528b4bf11f8b6eb55797c7307a96828ed8d8fc8c",
    "cavp/shakebittestvectors.zip": "69338cb9cfb1e39b91f54f34bbb82a5d3b0403eb5d77213a669fafed87efebb4",
    "cavp/shakebytetestvectors.zip": "debfebc3157b3ceea002b84ca38476420389a3bf7e97dc5f53ea4689a16de4c7",
    "wycheproof/testvectors_v1/kmac128_no_customization_test.json": "9482c88537dd71fe94048bffc479ce37398bc53299617d54a3d90dda07d293fa",
    "wycheproof/testvectors_v1/kmac256_no_customization_test.json": "950b9e8f64bd4e614aa3d825f0cd0570ec33c6cdfc81cbd043c429265149a671",
}

SHA3 = {224: hashlib.sha3_224, 256: hashlib.sha3_256, 384: hashlib.sha3_384, 512: hashlib.sha3_512}
SHAKE = {128: hashlib.shake_128, 256: hashlib.shake_256}


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_sources(root, used):
    """Every file read must match its digest in SOURCES; an unknown file prints its digest."""
    bad = []
    for rel in sorted(used):
        got = sha256(root / rel)
        want = SOURCES.get(rel)
        if want != got:
            bad.append(f'    "{rel}": "{got}",')
    if bad:
        sys.exit("official: these sources are missing from SOURCES or differ:\n" + "\n".join(bad))


def acvp_bits_to_h2b(hexstr, n):
    """An ACVP bit string of n bits as FIPS 202 h2b bytes (see the module docstring)."""
    data = bytearray(bytes.fromhex(hexstr))
    if len(data) != (n + 7) // 8:
        if n == 0:
            return b""
        sys.exit(f"official: {n} bits in {len(data)} bytes")
    k = n % 8
    if k:
        data[-1] >>= 8 - k
    return bytes(data)


def h2b_mask(data, n):
    """Clears the bits above n in the last byte, as h2b truncation does."""
    data = bytearray(data[: (n + 7) // 8])
    k = n % 8
    if k:
        data[-1] &= (1 << k) - 1
    return bytes(data)


def field(name, value):
    return f"{name}={value.hex() if isinstance(value, (bytes, bytearray)) else value}"


def msg_fields(msg, n):
    """msg= and, when n is not a whole number of bytes, bits=."""
    out = [field("msg", msg)]
    if n != 8 * len(msg):
        out.append(f"bits={n}")
    return out


def out_fields(name, value, n):
    out = [field(name, value)]
    if n != 8 * len(value):
        out.append(f"{name}bits={n}")
    return out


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
    """CAVP .rsp records: (section headers, fields) for each blank-line-separated block."""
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


# --- CAVP ---------------------------------------------------------------------------------------

def cavp_sha3(root, w, used):
    for kind in ["byte", "bit"]:
        zipname = f"sha-3{kind}testvectors"
        used.add(f"cavp/{zipname}.zip")
        lines = []
        for d in [224, 256, 384, 512]:
            for test in ["ShortMsg", "LongMsg"]:
                for _, r in rsp_records(root / f"cavp/x/{zipname}/SHA3_{d}{test}.rsp"):
                    n = int(r["Len"])
                    msg = bytes.fromhex(r["Msg"])[: (n + 7) // 8]
                    if kind == "byte":
                        assert hashlib.new(f"sha3_{d}", msg).hexdigest() == r["MD"]
                    lines.append(" ".join([f"sha3-{d}"] + msg_fields(msg, n) + [field("md", bytes.fromhex(r["MD"]))]))
            lines += w.keep(sha3_monte(root / f"cavp/x/{zipname}/SHA3_{d}Monte.rsp", d))
        w.emit(f"cavp-sha3-{kind}", [
            f"NIST CAVP SHA-3 {kind}-oriented response files ({zipname}.zip, SHA-256",
            f"{SOURCES[f'cavp/{zipname}.zip']}): every ShortMsg and LongMsg case, and each Monte",
            "Carlo checkpoint's first and last call (see official.py). bits= is the message length",
            "when it is not whole bytes; CAVP's message bytes are already h2b's form.",
        ], lines)


def sha3_monte(path, d):
    recs = rsp_records(path)
    seed = bytes.fromhex(next(r["Seed"] for _, r in recs if "Seed" in r))
    out = []
    for _, r in recs:
        if "MD" not in r:
            continue
        md = seed
        first = None
        for i in range(1000):
            prev = md
            md = SHA3[d](md).digest()
            if i == 0:
                first = (prev, md)
        if md.hex() != r["MD"]:
            sys.exit(f"official: {path.name} COUNT {r['COUNT']} replay differs")
        out.append(f"sha3-{d} {field('msg', first[0])} {field('md', first[1])}")
        out.append(f"sha3-{d} {field('msg', prev)} {field('md', bytes.fromhex(r['MD']))}")
        seed = md
    return out


def cavp_shake(root, w, used):
    for kind in ["byte", "bit"]:
        zipname = f"shake{kind}testvectors"
        used.add(f"cavp/{zipname}.zip")
        lines = []
        for c in [128, 256]:
            for test in ["ShortMsg", "LongMsg"]:
                for sec, r in rsp_records(root / f"cavp/x/{zipname}/SHAKE{c}{test}.rsp"):
                    n = int(r["Len"])
                    msg = bytes.fromhex(r["Msg"])[: (n + 7) // 8]
                    o = bytes.fromhex(r["Output"])
                    lines.append(" ".join([f"shake{c}"] + msg_fields(msg, n) + [field("out", o)]))
            for sec, r in rsp_records(root / f"cavp/x/{zipname}/SHAKE{c}VariableOut.rsp"):
                n = int(sec["Input Length"])
                outn = int(r["Outputlen"])
                msg = bytes.fromhex(r["Msg"])
                o = bytes.fromhex(r["Output"])
                if outn % 8 == 0:
                    assert SHAKE[c](msg).digest(outn // 8) == o
                lines.append(" ".join([f"shake{c}"] + msg_fields(msg, n) + out_fields("out", h2b_mask(o, outn), outn)))
            lines += w.keep(shake_monte_cavp(root / f"cavp/x/{zipname}/SHAKE{c}Monte.rsp", c))
        w.emit(f"cavp-shake-{kind}", [
            f"NIST CAVP SHAKE {kind}-oriented response files ({zipname}.zip, SHA-256",
            f"{SOURCES[f'cavp/{zipname}.zip']}): every ShortMsg, LongMsg and VariableOut case, and",
            "each Monte Carlo checkpoint's first and last call (see official.py). outbits= is the",
            "output length when it is not whole bytes.",
        ], lines)


def shake_monte_step(c, msg, outlen, minb, rng):
    """SHAKEVS section 6.3: one call, then the next call's message and output length (bytes)."""
    o = SHAKE[c](msg).digest(outlen)
    right = int.from_bytes(o[-2:], "big")
    return o, (o + bytes(16))[:16], minb + right % rng


def shake_monte_cavp(path, c):
    recs = rsp_records(path)
    sec0 = recs[0][0]
    minb = int(sec0["Minimum Output Length (bits)"]) // 8
    maxb = int(sec0["Maximum Output Length (bits)"]) // 8
    msg = bytes.fromhex(next(r["Msg"] for _, r in recs if "Msg" in r))[:16]
    outlen = maxb
    out = []
    for _, r in recs:
        if "Output" not in r:
            continue
        for i in range(1000):
            if i == 0:
                first = (msg, outlen)
            if i == 999:
                last = (msg, outlen)
            o, msg, outlen = shake_monte_step(c, msg, outlen, minb, maxb - minb + 1)
        if o.hex() != r["Output"] or 8 * len(o) != int(r["Outputlen"]):
            sys.exit(f"official: {path.name} COUNT {r['COUNT']} replay differs")
        f = SHAKE[c](first[0]).digest(first[1])
        out.append(f"shake{c} {field('msg', first[0])} {field('out', f)}")
        out.append(f"shake{c} {field('msg', last[0])} {field('out', bytes.fromhex(r['Output']))}")
    return out


# --- ACVP ---------------------------------------------------------------------------------------

def acvp(root, used, name):
    rel = f"acvp-server/gen-val/json-files/{name}/internalProjection.json"
    used.add(rel)
    return json.loads((root / rel).read_text())


def acvp_sha3(root, w, used):
    lines = []
    for d in [224, 256, 384, 512]:
        j = acvp(root, used, f"SHA3-{d}-2.0")
        for g in j["testGroups"]:
            if g["testType"] == "AFT":
                for t in g["tests"]:
                    n = int(t["len"])
                    msg = acvp_bits_to_h2b(t["msg"], n)
                    lines.append(" ".join([f"sha3-{d}"] + msg_fields(msg, n) + [field("md", bytes.fromhex(t["md"]))]))
            elif g["testType"] == "MCT":
                (t,) = g["tests"]
                md = bytes.fromhex(t["msg"])
                assert int(t["len"]) == 8 * len(md)
                for res in t["resultsArray"]:
                    for i in range(1000):
                        prev = md
                        md = SHA3[d](md).digest()
                        if i == 0:
                            first = (prev, md)
                    if md.hex().upper() != res["md"].upper():
                        sys.exit(f"official: SHA3-{d} MCT replay differs")
                    lines += w.keep([f"sha3-{d} {field('msg', first[0])} {field('md', first[1])}",
                                     f"sha3-{d} {field('msg', prev)} {field('md', bytes.fromhex(res['md']))}"])
            elif g["testType"] != "LDT":
                sys.exit(f"official: SHA3-{d} test type {g['testType']}")
    w.emit("acvp-sha3", [
        f"NIST ACVP-Server {ACVP_COMMIT} SHA3-224/256/384/512-2.0 internalProjection.json:",
        "every AFT case and each MCT checkpoint's first and last call (see official.py). The large-",
        "data tests (LDT) are left out. ACVP bit strings are converted to h2b's form (official.py).",
    ], lines)


def acvp_shake(root, w, used):
    lines = []
    for c in [128, 256]:
        for rev in ["1.0", "FIPS202"]:
            j = acvp(root, used, f"SHAKE-{c}-{rev}")
            for g in j["testGroups"]:
                if g["testType"] in ("AFT", "VOT"):
                    for t in g["tests"]:
                        n = int(t["len"])
                        outn = int(t["outLen"])
                        msg = acvp_bits_to_h2b(t["msg"], n)
                        # Revision 1.0 (VOT) writes SHAKE's output bytes untruncated, so the
                        # digest's first outLen bits are already in h2b's order; revision
                        # FIPS202 (AFT) MSB-justifies the digest like every other ACVP bit
                        # string. Each reading is the only one under which all of its
                        # source's fractional-byte outputs match SHAKE.
                        if rev == "1.0":
                            o = h2b_mask(bytes.fromhex(t["md"]), outn)
                        else:
                            o = acvp_bits_to_h2b(t["md"], outn)
                        lines.append(" ".join([f"shake{c}"] + msg_fields(msg, n) + out_fields("out", o, outn)))
                elif g["testType"] == "MCT":
                    (t,) = g["tests"]
                    lines += w.keep(shake_monte_acvp(c, g, t))
                else:
                    sys.exit(f"official: SHAKE-{c}-{rev} test type {g['testType']}")
    w.emit("acvp-shake", [
        f"NIST ACVP-Server {ACVP_COMMIT} SHAKE-128/256-1.0 and -FIPS202 internalProjection.json:",
        "every AFT and VOT case and each MCT checkpoint's first and last call (see official.py).",
        "ACVP bit strings are converted to h2b's form (official.py).",
    ], lines)


def shake_monte_acvp(c, g, t):
    """ACVP-Server ShakeMct.MctHash, in bytes: output length floor(max/8) first, then
    min + (8 * rightmost 16 bits) mod (max - min + 8) bits."""
    minb, maxb = g["minOutLen"] // 8, g["maxOutLen"] // 8
    msg = (bytes.fromhex(t["msg"]) + bytes(16))[:16]
    outlen = maxb
    out = []
    for res in t["resultsArray"]:
        for i in range(1000):
            if i == 0:
                first = (msg, outlen)
            if i == 999:
                last = (msg, outlen)
            o, msg, outlen = shake_monte_step(c, msg, outlen, minb, maxb - minb + 1)
        if o.hex().upper() != res["md"].upper():
            sys.exit(f"official: SHAKE-{c} MCT replay differs")
        f = SHAKE[c](first[0]).digest(first[1])
        out.append(f"shake{c} {field('msg', first[0])} {field('out', f)}")
        out.append(f"shake{c} {field('msg', last[0])} {field('out', bytes.fromhex(res['md']))}")
    return out


def customization(t):
    if "customizationHex" in t:
        return bytes.fromhex(t["customizationHex"])
    return t["customization"].encode("ascii")


def acvp_cshake(root, w, used):
    lines = []
    for c in [128, 256]:
        j = acvp(root, used, f"cSHAKE-{c}-1.0")
        for g in j["testGroups"]:
            if g["testType"] != "AFT":
                continue
            for t in g["tests"]:
                n = int(t["len"])
                outn = int(t["outLen"])
                msg = acvp_bits_to_h2b(t["msg"], n)
                o = acvp_bits_to_h2b(t["md"], outn)
                lines.append(" ".join([f"cshake{c}"] + msg_fields(msg, n) + [
                    field("n", t["functionName"].encode("ascii")), field("s", customization(t))] +
                    out_fields("out", o, outn)))
    w.emit("acvp-cshake", [
        f"NIST ACVP-Server {ACVP_COMMIT} cSHAKE-128/256-1.0 internalProjection.json: every AFT",
        "case. ACVP bit strings are converted to h2b's form (official.py); the MCT is left out",
        "(official.py).",
    ], lines)


def left_encode(x):
    """SP 800-185 section 2.3.1."""
    b = x.to_bytes(max(1, (x.bit_length() + 7) // 8), "big")
    return bytes([len(b)]) + b


def right_encode(x):
    """SP 800-185 section 2.3.1."""
    b = x.to_bytes(max(1, (x.bit_length() + 7) // 8), "big")
    return b + bytes([len(b)])


def bytepad(x, rate):
    """SP 800-185 section 2.3.3."""
    z = left_encode(rate) + x
    return z + bytes(-len(z) % rate)


def h2b_concat(parts):
    """The concatenation of (h2b bytes, bit count) parts, as h2b bytes and a bit count."""
    bits = [(data[i // 8] >> (i % 8)) & 1 for data, n in parts for i in range(n)]
    out = bytearray((len(bits) + 7) // 8)
    for i, bit in enumerate(bits):
        out[i // 8] |= bit << (i % 8)
    return bytes(out), len(bits)


def acvp_kmac_keyformat(fn, c, t, kn, msg, n, mac, outn):
    """A cSHAKE line on ACVP-Server's own KMAC input, for a key of a fractional number of bytes:
    bytepad(left_encode(kn) || all ceil(kn / 8) key bytes, rate) || X || right_encode(L)."""
    xof = fn.startswith("kmacxof")
    raw = bytes.fromhex(t["key"])
    head = bytepad(left_encode(kn) + raw, 168 if c == 128 else 136)
    tail = right_encode(0 if xof else outn)
    x, xn = h2b_concat([(head, 8 * len(head)), (msg, n), (tail, 8 * len(tail))])
    return " ".join([f"cshake{c}"] + msg_fields(x, xn) + [field("n", b"KMAC"),
        field("s", customization(t))] + out_fields("out", mac, outn))


def acvp_kmac(root, w, used):
    lines, keyformat, total = [], [], 0
    for c in [128, 256]:
        j = acvp(root, used, f"KMAC-{c}-1.0")
        for g in j["testGroups"]:
            fn = f"kmacxof{c}" if g["xof"] else f"kmac{c}"
            for t in g["tests"]:
                total += 1
                kn, n, outn = int(t["keyLen"]), int(t["msgLen"]), int(t["macLen"])
                msg = acvp_bits_to_h2b(t["msg"], n)
                mac = acvp_bits_to_h2b(t["mac"], outn)
                valid = []
                if g["testType"] == "MVT":
                    valid = ["valid=" + ("1" if t["testPassed"] in (True, "True", "true") else "0")]
                elif g["testType"] != "AFT":
                    sys.exit(f"official: KMAC test type {g['testType']}")
                if kn % 8:
                    # ACVP-Server's KmacHelpers.FormatMessage pads encode_string(K) with plain
                    # ConcatenateBits, so a key of kn bits enters cSHAKE as left_encode(kn) and all
                    # 8 * ceil(kn / 8) bits of its hex, the low zero bits first in the last byte.
                    # SP 800-185 sections 2.3.2 and 4.3 put K's kn bits right after left_encode(kn).
                    # No key of kn bits gives that input, so these cases run as cSHAKE on ACVP's
                    # own formatting instead (acvp-kmac-keyformat), which shows that the key
                    # encoding is the only difference.
                    keyformat.append(acvp_kmac_keyformat(fn, c, t, kn, msg, n, mac, outn) +
                        "".join(" " + v for v in valid))
                    continue
                key = acvp_bits_to_h2b(t["key"], kn)
                fs = [fn, field("key", key)]
                if kn != 8 * len(key):
                    fs.append(f"keybits={kn}")
                fs += msg_fields(msg, n) + [field("s", customization(t))] + out_fields("out", mac, outn)
                lines.append(" ".join(fs + valid))
    if len(lines) + len(keyformat) != total:
        sys.exit("official: a KMAC case is neither kept nor run on ACVP's key formatting")
    w.emit("acvp-kmac", [
        f"NIST ACVP-Server {ACVP_COMMIT} KMAC-128/256-1.0 internalProjection.json: every AFT and",
        f"MVT case whose key length is a multiple of 8 bits ({len(lines)} of {total}). valid= is",
        "MVT's testPassed: whether the given MAC is KMAC's output. ACVP bit strings are converted",
        "to h2b's form (official.py).",
    ], lines)
    w.emit("acvp-kmac-keyformat", [
        f"NIST ACVP-Server {ACVP_COMMIT} KMAC-128/256-1.0 internalProjection.json: the {len(keyformat)}",
        "cases whose key length is not a multiple of 8 bits, as cSHAKE with N = \"KMAC\" on",
        "ACVP-Server's own KMAC input bytepad(left_encode(kn) || all ceil(kn / 8) key bytes) || X ||",
        "right_encode(L). SP 800-185 sections 2.3.2 and 4.3 put only the key's kn bits after",
        "left_encode(kn), so KMAC itself does not give these MACs (official.py, acvp_kmac).",
    ], keyformat)


# --- Wycheproof ---------------------------------------------------------------------------------

def wycheproof_kmac(root, w, used):
    lines = []
    for c in [128, 256]:
        rel = f"wycheproof/testvectors_v1/kmac{c}_no_customization_test.json"
        used.add(rel)
        j = json.loads((root / rel).read_text())
        for g in j["testGroups"]:
            for t in g["tests"]:
                tag = bytes.fromhex(t["tag"])
                valid = {"valid": "1", "invalid": "0"}[t["result"]]
                lines.append(" ".join([f"kmac{c}", field("key", bytes.fromhex(t["key"])),
                    field("msg", bytes.fromhex(t["msg"])), "s=", field("out", tag), f"valid={valid}"]))
    w.emit("wycheproof-kmac", [
        f"C2SP Wycheproof {WYCHEPROOF_COMMIT} kmac128_no_customization_test.json and",
        "kmac256_no_customization_test.json: every case. valid= is Wycheproof's result (valid or",
        "invalid); KMAC with S = \"\" and L = 8 * |tag|.",
    ], lines, every=True)


def main():
    args = [a for a in sys.argv[1:] if a != "--full"]
    if len(args) != 1:
        sys.exit(__doc__)
    root = Path(args[0]).resolve()
    w, used = Writer("--full" in sys.argv), set()
    for f in [cavp_sha3, cavp_shake, acvp_sha3, acvp_shake, acvp_cshake, acvp_kmac, wycheproof_kmac]:
        f(root, w, used)
    check_sources(root, used)
    w.flush()
    for path, n in sorted(w.files.items()):
        print(f"{path.parent.name}/{path.name}: {n} vectors")


if __name__ == "__main__":
    main()
