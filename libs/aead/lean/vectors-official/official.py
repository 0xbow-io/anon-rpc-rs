#!/usr/bin/env python3
"""Writes the official bulk vector sets for AES, AES-GCM, ChaCha20-Poly1305 and XChaCha20-Poly1305
beside this script (vectors-official/) and, with --full, into ../vectors-full/.

Sources, read from a download directory given as the only argument and checked against the
SHA-256 digests in SOURCES before anything is written:
  - NIST CAVP's AES response files (KAT_AES.zip, aesmmt.zip, aesmct.zip) and GCM response files
    (gcmtestvectors.zip) from csrc.nist.gov, read from the zips under cavp/;
  - NIST ACVP-Server's gen-val/json-files (internalProjection.json, which holds the prompts and
    the expected results) for ACVP-AES-ECB-1.0, ACVP-AES-GCM-1.0 and ACVP-AES-GMAC-1.0, under
    acvp-server/;
  - C2SP Wycheproof's testvectors_v1 aes_gcm, aes_gmac, chacha20_poly1305 and
    xchacha20_poly1305 files, under wycheproof/.

Block cipher modes other than ECB (CBC, CFB, OFB, CTR) are left out: the spec has AES's cipher
and GCM, not those modes. A multi-block ECB case (MMT) is one aes-encrypt or aes-decrypt line
per block, since ECB enciphers each block alone.

Monte Carlo tests (AESAVS section 6.4, ACVP's AES MCT): each checkpoint chains 1,000 block
calls, then derives the next key from the last two outputs. This script replays every chain
with OpenSSL's AES (AEAD_LIBCRYPTO, through ctypes) and stops unless the replay reproduces every
published checkpoint, which fixes every intermediate value; the files hold each checkpoint's
first and last call, the last one's output being NIST's own number.

A committed file holds the cases whose line is at most SAMPLE_LINE_BYTES long, every Monte Carlo
line, every Wycheproof case and the first longer lines up to SAMPLE_LONG_BYTES per source;
--full writes the rest to ../vectors-full/, which git ignores. The script prints each file's
vector count as the runner counts it (a gcm-ad, aead-open or *-aead-open line that expects a
plaintext counts twice, for its tag-bit-flip rerun), for AeadVectors.lean's expectedCounts.

Run with an isolated Homebrew Python, from any directory:
  /opt/homebrew/bin/python3 -I libs/aead/lean/vectors-official/official.py <download directory> [--full]
"""

import ctypes
import hashlib
import json
import os
import sys
import zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
LIBCRYPTO = os.environ.get("AEAD_LIBCRYPTO", "/opt/homebrew/opt/openssl@3/lib/libcrypto.dylib")

# Files above about 900 KB are split, since the repository refuses tracked files over 1 MiB.
MAX_FILE_BYTES = 900_000

ACVP_COMMIT = "c719d09ba78c58c8a2083f0967c23fafb2e088bc"
WYCHEPROOF_COMMIT = "c0cfeee0654850a5f407628a00381e6e685227cd"

SOURCES = {
    "acvp-server/gen-val/json-files/ACVP-AES-ECB-1.0/internalProjection.json": "a804bbe1b4efbb775ec5a365245739ffaedad50f43d91b07ede26733e0f3b256",
    "acvp-server/gen-val/json-files/ACVP-AES-GCM-1.0/internalProjection.json": "0703118c1f751f32cdb8d32b8e54d5f80eb9bbe7bb99b83a6b0221cb40b34f0e",
    "acvp-server/gen-val/json-files/ACVP-AES-GMAC-1.0/internalProjection.json": "cf8dc167c74179468f0a428d6f235fba6957bb50c0a65d46ec7c50a38b86b200",
    "cavp/KAT_AES.zip": "a203b16c9246b2ebae31dee5de21a606be80cf78ceabaca37150236fa098eb60",
    "cavp/aesmct.zip": "6a2a72c00b1daacb9a7d20ab92617d322fa1c5dee493968660990e3f4571426b",
    "cavp/aesmmt.zip": "12d1616f7a713e807714055973f04efc402f46a14e3d81869717c7ace4ecbaf0",
    "cavp/gcmtestvectors.zip": "f9fc479e134cde2980b3bb7cddbcb567b2cd96fd753835243ed067699f26a023",
    "wycheproof/testvectors_v1/aes_gcm_test.json": "985e5ecc172e181eaf49e89508b9470dcf478002eb7e8559c707eb42dc97dfe7",
    "wycheproof/testvectors_v1/aes_gmac_test.json": "e2f98488d4d3a38ec5f72b5cf75b85ed393d6763a4c1828c090c81a79534aab6",
    "wycheproof/testvectors_v1/chacha20_poly1305_test.json": "fe61d25f90e1bde4461d00eafe61049e5f29bd999f36b766df9cda90906ad53d",
    "wycheproof/testvectors_v1/xchacha20_poly1305_test.json": "a79de072571b90eb40c3a63ce0c7f75dcb4b62323c8870228e1f61dcc61d63a9",
}

FLIPPABLE = {"chacha-aead-open", "xchacha-aead-open", "aead-open", "gcm-ad", "tls13-deprotect"}


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_sources(root, used):
    """Every file read must match its digest in SOURCES; an unknown file prints its digest."""
    bad = []
    for rel in sorted(used):
        got = sha256(root / rel)
        if SOURCES.get(rel) != got:
            bad.append(f'    "{rel}": "{got}",')
    if bad:
        sys.exit("official: these sources are missing from SOURCES or differ:\n" + "\n".join(bad))


def field(name, value):
    return f"{name}={value.hex() if isinstance(value, (bytes, bytearray)) else value}"


def verdicts(line):
    """How many outcomes the runner counts for a line."""
    name = line.split(" ", 1)[0]
    return 2 if name in FLIPPABLE and not line.endswith("pt=error") else 1


# --- Output -------------------------------------------------------------------------------------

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
        if not lines:
            sys.exit(f"official: {stem}: no vectors")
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
            self.files[where / name] = sum(verdicts(l) for l in part)

    def flush(self):
        for where in {p.parent for p in self.texts}:
            for stem in self.stems:
                for old in list(where.glob(f"{stem}.txt")) + list(where.glob(f"{stem}-*.txt")):
                    old.unlink()
        for path, text in self.texts.items():
            path.parent.mkdir(exist_ok=True)
            path.write_text(text)


# --- OpenSSL AES, for the Monte Carlo replay ----------------------------------------------------

class Aes:
    def __init__(self):
        self.lib = ctypes.CDLL(LIBCRYPTO)
        L = self.lib
        L.EVP_CIPHER_CTX_new.restype = ctypes.c_void_p
        for n in ["EVP_aes_128_ecb", "EVP_aes_192_ecb", "EVP_aes_256_ecb"]:
            getattr(L, n).restype = ctypes.c_void_p
        for n in ["EVP_EncryptInit_ex", "EVP_DecryptInit_ex"]:
            getattr(L, n).argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
                                      ctypes.c_char_p, ctypes.c_char_p]
        for n in ["EVP_EncryptUpdate", "EVP_DecryptUpdate"]:
            getattr(L, n).argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.POINTER(ctypes.c_int),
                                      ctypes.c_char_p, ctypes.c_int]
        L.EVP_CIPHER_CTX_set_padding.argtypes = [ctypes.c_void_p, ctypes.c_int]
        L.EVP_CIPHER_CTX_free.argtypes = [ctypes.c_void_p]

    def chain(self, key, x, n, encrypt):
        """The n outputs of x, f(x), f(f(x)), ... under AES-ECB with key, f its cipher or inverse."""
        L = self.lib
        cipher = getattr(L, f"EVP_aes_{8 * len(key)}_ecb")()
        ctx = L.EVP_CIPHER_CTX_new()
        try:
            init = L.EVP_EncryptInit_ex if encrypt else L.EVP_DecryptInit_ex
            update = L.EVP_EncryptUpdate if encrypt else L.EVP_DecryptUpdate
            if init(ctx, cipher, None, key, None) != 1:
                sys.exit("official: EVP init")
            L.EVP_CIPHER_CTX_set_padding(ctx, 0)
            out, m, outs = ctypes.create_string_buffer(32), ctypes.c_int(0), []
            for _ in range(n):
                if update(ctx, out, ctypes.byref(m), x, 16) != 1 or m.value != 16:
                    sys.exit("official: EVP update")
                x = out.raw[:16]
                outs.append(x)
            return outs
        finally:
            L.EVP_CIPHER_CTX_free(ctx)


def mct_next_key(key, outs):
    """AESAVS section 6.4.1: the key XORed with the last len(key) bytes of the last two outputs."""
    tail = (outs[-2] + outs[-1])[-len(key):]
    return bytes(a ^ b for a, b in zip(key, tail))


def mct_lines(aes, key, x, checkpoints, encrypt, what):
    """Replays an ECB Monte Carlo test; checkpoints are (key, input, output) as published."""
    fn = "aes-encrypt" if encrypt else "aes-decrypt"
    out = []
    for i, (ck, cx, cy) in enumerate(checkpoints):
        if (ck, cx) != (key, x):
            sys.exit(f"official: {what} MCT checkpoint {i} input differs from the replay")
        ys = aes.chain(key, x, 1000, encrypt)
        if ys[-1] != cy:
            sys.exit(f"official: {what} MCT checkpoint {i} output differs from the replay")
        out.append(" ".join([fn, field("key", key), field("in", x), field("out", ys[0])]))
        out.append(" ".join([fn, field("key", key), field("in", ys[-2]), field("out", ys[-1])]))
        key, x = mct_next_key(key, ys), ys[-1]
    return out


# --- CAVP ---------------------------------------------------------------------------------------

def cavp_text(root, used, zipname, member):
    used.add(f"cavp/{zipname}.zip")
    with zipfile.ZipFile(root / f"cavp/{zipname}.zip") as z:
        return z.read(member).decode("ascii")


def rsp_records(text):
    """CAVP .rsp records: (section headers, fields) for each blank-line-separated block. A bare
    [ENCRYPT] or [DECRYPT] header sets the section "direction"; a bare FAIL line sets FAIL."""
    sections, records, cur = {}, [], {}
    for raw in text.replace("\r", "").split("\n"):
        line = raw.strip()
        if line.startswith("#"):
            continue
        if line.startswith("[") and line.endswith("]"):
            body = line[1:-1]
            if "=" in body:
                k, v = body.split("=", 1)
                sections[k.strip()] = v.strip()
            else:
                sections["direction"] = body
            continue
        if not line:
            if cur:
                records.append((dict(sections), cur))
                cur = {}
            continue
        if line == "FAIL":
            cur["FAIL"] = True
        elif "=" in line:
            k, v = line.split("=", 1)
            cur[k.strip()] = v.strip()
    if cur:
        records.append((dict(sections), cur))
    return records


def blocks(data):
    if len(data) % 16:
        sys.exit("official: an ECB text is not whole blocks")
    return [data[i:i + 16] for i in range(0, len(data), 16)]


def ecb_lines(key, pt, ct, encrypt):
    fn = "aes-encrypt" if encrypt else "aes-decrypt"
    src, dst = (pt, ct) if encrypt else (ct, pt)
    return [" ".join([fn, field("key", key), field("in", x), field("out", y)])
            for x, y in zip(blocks(src), blocks(dst))]


def cavp_aes(root, w, used, aes):
    lines = []
    for test in ["GFSbox", "KeySbox", "VarKey", "VarTxt"]:
        for k in [128, 192, 256]:
            for sec, r in rsp_records(cavp_text(root, used, "KAT_AES", f"ECB{test}{k}.rsp")):
                lines += ecb_lines(bytes.fromhex(r["KEY"]), bytes.fromhex(r["PLAINTEXT"]),
                                   bytes.fromhex(r["CIPHERTEXT"]), sec["direction"] == "ENCRYPT")
    for k in [128, 192, 256]:
        for sec, r in rsp_records(cavp_text(root, used, "aesmmt", f"ECBMMT{k}.rsp")):
            lines += ecb_lines(bytes.fromhex(r["KEY"]), bytes.fromhex(r["PLAINTEXT"]),
                               bytes.fromhex(r["CIPHERTEXT"]), sec["direction"] == "ENCRYPT")
    for k in [128, 192, 256]:
        recs = rsp_records(cavp_text(root, used, "aesmct", f"ECBMCT{k}.rsp"))
        for direction in ["ENCRYPT", "DECRYPT"]:
            enc = direction == "ENCRYPT"
            rs = [r for sec, r in recs if sec["direction"] == direction]
            src, dst = ("PLAINTEXT", "CIPHERTEXT") if enc else ("CIPHERTEXT", "PLAINTEXT")
            cps = [(bytes.fromhex(r["KEY"]), bytes.fromhex(r[src]), bytes.fromhex(r[dst])) for r in rs]
            if len(cps) != 100:
                sys.exit(f"official: ECBMCT{k} {direction} has {len(cps)} checkpoints")
            lines += w.keep(mct_lines(aes, cps[0][0], cps[0][1], cps, enc, f"CAVP ECBMCT{k} {direction}"))
    w.emit("cavp-aes", [
        "NIST CAVP AES response files, ECB only: KAT_AES.zip's ECBGFSbox, ECBKeySbox, ECBVarKey and",
        "ECBVarTxt (every case, both directions), aesmmt.zip's ECBMMT (each block of every case) and",
        "aesmct.zip's ECBMCT (each checkpoint's first and last call, replayed with OpenSSL; see",
        "official.py), for 128-, 192- and 256-bit keys. SHA-256:",
    ] + [f"{z}.zip {SOURCES[f'cavp/{z}.zip']}" for z in ["KAT_AES", "aesmmt", "aesmct"]], lines)


def cavp_gcm(root, w, used):
    lines = []
    for k in [128, 192, 256]:
        for kind in ["EncryptExtIV", "Decrypt"]:
            for sec, r in rsp_records(cavp_text(root, used, "gcmtestvectors", f"gcm{kind}{k}.rsp")):
                ivlen, taglen = int(sec["IVlen"]), int(sec["Taglen"])
                if ivlen % 8 or taglen % 8:
                    sys.exit(f"official: gcm{kind}{k} IVlen {ivlen} Taglen {taglen}")
                key, iv, aad = (bytes.fromhex(r[f]) for f in ["Key", "IV", "AAD"])
                ct, tag = bytes.fromhex(r["CT"]), bytes.fromhex(r["Tag"])
                common = [field("key", key), field("iv", iv), field("aad", aad)]
                if kind == "EncryptExtIV":
                    lines.append(" ".join(["gcm-ae"] + common + [field("pt", bytes.fromhex(r["PT"])),
                                           field("ct", ct), field("tag", tag)]))
                else:
                    pt = "pt=error" if r.get("FAIL") else field("pt", bytes.fromhex(r["PT"]))
                    lines.append(" ".join(["gcm-ad"] + common + [field("ct", ct), field("tag", tag), pt]))
    w.emit("cavp-gcm", [
        "NIST CAVP GCM response files (gcmtestvectors.zip, SHA-256",
        f"{SOURCES['cavp/gcmtestvectors.zip']}): every case of gcmEncryptExtIV128/192/256",
        "as gcm-ae and of gcmDecrypt128/192/256 as gcm-ad, a FAIL case expecting pt=error.",
    ], lines)


# --- ACVP-Server --------------------------------------------------------------------------------

def acvp(root, used, name):
    rel = f"acvp-server/gen-val/json-files/{name}/internalProjection.json"
    used.add(rel)
    return json.loads((root / rel).read_text())


def acvp_aes(root, w, used, aes):
    lines = []
    j = acvp(root, used, "ACVP-AES-ECB-1.0")
    for g in j["testGroups"]:
        enc = g["direction"] == "encrypt"
        if g["direction"] not in ("encrypt", "decrypt"):
            sys.exit(f"official: AES-ECB direction {g['direction']}")
        if g["testType"] == "AFT":
            for t in g["tests"]:
                lines += ecb_lines(bytes.fromhex(t["key"]), bytes.fromhex(t["pt"]),
                                   bytes.fromhex(t["ct"]), enc)
        elif g["testType"] == "MCT":
            (t,) = g["tests"]
            src, dst = ("pt", "ct") if enc else ("ct", "pt")
            cps = [(bytes.fromhex(r["key"]), bytes.fromhex(r[src]), bytes.fromhex(r[dst]))
                   for r in t["resultsArray"]]
            lines += w.keep(mct_lines(aes, bytes.fromhex(t["key"]), bytes.fromhex(t[src]), cps, enc,
                                      f"ACVP AES-ECB tgId {g['tgId']}"))
        else:
            sys.exit(f"official: AES-ECB test type {g['testType']}")
    for name in ["ACVP-AES-GCM-1.0", "ACVP-AES-GMAC-1.0"]:
        for g in acvp(root, used, name)["testGroups"]:
            if g["testType"] != "AFT" or g["ivLen"] % 8 or g["tagLen"] % 8:
                sys.exit(f"official: {name} group {g['tgId']}")
            for t in g["tests"]:
                key, iv, aad = (bytes.fromhex(t[f]) for f in ["key", "iv", "aad"])
                common = [field("key", key), field("iv", iv), field("aad", aad)]
                ct, tag = bytes.fromhex(t.get("ct", "")), bytes.fromhex(t["tag"])
                if g["direction"] == "encrypt":
                    lines.append(" ".join(["gcm-ae"] + common + [field("pt", bytes.fromhex(t["pt"])),
                                           field("ct", ct), field("tag", tag)]))
                else:
                    ok = t["testPassed"] in (True, "True", "true")
                    pt = field("pt", bytes.fromhex(t["pt"])) if ok else "pt=error"
                    lines.append(" ".join(["gcm-ad"] + common + [field("ct", ct), field("tag", tag), pt]))
    w.emit("acvp-aes", [
        f"NIST ACVP-Server {ACVP_COMMIT} internalProjection.json for ACVP-AES-ECB-1.0 (every AFT",
        "case, one line per block, and each MCT checkpoint's first and last call, replayed with",
        "OpenSSL; see official.py), ACVP-AES-GCM-1.0 and ACVP-AES-GMAC-1.0 (every case: encrypt as",
        "gcm-ae, decrypt as gcm-ad, a case with testPassed false expecting pt=error).",
    ], lines)


# --- Wycheproof ---------------------------------------------------------------------------------

def wycheproof(root, used, name):
    rel = f"wycheproof/testvectors_v1/{name}"
    used.add(rel)
    return json.loads((root / rel).read_text())


def wycheproof_aead(root, w, used):
    lines, skipped = [], []
    for g in wycheproof(root, used, "aes_gcm_test.json")["testGroups"]:
        for t in g["tests"]:
            key, iv, aad, msg, ct, tag = (bytes.fromhex(t[f]) for f in ["key", "iv", "aad", "msg", "ct", "tag"])
            common = [field("key", key), field("iv", iv), field("aad", aad)]
            if t["result"] == "valid":
                lines.append(" ".join(["gcm-ae"] + common + [field("pt", msg), field("ct", ct), field("tag", tag)]))
                lines.append(" ".join(["gcm-ad"] + common + [field("ct", ct), field("tag", tag), field("pt", msg)]))
            elif t["result"] == "invalid":
                lines.append(" ".join(["gcm-ad"] + common + [field("ct", ct), field("tag", tag), "pt=error"]))
            else:
                sys.exit(f"official: aes_gcm result {t['result']}")
    for g in wycheproof(root, used, "aes_gmac_test.json")["testGroups"]:
        for t in g["tests"]:
            key, iv, msg, tag = (bytes.fromhex(t[f]) for f in ["key", "iv", "msg", "tag"])
            common = [field("key", key), field("iv", iv), field("aad", msg)]
            if t["result"] == "valid":
                lines.append(" ".join(["gcm-ae"] + common + ["pt=", "ct=", field("tag", tag)]))
                lines.append(" ".join(["gcm-ad"] + common + ["ct=", field("tag", tag), "pt="]))
            elif t["result"] == "invalid":
                lines.append(" ".join(["gcm-ad"] + common + ["ct=", field("tag", tag), "pt=error"]))
            else:
                sys.exit(f"official: aes_gmac result {t['result']}")
    for name, seal, opn, nonce_len in [
            ("chacha20_poly1305_test.json", "aead-seal alg=chacha20-poly1305", "aead-open alg=chacha20-poly1305", None),
            ("xchacha20_poly1305_test.json", "xchacha-aead-seal", "xchacha-aead-open", 24)]:
        for g in wycheproof(root, used, name)["testGroups"]:
            for t in g["tests"]:
                key, iv, aad, msg, ct, tag = (bytes.fromhex(t[f]) for f in ["key", "iv", "aad", "msg", "ct", "tag"])
                if nonce_len and len(iv) != nonce_len:
                    # The xchacha-aead functions take a 24-octet nonce by type, so a case with
                    # another nonce size has no input to give them.
                    if t["result"] != "invalid":
                        sys.exit(f"official: {name} tcId {t['tcId']} valid with a {len(iv)}-octet nonce")
                    skipped.append(t["tcId"])
                    continue
                common = [field("key", key), field("nonce", iv), field("aad", aad)]
                if nonce_len:
                    seal_out = [field("pt", msg), field("out", ct + tag)]
                    open_in = [field("ct", ct), field("tag", tag)]
                else:
                    seal_out = [field("pt", msg), field("out", ct + tag)]
                    open_in = [field("ct", ct + tag)]
                if t["result"] == "valid":
                    lines.append(" ".join([seal] + common + seal_out))
                    lines.append(" ".join([opn] + common + open_in + [field("pt", msg)]))
                elif t["result"] == "invalid":
                    lines.append(" ".join([opn] + common + open_in + ["pt=error"]))
                else:
                    sys.exit(f"official: {name} result {t['result']}")
    w.emit("wycheproof-aead", [
        f"C2SP Wycheproof {WYCHEPROOF_COMMIT} testvectors_v1 aes_gcm_test.json, aes_gmac_test.json,",
        "chacha20_poly1305_test.json and xchacha20_poly1305_test.json: a valid case as a seal and an",
        "open, an invalid one as an open expecting pt=error. GMAC is GCM with an empty plaintext.",
        f"Left out: the {len(skipped)} XChaCha20-Poly1305 cases whose nonce is not 24 octets, which",
        f"the xchacha-aead functions cannot take (tcIds {', '.join(map(str, skipped))}).",
    ], lines, every=True)


def main():
    args = [a for a in sys.argv[1:] if a != "--full"]
    if len(args) != 1:
        sys.exit(__doc__)
    root = Path(args[0]).resolve()
    w, used, aes = Writer("--full" in sys.argv), set(), Aes()
    cavp_aes(root, w, used, aes)
    cavp_gcm(root, w, used)
    acvp_aes(root, w, used, aes)
    wycheproof_aead(root, w, used)
    check_sources(root, used)
    w.flush()
    for path, n in sorted(w.files.items()):
        print(f'("{path.parent.name}", "{path.name}", {n}),')


if __name__ == "__main__":
    main()
