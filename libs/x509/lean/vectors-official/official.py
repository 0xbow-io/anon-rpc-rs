#!/usr/bin/env python3
"""Writes C2SP x509-limbo's server-validation cases beside this script (vectors-official/) and,
with --full, into ../vectors-full/. `x509-vectors vectors-official` (or `vectors-full`) runs them
with the `server` line of `X509/Vectors/Run.lean`.

Source, read from a download directory given as the only argument and checked against the
SHA-256 digest in SOURCES before anything is written: x509-limbo/limbo.json.

Each case becomes `server id=… ee=… inter=… anchors=… (dns=… | ip=…) time=… result=…`: the peer
certificate, the untrusted intermediates and the trusted certificates as DER hex, the expected
peer name (a DNS name as ASCII hex, an IP address as its octets), the validation time
(YYYYMMDDHHMMSS, UTC) and `ok` for limbo's SUCCESS or `refuse` for its FAILURE, which any refusal
matches. limbo's harnesses use the current time when a case sets none; this script uses
NULL_TIME, the pinned commit's date, so a run does not depend on when it happens.

Left out, each counted in the script's output, because `verifyServer` takes no such input:
CLIENT validation (an `id-kp-clientAuth` profile), CRLs (the profile leaves revocation to the
caller), a `max_chain_depth` (the profile fixes six intermediates), cases without an expected
peer name (the profile needs a reference identifier), and an `extended_key_usage` or
`key_usage` other than the profile's own `id-kp-serverAuth` and `digitalSignature`.

Also left out, by limbo's own feature flags: `denial-of-service` (limbo's verdict is an
implementation's work budget, and its descriptions call the name-constraint cases technically
valid; the specification states no budget, and its path search over limbo's 100 same-subject
intermediates does not finish), every `pedantic-*` feature, and `rfc5280-incompatible-with-webpki`
(limbo's conflicting pair, whose WebPKI side is kept). Each file's header lists every left-out
reason with its count over the whole source, as `# left out: REASON: N` lines, and the runner
prints them on every run.

The runner's `scopeList` names the kept cases whose limbo verdict the specification doesn't
share, by class; see `X509OfficialVectors.lean`.

Sampling. A committed file holds the first case of each kind (limbo's namespace and group,
verdict, features and peer-name kind), every line of at most SAMPLE_LINE_BYTES characters, and
the first others up to SAMPLE_LONG_BYTES per output file; --full writes the rest to one file in
../vectors-full/, which git ignores. Only committed files are split to stay under 1 MiB.

Run with an isolated Homebrew Python, from any directory:
  /opt/homebrew/bin/python3 -I libs/x509/lean/vectors-official/official.py <download directory> [--full]
"""

import base64
import hashlib
import ipaddress
import json
import re
import sys
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
MAX_FILE_BYTES = 900_000
SAMPLE_LINE_BYTES = 300
SAMPLE_LONG_BYTES = 100_000
LIMBO_COMMIT = "057ae7ed6a94b28d9dba07a223dc2ce1ec870a5c"
NULL_TIME = "20261207000000"
REL = "x509-limbo/limbo.json"

SOURCES = {
    "x509-limbo/limbo.json": "56799cefd65fc9e0bdb9cb0f97fce6734533b45df3de4fc17fdc7b7b79654fca",
}

PEM = re.compile(r"-----BEGIN CERTIFICATE-----\s*(.*?)\s*-----END CERTIFICATE-----", re.S)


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
            if where == HERE and cur and size + len(line) + 1 > MAX_FILE_BYTES:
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


def der(pem):
    blocks = PEM.findall(pem)
    if len(blocks) != 1:
        raise ValueError(f"expected one certificate, found {len(blocks)}")
    return base64.b64decode("".join(blocks[0].split()), validate=True).hex()


def ders(pems):
    return ",".join(der(p) for p in pems) or "-"


def time_field(t):
    if t is None:
        return NULL_TIME
    return datetime.fromisoformat(t).astimezone(timezone.utc).strftime("%Y%m%d%H%M%S")


def peer_field(name):
    if name["kind"] == "DNS":
        return "dns=" + (name["value"].encode("ascii").hex() or "-")
    if name["kind"] == "IP":
        return "ip=" + ipaddress.ip_address(name["value"]).packed.hex()
    raise ValueError(f"unknown peer name kind {name['kind']}")


def skip_reason(t):
    if t["validation_kind"] != "SERVER":
        return "CLIENT validation"
    if t.get("crls"):
        return "CRLs"
    if t.get("max_chain_depth") is not None:
        return "max_chain_depth"
    if not t.get("expected_peer_name"):
        return "no expected peer name"
    if (t.get("extended_key_usage") or []) not in ([], ["serverAuth"]):
        return "extended_key_usage other than serverAuth"
    if (t.get("key_usage") or []) not in ([], ["digitalSignature"]):
        return "key_usage other than digitalSignature"
    if t.get("signature_algorithms"):
        return "signature_algorithms"
    for f in t.get("features") or []:
        if f in ("denial-of-service", "rfc5280-incompatible-with-webpki") or f.startswith("pedantic-"):
            return f"feature {f}"
    return None


def main():
    args = [a for a in sys.argv[1:] if a != "--full"]
    if len(args) != 1:
        sys.exit(__doc__)
    path = Path(args[0]).resolve() / REL
    got = hashlib.sha256(path.read_bytes()).hexdigest()
    if SOURCES.get(REL) != got:
        sys.exit(f'official: the source is missing from SOURCES or differs:\n    "{REL}": "{got}",')
    w, counts, cases = Writer("--full" in sys.argv), {}, []
    for t in json.loads(path.read_text())["testcases"]:
        reason = skip_reason(t)
        if reason:
            count(counts, f"left out: {reason}")
            continue
        result = {"SUCCESS": "ok", "FAILURE": "refuse"}[t["expected_result"]]
        if not re.fullmatch(r"[A-Za-z0-9_.:-]+", t["id"]):
            raise ValueError(f"unexpected id {t['id']}")
        line = " ".join([
            "server", f"id={t['id']}", f"ee={der(t['peer_certificate'])}",
            f"inter={ders(t['untrusted_intermediates'])}", f"anchors={ders(t['trusted_certs'])}",
            peer_field(t["expected_peer_name"]), f"time={time_field(t['validation_time'])}",
            f"result={result}"])
        parts = t["id"].split("::")
        kind = (parts[0], parts[1] if len(parts) > 2 else "", result,
                tuple(sorted(t.get("features") or [])), t["expected_peer_name"]["kind"])
        cases.append((kind, line))
        count(counts, f"kept: {parts[0]} {t['expected_result']}")
    left = [f"left out: {k[len('left out: '):]}: {n}" for k, n in sorted(counts.items()) if k.startswith("left out: ")]
    w.emit("limbo-server", [f"C2SP x509-limbo {LIMBO_COMMIT} {REL}"] + left, cases)
    w.flush()
    for k, n in sorted(counts.items()):
        print(f"source {k}: {n}")
    for p, n in sorted(w.files.items()):
        print(f'("{p.parent.name}", "{p.name}", {n}),')


if __name__ == "__main__":
    main()
