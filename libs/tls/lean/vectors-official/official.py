#!/usr/bin/env python3
"""Writes NIST ACVP-Server's TLS 1.3 key schedule set (TLS-v1.3-KDF-RFC9846) beside this script
(vectors-official/). `tls-vectors vectors-official` runs it.

Source, read from a download directory given as the only argument and checked against the
SHA-256 digest in SOURCES before anything is written: acvp-server/gen-val/json-files/
TLS-v1.3-KDF-RFC9846/internalProjection.json.

Every case is written: the 250 lines take about 300 KB, so there is no sample and no
vectors-full set.

Each line is `kdf13 key=value ...`: the case's tcId, the hash (sha256 or sha384), ACVP's running
mode (DHE, PSK or PSK-DHE), the PSK and (EC)DHE inputs, the four random strings ACVP uses as the
handshake messages (ch for ClientHello, sh for ServerHello, sf for the server Finished, cf for
the client Finished), and the eight secrets ACVP lists. ACVP's TLS 1.3 KDF (TlsKdfv13.cs) takes
Derive-Secret's transcripts as ClientHello for the early secrets, ClientHello...ServerHello for
the handshake secrets, ClientHello...server Finished for the application and exporter secrets,
and ClientHello...client Finished for the resumption secret, as RFC 9846 section 7.1 does. In
DHE mode ACVP's PSK is the all-zero string and in PSK mode its (EC)DHE value is; the script
stops otherwise, and the runner passes the unused input as absent, so section 7.1's 0-value
rule supplies it.

Run with an isolated Homebrew Python, from any directory:
  /opt/homebrew/bin/python3 -I libs/tls/lean/vectors-official/official.py <download directory>
"""

import hashlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ACVP_COMMIT = "c719d09ba78c58c8a2083f0967c23fafb2e088bc"
REL = "acvp-server/gen-val/json-files/TLS-v1.3-KDF-RFC9846/internalProjection.json"
SOURCES = {
    "acvp-server/gen-val/json-files/TLS-v1.3-KDF-RFC9846/internalProjection.json": "ebdadd55aef7fc9693173dd83bf83d0e56d02688917dbc78638c3f4590d24544",
}

HASHES = {"SHA2-256": ("sha256", 32), "SHA2-384": ("sha384", 48)}
MODES = {"DHE", "PSK", "PSK-DHE"}
OUTPUTS = [("cet", "clientEarlyTrafficSecret"), ("eem", "earlyExporterMasterSecret"),
           ("chts", "clientHandshakeTrafficSecret"), ("shts", "serverHandshakeTrafficSecret"),
           ("cats", "clientApplicationTrafficSecret"), ("sats", "serverApplicationTrafficSecret"),
           ("ems", "exporterMasterSecret"), ("rms", "resumptionMasterSecret")]
INPUTS = [("psk", "psk"), ("dhe", "dhe"), ("ch", "helloClientRandom"), ("sh", "helloServerRandom"),
          ("sf", "finishedServerRandom"), ("cf", "finishedClientRandom")]


def octets(s):
    if not s or len(s) % 2:
        raise ValueError(f"empty or odd-length octet string {s[:40]}")
    bytes.fromhex(s)
    return s.lower()


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    path = Path(sys.argv[1]).resolve() / REL
    got = hashlib.sha256(path.read_bytes()).hexdigest()
    if SOURCES.get(REL) != got:
        sys.exit(f'official: the source is missing from SOURCES or differs:\n    "{REL}": "{got}",')
    j = json.loads(path.read_text())
    lines, counts = [], {}
    for g in j["testGroups"]:
        name, length = HASHES[g["hmacAlg"]]
        mode = g["runningMode"]
        if mode not in MODES or g["testType"] != "AFT":
            raise ValueError(f"unknown group {g['tgId']}")
        for t in g["tests"]:
            if not t["testPassed"]:
                raise ValueError(f"unexpected failing case {t['tcId']}")
            unused = {"DHE": "psk", "PSK": "dhe", "PSK-DHE": None}[mode]
            if unused and bytes.fromhex(t[unused]) != bytes(length):
                raise ValueError(f"tcId {t['tcId']}: {mode} mode with a nonzero {unused}")
            fields = [f"id={t['tcId']}", f"hash={name}", f"mode={mode}"]
            fields += [f"{k}={octets(t[v])}" for k, v in INPUTS + OUTPUTS]
            lines.append("kdf13 " + " ".join(fields))
            counts[(name, mode)] = counts.get((name, mode), 0) + 1
    header = [f"NIST ACVP-Server {ACVP_COMMIT} {REL}",
              "Written by libs/tls/lean/vectors-official/official.py."]
    out = HERE / "acvp-tls13-kdf.txt"
    out.write_text("".join(f"# {h}\n" for h in header) + "".join(l + "\n" for l in lines))
    for k, n in sorted(counts.items()):
        print(f"source {k[0]} {k[1]}: {n}")
    print(f'("{out.name}", {len(lines)}),')


if __name__ == "__main__":
    main()
