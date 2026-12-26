"""Writes dos.txt: x509-limbo's denial-of-service cases as server vector lines.

Usage: python3 generate.py <x509-limbo checkout>

Each case becomes `server id=… ee=… inter=… anchors=… dns=… time=… result=…`, the line
format of lean/vectors, with time 20261207000000 where limbo gives none. The cases stay out of
lean/vectors because the specification's path search has no bound on total work, so its runner
doesn't finish them; tests/kat.rs runs them against a time limit instead.
"""

import base64
import hashlib
import json
import re
import sys
from datetime import datetime, timezone
from pathlib import Path

LIMBO_COMMIT = "057ae7ed6a94b28d9dba07a223dc2ce1ec870a5c"
LIMBO_SHA256 = "56799cef"
NULL_TIME = "20261207000000"
PEM = re.compile(r"-----BEGIN CERTIFICATE-----(.*?)-----END CERTIFICATE-----", re.S)


def der(pem):
    (block,) = PEM.findall(pem)
    return base64.b64decode("".join(block.split()), validate=True).hex()


def ders(pems):
    return ",".join(der(p) for p in pems) or "-"


def main():
    path = Path(sys.argv[1]) / "limbo.json"
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    if not digest.startswith(LIMBO_SHA256):
        sys.exit(f"generate: limbo.json is {digest}, want {LIMBO_SHA256}...")
    lines = [f"# x509-limbo {LIMBO_COMMIT} limbo.json, feature denial-of-service (Apache-2.0)"]
    for t in json.loads(path.read_text())["testcases"]:
        if "denial-of-service" not in (t.get("features") or []):
            continue
        assert t["validation_kind"] == "SERVER" and t["expected_peer_name"]["kind"] == "DNS"
        time = t["validation_time"]
        time = NULL_TIME if time is None else datetime.fromisoformat(time).astimezone(
            timezone.utc).strftime("%Y%m%d%H%M%S")
        result = {"SUCCESS": "ok", "FAILURE": "refuse"}[t["expected_result"]]
        lines.append(" ".join([
            "server", f"id={t['id']}", f"ee={der(t['peer_certificate'])}",
            f"inter={ders(t['untrusted_intermediates'])}", f"anchors={ders(t['trusted_certs'])}",
            "dns=" + t["expected_peer_name"]["value"].encode("ascii").hex(),
            f"time={time}", f"result={result}"]))
    Path(__file__).with_name("dos.txt").write_text("\n".join(lines) + "\n")
    print(f"generate: {len(lines) - 1} cases")


if __name__ == "__main__":
    main()
