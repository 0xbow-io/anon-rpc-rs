#!/usr/bin/env python3
"""Builds one fixture set from extracted CollecTor archives.

Usage (run isolated, on archives extracted into their own directory):

    python3 -I trim-collector.py <extracted> <YYYY-MM> <consensus stamp> <output>

<extracted> holds microdescs-<YYYY-MM>/ from
https://collector.torproject.org/archive/relay-descriptors/microdescs/microdescs-<YYYY-MM>.tar.xz
and certs/ from https://collector.torproject.org/archive/relay-descriptors/certs.tar.xz.
The consensus stamp names one consensus, such as 2026-09-15-12-00-00.

The script writes three files with the @type annotations removed: the consensus, the
certificate of each signing key that signed it and was valid at its valid-after time, and
the microdescriptors whose digests the consensus lists, in consensus order. It finds each
microdescriptor by the SHA-256 of its text, since the archive names files differently
across months.
"""

import base64
import hashlib
import os
import sys


def strip_annotations(data):
    lines = data.split(b"\n")
    while lines and lines[0].startswith(b"@"):
        lines.pop(0)
    return b"\n".join(lines)


def micro_index(root):
    index = {}
    for dirpath, _, files in os.walk(root):
        for name in files:
            path = os.path.join(dirpath, name)
            body = strip_annotations(open(path, "rb").read())
            index[hashlib.sha256(body).hexdigest()] = path
    return index


def consensus_digests(text):
    for line in text.split(b"\n"):
        if line.startswith(b"m "):
            encoded = line.split()[1]
            padded = encoded + b"=" * (-len(encoded) % 4)
            yield base64.b64decode(padded).hex()


def signer_ids(text):
    ids = set()
    for line in text.split(b"\n"):
        if line.startswith(b"directory-signature "):
            parts = line.split()
            ids.add((parts[-2].decode(), parts[-1].decode()))
    return ids


def field(text, keyword):
    for line in text.split(b"\n"):
        if line.startswith(keyword + b" "):
            return line[len(keyword) + 1:].decode()
    return None


def signing_key_digest(cert):
    start = cert.index(b"dir-signing-key\n") + len(b"dir-signing-key\n")
    end = cert.index(b"-----END RSA PUBLIC KEY-----", start)
    body = cert[start:end].split(b"\n", 1)[1]
    der = base64.b64decode(b"".join(body.split()))
    return hashlib.sha1(der).hexdigest().upper()


def certs_for(root, signers, valid_after):
    chosen = []
    for identity, digest in sorted(signers):
        for name in sorted(os.listdir(root)):
            if not name.startswith(identity):
                continue
            cert = strip_annotations(open(os.path.join(root, name), "rb").read())
            if signing_key_digest(cert) != digest.upper():
                continue
            published = field(cert, b"dir-key-published")
            expires = field(cert, b"dir-key-expires")
            if published <= valid_after < expires:
                chosen.append(cert)
                break
    return chosen


def main():
    root, month, stamp, out = sys.argv[1:5]
    day = stamp.split("-")[2]
    path = os.path.join(root, f"microdescs-{month}", "consensus-microdesc", day, f"{stamp}-consensus-microdesc")
    consensus = strip_annotations(open(path, "rb").read())
    valid_after = field(consensus, b"valid-after")
    index = micro_index(os.path.join(root, f"microdescs-{month}", "micro"))
    mds = []
    missing = 0
    for digest in consensus_digests(consensus):
        found = index.get(digest)
        if found is None:
            missing += 1
            continue
        body = strip_annotations(open(found, "rb").read())
        if hashlib.sha256(body).hexdigest() != digest:
            sys.exit(f"digest mismatch for {digest}")
        mds.append(body)
    certs = certs_for(os.path.join(root, "certs"), signer_ids(consensus), valid_after)
    os.makedirs(out, exist_ok=True)
    files = {
        "consensus-microdesc": consensus,
        "authority-certs": b"".join(certs),
        "microdescs": b"".join(mds),
    }
    for name, data in files.items():
        open(os.path.join(out, name), "wb").write(data)
    print(f"{stamp}: valid-after {valid_after}, {len(mds)} microdescriptors, {missing} missing, {len(certs)} certs")


main()
