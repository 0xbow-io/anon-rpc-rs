#!/usr/bin/env python3
"""Rewrites the RFC 8448 trace files from the RFC's text.

Usage: python3 -I extract.py <rfc8448.txt>

Each "{client}" or "{server}" step of sections 3 to 7 becomes one line: the step's action, the
side, and its fields as hex. Steps that only say "(same as ...)" carry no values and are left out.
The RFC text is rfc-editor.org's rfc8448.txt; its SHA-256 is checked so a different text fails
loudly instead of silently changing the vectors.
"""

import hashlib
import pathlib
import re
import sys

RFC_SHA256 = "6564d1376d1ec744fc7a9993da15ebc1b9be361908b166091f47ef605c537fba"

SECTIONS = [
    ("3", "Simple 1-RTT Handshake", "sec3-simple-1rtt.txt"),
    ("4", "Resumed 0-RTT Handshake", "sec4-resumed-0rtt.txt"),
    ("5", "HelloRetryRequest", "sec5-hello-retry-request.txt"),
    ("6", "Client Authentication", "sec6-client-authentication.txt"),
    ("7", "Compatibility Mode", "sec7-compatibility-mode.txt"),
]

FIELD_NAMES = {
    "private key": "private",
    "public key": "public",
    "payload": "payload",
    "complete record": "record",
    "salt": "salt",
    "IKM": "ikm",
    "secret": "secret",
    "PRK": "prk",
    "hash": "hash",
    "info": "info",
    "expanded": "expanded",
    "key info": "key_info",
    "key expanded": "key",
    "iv info": "iv_info",
    "iv expanded": "iv",
    "finished": "finished",
    "ClientHello prefix": "prefix",
    "binder hash": "binder_hash",
}

MESSAGES = {
    "ClientHello", "ServerHello", "EncryptedExtensions", "Certificate", "CertificateVerify",
    "CertificateRequest", "Finished", "NewSessionTicket", "EndOfEarlyData",
}


def body_lines(text):
    """The text without page breaks, page footers and page headers."""
    out = []
    for line in text.split("\n"):
        line = line.replace("\f", "")
        if line.startswith("Thomson ") or line.startswith("RFC 8448 "):
            continue
        out.append(line)
    return out


def section_lines(lines, number, title):
    start = None
    for i, line in enumerate(lines):
        if line.startswith(f"{number}.  {title}"):
            start = i + 1
        elif start is not None and re.match(r"^\d+\.  ", line):
            return lines[start:i]
    raise SystemExit(f"section {number} not found")


def action_of(desc):
    """(action, attributes) for a step description, or None for an unknown step."""
    m = re.match(r'create an ephemeral (x25519|P-256) key pair', desc)
    if m:
        return "keypair", {"group": {"x25519": "x25519", "P-256": "secp256r1"}[m.group(1)]}
    m = re.match(r'construct an? (\w+) handshake message', desc)
    if m:
        return "construct", {"message": m.group(1)}
    m = re.match(r'send (handshake|alert|application_data|change_cipher_spec) record', desc)
    if m:
        return "record", {"content": m.group(1)}
    m = re.match(r'extract secret "(\w+)"', desc)
    if m:
        return "extract", {"label": m.group(1)}
    m = re.match(r'derive secret (?:for (?:handshake|master) )?"([^"]+)"', desc)
    if m:
        return "derive", {"label": m.group(1).replace(" ", "_")}
    m = re.match(r'derive (write|read) traffic keys for (handshake|application|early application)'
                 r' data', desc)
    if m:
        return "keys", {"direction": m.group(1), "purpose": m.group(2).split()[0]}
    if desc.startswith('calculate finished "tls13 finished"'):
        return "finished", {}
    if desc.startswith("calculate PSK binder"):
        return "binder", {}
    if desc.startswith('generate resumption secret "tls13 resumption"'):
        return "resumption", {}
    return None


def parse_steps(lines):
    steps = []
    i = 0
    while i < len(lines):
        m = re.match(r"^   \{(client|server)\}  (.*)$", lines[i])
        if not m:
            i += 1
            continue
        side, desc = m.group(1), m.group(2)
        i += 1
        while i < len(lines) and re.match(r"^      \S", lines[i]) and ":" not in lines[i]:
            desc += " " + lines[i].strip()
            i += 1
        fields = []
        while i < len(lines) and not re.match(r"^   \{", lines[i]) and not re.match(r"^\d", lines[i]):
            fm = re.match(r"^      ([A-Za-z][A-Za-z ]*?)(?: \((\d+) octets\))?:  ?(.*)$", lines[i])
            if fm:
                name, count, rest = fm.group(1), fm.group(2), fm.group(3)
                value = rest.strip()
                i += 1
                while True:
                    j = i
                    while j < len(lines) and lines[j].strip() == "":
                        j += 1
                    if j < len(lines) and re.match(r"^         [0-9a-f]{2}( |$)", lines[j]):
                        value += " " + lines[j].strip()
                        i = j + 1
                    else:
                        break
                fields.append((name, count, value))
            else:
                i += 1
        steps.append((side, desc, fields))
    return steps


def hex_value(name, count, value):
    if value == "(empty)":
        assert count == "0", (name, count)
        return ""
    if value == "0 (all zero octets)":
        return "0"
    digits = value.replace(" ", "")
    assert re.fullmatch(r"[0-9a-f]*", digits), (name, value)
    assert len(digits) == 2 * int(count), (name, count, len(digits))
    return digits


def render(steps):
    out = []
    for side, desc, fields in steps:
        action = action_of(desc)
        if action is None:
            raise SystemExit(f"unknown step: {desc!r}")
        if not fields:
            if "(same as" not in desc:
                raise SystemExit(f"step without values: {desc!r}")
            continue
        name, attrs = action
        parts = [name, f"side={side}"] + [f"{k}={v}" for k, v in attrs.items()]
        for fname, count, value in fields:
            if name == "construct" and fname in MESSAGES:
                key = "msg"
            elif fname in FIELD_NAMES:
                key = FIELD_NAMES[fname]
            else:
                raise SystemExit(f"unknown field {fname!r} in {desc!r}")
            parts.append(f"{key}={hex_value(fname, count, value)}")
        out.append(" ".join(parts))
    return out


def main():
    src = pathlib.Path(sys.argv[1]).read_bytes()
    digest = hashlib.sha256(src).hexdigest()
    if digest != RFC_SHA256:
        raise SystemExit(f"rfc8448.txt has SHA-256 {digest}, expected {RFC_SHA256}")
    lines = body_lines(src.decode("ascii"))
    here = pathlib.Path(__file__).resolve().parent
    for number, title, name in SECTIONS:
        steps = parse_steps(section_lines(lines, number, title))
        body = render(steps)
        header = [
            f"# RFC 8448 section {number}, {title}: every step with values, in the RFC's order.",
            f"# Extracted by extract.py from rfc-editor.org's rfc8448.txt (SHA-256 {RFC_SHA256}).",
        ]
        (here / name).write_text("\n".join(header + body) + "\n")


if __name__ == "__main__":
    main()
