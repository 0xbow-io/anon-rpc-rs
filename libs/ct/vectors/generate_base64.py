#!/usr/bin/env python3
"""Writes base64.txt: known answers for ct-base64's encodes and decodes in its three alphabets,
computed with Python's own base64 module, which shares no code with the crate. Python's decoder
is lenient (it accepts non-zero bits past the last byte), so a text counts as valid only when it
is in the alphabet and re-encoding what Python decodes gives the text back: RFC 4648's canonical
encoding, section 3.5.

Each line is `op alphabet args expected`; byte strings are written as hex ("-" for empty), so
any byte, a space or a non-ASCII one included, can be an input:
  enc  A IN OUT       encode of bytes IN in alphabet A (S standard padded, U URL-safe
                      unpadded, N standard unpadded): the text OUT, as hex
  dec  A IN OUT       decode of text IN: the bytes OUT, or "bad"
  opt  S IN OUT       decode of text IN in the standard alphabet with padding optional, as
                      Tor's directory documents carry it: the bytes of the text's padded or
                      unpadded canonical encoding, or "bad" when it is neither
Inputs are edge cases and a fixed pseudo-random sample (seed 1), so the file is reproducible:
`python3 generate_base64.py > base64.txt`.
"""
import base64
import binascii
import random

STANDARD = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
URL = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"


def h(data):
    return data.hex() or "-"


def encode(data, alphabet):
    if alphabet == "S":
        return base64.b64encode(data)
    if alphabet == "N":
        return base64.b64encode(data).rstrip(b"=")
    return base64.urlsafe_b64encode(data).rstrip(b"=")


def decode(text, alphabet):
    if alphabet == "S":
        if any(c not in STANDARD + b"=" for c in text):
            return "bad"
        try:
            data = base64.b64decode(text, validate=True)
        except binascii.Error:
            return "bad"
    else:
        symbols = URL if alphabet == "U" else STANDARD
        if any(c not in symbols for c in text) or len(text) % 4 == 1:
            return "bad"
        padded = text.translate(bytes.maketrans(b"-_", b"+/")) + b"=" * (-len(text) % 4)
        try:
            data = base64.b64decode(padded, validate=True)
        except binascii.Error:
            return "bad"
    if encode(data, alphabet) != text:
        return "bad"
    return h(data)


def decode_padding_optional(text):
    padded = decode(text, "S")
    return padded if padded != "bad" else decode(text, "N")


def main():
    rng = random.Random(1)
    lines = []
    inputs = [bytes(range(n)) for n in range(13)]
    inputs += [bytes([0xff] * n) for n in range(1, 7)]
    inputs += [bytes([0xfb, 0xff, 0xbf]), bytes([0xf8]), bytes([0x03, 0xe0])]
    inputs += [bytes(rng.randrange(256) for _ in range(rng.randrange(1, 200))) for _ in range(40)]
    for data in inputs:
        for alphabet in "SUN":
            lines.append(f"enc {alphabet} {h(data)} {h(encode(data, alphabet))}")
    texts = [b""]
    symbols = b"AQgw+/-_=9a\x00\xff "
    frontier = [b""]
    for _ in range(3):
        frontier = [t + bytes([s]) for t in frontier for s in symbols]
        texts += frontier
    texts += [
        b"AAAAAA==", b"AAAAAAA=", b"AAAAAB==", b"AAAAAAB=", b"QUJD", b"QUJDRA==", b"QUJDRA",
        b"QUJDRB", b"QUJDRA=", b"QUJDRA===", b"=QUJD", b"QU=D", b"QUJD\n", b" QUJD", b"QUJ",
        b"QUI", b"QUJ=", b"QUI=", b"QR==", b"QQ==", b"QQ", b"QR", b"AA==AA==", b"////", b"____",
        b"-_8", b"+/8=", b"+/8", b"-_8=", b"aGk=", b"aGl=", b"aGk", b"aGl", b"A===", b"====",
        b"A", b"AAAAA",
    ]
    for data in inputs[:20]:
        for alphabet in "SU":
            texts.append(encode(data, alphabet))
    for _ in range(60):
        data = bytes(rng.randrange(256) for _ in range(rng.randrange(0, 40)))
        text = bytearray(encode(data, rng.choice("SU")))
        if text:
            text[rng.randrange(len(text))] = rng.choice(STANDARD + b"=-_ \x80")
        texts.append(bytes(text))
    texts += [
        b"fhhP23UKD4L2jehA5gopAo5b6NSoB+kZN5Q4ULv3Zww",
        b"fhhP23UKD4L2jehA5gopAo5b6NSoB+kZN5Q4ULv3Zww=",
        b"fhhP23UKD4L2jehA5gopAo5b6NSoB+kZN5Q4ULv3Zwx",
        b"fhhP23UKD4L2jehA5gopAo5b6NSoB+kZN5Q4ULv3Zwx=",
        b"fhhP23UKD4L2jehA5gopAo5b6NSoB+kZN5Q4ULv3Zww==",
        b"b54cKgML0ykRyhdIRcq1xtW19iEVsMYnGNbdY+vvcas",
        b"b54cKgML0ykRyhdIRcq1xtW19iEVsMYnGNbdY+vvcas=",
        b"b54cKgML0ykRyhdIRcq1xtW19iEVsMYnGNbdY-vvcas",
        b"qpL/LxLYVEXghU76iG3LsSI/UW7MBpIROZK0AB18560",
        b"qpL/LxLYVEXghU76iG3LsSI/UW7MBpIROZK0AB18561",
        b"AAECAwQFBgcICQoLDA0ODxAREhMUFRYXGBkaGxwdHh8gISIjJCUmJygpKissLS4vMDEyMzQ1Njc4OTo7PD0+P0BB",
    ]
    for text in texts:
        for alphabet in "SUN":
            lines.append(f"dec {alphabet} {h(text)} {decode(text, alphabet)}")
        lines.append(f"opt S {h(text)} {decode_padding_optional(text)}")
    print(f"# {len(lines)} vectors, written by generate_base64.py")
    print("\n".join(lines))


main()
