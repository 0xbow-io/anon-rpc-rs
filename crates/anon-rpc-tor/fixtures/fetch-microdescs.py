#!/usr/bin/env python3
"""Fetches the microdescriptors a saved consensus names from one directory authority.

Usage (run isolated):

    python3 -I fetch-microdescs.py <consensus-microdesc> <authority ip:port> <output>

The digests are the consensus `m` lines, which carry base64 without padding. The authority
serves them from /tor/micro/d/<digest>-<digest>... over plain HTTP. The script asks for
REQUEST_DIGESTS at a time, in consensus order, and writes the bodies one after another.
"""

import sys
import urllib.request

REQUEST_DIGESTS = 92


def digests(consensus):
    for line in open(consensus, "rb"):
        if line.startswith(b"m "):
            yield line.split()[1].decode()


def main():
    consensus, authority, output = sys.argv[1:4]
    wanted = list(digests(consensus))
    with open(output, "wb") as out:
        for start in range(0, len(wanted), REQUEST_DIGESTS):
            batch = wanted[start:start + REQUEST_DIGESTS]
            url = f"http://{authority}/tor/micro/d/" + "-".join(batch)
            with urllib.request.urlopen(url, timeout=60) as response:
                out.write(response.read())
    print(f"{len(wanted)} digests requested")


main()
