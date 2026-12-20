"""Writes the state-guards, state-cbt and params lines of parity/vectors.txt to standard output.

Run from the package directory: python3 -I parity/state.py > state.txt

The state vectors are the path_state fuzz corpus's inputs under 1024 octets, the state files of
tests/vectors, the cases in this file, and files built from SHAKE-256 of a label. The fuzz target
reads the first octet as the file: even for a guard file, odd for a timeout file. The params
vectors are the params lines of tests/vectors/congestion_params.txt, every parameter that file
names at each of a set of values across the ranges, each parameter alone one below and one above
its default where that fits an `i32`, and pair lists built from SHAKE-256 of a label; each asks
for every parameter the file names, then names the client doesn't read.
AnonRpcTor/Parity/State.lean documents the kinds.
"""

import hashlib
import pathlib

CRATE = pathlib.Path(__file__).resolve().parents[2]
CORPUS = CRATE / "fuzz" / "corpus" / "path_state"
VECTORS = CRATE / "tests" / "vectors"
CORPUS_BYTES_MAX = 1024
BUILT = 120
GUARDS = b"anon-rpc-tor-guards 1\n"
CBT = b"anon-rpc-tor-cbt 1\n"
STATE_BYTES_MAX = 131072
VALUES = [
    -(2**31), -1, 0, 1, 2, 30, 31, 99, 100, 254, 255, 256, 999, 1000, 1001, 10000, 10001,
    32767, 32768, 2**31 - 1,
]


def shake(label, n):
    return hashlib.shake_256(label.encode()).digest(n)


def ids(index):
    seed = shake(f"state ids {index}", 52)
    return seed[:32].hex() + " " + seed[32:].hex()


def g_line(index, rest="1765000000 - - 192.0.2.1:9001 -"):
    return f"g {ids(index)} {rest}\n".encode()


def c_line(index):
    return f"c {ids(index)}\n".encode()


V6 = "20010db8000000000000000000000001"

GUARD_CASES = [
    b"", b"\n", GUARDS[:-1], GUARDS, GUARDS + b"\n", b"anon-rpc-tor-guards 2\n",
    GUARDS + g_line(0), GUARDS + g_line(0)[:-1],
    GUARDS + g_line(0, "0 0 0 0.0.0.0:0 -"),
    GUARDS + g_line(0, "01 - - 192.0.2.1:9001 -"),
    GUARDS + g_line(0, "18446744073709551615 18446744073709551615 - 192.0.2.1:9001 -"),
    GUARDS + g_line(0, "18446744073709551616 - - 192.0.2.1:9001 -"),
    GUARDS + g_line(0, "1 - - 192.0.2.256:9001 -"),
    GUARDS + g_line(0, "1 - - 192.0.2.1:65535 -"),
    GUARDS + g_line(0, "1 - - 192.0.2.1:65536 -"),
    GUARDS + g_line(0, "1 - - 192.0.2.1 -"),
    GUARDS + g_line(0, "1 - - 192.0.2:9001 -"),
    GUARDS + g_line(0, "1 - - 192.0.2.1.5:9001 -"),
    GUARDS + g_line(0, "1 - - 192.0.2.1: -"),
    GUARDS + g_line(0, "1 - - 192.0..1:9001 -"),
    GUARDS + g_line(0, f"1 - - 192.0.2.1:9001 {V6}:443"),
    GUARDS + g_line(0, f"1 - - 192.0.2.1:9001 {V6.upper()}:443"),
    GUARDS + g_line(0, f"1 - - 192.0.2.1:9001 {V6[:-1]}:443"),
    GUARDS + g_line(0, f"1 - - 192.0.2.1:9001 {V6}443"),
    GUARDS + g_line(0, f"1 - - 192.0.2.1:9001 {V6}:"),
    GUARDS + g_line(0, "1 - - 192.0.2.1:9001 - extra"),
    GUARDS + g_line(0, "1 - - 192.0.2.1:9001"),
    GUARDS + g_line(0, "1 -- - 192.0.2.1:9001 -"),
    GUARDS + g_line(0, "1  - 192.0.2.1:9001 -"),
    GUARDS + g_line(0).upper(),
    GUARDS + g_line(0) + c_line(0),
    GUARDS + g_line(0) + g_line(1) + c_line(1) + c_line(0),
    GUARDS + g_line(0) + c_line(1),
    GUARDS + g_line(0) + c_line(0) + c_line(0),
    GUARDS + g_line(0) + c_line(0) + g_line(1),
    GUARDS + c_line(0),
    GUARDS + g_line(0) + b"c " + ids(0).encode() + b" x\n",
    GUARDS + g_line(0) + b"x " + ids(0).encode() + b"\n",
    GUARDS + g_line(0) + g_line(0),
    GUARDS + g_line(0) + f"g {ids(0)[:65]}{ids(1)[65:]} 1 - - 192.0.2.1:9001 -\n".encode(),
    GUARDS + g_line(0) + f"g {ids(1)[:65]}{ids(0)[65:]} 1 - - 192.0.2.1:9001 -\n".encode(),
    GUARDS + g_line(0) + g_line(0) + b"bad\n",
    GUARDS + b"\n" * 512,
    GUARDS + b"\n" * 513,
    GUARDS + b"".join(g_line(i) for i in range(256)),
    GUARDS + b"".join(g_line(i) for i in range(256)) + b"".join(c_line(i) for i in range(256)),
    GUARDS + b"".join(g_line(i) for i in range(257)),
    GUARDS + b"\n" * (STATE_BYTES_MAX - len(GUARDS)),
    GUARDS + b"\n" * (STATE_BYTES_MAX - len(GUARDS) + 1),
]

CBT_CASES = [
    b"", b"\n", CBT[:-1], CBT, CBT + b"\n", CBT + b"t 0\n", CBT + b"t 00\n", CBT + b"t 01\n",
    CBT + b"t 4294967295\n", CBT + b"t 4294967296\n", CBT + b"t 18446744073709551616\n",
    CBT + b"t\n", CBT + b"t \n", CBT + b"t  1\n", CBT + b"T 1\n", CBT + b"t 1 \n",
    CBT + b"t -1\n", CBT + b"t +1\n", CBT + b"t 1\nt 2", CBT + b"t 1\n\n",
    CBT + b"".join(f"t {i}\n".encode() for i in range(1000)),
    CBT + b"".join(f"t {i}\n".encode() for i in range(1001)),
]


def built_guards(index):
    seed = shake(f"state-guards {index}", 64)
    count = seed[0] % 5
    lines = [GUARDS[:-1]]
    for g in range(count):
        added = int.from_bytes(seed[8 + g : 12 + g], "big")
        conf = "-" if seed[20 + g] % 2 else str(added + seed[24 + g])
        unl = "-" if seed[28 + g] % 3 else str(seed[32 + g])
        v4 = ".".join(str(x) for x in seed[36 + g : 40 + g]) + f":{seed[40 + g] * 251}"
        v6 = "-" if seed[44 + g] % 2 else shake(f"v6 {index} {g}", 16).hex() + f":{seed[45 + g]}"
        lines.append(f"g {ids(index * 8 + g)} {added} {conf} {unl} {v4} {v6}".encode())
    for g in range(count):
        if seed[50 + g] % 2:
            lines.append(f"c {ids(index * 8 + g)}".encode())
    text = b"\n".join(lines) + b"\n"
    mutation = seed[60] % 6
    if mutation == 0 and len(text) > 1:
        cut = seed[61] * 256 + seed[62]
        text = text[: cut % len(text)]
    elif mutation == 1:
        at = (seed[61] * 256 + seed[62]) % len(text)
        text = text[:at] + bytes([seed[63]]) + text[at + 1 :]
    return text


def built_cbt(index):
    seed = shake(f"state-cbt {index}", 128)
    count = seed[0] % 12
    lines = [CBT[:-1]] + [
        f"t {int.from_bytes(seed[4 + 4 * i : 8 + 4 * i], 'big') >> (seed[1] % 32)}".encode()
        for i in range(count)
    ]
    text = b"\n".join(lines) + b"\n"
    if seed[2] % 5 == 0 and len(text) > 1:
        text = text[: seed[3] % len(text)]
    return text


def state_lines():
    out = []
    for path in sorted(CORPUS.iterdir()):
        data = path.read_bytes()
        if not data or len(data) >= CORPUS_BYTES_MAX:
            continue
        kind = "state-guards" if data[0] % 2 == 0 else "state-cbt"
        out.append(f"{kind} {data[1:].hex()}")
    out.append(f"state-guards {(VECTORS / 'path_guards.state').read_bytes().hex()}")
    out.append(f"state-cbt {(VECTORS / 'path_cbt.state').read_bytes().hex()}")
    out += [f"state-guards {case.hex()}" for case in GUARD_CASES]
    out += [f"state-cbt {case.hex()}" for case in CBT_CASES]
    out += [f"state-guards {built_guards(i).hex()}" for i in range(BUILT)]
    out += [f"state-cbt {built_cbt(i).hex()}" for i in range(BUILT)]
    return out


def params_lines():
    text = (VECTORS / "congestion_params.txt").read_text().splitlines()
    defaults = next(line for line in text if line.startswith("defaults "))
    names = [pair.split("=")[0] for pair in defaults.split()[1:]]
    ask = ",".join(names + ["bogus", "CC_ALG", "circwindow2"])
    out = []

    def add(pairs):
        out.append(f"params {','.join(pairs) or '-'} {ask}")

    for line in text:
        if line.startswith("line "):
            add(line[len("line ") :].split(" => ")[0].split())
    add([])
    for value in VALUES:
        add([f"{name}={value}" for name in names])
    for pair in defaults.split()[1:]:
        name, value = pair.split("=")
        for near in (int(value) - 1, int(value) + 1):
            if -(2**31) <= near < 2**31:
                add([f"{name}={near}"])
    add([f"{names[0]}=0"] * 1024)
    add([f"{names[0]}=0"] * 1025)
    add(["unknown=1"] * 1023 + [f"{names[1]}=5"])
    for index in range(BUILT):
        seed = shake(f"params {index}", 96)
        pairs = []
        for k in range(seed[0] % 16):
            name = names[seed[1 + k] % len(names)] if seed[20 + k] % 4 else f"x{seed[1 + k]}"
            value = int.from_bytes(seed[40 + 3 * k : 43 + 3 * k], "big") - 2**23
            pairs.append(f"{name}={value}")
        add(pairs)
    return out


def main():
    for line in state_lines() + params_lines():
        print(line)


main()
