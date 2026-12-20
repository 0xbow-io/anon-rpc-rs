"""Writes the tor1-* lines of parity/vectors.txt to standard output.

Usage: python3 -I parity/tor1.py ../tests/vectors/cell_crypt.txt > tor1.txt

The first line is tor's tor1 vector (tests/vectors/cell_crypt.txt): three layers and 51 DATA cells
sent to the third hop, each carrying the next 498 octets of SHAKE-256(seed). The other lines use
layers and bodies drawn from SHAKE-256 of a label, so they are reproducible without a source:

  tor1-send hop=K layers=M,M,... bodies=B,B,...
      the client encrypts each body for hop K (from 0) in turn.
  tor1-reply hop=K relays=M,... client=M,... bodies=B,B,...
      the relay at hop K originates each body toward the client, the relays before it add their
      layers, and a client holding `client` decrypts it. A client whose material differs from
      the relays' in one hop's backward digest seed decrypts the body but must not recognize it.
      A relay seals and encrypts a backward cell with its backward digest and key, so the Rust
      runner plays the relays with `ClientCrypt` over materials whose halves are swapped.
  tor1-recv layers=M,... cells=C,C,...
      the client decrypts each cell in turn.
  tor1-through layers=M,... bodies=B,B,...
      the client adds every layer's forward encryption to each body in turn and seals none, as
      it does for a cell an onion service's virtual hop has already sealed.

M is a layer's 92 octets of key material (Df | Db | Kf | Kb | nonce), B a 509-octet relay cell
body and C a 509-octet encrypted cell, all in hexadecimal.
"""

import hashlib
import sys

BODY_LEN = 509
MATERIAL_LEN = 92


def shake(label, n):
    return hashlib.shake_256(label.encode()).digest(n)


def data_body(stream_id, data):
    header = bytes([2, 0, 0, stream_id >> 8, stream_id & 0xFF, 0, 0, 0, 0,
                    len(data) >> 8, len(data) & 0xFF])
    body = header + data
    return body + bytes(BODY_LEN - len(body))


def hexes(items):
    return ",".join(item.hex() for item in items)


def tor_vector(path):
    layers, seed = [], None
    for line in open(path, encoding="ascii"):
        if line.startswith("#") or not line.strip():
            continue
        kind, rest = line.split(" ", 1)
        value = rest.strip().rsplit("=", 1)[1]
        if kind == "layer":
            layers.append(bytes.fromhex(value))
        elif kind == "seed":
            seed = bytes.fromhex(value)
    stream = hashlib.shake_256(seed).digest(498 * 51)
    bodies = [data_body(1, stream[498 * i:498 * (i + 1)]) for i in range(51)]
    return f"tor1-send hop=2 layers={hexes(layers)} bodies={hexes(bodies)}"


def materials(label, hops):
    return [shake(f"{label} layer {i}", MATERIAL_LEN) for i in range(hops)]


def bodies(label, count):
    out = []
    for i in range(count):
        size = shake(f"{label} size {i}", 2)
        length = int.from_bytes(size, "big") % (BODY_LEN - 11 + 1)
        out.append(data_body(1 + i, shake(f"{label} data {i}", length)))
    return out


def main():
    lines = [tor_vector(sys.argv[1])]
    for hops in (1, 2, 3):
        for hop in range(hops):
            label = f"send {hops} {hop}"
            lines.append(f"tor1-send hop={hop} layers={hexes(materials(label, hops))} "
                         f"bodies={hexes(bodies(label, 3))}")
    for hops in (1, 2, 3):
        for hop in range(hops):
            label = f"reply {hops} {hop}"
            relays = materials(label, hops)
            lines.append(f"tor1-reply hop={hop} relays={hexes(relays)} client={hexes(relays)} "
                         f"bodies={hexes(bodies(label, 3))}")
    for hop in range(3):
        label = f"reply wrong seed {hop}"
        relays = materials(label, 3)
        client = list(relays)
        seed = bytearray(client[hop])
        seed[20] ^= 1
        client[hop] = bytes(seed)
        lines.append(f"tor1-reply hop={hop} relays={hexes(relays)} client={hexes(client)} "
                     f"bodies={hexes(bodies(label, 2))}")
    for hops in (1, 3):
        label = f"recv {hops}"
        cells = [shake(f"{label} cell {i}", BODY_LEN) for i in range(3)]
        lines.append(f"tor1-recv layers={hexes(materials(label, hops))} cells={hexes(cells)}")
    for hops in (1, 2, 3):
        label = f"through {hops}"
        lines.append(f"tor1-through layers={hexes(materials(label, hops))} "
                     f"bodies={hexes(bodies(label, 3))}")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
