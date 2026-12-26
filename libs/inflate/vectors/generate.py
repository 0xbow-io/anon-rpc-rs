#!/usr/bin/env python3
"""Writes the cases of inflate.txt, the known answers for inflate-decoder's one-shot `decompress`.
zlib-rs answers them, through the fuzz workspace's `answer` example, because the zlib this
machine's Python links is Apple's, which reports some faults under another message:

  python3 vectors/generate.py | cargo run --release --manifest-path fuzz/Cargo.toml \
    --example answer > vectors/inflate.txt

Each line of inflate.txt is one case, with byte strings as hex ("-" for empty):
  W CAP IN ok OUT REST    the stream IN, with wrapper W (z for zlib, g for gzip) and an output cap
                          of CAP bytes ("-" for none), decodes to OUT and leaves REST bytes after it
  W CAP IN err NAME       it fails with the error NAME, as inflate-decoder's `Error` names it
zlib-rs decodes each stream with room for CAP + 1 bytes: more than CAP bytes is `OutputCap`, a
stream zlib-rs hasn't ended once the input runs out is `Truncated`, and zlib's message names any
other fault. Inputs are zlib's own streams at every level, window and strategy, with flushes
between their blocks; gzip headers with each optional field; streams written bit by bit for
each fault zlib reports; every prefix of short streams; output caps around each stream's length;
and streams with flipped bits or random bits after a valid header, from a fixed seed (1), so the
file is reproducible.
"""
import random
import zlib

ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]


def h(data):
    return data.hex() or "-"


class Bits:
    """Bits written least significant first, as deflate packs them."""

    def __init__(self):
        self.bytes = bytearray()
        self.used = 0

    def put(self, value, count):
        for bit in range(count):
            if self.used % 8 == 0:
                self.bytes.append(0)
            self.bytes[-1] |= ((value >> bit) & 1) << (self.used % 8)
            self.used += 1

    def code(self, code, length):
        """A Huffman code, most significant bit first."""
        for bit in reversed(range(length)):
            self.put((code >> bit) & 1, 1)

    def align(self):
        self.used = 8 * len(self.bytes)


def canonical(lengths):
    """The canonical Huffman codes of RFC 1951 section 3.2.2, by symbol."""
    counts = [0] * 16
    for length in lengths:
        if length:
            counts[length] += 1
    code, first = 0, [0] * 16
    for bits in range(1, 16):
        code = (code + counts[bits - 1]) << 1
        first[bits] = code
    codes = []
    for length in lengths:
        if length:
            codes.append((first[length], length))
            first[length] += 1
        else:
            codes.append(None)
    return codes


FIXED_LITERALS = [8] * 144 + [9] * 112 + [7] * 24 + [8] * 8
FIXED = canonical(FIXED_LITERALS)


def fixed_symbol(bits, symbol):
    bits.code(*FIXED[symbol])


def zlib_stream(deflate, data=b""):
    return b"\x78\x01" + deflate + zlib.adler32(data).to_bytes(4, "big")


def gzip_stream(deflate, data=b""):
    trailer = zlib.crc32(data).to_bytes(4, "little") + (len(data) % 2**32).to_bytes(4, "little")
    return b"\x1f\x8b\x08\x00\x00\x00\x00\x00\x00\xff" + deflate + trailer


def fixed_block(symbols, final=True):
    """A fixed-code block of (symbol, extra bits, extra value) or symbol entries; a tuple
    ("d", code, extra bits, value) writes a five-bit distance code."""
    bits = Bits()
    bits.put(1 if final else 0, 1)
    bits.put(1, 2)
    for item in symbols:
        if isinstance(item, int):
            fixed_symbol(bits, item)
        elif item[0] == "d":
            bits.code(item[1], 5)
            bits.put(item[3], item[2])
        else:
            fixed_symbol(bits, item[0])
            bits.put(item[2], item[1])
    return bits


def dynamic_block(hlit, hdist, cl_lengths, runs, body=(), hclen=19):
    """A dynamic block: `cl_lengths` by code length symbol, `runs` the code length symbols as
    (symbol, extra bits, value), and `body` symbols written with `literal_lengths`."""
    bits = Bits()
    bits.put(0b101, 3)
    bits.put(hlit - 257, 5)
    bits.put(hdist - 1, 5)
    bits.put(hclen - 4, 4)
    for symbol in ORDER[:hclen]:
        bits.put(cl_lengths[symbol], 3)
    codes = canonical(cl_lengths)
    for symbol, extra, value in runs:
        bits.code(*codes[symbol])
        bits.put(value, extra)
    return bits


def runs_of(lengths):
    """Code length symbols that write `lengths` one by one."""
    return [(length, 0, 0) for length in lengths]


CL_ALL = [4] * 19
CL_ALL[14], CL_ALL[15], CL_ALL[17], CL_ALL[18] = 0, 0, 5, 5


def lit_dist_block(literal_lengths, distance_lengths, body):
    """A dynamic block with the given codes, then `body` as ("l", symbol) and ("d", symbol)."""
    hlit, hdist = len(literal_lengths), len(distance_lengths)
    bits = dynamic_block(hlit, hdist, CL_ALL, runs_of(literal_lengths + distance_lengths))
    literals, distances = canonical(literal_lengths), canonical(distance_lengths)
    for kind, symbol, extra, value in body:
        bits.code(*(literals if kind == "l" else distances)[symbol])
        bits.put(value, extra)
    return bits


def crafted():
    """Streams written bit by bit, each for a case zlib's verdict turns on."""
    cases = []
    abc = fixed_block([0x61, 0x62, 0x63, 256])
    cases.append(("fixed abc", zlib_stream(bytes(abc.bytes), b"abc")))
    cases.append(("fixed symbol 286", zlib_stream(bytes(fixed_block([0x61, 286]).bytes))))
    cases.append(("fixed symbol 287", zlib_stream(bytes(fixed_block([287]).bytes))))
    cases.append(("distance code 30",
                  zlib_stream(bytes(fixed_block([0x61, (257, 0, 0), ("d", 30, 0, 0)]).bytes))))
    cases.append(("distance code 31",
                  zlib_stream(bytes(fixed_block([0x61, (257, 0, 0), ("d", 31, 0, 0)]).bytes))))
    cases.append(("match before any output",
                  zlib_stream(bytes(fixed_block([(257, 0, 0), ("d", 0, 0, 0), 256]).bytes))))
    cases.append(("match one past the output",
                  zlib_stream(bytes(fixed_block([0x61, (257, 0, 0), ("d", 1, 0, 0), 256]).bytes))))
    run = fixed_block([0x61, (285, 0, 0), ("d", 0, 0, 0), 256])
    cases.append(("a run of 259", zlib_stream(bytes(run.bytes), b"a" * 259)))
    far = Bits()
    far.put(0, 1)
    far.put(0, 2)
    far.align()
    far.bytes += (32768).to_bytes(2, "little") + (0xffff ^ 32768).to_bytes(2, "little")
    window = random.Random(7)
    data = bytes(window.randrange(256) for _ in range(32768))
    far.bytes += data
    far.used = 8 * len(far.bytes)
    far.put(1, 1)
    far.put(1, 2)
    fixed_symbol(far, 257)
    far.code(29, 5)
    far.put(8191, 13)
    fixed_symbol(far, 256)
    cases.append(("distance 32768", zlib_stream(bytes(far.bytes), data + data[:3])))
    block_type = Bits()
    block_type.put(0b111, 3)
    cases.append(("block type 3", zlib_stream(bytes(block_type.bytes))))
    stored = Bits()
    stored.put(1, 3)
    stored.align()
    stored.bytes += b"\x05\x00\xfa\xfe" + b"hello"
    cases.append(("stored lengths", zlib_stream(bytes(stored.bytes))))
    empty = Bits()
    empty.put(1, 3)
    empty.align()
    empty.bytes += b"\x00\x00\xff\xff"
    cases.append(("empty stored", zlib_stream(bytes(empty.bytes))))
    cases.append(("empty stored, gzip", gzip_stream(bytes(empty.bytes))))
    cases += crafted_tables()
    return cases


def crafted_tables():
    cases = []
    literal_lengths = [9] * 256 + [1]
    lit = dynamic_block(287, 1, CL_ALL, [])
    cases.append(("287 literal codes", zlib_stream(bytes(lit.bytes))))
    dist = dynamic_block(257, 31, CL_ALL, [])
    cases.append(("31 distance codes", zlib_stream(bytes(dist.bytes))))
    incomplete = [0] * 19
    incomplete[0] = 1
    cases.append(("incomplete code length code",
                  zlib_stream(bytes(dynamic_block(257, 1, incomplete, []).bytes))))
    over = [0] * 19
    over[0], over[8], over[9] = 1, 1, 1
    cases.append(("oversubscribed code length code",
                  zlib_stream(bytes(dynamic_block(257, 1, over, []).bytes))))
    cases.append(("repeat first",
                  zlib_stream(bytes(dynamic_block(257, 1, CL_ALL, [(16, 2, 0)]).bytes))))
    too_long = runs_of([8] * 200) + [(18, 7, 127)]
    cases.append(("repeat past the end",
                  zlib_stream(bytes(dynamic_block(257, 1, CL_ALL, too_long).bytes))))
    no_end = runs_of([9] * 256 + [0] + [1])
    cases.append(("no end of block",
                  zlib_stream(bytes(dynamic_block(257, 1, CL_ALL, no_end).bytes))))
    over_lit = runs_of([1] * 3 + [0] * 253 + [1] + [1])
    cases.append(("oversubscribed literal code",
                  zlib_stream(bytes(dynamic_block(257, 1, CL_ALL, over_lit).bytes))))
    inc_lit = runs_of([1] + [0] * 255 + [2] + [1])
    cases.append(("incomplete literal code",
                  zlib_stream(bytes(dynamic_block(257, 1, CL_ALL, inc_lit).bytes))))
    over_dist = runs_of(literal_lengths + [1, 1, 1])
    cases.append(("oversubscribed distance code",
                  zlib_stream(bytes(dynamic_block(257, 3, CL_ALL, over_dist).bytes))))
    inc_dist = runs_of(literal_lengths + [1, 2])
    cases.append(("incomplete distance code",
                  zlib_stream(bytes(dynamic_block(257, 2, CL_ALL, inc_dist).bytes))))
    body = [("l", 0x7a, 0, 0), ("l", 257, 0, 0), ("d", 0, 0, 0), ("l", 256, 0, 0)]
    one_dist = lit_dist_block([9] * 256 + [2, 2], [1], body)
    cases.append(("a single one-bit distance code", zlib_stream(bytes(one_dist.bytes), b"zzzz")))
    unused = lit_dist_block([9] * 256 + [2, 2], [1], [("l", 0x7a, 0, 0), ("l", 257, 0, 0)])
    unused.put(1, 1)
    cases.append(("the unused one-bit distance code", zlib_stream(bytes(unused.bytes))))
    no_dist = lit_dist_block([9] * 256 + [1], [0], [("l", 0x7a, 0, 0), ("l", 256, 0, 0)])
    cases.append(("no distance codes", zlib_stream(bytes(no_dist.bytes), b"z")))
    no_dist_used = lit_dist_block([9] * 256 + [2, 2], [0], [("l", 0x7a, 0, 0), ("l", 257, 0, 0)])
    no_dist_used.put(0, 1)
    cases.append(("a match with no distance codes", zlib_stream(bytes(no_dist_used.bytes))))
    only_end = lit_dist_block([0] * 256 + [1], [0], [("l", 256, 0, 0)])
    cases.append(("a code of the end alone", zlib_stream(bytes(only_end.bytes))))
    only_end_bad = lit_dist_block([0] * 256 + [1], [0], [])
    only_end_bad.put(1, 1)
    cases.append(("the unused one-bit literal code", zlib_stream(bytes(only_end_bad.bytes))))
    zero_cl = dynamic_block(257, 1, [0] * 19, [], hclen=4)
    zero_cl.put(0, 258)
    cases.append(("an empty code length code", zlib_stream(bytes(zero_cl.bytes))))
    return cases


def gzip_headers(rng):
    """gzip streams whose headers carry each set of the optional fields."""
    cases = []
    data = b"Tor directory documents travel in deflate and gzip. " * 20
    body = zlib.compressobj(6, zlib.DEFLATED, -15)
    deflate = body.compress(data) + body.flush()
    trailer = zlib.crc32(data).to_bytes(4, "little") + len(data).to_bytes(4, "little")
    for flags in range(16):
        header = bytearray([0x1f, 0x8b, 8, flags << 1]) + bytes(rng.randrange(256) for _ in range(6))
        if flags & 2:
            extra = bytes(rng.randrange(256) for _ in range(rng.randrange(40)))
            header += len(extra).to_bytes(2, "little") + extra
        for flag in (4, 8):
            if flags & flag:
                header += bytes(rng.randrange(1, 256) for _ in range(rng.randrange(20))) + b"\x00"
        if flags & 1:
            header += (zlib.crc32(bytes(header)) & 0xffff).to_bytes(2, "little")
        cases.append((f"gzip flags {flags:#x}", bytes(header) + deflate + trailer))
        if flags & 1:
            broken = bytearray(header)
            broken[-1] ^= 1
            cases.append(("gzip header crc", bytes(broken) + deflate + trailer))
    cases.append(("gzip magic", b"\x1f\x8c" + cases[0][1][2:]))
    cases.append(("gzip method", b"\x1f\x8b\x07" + cases[0][1][3:]))
    cases.append(("gzip reserved flag", b"\x1f\x8b\x08\x20" + cases[0][1][4:]))
    whole = cases[0][1]
    cases.append(("gzip crc", whole[:-8] + bytes([whole[-8] ^ 1]) + whole[-7:]))
    cases.append(("gzip length", whole[:-4] + bytes([whole[-4] ^ 1]) + whole[-3:]))
    return cases


def zlib_headers():
    cases = []
    good = zlib.compress(b"header")
    for cmf in [info << 4 | method for info in (0, 7, 8, 15) for method in (0, 7, 9, 15)] + [
            info << 4 | 8 for info in range(16)]:
        flg = (31 - (cmf * 256) % 31) % 31
        cases.append((f"zlib header {cmf:#x}", bytes([cmf, flg]) + good[2:]))
    cases.append(("zlib header check", b"\x78\x9d" + good[2:]))
    dictionary = zlib.compressobj(zdict=b"a preset dictionary")
    cases.append(("zlib dictionary", dictionary.compress(b"a preset") + dictionary.flush()))
    cases.append(("zlib dictionary id cut", b"\x78\xbb\x00\x00"))
    cases.append(("zlib data check", good[:-1] + bytes([good[-1] ^ 1])))
    return cases


def plain(rng, length):
    """Text that repeats at every distance up to a few KiB, with runs and random stretches."""
    out = bytearray()
    while len(out) < length:
        pick = rng.randrange(4)
        if pick == 0:
            out += bytes(rng.randrange(256) for _ in range(rng.randrange(64)))
        elif pick == 1:
            out += bytes([rng.randrange(256)]) * rng.randrange(600)
        elif pick == 2 and out:
            start = rng.randrange(len(out))
            out += out[start:start + rng.randrange(300)]
        else:
            out += b"r relay 192.0.2.1 9001 0\ns Fast Guard Running Stable Valid\nw Bandwidth=1\n"
    return bytes(out[:length])


def zlib_made(rng):
    """zlib's own streams at every level, window, memory level and strategy, with flushes."""
    cases = []
    strategies = [zlib.Z_DEFAULT_STRATEGY, zlib.Z_FILTERED, zlib.Z_HUFFMAN_ONLY, zlib.Z_RLE,
                  zlib.Z_FIXED]
    for index in range(60):
        data = plain(rng, [0, 1, 300, 1500, 3000][index % 5])
        level, strategy = rng.randrange(10), strategies[index % 5]
        bits = 9 + index % 7
        gzip = index % 3 == 0
        encoder = zlib.compressobj(level, zlib.DEFLATED, bits + 16 if gzip else bits,
                                   1 + rng.randrange(9), strategy)
        cut = rng.randrange(len(data) + 1)
        stream = encoder.compress(data[:cut])
        stream += encoder.flush(rng.choice([zlib.Z_SYNC_FLUSH, zlib.Z_FULL_FLUSH,
                                            zlib.Z_NO_FLUSH]))
        stream += encoder.compress(data[cut:]) + encoder.flush()
        cases.append(("g" if gzip else "z", f"made {index}", stream, len(data)))
    return cases


def mutated(rng, made):
    cases = []
    for wrapper, _, stream, _ in made[:40]:
        for _ in range(4):
            broken = bytearray(stream)
            at = rng.randrange(len(broken))
            broken[at] ^= 1 << rng.randrange(8)
            cases.append((wrapper, "flipped", bytes(broken)))
        header = 2 if wrapper == "z" else 10
        tail = bytearray(stream[:header])
        tail[header - 1] &= ~0x08 & 0xff
        if wrapper == "z":
            tail[1] = (tail[1] & 0xe0) | (31 - (tail[0] * 256 + (tail[1] & 0xe0)) % 31) % 31
        random_bits = bytearray(rng.randrange(256) for _ in range(rng.randrange(1, 200)))
        random_bits[0] = random_bits[0] & ~0b110 & 0xff | 0b100
        cases.append((wrapper, "random dynamic", bytes(tail) + bytes(random_bits)))
    return cases


def main():
    rng = random.Random(1)
    lines = []

    def case(wrapper, stream, cap=None):
        lines.append(f"{wrapper} {'-' if cap is None else cap} {h(stream)}")

    for name, stream in crafted():
        case("g" if name.endswith("gzip") else "z", stream)
    for _, stream in zlib_headers():
        case("z", stream)
    for _, stream in gzip_headers(rng):
        case("g", stream)
    made = zlib_made(rng)
    for wrapper, _, stream, length in made:
        case(wrapper, stream)
        case(wrapper, stream + b"trailing", None)
        for cap in sorted({0, length // 2, max(length - 1, 0), length, length + 1}):
            case(wrapper, stream, cap)
    for wrapper, _, stream, _ in made[:12]:
        if len(stream) < 400:
            for cut in range(0, len(stream), 1 if len(stream) < 100 else 7):
                case(wrapper, stream[:cut])
    for wrapper, _, stream in mutated(rng, made):
        case(wrapper, stream)
    print(f"# {len(lines)} vectors, written by generate.py and answered by zlib-rs")
    print("\n".join(lines))


main()
