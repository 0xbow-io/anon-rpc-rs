"""Per-crate text size of a linked binary from its symbol table.

usage: crate_sizes.py <binary> [crate ...]
Needs the llvm-tools component (llvm-nm in the toolchain sysroot).
Sorts the defined text symbols by address and charges each the bytes up
to the next symbol, as cargo-bloat does, then groups them by the first
path segment of the demangled name. Code that LTO inlined into another
crate's function is charged to that function's crate.
"""
import re
import subprocess
import sys
from collections import defaultdict



def llvm_nm():
    sysroot = subprocess.run(["rustc", "--print", "sysroot"], capture_output=True, text=True, check=True).stdout.strip()
    host = subprocess.run(["rustc", "--print", "host-tuple"], capture_output=True, text=True, check=True).stdout.strip()
    return f"{sysroot}/lib/rustlib/{host}/bin/llvm-nm"


def crate_of(name):
    name = re.sub(r"^_+", "", name)
    while name.startswith("<"):
        name = name[1:]
    if name.startswith("&"):
        name = name.lstrip("&").removeprefix("mut ")
    m = re.match(r"([A-Za-z_][A-Za-z0-9_]*)::", name)
    if m:
        return m.group(1)
    return "[other]"


def main():
    path = sys.argv[1]
    want = sys.argv[2:]
    out = subprocess.run([llvm_nm(), "-n", "--defined-only", "-C", path], capture_output=True, text=True, check=True).stdout
    syms = []
    for line in out.splitlines():
        parts = line.split(" ", 2)
        if len(parts) < 3 or parts[1] not in "tTwW":
            continue
        syms.append((int(parts[0], 16), parts[2]))
    sizes = defaultdict(int)
    for (addr, name), (nxt, _) in zip(syms, syms[1:]):
        if nxt - addr < 1 << 22:
            sizes[crate_of(name)] += nxt - addr
    total = sum(sizes.values())
    rows = sorted(sizes.items(), key=lambda kv: -kv[1])
    if want:
        rows = [(c, sizes.get(c, 0)) for c in want]
    for crate, size in rows:
        print(f"{crate}\t{size}")
    print(f"[text total]\t{total}")


main()
