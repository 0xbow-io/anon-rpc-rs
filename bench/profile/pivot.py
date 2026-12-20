"""Pivots a sweep results file into rows of (case) x (z, s, 2, 3) for our implementation.

usage: pivot.py <kind> <results file>
kinds: inflate json httpurl stream ct zstd cell http1 size
Per case it reports the minimum over repetitions (instructions where the
bench counts them, else time), then the change from z to each level.
"""
import re
import sys
from collections import defaultdict

LEVELS = ["z", "s", "2", "3"]


def parse(kind, path):
    data = defaultdict(lambda: defaultdict(list))
    sizes = defaultdict(dict)
    level, stream = None, ""
    for line in open(path):
        m = re.match(r"size (\S+) (\S+)\t(\d+)", line)
        if m:
            sizes[m.group(2)][m.group(1)] = int(m.group(3))
            continue
        m = re.match(r"run (\S+) ", line)
        if m:
            level = m.group(1)
            continue
        m = re.match(r"\s+(\d+)\s+instructions retired", line)
        if m:
            data["process instructions"][level].append(int(m.group(1)))
            continue
        if kind == "inflate":
            m = re.match(r"(\w+ level \d+): ", line)
            if m:
                stream = m.group(1)
            m = re.match(r"\s+(inflate-decoder [\w ]+?)\s+median\s+[\d.]+ ms\s+min\s+([\d.]+) ms", line)
            if m:
                data[f"{stream} {m.group(1)} ms"][level].append(float(m.group(2)))
        elif kind == "json":
            m = re.match(r"\| json \| ([\w-]+) \| (\d+) \|", line)
            if m:
                data[m.group(1) + " instr"][level].append(int(m.group(2)))
        elif kind == "httpurl":
            cells = [c.strip() for c in line.split("|")]
            if len(cells) > 8 and re.match(r"[\d.]+$", cells[7] or "x"):
                data[cells[1] + " instr"][level].append(float(cells[7]))
        elif kind == "stream":
            m = re.match(r"(\S+)\s+(tls-stream|poll-loop|poll-loop-caller)\s+cpu\s+[\d.]+s.*?instr\s+(\d+)", line)
            if m:
                data[f"{m.group(1)} {m.group(2)} instr"][level].append(int(m.group(3)))
        elif kind == "ct":
            cells = [c.strip() for c in line.split("|")]
            if len(cells) > 5 and re.match(r"\d+$", cells[3]) and not cells[1].startswith(("subtle", "zeroize", "base64", "rustls", "aws", "ring")):
                data[f"{cells[1]} {cells[2]} instr"][level].append(int(cells[3]))
        elif kind == "zstd":
            m = re.match(r"(\S+)\s+([\d.]+)\s+([\d.]+)\s+([\d.]+)\s+([\d.]+)\s*$", line)
            if m:
                data[m.group(1) + " decode us"][level].append(float(m.group(2)))
                data[m.group(1) + " Decoder us"][level].append(float(m.group(3)))
        elif kind == "cell":
            m = re.match(r"(.+?)\s+ours\s+([\d.]+) ns/op", line)
            if m:
                data[m.group(1).strip() + " ns"][level].append(float(m.group(2)))
        elif kind == "http1":
            m = re.match(r"\s*(.+?)\s+(?:ours|http1)\s+.*?([\d.]+) ns", line)
            if m:
                data[m.group(1).strip() + " ns"][level].append(float(m.group(2)))
    return data, sizes


def main():
    kind, path = sys.argv[1], sys.argv[2]
    data, sizes = parse(kind, path)
    print(f"{'case':<48}" + "".join(f"{lv:>12}" for lv in LEVELS) + "   s/z    2/z    3/z")
    for case, per in data.items():
        best = {lv: min(per[lv]) for lv in LEVELS if per.get(lv)}
        if "z" not in best:
            continue
        cells = "".join(f"{best.get(lv, float('nan')):>12.6g}" for lv in LEVELS)
        ratios = " ".join(f"{best[lv] / best['z']:.3f}" if lv in best and best["z"] else "  -  " for lv in LEVELS[1:])
        print(f"{case[:48]:<48}{cells}  {ratios}")
    for crate, per in sizes.items():
        print(f"{'size ' + crate:<48}" + "".join(f"{per.get(lv, 0):>12}" for lv in LEVELS))


main()
