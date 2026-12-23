"""Times each kernel of bench/profile/kernels in two or more builds, interleaved.

usage: kernels_measure.py OUT REPS ZLIB LABEL=BINARY... [-- KERNEL...]

For each kernel it picks an iteration count N that takes about TARGET_S in the
first build, then runs every build REPS times in rotating order, each time with
N iterations and with none, under /usr/bin/time -l. Per call it reports the
difference over N: instructions, cycles and the loop's own wall time. Medians
go to stdout and every run to OUT as JSON lines.
"""
import json
import re
import statistics
import subprocess
import sys

TARGET_S = 0.25
FIELDS = {"instructions": r"(\d+)\s+instructions retired", "cycles": r"(\d+)\s+cycles elapsed"}


def run(binary, kernel, iterations, zlib):
    done = subprocess.run(
        ["/usr/bin/time", "-l", binary, kernel, str(iterations), zlib],
        capture_output=True, text=True, check=True,
    )
    row = {"ns": int(re.search(r" ns (\d+)", done.stdout).group(1))}
    for name, pattern in FIELDS.items():
        row[name] = int(re.search(pattern, done.stderr).group(1))
    return row


def per_call(binary, kernel, iterations, zlib):
    full = run(binary, kernel, iterations, zlib)
    empty = run(binary, kernel, 0, zlib)
    return {name: (full[name] - empty[name]) / iterations for name in full}


def main():
    args = sys.argv[1:]
    out, reps, zlib = args[0], int(args[1]), args[2]
    rest = args[3:]
    kernels = []
    if "--" in rest:
        kernels = rest[rest.index("--") + 1:]
        rest = rest[: rest.index("--")]
    builds = [item.split("=", 1) for item in rest]
    if not kernels:
        listed = subprocess.run([builds[0][1], "list"], capture_output=True, text=True, check=True)
        kernels = listed.stdout.split()
    first = builds[0][1]
    labels = [label for label, _ in builds]
    print("kernel\t" + "\t".join(f"{l} I\t{l} C\t{l} ns" for l in labels) + "\t" + "\t".join(
        f"I {l}/{labels[0]}\tns {l}/{labels[0]}" for l in labels[1:]))
    with open(out, "a") as log:
        for kernel in kernels:
            probe = run(first, kernel, 8, zlib)["ns"] / 8
            iterations = max(16, int(TARGET_S * 1e9 / max(probe, 1.0)))
            samples = {label: [] for label in labels}
            for rep in range(reps):
                order = builds[rep % len(builds):] + builds[: rep % len(builds)]
                for label, binary in order:
                    row = per_call(binary, kernel, iterations, zlib)
                    samples[label].append(row)
                    log.write(json.dumps({"kernel": kernel, "build": label, "n": iterations, **row}) + "\n")
            med = {
                label: {f: statistics.median(r[f] for r in rows) for f in ("instructions", "cycles", "ns")}
                for label, rows in samples.items()
            }
            base = med[labels[0]]
            cells = [f"{med[l]['instructions']:.0f}\t{med[l]['cycles']:.0f}\t{med[l]['ns']:.1f}" for l in labels]
            ratios = [
                f"{med[l]['instructions'] / base['instructions']:.3f}\t{med[l]['ns'] / base['ns']:.3f}"
                for l in labels[1:]
            ]
            print(f"{kernel}\t" + "\t".join(cells) + "\t" + "\t".join(ratios), flush=True)


main()
