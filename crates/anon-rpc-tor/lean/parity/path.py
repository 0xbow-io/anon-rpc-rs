"""Writes the weight and cbt lines of parity/vectors.txt to standard output: weight vectors over
random consensus weight tables and relay lists, then cbt vectors at the edges of the parameters
and in ordinary learning. The seed is fixed, so the lines are reproducible:
python3 -I parity/path.py > path.txt.
"""
import random, sys
rnd = random.Random(20261219)
names = ["Wgg","Wgm","Wgd","Wmg","Wmm","Wme","Wmd","Weg","Wem","Wee","Wed","Wbg","Wbm","Wbe","Wbd","Wmb","Wgb","Web","Wdb"]
roles = ["guard","middle","exit","begindir","hsintro","hsrend","unweighted"]
out = []
def pairs():
    k = rnd.choice([0, 3, 10, 19, 30])
    if k == 0: return "-"
    ps = []
    for _ in range(k):
        n = rnd.choice(names)
        v = rnd.choice([0, 1, 5000, 10000, rnd.randint(0, 10000), rnd.randint(-5, 5), 65536, 2**31 - 1, -(2**31)])
        ps.append(f"{n}={v}")
    return ",".join(ps)
def relays():
    n = rnd.choice([1, 2, 5, 20, 60])
    big = rnd.random() < 0.3
    mode = rnd.choice(["all", "none", "mixed", "zero"])
    rs = []
    for _ in range(n):
        flags = rnd.randint(0, 511)
        bw = 0 if mode == "zero" else (rnd.randint(0, 2**32 - 1) if big else rnd.randint(0, 100000))
        m = {"all": 1, "none": 0, "mixed": rnd.randint(0, 1), "zero": rnd.randint(0, 1)}[mode]
        rs.append(f"{flags}:{bw}:{m}")
    return ",".join(rs)
for _ in range(160):
    scale = rnd.choice([0, 1, 10000, 10000, 10000, rnd.randint(1, 2**32 - 1)])
    out.append(f"weight {scale} {pairs()} {rnd.choice(roles)} {relays()}")
actions = ["b3", "b4", "b0", "b2", "b64", "b200", "r2", "r0", "r100", "o5", "o200", "e2.4", "e5.3", "e0.255", "e70.80"]
shapes = [(300, 900), (150, 4000), (900, 20), (10, 100), (0, 0), (5000, 100000), (2**31, 2**33)]
for i in range(140):
    seed = rnd.randint(0, 2**64 - 1)
    count = rnd.choice([0, 1, 2, 50, 99, 100, 101, 500, 999, 1000])
    low, spread = rnd.choice(shapes)
    modes = rnd.choice([0, 1, 3, 10, 10, 20, 25])
    mincircs = rnd.choice([0, 1, 100, 100, 1000, 2000])
    q = rnd.choice([0, 10, 50, 80, 80, 99, 100, 150])
    c = rnd.choice([0, 10, 60, 99, 99, 100])
    minms = rnd.choice([0, 10, 10, 1500, 2**31 - 1])
    dis = 1 if rnd.random() < 0.05 else 0
    out.append(f"cbt {seed} {count} {low} {spread} {modes} {mincircs} {q} {c} {minms} {dis} {rnd.choice(actions)}")
for i in range(160):
    seed = rnd.randint(0, 2**64 - 1)
    count = rnd.choice([100, 150, 300, 600, 1000])
    low, spread = rnd.choice(shapes[:4] + [(50, 30000), (2000, 500)])
    modes = rnd.choice([1, 3, 10, 20])
    mincircs = rnd.choice([0, 1, 100])
    q = rnd.choice([10, 50, 80, 95, 99])
    c = rnd.choice([60, 90, 99])
    minms = rnd.choice([0, 10])
    out.append(f"cbt {seed} {count} {low} {spread} {modes} {mincircs} {q} {c} {minms} 0 {rnd.choice(['b3', 'b4', 'b5', 'b8', 'r1', 'r3', 'o2', 'e1.3', 'e3.4'])}")
print("\n".join(out))
