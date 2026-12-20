"""Converts the upstream ML-KEM vector files into the compact files next to this script.

Usage: python3 -I convert.py ACVP_DIR WYCHEPROOF_DIR

ACVP_DIR holds keyGen/internalProjection.json and encapDecap/internalProjection.json from
usnistgov/ACVP-Server (gen-val/json-files/ML-KEM-{keyGen,encapDecap}-FIPS203). WYCHEPROOF_DIR
holds the mlkem_768_*.json and mlkem_1024_*.json files from C2SP/wycheproof (testvectors_v1).
ML-KEM-768 files keep their original names; ML-KEM-1024 files carry a "_1024" suffix. Each
output line is one test case: space-separated fields, hex for bytes, "-" for an empty or absent
value. Fields named *_sha3 hold the SHA3-256 digest of the value instead of the value.
"""

import hashlib
import json
import os
import sys

ACVP_COMMIT = "975de31eb83d87039ec88934fdc47d8c312b892d"
WYCHEPROOF_COMMIT = "65ca494727a52944c204441c860b039e6786b99b"
ACVP_URL = "https://raw.githubusercontent.com/usnistgov/ACVP-Server/" + ACVP_COMMIT + "/gen-val/json-files/ML-KEM-{}-FIPS203/internalProjection.json"
WYCHEPROOF_URL = "https://raw.githubusercontent.com/C2SP/wycheproof/" + WYCHEPROOF_COMMIT + "/testvectors_v1/{}"

OUT = os.path.dirname(os.path.abspath(__file__))


def sha256_file(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def sha3(hexstr):
    return hashlib.sha3_256(bytes.fromhex(hexstr)).hexdigest()


def field(value):
    return value.lower() if value else "-"


def write(name, url, src, fields, rows):
    with open(os.path.join(OUT, name), "w") as f:
        f.write("# source: " + url + "\n")
        f.write("# sha256: " + sha256_file(src) + "\n")
        f.write("# fields: " + " ".join(fields) + "\n")
        for row in rows:
            f.write(" ".join(field(str(v)) for v in row) + "\n")


def named(name, suffix):
    return name.replace(".txt", suffix + ".txt")


def acvp(acvp_dir, param_set, suffix):
    src = os.path.join(acvp_dir, "keyGen", "internalProjection.json")
    j = json.load(open(src))
    rows = []
    for g in j["testGroups"]:
        if g["parameterSet"] != param_set:
            continue
        for t in g["tests"]:
            rows.append((t["tcId"], t["d"], t["z"], sha3(t["ek"]), sha3(t["dk"])))
    write(named("acvp_keygen.txt", suffix), ACVP_URL.format("keyGen"), src, ["tcId", "d", "z", "ek_sha3", "dk_sha3"], rows)

    src = os.path.join(acvp_dir, "encapDecap", "internalProjection.json")
    j = json.load(open(src))
    url = ACVP_URL.format("encapDecap")
    by_fn = {}
    for g in j["testGroups"]:
        if g["parameterSet"] == param_set:
            by_fn[g["function"]] = g["tests"]
    write(named("acvp_encaps.txt", suffix), url, src, ["tcId", "ek", "m", "c_sha3", "k"],
          [(t["tcId"], t["ek"], t["m"], sha3(t["c"]), t["k"]) for t in by_fn["encapsulation"]])
    write(named("acvp_decaps.txt", suffix), url, src, ["tcId", "dk", "c", "k"],
          [(t["tcId"], t["dk"], t["c"], t["k"]) for t in by_fn["decapsulation"]])
    write(named("acvp_ek_check.txt", suffix), url, src, ["tcId", "passed", "ek"],
          [(t["tcId"], int(t["testPassed"]), t["ek"]) for t in by_fn["encapsulationKeyCheck"]])
    write(named("acvp_dk_check.txt", suffix), url, src, ["tcId", "passed", "dk"],
          [(t["tcId"], int(t["testPassed"]), t["dk"]) for t in by_fn["decapsulationKeyCheck"]])


def wycheproof(w_dir, size, suffix):
    def tests(name):
        src = os.path.join(w_dir, name)
        j = json.load(open(src))
        return src, WYCHEPROOF_URL.format(name), [t for g in j["testGroups"] for t in g["tests"]]

    src, url, ts = tests("mlkem_" + size + "_keygen_seed_test.json")
    write(named("wycheproof_keygen_seed.txt", suffix), url, src, ["tcId", "result", "seed", "ek_sha3", "dk_sha3"],
          [(t["tcId"], t["result"], t["seed"], sha3(t["ek"]), sha3(t["dk"])) for t in ts])
    src, url, ts = tests("mlkem_" + size + "_test.json")
    write(named("wycheproof_mlkem.txt", suffix), url, src, ["tcId", "result", "seed", "ek_sha3", "c", "K"],
          [(t["tcId"], t["result"], t["seed"], sha3(t["ek"]) if t.get("ek") else "", t["c"], t["K"]) for t in ts])
    src, url, ts = tests("mlkem_" + size + "_encaps_test.json")
    write(named("wycheproof_encaps.txt", suffix), url, src, ["tcId", "result", "ek", "m", "c_sha3", "K"],
          [(t["tcId"], t["result"], t["ek"], t["m"], sha3(t["c"]) if t["c"] else "", t["K"]) for t in ts])
    src, url, ts = tests("mlkem_" + size + "_semi_expanded_decaps_test.json")
    write(named("wycheproof_semi_expanded_decaps.txt", suffix), url, src, ["tcId", "result", "dk", "c", "K"],
          [(t["tcId"], t["result"], t["dk"], t["c"], t.get("K", "")) for t in ts])


if __name__ == "__main__":
    for param_set, size, suffix in [("ML-KEM-768", "768", ""), ("ML-KEM-1024", "1024", "_1024")]:
        acvp(sys.argv[1], param_set, suffix)
        wycheproof(sys.argv[2], size, suffix)
