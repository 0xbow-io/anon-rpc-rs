import base64, gzip, hashlib, json, os, sys
cap, out = sys.argv[1], sys.argv[2]
def load(n): return gzip.decompress(open(os.path.join(cap, n + ".gz"), "rb").read())
def put(target, data):
    d = os.path.join(out, target); os.makedirs(d, exist_ok=True)
    open(os.path.join(d, hashlib.sha1(data).hexdigest()), "wb").write(data)
rows = json.loads(load("records-0"))["entries"]["data"]
sel = {"sphinx_key": 0, "node_information": 1, "mixnet_service_providers": 2}
seen = set()
for r in rows:
    n = r.get("node")
    if n and n["label"] in sel and (n["label"], len(seen)) not in seen and len([s for s in seen if s[0] == n["label"]]) < 6:
        seen.add((n["label"], len(seen)))
        put("dir_payload", bytes([sel[n["label"]]]) + base64.b64decode(n["entry"]["data"]))
for p in ["proof-active-roles", "proof-roles-metadata", "proof-role-0", "proof-interval"]:
    ops = json.loads(load(p))["result"]["response"]["proofOps"]["ops"]
    put("dir_ics23", b"\x00" + base64.b64decode(ops[0]["data"]))
    put("dir_ics23", b"\x01" + base64.b64decode(ops[1]["data"]))
H = "27266600"
for k in (3, 20):
    sub = rows[:k]
    page = {"height": H, "entries": {"pagination": {"total": k, "page": 0, "size": k}, "data": sub}}
    put("dir_records", b"\x00" + json.dumps(page, separators=(",", ":")).encode())
ids = json.loads(load("node-identities"))
small = dict(list(ids["node_identities"].items())[:8])
put("dir_records", b"\x01" + json.dumps({"height": H, "node_identities": small}).encode())
put("dir_records", b"\x03" + load("snapshot-0"))
put("dir_records", b"\x04" + load("proof-active-roles"))
for i in range(4):
    put("dir_lthash", bytes([5, 1, 2, 3, 4, 5, 0, 200]) + hashlib.shake_256(bytes([i])).digest(200))
