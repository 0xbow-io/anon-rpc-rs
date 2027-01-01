import gzip, json, os, sys, urllib.request

SIGNERS = [
    "https://nym-api-signer-1.nymtech.net/api",
    "https://nym-api-signer-2.nymtech.net/api",
    "https://validator.nymtech.net/api",
]
RPC = "https://rpc.nymtech.net"
MIXNET = "n17srjznxl9dvzdkpwpw24gg668wc73val88a6m5ajg6ankwvz9wtst0cznr"
CHARSET = "qpzry9x8gf2tvdw0s3jn54khce6mua7l"


def bech32_bytes(addr):
    data = [CHARSET.index(c) for c in addr[addr.rindex("1") + 1:]][:-6]
    acc, bits, out = 0, 0, []
    for v in data:
        acc = (acc << 5) | v
        bits += 5
        while bits >= 8:
            bits -= 8
            out.append((acc >> bits) & 0xFF)
    return bytes(out)


def get(url, out_dir, name):
    req = urllib.request.Request(url, headers={"Accept-Encoding": "gzip"})
    with urllib.request.urlopen(req, timeout=60) as resp:
        raw = resp.read()
        status = resp.status
    if raw[:2] == b"\x1f\x8b":
        gz = raw
    else:
        gz = gzip.compress(raw, mtime=0)
    with open(os.path.join(out_dir, name + ".gz"), "wb") as f:
        f.write(gz)
    body = gzip.decompress(gz)
    return status, len(raw), body


def map_key(contract, namespace, middle, last):
    key = bytes([3]) + contract
    for part in [namespace.encode()] + middle:
        key += len(part).to_bytes(2, "big") + part
    return key + last


def proof(out_dir, name, height, key, log):
    url = f'{RPC}/abci_query?path="/store/wasm/key"&data=0x{key.hex()}&height={height}&prove=true'
    _, n, body = get(url, out_dir, name)
    log[name] = n
    return json.loads(body)


def main():
    out_dir = sys.argv[1]
    os.makedirs(out_dir, exist_ok=True)
    log = {}
    heights = []
    for i, base in enumerate(SIGNERS):
        _, n, body = get(f"{base}/v1/directory/snapshot/latest", out_dir, f"snapshot-latest-{i}")
        log[f"snapshot-latest-{i}"] = n
        heights.append(int(json.loads(body)["snapshot"]["height"]))
    height = min(heights)
    for i, base in enumerate(SIGNERS):
        _, n, _ = get(f"{base}/v1/directory/snapshot/{height}", out_dir, f"snapshot-{i}")
        log[f"snapshot-{i}"] = n
    source = SIGNERS[2]
    page = 0
    while page < 64:
        _, n, body = get(f"{source}/v1/directory/entries/{height}/records?page={page}&per_page=500", out_dir, f"records-{page}")
        log[f"records-{page}"] = n
        reply = json.loads(body)
        if (page + 1) * 500 >= reply["entries"]["pagination"]["total"]:
            break
        page += 1
    _, n, _ = get(f"{source}/v1/directory/entries/{height}/node-identities", out_dir, "node-identities")
    log["node-identities"] = n
    mixnet = bech32_bytes(MIXNET)
    active = proof(out_dir, "proof-active-roles", height, bytes([3]) + mixnet + b"active_roles", log)
    import base64
    bucket = json.loads(base64.b64decode(active["result"]["response"]["value"]))
    b = 0 if bucket in ("A", "a") else 1
    proof(out_dir, "proof-roles-metadata", height, map_key(mixnet, "roles_metadata", [], bytes([b])), log)
    for role in range(5):
        proof(out_dir, f"proof-role-{role}", height, map_key(mixnet, "roles", [bytes([b])], bytes([role])), log)
    proof(out_dir, "proof-key-rotation", height, bytes([3]) + mixnet + b"key_rot_state", log)
    proof(out_dir, "proof-interval", height, bytes([3]) + mixnet + b"ci", log)
    for i, base in enumerate(SIGNERS):
        _, n, _ = get(f"{base}/v1/performance/snapshot/{height}", out_dir, f"performance-snapshot-{i}")
        log[f"performance-snapshot-{i}"] = n
    page = 0
    while page < 16:
        _, n, body = get(f"{source}/v1/performance/entries/{height}/records?page={page}&per_page=500", out_dir, f"performance-{page}")
        log[f"performance-{page}"] = n
        if (page + 1) * 500 >= json.loads(body)["entries"]["pagination"]["total"]:
            break
        page += 1
    for name, path in [("rewarded-set", "/v1/nym-nodes/rewarded-set"), ("epoch", "/v1/epoch/current"),
                       ("key-rotation", "/v1/epoch/key-rotation-info"), ("described", "/v1/nym-nodes/described"),
                       ("skimmed-mixnodes", "/v2/unstable/nym-nodes/skimmed/mixnodes/active?per_page=1000"),
                       ("skimmed-entry", "/v2/unstable/nym-nodes/skimmed/entry-gateways?per_page=1000"),
                       ("skimmed-exit", "/v2/unstable/nym-nodes/skimmed/exit-gateways?per_page=1000")]:
        try:
            _, n, _ = get(source + path, out_dir, name)
            log[name] = n
        except Exception as e:
            log[name] = str(e)
    with open(os.path.join(out_dir, "capture.json"), "w") as f:
        json.dump({"height": height, "latest_heights": heights, "bytes_on_wire": log}, f, indent=1)
    print(json.dumps({"height": height, "latest": heights, "wire": sum(v for v in log.values() if isinstance(v, int))}))


main()
