import { AnonRpcWorker } from "@0xbow/anon-rpc-rs-react-native";

// Bootstraps Tor in the background; fetches made before readiness wait for it.
const worker = AnonRpcWorker.tor();

// A standard fetch, routed over Tor.
const res = await worker.fetch("https://ethereum-rpc.publicnode.com", {
  method: "POST",
  headers: { "content-type": "application/json" },
  body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "eth_blockNumber", params: [] }),
});
const { result } = (await res.json()) as { result: string };
console.log(result);

worker.close();
