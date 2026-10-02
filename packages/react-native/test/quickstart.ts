import { AnonRpcWorker } from "@0xbow-io/anon-rpc-rs-react-native";

const worker = new AnonRpcWorker({
  // The anonymizing network's specifier contract, on mainnet.
  address: "0x4fd77be300f31c5fe6ab266d35d27750a3478d27",
  preExisting: {
    // Reads the specifier contract once; any EIP-1193-style provider works.
    rpcProvider: {
      request: async ({ method, params }) => {
        const response = await fetch("https://ethereum-rpc.publicnode.com", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }),
        });
        return ((await response.json()) as { result: unknown }).result;
      },
    },
  },
});

// A standard fetch, routed through the hash-pinned worker.
const res = await worker.fetch("https://ethereum-rpc.publicnode.com", {
  method: "POST",
  headers: { "content-type": "application/json" },
  body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "eth_blockNumber", params: [] }),
});
const { result } = (await res.json()) as { result: string };
console.log(result);

worker.close();
