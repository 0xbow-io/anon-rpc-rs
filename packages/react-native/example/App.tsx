// Runs the conformance cases through the real native module and reports
// each result to the host that `check.mjs` serves on port 8765.

import { AnonRpcWorker, RpcError, isTorExitFailure } from "@0xbow/anon-rpc-rs-react-native";
import { useEffect, useState } from "react";
import { ScrollView, Text } from "react-native";

const host = "http://127.0.0.1:8765";

type Result = { name: string; ok: boolean; detail: string };

async function fixture(name: string): Promise<string> {
  return (await fetch(`${host}/${name}`)).text();
}

/** The settled rejection of `promise`, or `undefined` if it fulfils. */
function rejection(promise: Promise<unknown>): Promise<unknown> {
  return promise.then(
    () => undefined,
    (e: unknown) => e,
  );
}

const cases: [string, () => Promise<string>][] = [
  [
    "a direct worker serves a fetch",
    async () => {
      const worker = AnonRpcWorker.direct();
      try {
        const response = await worker.fetch(`${host}/hello`);
        const text = await response.text();
        if (text !== "hello" || response.url !== `${host}/hello` || response.status !== 200) {
          throw new Error(`got ${response.status} ${response.url} ${text}`);
        }
        return text;
      } finally {
        worker.close();
      }
    },
  ],
  [
    "an AbortSignal cancels the transfer at the local server",
    async () => {
      const worker = AnonRpcWorker.direct();
      try {
        const controller = new AbortController();
        const pending = worker.fetch(`${host}/hold/abort`, { signal: controller.signal });
        await (await fetch(`${host}/held/abort`)).text();
        controller.abort();
        const error = await rejection(pending);
        if ((error as Error | undefined)?.name !== "AbortError") throw new Error(`fetch settled with ${String(error)}`);
        const closed = await (await fetch(`${host}/hold-closed/abort`)).text();
        if (closed !== "closed") throw new Error(`the server saw ${closed}`);
        return "closed";
      } finally {
        worker.close();
      }
    },
  ],
  [
    "close fails a pending fetch with closed",
    async () => {
      const worker = AnonRpcWorker.direct();
      const pending = worker.fetch(`${host}/hold/close`);
      await (await fetch(`${host}/held/close`)).text();
      worker.close();
      const error = await rejection(pending);
      if (!(error instanceof RpcError) || error.code !== "closed") throw new Error(`fetch settled with ${String(error)}`);
      const closed = await (await fetch(`${host}/hold-closed/close`)).text();
      if (closed !== "closed") throw new Error(`the server saw ${closed}`);
      return error.code;
    },
  ],
  [
    "header fields cross the module as React Native's Headers hold them",
    async () => {
      type Pairs = [string, string][];
      const { cases } = JSON.parse(await fixture("header-cases.json")) as {
        cases: { name: string; request: Pairs; response: Pairs; ordered: Pairs }[];
      };
      // The fields the local server adds to every response.
      const added = new Set(["content-length", "connection"]);
      const worker = AnonRpcWorker.direct();
      try {
        for (const { name, request, response, ordered } of cases) {
          const reply = await worker.fetch(`${host}/echo`, {
            headers: [...request, ["x-respond", JSON.stringify(response)]],
          });
          // What the facade hands the native module, and what the library's
          // ordered response fields become in a React Native Response. The
          // library adds the empty user-agent (§9.1), and asks for gzip when
          // the call doesn't set accept-encoding (§9.2).
          const fromHost = [...(new Headers(request) as unknown as Iterable<[string, string]>), ["user-agent", ""]];
          const gzip = new Headers(request).has("accept-encoding") ? [] : [["accept-encoding", "gzip"]];
          const sent = JSON.stringify([...fromHost, ...gzip]);
          const received = JSON.stringify(await reply.json());
          if (received !== sent) throw new Error(`${name}: the server received ${received}, not ${sent}`);
          const expected = JSON.stringify([...(new Headers(ordered) as unknown as Iterable<[string, string]>)]);
          const fields = [...(reply.headers as unknown as Iterable<[string, string]>)].filter(([field]) => !added.has(field));
          const headers = JSON.stringify(fields);
          if (headers !== expected) throw new Error(`${name}: the response carried ${headers}, not ${expected}`);
        }
        return `${cases.length} cases`;
      } finally {
        worker.close();
      }
    },
  ],
  [
    "a retained log entry is read after close",
    async () => {
      const worker = AnonRpcWorker.direct();
      await worker.ready;
      const first = await worker.acceptLog();
      if (JSON.stringify(first) !== '{"level":"info","args":["Tor is ready"]}') throw new Error(JSON.stringify(first));
      // An aborted take consumes nothing, including one the native side is waiting on.
      const controller = new AbortController();
      const take = worker.acceptLog({ signal: controller.signal });
      await new Promise((resolve) => setTimeout(resolve, 200));
      controller.abort();
      const aborted = await rejection(take);
      if ((aborted as Error | undefined)?.name !== "AbortError") throw new Error(`take settled with ${String(aborted)}`);
      worker.close();
      const entry = await worker.acceptLog();
      if (JSON.stringify(entry) !== '{"level":"info","args":["worker closed"]}') throw new Error(JSON.stringify(entry));
      return JSON.stringify(entry.args);
    },
  ],
];

/** The cases that need the live Tor, Nym and Nox networks, which run when `check.mjs` is live. */
const liveCases: [string, () => Promise<string>][] = [
  ...(["nym", "nox"] as const).map((network): [string, () => Promise<string>] => [
    `native ${network} reads mainnet's chain ID`,
    async () => {
      const worker = AnonRpcWorker[network]();
      try {
        const started = Date.now();
        await worker.ready;
        const ready = Date.now();
        const response = await worker.fetch("https://ethereum-rpc.publicnode.com", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "eth_chainId", params: [] }),
        });
        const { result } = (await response.json()) as { result: unknown };
        if (result !== "0x1") throw new Error(`eth_chainId: ${String(result)}`);
        return `ready in ${ready - started} ms, answered in ${Date.now() - ready} ms`;
      } finally {
        worker.close();
      }
    },
  ]),
  [
    "native Tor answers IsTor",
    async () => {
      const worker = AnonRpcWorker.tor();
      try {
        await worker.ready;
        const response = await worker.fetch("https://check.torproject.org/api/ip");
        const { IsTor } = (await response.json()) as { IsTor: boolean };
        if (IsTor !== true) throw new Error(`IsTor: ${IsTor}`);
        return `IsTor: ${IsTor}`;
      } finally {
        worker.close();
      }
    },
  ],
  [
    "native Tor keeps isolation keys apart and reports an exit failure's torKind",
    async () => {
      const worker = AnonRpcWorker.tor();
      const egress = async (isolationKey: string) =>
        ((await (await worker.fetch("https://api.ipify.org?format=json", { anonOptions: { isolationKey } })).json()) as {
          ip: string;
        }).ip;
      try {
        await worker.ready;
        // Two exits can be the same relay by chance, so a third key gets a second draw.
        const exits = [await egress("live-a"), await egress("live-b")];
        if (exits[1] === exits[0]) exits.push(await egress("live-c"));
        if (exits.every((ip) => ip === exits[0])) throw new Error(`every key left from ${exits[0]}`);
        const reused = await egress("live-a");
        // A documentation address drops every SYN, so the exit times out.
        const failure = await rejection(
          worker.fetch("https://198.51.100.1/", { anonOptions: { isolationKey: "live-blackhole" } }),
        );
        const torKind = (failure as { torKind?: unknown } | undefined)?.torKind;
        if (!(failure instanceof RpcError) || typeof torKind !== "string" || !isTorExitFailure(failure)) {
          throw new Error(`exit failure: ${String(failure)} ${String(torKind)}`);
        }
        return `exits ${exits.join(", ")}; live-a again ${reused}; ${failure.code} ${torKind}`;
      } finally {
        worker.close();
      }
    },
  ],
];

export default function App() {
  const [results, setResults] = useState<Result[]>([]);

  useEffect(() => {
    (async () => {
      const done: Result[] = [];
      const live = (await fixture("live")) === "1";
      for (const [name, run] of live ? [...cases, ...liveCases] : cases) {
        try {
          done.push({ name, ok: true, detail: await run() });
        } catch (error) {
          done.push({ name, ok: false, detail: error instanceof Error ? `${error.name}: ${error.message}` : String(error) });
        }
        setResults([...done]);
      }
      await fetch(`${host}/report`, { method: "POST", body: JSON.stringify(done) });
    })();
  }, []);

  return (
    <ScrollView contentContainerStyle={{ padding: 24, paddingTop: 64 }}>
      {results.map(({ name, ok, detail }) => (
        <Text key={name}>{`${ok ? "PASS" : "FAIL"} ${name}: ${detail}`}</Text>
      ))}
    </ScrollView>
  );
}
