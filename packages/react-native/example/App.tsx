// Runs the conformance cases through the real native module and reports
// each result to the host that `check.mjs` serves on port 8765.

import { AnonRpcWorker, RpcError, isTorExitFailure } from "@0xbow/anon-rpc-rs-react-native";
import { useEffect, useState } from "react";
import { ScrollView, Text } from "react-native";

const host = "http://127.0.0.1:8765";

type Result = { name: string; ok: boolean; detail: string };

async function bundle(source: string): Promise<AnonRpcWorker> {
  return AnonRpcWorker.bundle(new TextEncoder().encode(source), { allowPrivateNetworks: true });
}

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

const passthroughAddress = "0x4fd77be300f31c5fe6ab266d35d27750a3478d27";

/** The ABI encoding of a `string[]` return. */
function abiStrings(strings: string[]): string {
  const word = (n: number) => n.toString(16).padStart(64, "0");
  let head = word(32) + word(strings.length);
  let tail = "";
  for (const string of strings) {
    head += word(strings.length * 32 + tail.length / 2);
    const bytes = [...new TextEncoder().encode(string)];
    tail += word(bytes.length) + bytes.map((b) => b.toString(16).padStart(2, "0")).join("");
    tail = tail.padEnd(Math.ceil(tail.length / 64) * 64, "0");
  }
  return `0x${head}${tail}`;
}

const cases: [string, () => Promise<string>][] = [
  [
    "the passthrough bundle serves a fetch",
    async () => {
      const worker = await bundle(await fixture("passthrough-worker.js"));
      try {
        const response = await worker.fetch(`${host}/hello`);
        const text = await response.text();
        if (text !== "hello" || response.url !== `${host}/hello`) throw new Error(`got ${response.url} ${text}`);
        return text;
      } finally {
        worker.close();
      }
    },
  ],
  [
    "the address constructor reads the specifier through its provider",
    async () => {
      const methods: string[] = [];
      const passthroughHash = JSON.parse(await fixture("manifest.json")).workers["passthrough-worker.js"];
      const worker = new AnonRpcWorker({
        address: passthroughAddress,
        allowPrivateNetworks: true,
        preExisting: {
          rpcProvider: {
            async request({ method, params }) {
              methods.push(method);
              const [{ data }] = params as [{ data: string }];
              return data === "0x3898587d" ? passthroughHash : abiStrings([`${host}/passthrough-worker.js`]);
            },
          },
        },
      });
      try {
        await worker.ready;
        const text = await (await worker.fetch(`${host}/hello`)).text();
        if (text !== "hello" || methods.join() !== "eth_call,eth_call") throw new Error(`got ${methods.join()} ${text}`);
        return text;
      } finally {
        worker.close();
      }
    },
  ],
  [
    "the streaming guest serves a fetch",
    async () => {
      const worker = await bundle(await fixture("streaming-worker.js"));
      try {
        const response = await worker.fetch(`${host}/hello`);
        const text = await response.text();
        if (text !== "hello" || response.status !== 200) throw new Error(`got ${response.status} ${text}`);
        return text;
      } finally {
        worker.close();
      }
    },
  ],
  [
    "an AbortSignal cancels the transfer at the local server",
    async () => {
      const worker = await bundle(await fixture("streaming-worker.js"));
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
      const worker = await bundle(await fixture("streaming-worker.js"));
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
      const worker = await bundle(await fixture("header-echo-worker.js"));
      try {
        for (const { name, request, response, ordered } of cases) {
          const reply = await worker.fetch("https://echo.test/", {
            headers: [...request, ["x-respond", JSON.stringify(response)]],
          });
          // What the facade hands the native module, and what the worker
          // host's ordered response fields become in a React Native Response.
          // The harness adds the empty user-agent (§9.1).
          const sent = JSON.stringify([...(new Headers(request) as unknown as Iterable<[string, string]>), ["user-agent", ""]]);
          const received = JSON.stringify(await reply.json());
          if (received !== sent) throw new Error(`${name}: the worker received ${received}, not ${sent}`);
          const expected = JSON.stringify([...(new Headers(ordered) as unknown as Iterable<[string, string]>)]);
          const headers = JSON.stringify([...(reply.headers as unknown as Iterable<[string, string]>)]);
          if (headers !== expected) throw new Error(`${name}: the response carried ${headers}, not ${expected}`);
        }
        return `${cases.length} cases`;
      } finally {
        worker.close();
      }
    },
  ],
  [
    "a worker-defined code reaches RpcError.code",
    async () => {
      const worker = await bundle(`(async () => {
        anonRpcWorker.signalReady();
        const call = await anonRpcWorker.acceptCall();
        call.respond(Promise.reject(Object.assign(new Error("chain 7"), { code: "unsupported-chain" })));
      })();`);
      try {
        const error = await rejection(worker.fetch("http://x.invalid/"));
        if (!(error instanceof RpcError) || error.code !== "unsupported-chain") throw new Error(String(error));
        return error.code;
      } finally {
        worker.close();
      }
    },
  ],
  [
    "a retained log entry is read after close",
    async () => {
      // The guest logs once a call arrives, so the first take is pending.
      const worker = await bundle(`(async () => {
        anonRpcWorker.signalReady();
        const call = await anonRpcWorker.acceptCall();
        anonRpcWorker.log.info("retained", 7);
        call.respond({ status: 200, headers: [], body: new Uint8Array() });
      })();`);
      await worker.ready;
      // An aborted take consumes nothing, including one the native side is waiting on.
      const controller = new AbortController();
      const take = worker.acceptLog({ signal: controller.signal });
      await new Promise((resolve) => setTimeout(resolve, 200));
      controller.abort();
      const aborted = await rejection(take);
      if ((aborted as Error | undefined)?.name !== "AbortError") throw new Error(`take settled with ${String(aborted)}`);
      await worker.fetch("http://x.invalid/");
      worker.close();
      const entry = await worker.acceptLog();
      if (JSON.stringify(entry) !== '{"level":"info","args":["retained",7]}') throw new Error(JSON.stringify(entry));
      return JSON.stringify(entry.args);
    },
  ],
];

/** The cases that need the live Tor network, which run when `check.mjs` is live. */
const liveCases: [string, () => Promise<string>][] = [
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
