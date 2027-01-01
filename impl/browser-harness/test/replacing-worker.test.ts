import { test } from "node:test";
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { WorkerHashMismatchError, isTorExitFailure } from "@0xbow/anon-rpc-rs-harness-core";
import {
  ReplacingWorker,
  WorkerPool,
  routeHealth,
  type ReplaceableWorker,
  type WorkerPoolOptions,
} from "../src/host/replacing-worker.js";
import { markWorkerFailure } from "../src/host/replacing/calls.js";

type Answer = "ok" | "fail" | "exit-failure" | "dead" | "hang";

type Route = (host: string, key?: string) => Answer;

// A worker whose calls answer as `route` says for the URL's host and the
// call's isolation key, and which
// honours its calls' signals as AnonRpcWorker does.
class FakeWorker implements ReplaceableWorker {
  ready: Promise<void>;
  closed = false;
  calls = 0;
  #becomeReady!: () => void;
  #failReady!: (e: unknown) => void;

  constructor(readonly id: number, readonly route: Route, readyNow = true) {
    this.ready = new Promise((res, rej) => {
      this.#becomeReady = res;
      this.#failReady = rej;
    });
    this.ready.catch(() => {});
    if (readyNow) this.#becomeReady();
  }

  becomeReady(): void {
    this.#becomeReady();
  }

  failReady(e: unknown): void {
    this.#failReady(e);
  }

  inits: (RequestInit | undefined)[] = [];

  fetch = (input: RequestInfo | URL, init?: RequestInit): Promise<Response> => {
    this.calls++;
    this.inits.push(init);
    const host = new URL(String(input)).host;
    if (this.closed) return Promise.reject(new Error("worker closed"));
    return new Promise((resolve, reject) => {
      init?.signal?.addEventListener("abort", () => reject(new DOMException("aborted", "AbortError")));
      const key = (init as { anonOptions?: { isolationKey?: string } })?.anonOptions?.isolationKey;
      const answer = this.route(host, key);
      const exitFailure = () =>
        Object.assign(new Error(`the exit failed the stream to ${host} under ${key}`), { torKind: "RemoteStreamError" });
      if (answer === "ok") resolve(new Response(`worker ${this.id}`));
      else if (answer === "fail") reject(new Error(`no route to ${host}`));
      else if (answer === "exit-failure") reject(exitFailure());
      else if (answer === "dead") {
        const failure = new Error("the worker failed");
        markWorkerFailure(failure);
        reject(failure);
      }
    });
  };

  close(): void {
    this.closed = true;
  }
}

function harness(
  routes: Route[],
  options: { callTimeoutMs?: number; readyTimeoutMs?: number } = {},
) {
  const workers: FakeWorker[] = [];
  const replacing = new ReplacingWorker<FakeWorker>({
    ...options,
    start: () => {
      const id = workers.length;
      const w = new FakeWorker(id, routes[Math.min(id, routes.length - 1)]);
      workers.push(w);
      return w;
    },
  });
  const text = async (url: string, init?: RequestInit) => (await replacing.fetch(url, init)).text();
  return { replacing, workers, text };
}

// The repository's file at `path`, found upward from wherever the runner put
// this test once bundled.
function findUp(path: string): URL {
  for (let dir = new URL(".", import.meta.url); ; dir = new URL("..", dir)) {
    const file = new URL(path, dir);
    if (existsSync(file)) return file;
    if (new URL("..", dir).href === dir.href) break;
  }
  throw new Error(`${path} not found above ${import.meta.url}`);
}

type Step =
  | { send: string }
  | { settle: number; outcome: "answered" | "failed" | "timeout" | "abandoned"; replace: boolean };

// The cases the Rust crate's route health runs too, so the two cannot drift.
const routeHealthCases: { cases: { name: string; steps: Step[] }[] } = JSON.parse(
  readFileSync(findUp("crates/anon-rpc/src/tests/fixtures/route-health.json"), "utf8"),
);

assert.ok(routeHealthCases.cases.length > 0);
for (const { name, steps } of routeHealthCases.cases) {
  test(`route health: ${name}`, () => {
    const health = routeHealth();
    const sent: { host: string; answers: number }[] = [];
    for (const step of steps) {
      if ("send" in step) {
        sent.push({ host: step.send, answers: health.sent(step.send) });
      } else {
        const { host, answers } = sent[step.settle];
        assert.equal(health.settled(host, step.outcome, answers), step.replace, JSON.stringify(step));
      }
    }
  });
}

const ok = () => "ok" as const;
const dead = () => "fail" as const;

test("starts a worker on the first call and keeps it while calls answer", async () => {
  const { replacing, workers, text } = harness([ok]);
  assert.equal(replacing.worker, undefined);
  assert.equal(await text("https://a.example/"), "worker 0");
  assert.equal(await text("https://b.example/"), "worker 0");
  assert.equal(workers.length, 1);
});

const keyed = (isolationKey: string) => ({ anonOptions: { isolationKey } }) as RequestInit;

test("calls under a key that keep failing or timing out keep the worker", async () => {
  const { workers, text } = harness([(_host, key) => (key === "stuck" ? "fail" : key === "silent" ? "hang" : "ok")], { callTimeoutMs: 10 });
  for (let i = 0; i < 3; i++) {
    await assert.rejects(text("https://a.example/", keyed("stuck")), /no route/);
    await assert.rejects(text("https://a.example/", keyed("silent")), (error: { code?: string }) => error.code === "timeout");
  }
  assert.equal(workers.length, 1);
  assert.equal(workers[0].closed, false);
  assert.equal(await text("https://a.example/", keyed("answers")), "worker 0");
});

for (const [label, init] of [["under a key", keyed("account:0")], ["without a key", undefined]] as const) {
  test(`a call ${label} that fails because the worker failed replaces it at once`, async () => {
    let up = true;
    const { workers, text } = harness([() => (up ? "ok" : "dead"), ok]);
    assert.equal(await text("https://a.example/", init), "worker 0");
    up = false;
    await assert.rejects(text("https://a.example/", init), /the worker failed/);
    assert.equal(workers[0].closed, true);
    assert.equal(await text("https://a.example/", init), "worker 1");
  });
}

const keyOf = (init: RequestInit | undefined) => (init as { anonOptions?: { isolationKey?: string } })?.anonOptions?.isolationKey;

test("a keyed exit failure reaches the host at its first attempt and retires nothing", async () => {
  const { workers, text } = harness([() => "exit-failure"]);
  await assert.rejects(text("https://a.example/", keyed("account:0")), (error) => isTorExitFailure(error));
  assert.deepEqual(workers[0].inits.map(keyOf), ["account:0"]);
  assert.equal(workers[0].closed, false, "a keyed exit failure counts for nothing");
});

test("replaces a worker whose first call fails", async () => {
  const { workers, text } = harness([dead, ok]);
  await assert.rejects(text("https://a.example/"), /no route/);
  assert.equal(workers[0].closed, true);
  assert.equal(await text("https://a.example/"), "worker 1");
});

test("a worker that has answered is replaced at its second failure in a row", async () => {
  let up = true;
  const { workers, text } = harness([() => (up ? "ok" : "fail"), ok]);
  assert.equal(await text("https://a.example/"), "worker 0");
  up = false;
  await assert.rejects(text("https://a.example/"));
  assert.equal(workers[0].closed, false);
  await assert.rejects(text("https://a.example/"));
  assert.equal(workers[0].closed, true);
  assert.equal(await text("https://a.example/"), "worker 1");
});

test("a failing host is not the route's fault while another host's call waits", async () => {
  const { replacing, workers } = harness([(host) => (host === "a.example" ? "fail" : "hang")]);
  const b = replacing.fetch("https://b.example/");
  b.catch(() => {});
  await assert.rejects(replacing.fetch("https://a.example/"));
  assert.equal(workers[0].closed, false, "b.example may still answer");
  replacing.close();
});

test("calls their callers abort count for nothing", async () => {
  const { replacing, workers } = harness([() => "hang"]);
  for (let i = 0; i < 3; i++) {
    const ac = new AbortController();
    const call = replacing.fetch("https://a.example/", { signal: ac.signal });
    setTimeout(() => ac.abort(), 5);
    await assert.rejects(call, (e: Error) => e.name === "AbortError");
  }
  assert.equal(workers.length, 1);
  assert.equal(workers[0].closed, false);
});

test("a request the harness refuses counts for nothing", async () => {
  const { workers, text } = harness([ok]);
  const init = { method: "POST", notPlain: () => {} } as RequestInit;
  for (let i = 0; i < 3; i++) await assert.rejects(text("https://a.example/", init), TypeError);
  assert.equal(await text("https://a.example/"), "worker 0");
  assert.equal(workers.length, 1);
});

test("a call that outlasts callTimeoutMs fails with code timeout and replaces the worker", async () => {
  const { workers, text } = harness([() => "hang", ok], { callTimeoutMs: 20 });
  await assert.rejects(text("https://a.example/"), (e: Error & { code?: string }) => e.code === "timeout");
  assert.equal(workers[0].closed, true);
  assert.equal(await text("https://a.example/"), "worker 1");
});

test("a route that answers nothing is replaced at its first timeout while calls to new hosts wait", async () => {
  const { replacing, workers } = harness([() => "hang", ok], { callTimeoutMs: 40 });
  const a = replacing.fetch("https://a.example/");
  await new Promise((resolve) => setTimeout(resolve, 20));
  const b = replacing.fetch("https://b.example/");
  b.catch(() => {});
  await assert.rejects(a, (e: Error & { code?: string }) => e.code === "timeout");
  assert.equal(workers[0].closed, true, "nothing answered during a.example's deadline");
  assert.equal(await (await replacing.fetch("https://b.example/")).text(), "worker 1");
});

test("a route that stops answering is replaced at its second timeout while calls to new hosts wait", async () => {
  let up = true;
  const { replacing, workers } = harness([() => (up ? "ok" : "hang"), ok], { callTimeoutMs: 30 });
  assert.equal(await (await replacing.fetch("https://a.example/")).text(), "worker 0");
  up = false;
  const first = replacing.fetch("https://a.example/");
  await new Promise((resolve) => setTimeout(resolve, 15));
  const second = replacing.fetch("https://a.example/");
  const c = replacing.fetch("https://c.example/");
  for (const call of [second, c]) call.catch(() => {});
  await assert.rejects(first, (e: Error & { code?: string }) => e.code === "timeout");
  assert.equal(workers[0].closed, false, "a worker that has answered survives its first failure");
  await assert.rejects(second, (e: Error & { code?: string }) => e.code === "timeout");
  assert.equal(workers[0].closed, true);
});

test("timeouts keep the route when another host answered during their deadline", async () => {
  let bAnswers = true;
  const { replacing, workers } = harness([(host) => (host === "b.example" && bAnswers ? "ok" : "hang")], {
    callTimeoutMs: 30,
  });
  await replacing.fetch("https://b.example/");
  const calls = [replacing.fetch("https://a.example/"), replacing.fetch("https://a.example/")];
  await new Promise((resolve) => setTimeout(resolve, 10));
  await replacing.fetch("https://b.example/");
  bAnswers = false;
  const b = replacing.fetch("https://b.example/");
  for (const call of [...calls, b]) call.catch(() => {});
  await Promise.allSettled(calls);
  assert.equal(workers[0].closed, false, "b.example answered while a.example waited");
  replacing.close();
});

test("the call deadline starts once the worker is ready", async () => {
  const workers: FakeWorker[] = [];
  const replacing = new ReplacingWorker<FakeWorker>({
    callTimeoutMs: 20,
    start: () => {
      const w = new FakeWorker(workers.length, ok, false);
      workers.push(w);
      setTimeout(() => w.becomeReady(), 60);
      return w;
    },
  });
  assert.equal(await (await replacing.fetch("https://a.example/")).text(), "worker 0");
});

test("a worker that fails to start is dropped, and the next call starts another", async () => {
  let attempt = 0;
  const replacing = new ReplacingWorker<FakeWorker>({
    start: async () => {
      if (attempt++ === 0) throw new Error("gateway down");
      return new FakeWorker(attempt, ok);
    },
  });
  await assert.rejects(replacing.fetch("https://a.example/"), /gateway down/);
  assert.equal(await (await replacing.fetch("https://a.example/")).text(), "worker 2");
});

test("a worker not ready within readyTimeoutMs is closed, and the next call starts another", async () => {
  const workers: FakeWorker[] = [];
  const replacing = new ReplacingWorker<FakeWorker>({
    readyTimeoutMs: 20,
    start: () => {
      const w = new FakeWorker(workers.length, ok, workers.length > 0);
      workers.push(w);
      return w;
    },
  });
  await assert.rejects(replacing.fetch("https://a.example/"), (e: Error & { code?: string }) => e.code === "timeout");
  assert.equal(workers[0].closed, true);
  assert.equal(await (await replacing.fetch("https://a.example/")).text(), "worker 1");
});

test("close() fails calls waiting for the worker and every later call", async () => {
  const workers: FakeWorker[] = [];
  const replacing = new ReplacingWorker<FakeWorker>({
    start: () => {
      const w = new FakeWorker(workers.length, ok, false);
      workers.push(w);
      return w;
    },
  });
  const waiting = replacing.fetch("https://a.example/");
  await Promise.resolve();
  replacing.close();
  const closed = (e: Error & { code?: string }) => e.code === "closed";
  await assert.rejects(waiting, closed);
  await assert.rejects(replacing.fetch("https://a.example/"), closed);
  assert.equal(workers[0].closed, true);
});

test("a start that finishes after close() has its worker closed", async () => {
  let finish!: (w: FakeWorker) => void;
  const replacing = new ReplacingWorker<FakeWorker>({ start: () => new Promise((r) => (finish = r)) });
  const waiting = replacing.fetch("https://a.example/");
  waiting.catch(() => {});
  await Promise.resolve();
  replacing.close();
  const late = new FakeWorker(0, ok);
  finish(late);
  await assert.rejects(waiting);
  await new Promise((r) => setTimeout(r, 0));
  assert.equal(late.closed, true);
});

test("the caller's signal still reaches the call after its response", async () => {
  let callSignal: AbortSignal | undefined;
  const replacing = new ReplacingWorker({
    start: () => ({
      ready: Promise.resolve(),
      close() {},
      fetch: async (_input: RequestInfo | URL, init?: RequestInit) => {
        callSignal = init?.signal ?? undefined;
        return new Response("streaming");
      },
    }),
  });
  const ac = new AbortController();
  await replacing.fetch("https://a.example/", { signal: ac.signal });
  await new Promise((r) => setTimeout(r, 40));
  assert.equal(callSignal?.aborted, false);
  ac.abort();
  assert.equal(callSignal?.aborted, true, "the caller's abort reaches the body");

  // A body read to its end leaves nothing on the caller's signal.
  const later = new AbortController();
  assert.equal(await (await replacing.fetch("https://a.example/", { signal: later.signal })).text(), "streaming");
  later.abort();
  assert.equal(callSignal?.aborted, false);
});

test("a caller's abort rejects with the caller's reason, while waiting for a worker or an answer", async () => {
  for (const [stage, reason] of [
    ["start", new Error("gave up at start")],
    ["answer", new Error("gave up at answer")],
    ["answer", null],
  ] as const) {
    const replacing = new ReplacingWorker<FakeWorker>({
      start: () => new FakeWorker(0, () => "hang", stage === "answer"),
    });
    const ac = new AbortController();
    const call = replacing.fetch("https://a.example/", { signal: ac.signal });
    setTimeout(() => ac.abort(reason), 5);
    await assert.rejects(call, (e) => e === reason);
    replacing.close();
  }
});

test("a call whose caller aborts while the worker fails it leaves no unhandled rejection", async () => {
  const unhandled: unknown[] = [];
  const onUnhandled = (e: unknown) => unhandled.push(e);
  process.on("unhandledRejection", onUnhandled);
  try {
    const ac = new AbortController();
    const replacing = new ReplacingWorker({
      start: () => ({
        ready: Promise.resolve(),
        close() {},
        fetch: () => {
          ac.abort();
          return Promise.reject(new Error("tls handshake eof"));
        },
      }),
    });
    await assert.rejects(replacing.fetch("https://a.example/", { signal: ac.signal }), (e: Error) => e.name === "AbortError");
    await new Promise((r) => setTimeout(r, 10));
    assert.deepEqual(unhandled, []);
  } finally {
    process.off("unhandledRejection", onUnhandled);
  }
});

test("readyTimeoutMs also bounds a start that never returns a worker", async () => {
  let starts = 0;
  let firstSignal: AbortSignal | undefined;
  const replacing = new ReplacingWorker<FakeWorker>({
    readyTimeoutMs: 20,
    start: (signal) => {
      if (starts++ === 0) {
        firstSignal = signal;
        return new Promise<FakeWorker>(() => {});
      }
      return new FakeWorker(1, ok);
    },
  });
  await assert.rejects(replacing.fetch("https://a.example/"), (e: Error & { code?: string }) => e.code === "timeout");
  assert.equal(firstSignal?.aborted, true, "the stuck start is told to stop");
  assert.equal(await (await replacing.fetch("https://a.example/")).text(), "worker 1");
});

// A pool whose nth worker answers as routes[n] says (the last route repeats).
function pool(routes: ((host: string) => Answer)[], options: Omit<WorkerPoolOptions<FakeWorker>, "start">) {
  const workers: FakeWorker[] = [];
  const p = new WorkerPool<FakeWorker>({
    ...options,
    start: () => {
      const id = workers.length;
      const w = new FakeWorker(id, routes[Math.min(id, routes.length - 1)]);
      workers.push(w);
      return w;
    },
  });
  const text = async (group: string, init?: RequestInit) => (await p.group(group).fetch(`https://${group}.example/`, init)).text();
  return { pool: p, workers, text };
}

const tick = (ms = 0) => new Promise((resolve) => setTimeout(resolve, ms));

type PoolStep = {
  call?: string;
  hold?: boolean;
  group?: string;
  ready?: string;
  abort?: number;
  answers?: number;
  fails?: number;
  code?: string;
  failStarts?: boolean;
  idle?: number;
  closeGroup?: string;
  closePool?: boolean;
  started?: number;
  closed?: number[];
  open?: number[];
};

// The cases the Rust crate's pool runs too, so the two cannot drift.
const poolCases: { cases: { name: string; maxWorkers: number; spare?: number; idleCloseMs?: number; steps: PoolStep[] }[] } =
  JSON.parse(readFileSync(findUp("crates/anon-rpc/src/tests/fixtures/worker-pool.json"), "utf8"));
assert.ok(poolCases.cases.length > 0);

for (const { name, steps, ...options } of poolCases.cases) {
  test(`worker pool: ${name}`, { timeout: 5_000 }, async () => {
    const workers: FakeWorker[] = [];
    let failStarts = false;
    const p = new WorkerPool<FakeWorker>({
      ...options,
      start: () => {
        const w = new FakeWorker(workers.length, (host) => (host.startsWith("held.") ? "hang" : "ok"), !failStarts);
        if (failStarts) w.failReady(new Error("start failed"));
        workers.push(w);
        return w;
      },
    });
    const calls: { result: Promise<string>; caller: AbortController }[] = [];
    for (const step of steps) {
      const at = JSON.stringify(step);
      if (step.call !== undefined) {
        const caller = new AbortController();
        const url = `https://${step.hold ? "held" : "ok"}.${step.call}.example/`;
        const result = (async () => (await p.group(step.call!).fetch(url, { signal: caller.signal })).text())();
        result.catch(() => {});
        calls.push({ result, caller });
        await tick(10);
      } else if (step.group !== undefined) {
        p.group(step.group);
        await tick(10);
      } else if (step.ready !== undefined) {
        const taken = workers.reduce((n, w) => n + w.calls, 0);
        await p.group(step.ready).ready();
        assert.equal(workers.reduce((n, w) => n + w.calls, 0), taken, `${at}: ready sent no call`);
      } else if (step.abort !== undefined) {
        calls[step.abort].caller.abort(new Error("aborted"));
        await tick(10);
      } else if (step.answers !== undefined) {
        await calls[step.answers].result;
      } else if (step.fails !== undefined) {
        await assert.rejects(calls[step.fails].result, { code: step.code }, at);
      } else if (step.failStarts !== undefined) {
        failStarts = step.failStarts;
      } else if (step.idle !== undefined) {
        await tick(step.idle);
      } else if (step.closeGroup !== undefined) {
        p.group(step.closeGroup).close();
        await tick(10);
      } else if (step.closePool) {
        p.close();
        await tick(10);
      } else if (step.started !== undefined) {
        assert.equal(workers.length, step.started, at);
      } else {
        for (const n of step.closed ?? []) assert.equal(workers[n].closed, true, at);
        for (const n of step.open ?? []) assert.equal(workers[n].closed, false, at);
      }
    }
  });
}

// A pool whose workers answer group "a" with a body that streams until
// `finish` runs, and every other group at once. With `headsLater`, a's
// response itself waits for `answer`.
function streaming(options: Omit<WorkerPoolOptions<FakeWorker>, "start">, headsLater = false) {
  const workers: FakeWorker[] = [];
  let finish = () => {};
  let answer = () => {};
  const p = new WorkerPool<FakeWorker>({
    ...options,
    start: () => {
      const w = new FakeWorker(workers.length, () => "ok");
      const answerAtOnce = w.fetch;
      w.fetch = (input, init) => {
        if (!String(input).startsWith("https://a.")) return answerAtOnce(input, init);
        w.calls++;
        const body = new ReadableStream<Uint8Array>({
          start: (controller) => {
            controller.enqueue(new TextEncoder().encode("part "));
            finish = () => {
              if (w.closed) controller.error(new Error("worker closed"));
              else {
                controller.enqueue(new TextEncoder().encode(`of worker ${w.id}`));
                controller.close();
              }
            };
          },
        });
        if (!headsLater) return Promise.resolve(new Response(body));
        return new Promise<Response>((resolve) => (answer = () => resolve(new Response(body))));
      };
      workers.push(w);
      return w;
    },
  });
  return { pool: p, workers, finish: () => finish(), answer: () => answer() };
}

test("a drained worker stays open while a response body is still being read", { timeout: 5_000 }, async () => {
  const { pool: p, workers, finish } = streaming({ maxWorkers: 1 });
  const a = await p.group("a").fetch("https://a.example/");
  const b = p.group("b").fetch("https://b.example/");
  await tick(10);
  assert.equal(workers[0].closed, false, "the body is still arriving");
  finish();
  assert.equal(await a.text(), "part of worker 0");
  assert.equal(await (await b).text(), "worker 1");
  assert.equal(workers[0].closed, true);
  p.close();
});

test("a worker drained before its response arrives stays open while the body is read", { timeout: 5_000 }, async () => {
  const { pool: p, workers, finish, answer } = streaming({ maxWorkers: 1 }, true);
  const a = p.group("a").fetch("https://a.example/");
  await tick();
  const b = p.group("b").fetch("https://b.example/");
  await tick();
  answer();
  const response = await a;
  await tick(10);
  assert.equal(workers[0].closed, false, "the body is still arriving");
  finish();
  assert.equal(await response.text(), "part of worker 0");
  assert.equal(await (await b).text(), "worker 1");
  p.close();
});

test("a group drained as it takes its place, with nothing pending, frees the place for the next", { timeout: 5_000 }, async () => {
  const { pool: p, workers, finish } = streaming({ maxWorkers: 1 });
  const a = await p.group("a").fetch("https://a.example/");
  const ac = new AbortController();
  const b = p.group("b").fetch("https://b.example/", { signal: ac.signal });
  await tick();
  ac.abort(new Error("gave up"));
  await assert.rejects(b, /gave up/);
  const c = p.group("c").fetch("https://c.example/");
  await tick();
  finish();
  await a.text();
  assert.match(await (await c).text(), /^worker \d$/);
  assert.equal(workers[0].closed, true);
  p.close();
});

test("a drained worker closes callTimeoutMs after it was drained, read or not", { timeout: 5_000 }, async () => {
  const { pool: p, workers } = streaming({ maxWorkers: 1, callTimeoutMs: 100 });
  const a = await p.group("a").fetch("https://a.example/");
  const b = p.group("b").fetch("https://b.example/");
  await tick(30);
  assert.equal(workers[0].closed, false, "open until the deadline");
  assert.equal(await (await b).text(), "worker 1");
  assert.equal(workers[0].closed, true);
  void a.body?.cancel().catch(() => {});
  p.close();
});

test("a group's idleCloseMs overrides the pool's", async () => {
  const { pool: p, workers } = pool([ok], { maxWorkers: 2, idleCloseMs: 20 });
  await p.group("kept", { idleCloseMs: 1_000 }).ready();
  await tick(40);
  assert.equal(workers[0].closed, false);
  p.close();
});

test("a group's callTimeoutMs overrides the pool's", async () => {
  const { pool: p } = pool([() => "hang"], { maxWorkers: 2, callTimeoutMs: 20 });
  const settled: string[] = [];
  const ac = new AbortController();
  const call = (key: string, group: ReturnType<typeof p.group>) =>
    group.fetch("https://a.example/", { signal: ac.signal }).catch((e: { code?: string; name: string }) => {
      settled.push(`${key} ${e.code ?? e.name}`);
    });
  const download = call("download", p.group("download", { callTimeoutMs: 1_000 }));
  await call("read", p.group("read"));
  await tick(60);
  assert.deepEqual(settled, ["read timeout"]);
  ac.abort(Object.assign(new Error("enough"), { code: "aborted" }));
  await download;
  assert.deepEqual(settled, ["read timeout", "download aborted"]);
  p.close();
});

test("a worker retired from a dead route frees its place for the group's next worker", async () => {
  const { pool: p, workers, text } = pool([dead, ok], { maxWorkers: 1 });
  await assert.rejects(text("a"), /no route/);
  assert.equal(workers[0].closed, true);
  assert.equal(await text("a"), "worker 1");
  p.close();
});

test("a caller's abort ends its call's wait for a place", async () => {
  const { pool: p, text } = pool([ok], { maxWorkers: 1 });
  await text("a");
  const ac = new AbortController();
  const b = text("b", { signal: ac.signal });
  ac.abort(new Error("gave up"));
  await assert.rejects(b, /gave up/);
  p.close();
});

test("a group closed before its start ran frees the spare's place", async () => {
  const { pool: p, text } = pool([ok], { maxWorkers: 1, spare: 1, readyTimeoutMs: 200 });
  const a = p.group("a");
  void a.ready().catch(() => {});
  a.close();
  assert.equal(await text("b"), "worker 0");
  p.close();
});

test("a pool refuses a group's negative deadlines", () => {
  const p = new WorkerPool({ start: () => new FakeWorker(0, ok), maxWorkers: 1 });
  assert.throws(() => p.group("a", { idleCloseMs: -1 }), { code: "unsupported" });
  assert.throws(() => p.group("a", { callTimeoutMs: -1 }), { code: "unsupported" });
  p.close();
});

test("worker-defined fields reach the worker through a replacing worker and a pool group (§9.3)", async () => {
  const { replacing, workers } = harness([ok]);
  const init = { method: "POST", isolationKey: "account-1" } as RequestInit;
  await (await replacing.fetch("https://a.example/", init)).text();
  assert.equal((workers[0].inits[0] as Record<string, unknown>).isolationKey, "account-1");
  replacing.close();

  const { pool: p, workers: pooled, text } = pool([ok], { maxWorkers: 2 });
  await text("a", { isolationKey: "account-2" } as RequestInit);
  assert.equal((pooled[0].inits[0] as Record<string, unknown>).isolationKey, "account-2");
  p.close();
});

test("a call whose anon options are not of their type fails before it is sent and counts for nothing", async () => {
  const { replacing, workers, text } = harness([ok]);
  await replacing.ready();
  const bad = [null, "account", ["a"], { isolationKey: 42 }, { isolationKey: null }];
  for (const anonOptions of bad) {
    const call = replacing.fetch("https://a.example/", { anonOptions } as unknown as RequestInit);
    await assert.rejects(call, { code: "unsupported" }, JSON.stringify(anonOptions));
  }
  assert.equal(await text("https://a.example/"), "worker 0");
  assert.deepEqual([workers.length, workers[0].calls], [1, 1]);
  replacing.close();
});

test("a replacing worker and a pool group take init as it is when called, not when their worker is ready", async () => {
  const late = new FakeWorker(0, ok, false);
  const replacing = new ReplacingWorker<FakeWorker>({ start: () => late });
  const init = { anonOptions: { isolationKey: "a" }, bytes: new Uint8Array([1]) };
  const call = replacing.fetch("https://a.example/", init as RequestInit);
  init.anonOptions.isolationKey = "b";
  init.bytes[0] = 2;
  late.becomeReady();
  await (await call).text();
  const sent = late.inits[0] as Record<string, unknown>;
  assert.deepEqual([sent.anonOptions, sent.bytes], [{ isolationKey: "a" }, new Uint8Array([1])]);
  replacing.close();

  // Each member is read once, and an undefined one is copied as undefined
  // (§9.4).
  const later = new FakeWorker(2, ok, false);
  const wrapped = new ReplacingWorker<FakeWorker>({ start: () => later });
  let reads = 0;
  const odd = {
    options: { a: undefined as string | undefined },
    get key() {
      return reads++ === 0 ? "a" : "b";
    },
  };
  const oddCall = wrapped.fetch("https://a.example/", odd as unknown as RequestInit);
  odd.options.a = "later";
  later.becomeReady();
  await (await oddCall).text();
  const oddSent = later.inits[0] as Record<string, unknown>;
  assert.deepEqual([oddSent.key, oddSent.options, reads], ["a", { a: undefined }, 1]);
  // A forwarded value that is not plain rejects the call (§9.1).
  await assert.rejects(wrapped.fetch("https://a.example/", { when: new Date() } as unknown as RequestInit), TypeError);
  wrapped.close();

  const queued = new FakeWorker(1, ok, false);
  const p = new WorkerPool<FakeWorker>({ start: () => queued, maxWorkers: 1 });
  const grouped = { anonOptions: { isolationKey: "a" } } as RequestInit & { anonOptions: { isolationKey: string } };
  const groupCall = p.group("g").fetch("https://g.example/", grouped);
  grouped.anonOptions.isolationKey = "b";
  queued.becomeReady();
  await (await groupCall).text();
  assert.deepEqual((queued.inits[0] as Record<string, unknown>).anonOptions, { isolationKey: "a" });
  await assert.rejects(p.group("g").fetch("https://g.example/", { when: new Date() } as unknown as RequestInit), TypeError);
  p.close();
});

test("a replacing worker and a pool group follow a signal init inherits", async () => {
  const replacing = new ReplacingWorker<FakeWorker>({ start: () => new FakeWorker(0, () => "hang") });
  const ac = new AbortController();
  const call = replacing.fetch("https://a.example/", Object.create({ signal: ac.signal }) as RequestInit);
  ac.abort();
  await assert.rejects(call, { name: "AbortError" });
  replacing.close();

  const p = new WorkerPool<FakeWorker>({ start: () => new FakeWorker(1, () => "hang"), maxWorkers: 1 });
  const pooled = new AbortController();
  const groupCall = p.group("g").fetch("https://g.example/", Object.create({ signal: pooled.signal }) as RequestInit);
  pooled.abort();
  await assert.rejects(groupCall, { name: "AbortError" });
  p.close();
});

test("a pool refuses a budget it cannot keep", () => {
  const start = () => new FakeWorker(0, ok);
  assert.throws(() => new WorkerPool({ start, maxWorkers: 0 }), { code: "unsupported" });
  assert.throws(() => new WorkerPool({ start, maxWorkers: 1, spare: 2 }), { code: "unsupported" });
  assert.throws(() => new WorkerPool({ start, maxWorkers: 1, idleCloseMs: -1 }), { code: "unsupported" });
  // The deadlines the native lanes' pools refuse, refused here too.
  for (const deadline of [-1, Number.NaN, Infinity]) {
    assert.throws(() => new WorkerPool({ start, maxWorkers: 1, callTimeoutMs: deadline }), { code: "unsupported" });
    assert.throws(() => new WorkerPool({ start, maxWorkers: 1, readyTimeoutMs: deadline }), { code: "unsupported" });
    assert.throws(() => new ReplacingWorker({ start, callTimeoutMs: deadline }), { code: "unsupported" });
    assert.throws(() => new ReplacingWorker({ start, readyTimeoutMs: deadline }), { code: "unsupported" });
  }
  assert.throws(() => new WorkerPool({ start, maxWorkers: 1.5 }), { code: "unsupported" });
  new WorkerPool({ start, maxWorkers: 1, callTimeoutMs: 1.5 }).close();
});

const PINNED = "0x" + "01".repeat(32);
const EXPECTED = "0x" + "ab".repeat(32);

// Workers whose ready rejects as a specifier pinning another bundle does,
// counting the starts.
function refusing() {
  const started: FakeWorker[] = [];
  const start = () => {
    const worker = new FakeWorker(started.length, ok, false);
    worker.failReady(new WorkerHashMismatchError(EXPECTED, PINNED));
    started.push(worker);
    return worker;
  };
  return { start, started };
}

const isRefusal = (error: unknown) => {
  assert.ok(error instanceof WorkerHashMismatchError, String(error));
  assert.equal(error.expectedWorkerHash, EXPECTED);
  assert.equal(error.actualWorkerHash, PINNED);
  return true;
};

test("a refused bundle hash starts no other worker until close()", async () => {
  const { start, started } = refusing();
  const replacing = new ReplacingWorker({ start });
  const errors: unknown[] = [];
  for (let i = 0; i < 3; i++) errors.push(await replacing.fetch("https://a.example/").catch((e) => e));
  errors.push(await replacing.ready().catch((e) => e));
  assert.ok(errors.every(isRefusal));
  assert.ok(errors.every((error) => error === errors[0]), "the same error");
  assert.equal(started.length, 1);
  replacing.close();
  await assert.rejects(replacing.fetch("https://a.example/"), { code: "closed" });
  assert.equal(started.length, 1);
});

test("another start failure still starts the next worker", async () => {
  let n = 0;
  const replacing = new ReplacingWorker({
    start: () => {
      const worker = new FakeWorker(n++, ok, false);
      if (n === 1) worker.failReady(new Error("no guard answered"));
      else worker.becomeReady();
      return worker;
    },
  });
  await assert.rejects(replacing.fetch("https://a.example/"), /no guard answered/);
  assert.equal(await (await replacing.fetch("https://a.example/")).text(), "worker 1");
  assert.equal(n, 2);
});

test("a refused bundle hash fails every later start, later group() and spare refill of a pool", async () => {
  const { start, started } = refusing();
  const p = new WorkerPool({ start, maxWorkers: 3, spare: 1 });
  // The first group starts the spare, which refuses the hash.
  const a = p.group("a");
  const b = p.group("b");
  let refused: unknown;
  while (refused === undefined) {
    try {
      p.group("c");
      await tick(5);
    } catch (error) {
      refused = error;
    }
  }
  isRefusal(refused);
  const errors = [
    await a.fetch("https://a.example/").catch((e) => e),
    await b.fetch("https://b.example/").catch((e) => e),
    await a.ready().catch((e) => e),
    await b.fetch("https://b.example/").catch((e) => e),
  ];
  assert.ok(errors.every(isRefusal));
  assert.equal(started.length, 1);
  p.close();
});

test("a refused bundle hash leaves a running group and fails later groups", async () => {
  const refused = refusing();
  let first = true;
  const start = () => (first ? ((first = false), new FakeWorker(0, ok)) : refused.start());
  const p = new WorkerPool({ start, maxWorkers: 2 });
  const a = p.group("a");
  assert.equal(await (await a.fetch("https://a.example/")).text(), "worker 0");
  await assert.rejects(p.group("b").fetch("https://b.example/"), isRefusal);
  assert.throws(() => p.group("c"), isRefusal);
  // The running group's worker passed its own hash check.
  assert.equal(await (await a.fetch("https://a.example/")).text(), "worker 0");
  p.close();
});

test("a refused bundle hash fails a group waiting for a place", async () => {
  const { start, started } = refusing();
  const p = new WorkerPool({ start, maxWorkers: 1 });
  const calls = [p.group("a").fetch("https://a.example/"), p.group("b").fetch("https://b.example/")];
  for (const call of calls) await assert.rejects(call, isRefusal);
  assert.equal(started.length, 1);
  p.close();
});

// A replacing worker whose calls answer with a body that sends "part " and
// then nothing.
function slowBody(options: { callTimeoutMs?: number } = {}) {
  const workers: FakeWorker[] = [];
  const replacing = new ReplacingWorker<FakeWorker>({
    ...options,
    start: () => {
      const w = new FakeWorker(workers.length, ok);
      const answerAtOnce = w.fetch;
      w.fetch = (input, init) => {
        if (!String(input).startsWith("https://slow.")) return answerAtOnce(input, init);
        w.calls++;
        const body = new ReadableStream<Uint8Array>({
          start: (controller) => {
            controller.enqueue(new TextEncoder().encode("part "));
          },
        });
        return Promise.resolve(new Response(body));
      };
      workers.push(w);
      return w;
    },
  });
  return { replacing, workers };
}

test("a body still open at callTimeoutMs errors with code timeout, and the worker stays", { timeout: 5_000 }, async () => {
  const { replacing, workers } = slowBody({ callTimeoutMs: 50 });
  const response = await replacing.fetch("https://slow.example/");
  const reader = response.body!.getReader();
  assert.equal(new TextDecoder().decode((await reader.read()).value), "part ");
  await assert.rejects(reader.read(), { code: "timeout" });
  assert.equal(workers[0].closed, false);
  assert.equal(await (await replacing.fetch("https://a.example/")).text(), "worker 0");
});

test("a replacing worker sends calls in the order they were made, with a signal or without (§8)", async () => {
  const sent: string[] = [];
  const worker: ReplaceableWorker = {
    ready: Promise.resolve(),
    fetch: async (input) => (sent.push(String(input)), new Response("ok")),
    close: () => {},
  };
  const replacing = new ReplacingWorker({ start: () => worker });
  const signal = new AbortController().signal;
  const made = ["https://a.example/", "https://b.example/", "https://c.example/"];
  await Promise.all(made.map((url, i) => replacing.fetch(url, i % 2 ? undefined : { signal })));
  assert.deepEqual(sent, made);
  sent.length = 0;
  await Promise.all(made.map((url, i) => replacing.fetch(url, i % 2 ? undefined : { signal })));
  assert.deepEqual(sent, made);
});
