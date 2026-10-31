import { test } from "node:test";
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import {
  ReplacingWorker,
  WorkerPool,
  routeHealth,
  type ReplaceableWorker,
  type WorkerPoolOptions,
} from "../src/host/replacing-worker.js";

type Answer = "ok" | "fail" | "hang";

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
      const answer = this.route(host, (init as { anonOptions?: { isolationKey?: string } })?.anonOptions?.isolationKey);
      if (answer === "ok") resolve(new Response(`worker ${this.id}`));
      else if (answer === "fail") reject(new Error(`no route to ${host}`));
    });
  };

  close(): void {
    this.closed = true;
  }
}

function harness(routes: Route[], options: { callTimeoutMs?: number; readyTimeoutMs?: number } = {}) {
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
  | { send: string; key?: string }
  | { settle: number; outcome: "answered" | "failed" | "timeout" | "abandoned"; replace: boolean };

// The cases the Rust crate's route health runs too, so the two cannot drift.
const routeHealthCases: { cases: { name: string; steps: Step[] }[] } = JSON.parse(
  readFileSync(findUp("crates/anon-rpc/src/tests/fixtures/route-health.json"), "utf8"),
);

assert.ok(routeHealthCases.cases.length > 0);
for (const { name, steps } of routeHealthCases.cases) {
  test(`route health: ${name}`, () => {
    const health = routeHealth();
    const sent: { host: string; key?: string; answers: number }[] = [];
    for (const step of steps) {
      if ("send" in step) {
        sent.push({ host: step.send, key: step.key, answers: health.sent(step.send, step.key) });
      } else {
        const { host, key, answers } = sent[step.settle];
        assert.equal(health.settled(host, step.outcome, answers, key), step.replace, JSON.stringify(step));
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

test("a key whose calls keep failing replaces the worker while other keys answer", async () => {
  const keyed = (isolationKey: string) => ({ anonOptions: { isolationKey } }) as RequestInit;
  const { workers, text } = harness([(_host, key) => (key === "stuck" ? "fail" : "ok"), ok]);
  for (let i = 0; i < 2; i++) {
    assert.equal(await text("https://a.example/", keyed("answers")), "worker 0");
    await assert.rejects(text("https://a.example/", keyed("stuck")), /no route/);
  }
  assert.equal(workers[0].closed, true);
  assert.equal(await text("https://a.example/", keyed("stuck")), "worker 1");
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

test("the caller's signal still reaches the call after its response; the deadline does not", async () => {
  let callSignal: AbortSignal | undefined;
  const replacing = new ReplacingWorker({
    callTimeoutMs: 20,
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
  assert.equal(callSignal?.aborted, false, "the deadline stopped at the response");
  ac.abort();
  assert.equal(callSignal?.aborted, true, "the caller's abort reaches the body");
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

// A pool whose nth worker answers as routes[n] says (the last route repeats),
// and whose start fails while `failStart` says so.
function pool(routes: ((host: string) => Answer)[], options: Omit<WorkerPoolOptions<FakeWorker>, "start">) {
  const workers: FakeWorker[] = [];
  let failStart = false;
  const p = new WorkerPool<FakeWorker>({
    ...options,
    start: () => {
      if (failStart) throw new Error("start failed");
      const id = workers.length;
      const w = new FakeWorker(id, routes[Math.min(id, routes.length - 1)]);
      workers.push(w);
      return w;
    },
  });
  const text = async (group: string, init?: RequestInit) => (await p.group(group).fetch(`https://${group}.example/`, init)).text();
  return { pool: p, workers, text, failStarts: (v: boolean) => (failStart = v) };
}

const tick = (ms = 0) => new Promise((resolve) => setTimeout(resolve, ms));
const closedCode = (e: Error & { code?: string }) => e.code === "closed";

// Calls to a host in `held` wait until the host is let go.
function holding() {
  const held = new Set<string>();
  return { held, route: (host: string): Answer => (held.has(host) ? "hang" : "ok") };
}

test("a pool counts every live worker, and a new group waits for a place rather than share a worker", { timeout: 5_000 }, async () => {
  const { held, route } = holding();
  const { pool: p, workers, text } = pool([route], { maxWorkers: 2 });
  held.add("a.example").add("b.example");
  const ac = new AbortController();
  const a = text("a", { signal: ac.signal });
  const b = text("b", { signal: ac.signal });
  const c = text("c");
  await tick(10);
  assert.equal(workers.length, 2, "the third group waits");
  ac.abort(new Error("done"));
  await assert.rejects(a, /done/);
  await assert.rejects(b, /done/);
  assert.equal(await c, "worker 2");
  assert.equal(workers[0].closed, true, "the least recently used group gave up its place");
  assert.equal(workers[1].closed, false);
  p.close();
});

test("a group drained for a waiting group takes no new calls, and the groups take turns", { timeout: 5_000 }, async () => {
  const { held, route } = holding();
  const { pool: p, workers, text } = pool([route], { maxWorkers: 1 });
  held.add("a.example");
  const ac = new AbortController();
  const a1 = text("a", { signal: ac.signal });
  await tick();
  const b = text("b");
  await tick();
  held.delete("a.example");
  const a2 = text("a");
  await tick(10);
  assert.equal(workers.length, 1, "a's next call waits for a place instead of joining the drained worker");
  assert.equal(workers[0].calls, 1);
  ac.abort(new Error("done"));
  await assert.rejects(a1, /done/);
  assert.equal(await b, "worker 1");
  assert.equal(await a2, "worker 2", "b in turn gives up its place to a");
  assert.equal(workers[1].closed, true);
  p.close();
});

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

test("spares start with the first group and go to the next group that needs a worker", async () => {
  const { pool: p, workers, text } = pool([ok], { maxWorkers: 2, spare: 1 });
  assert.equal(workers.length, 0, "nothing starts before the first group");
  p.group("a");
  await tick();
  assert.equal(workers.length, 1);
  assert.equal(await text("a"), "worker 0");
  await tick();
  assert.equal(workers.length, 2, "a new spare replaces the one taken");
  assert.equal(await text("b"), "worker 1");
  await tick();
  assert.equal(workers.length, 2, "no spare past maxWorkers");
  p.close();
});

test("idleCloseMs closes an unused group's worker and frees its place; the group's next call starts another", async () => {
  const { pool: p, workers, text } = pool([ok], { maxWorkers: 1, idleCloseMs: 20 });
  assert.equal(await text("a"), "worker 0");
  await tick(40);
  assert.equal(workers[0].closed, true);
  assert.equal(await text("b"), "worker 1");
  p.group("b").close();
  assert.equal(await text("a"), "worker 2");
  p.close();
});

test("a group's idleCloseMs overrides the pool's", async () => {
  const { pool: p, workers } = pool([ok], { maxWorkers: 2, idleCloseMs: 20 });
  await p.group("kept", { idleCloseMs: 1_000 }).ready();
  await tick(40);
  assert.equal(workers[0].closed, false);
  p.close();
});

test("ready() starts a group's worker without a call", async () => {
  const { pool: p, workers } = pool([ok], { maxWorkers: 1 });
  await p.group("a").ready();
  assert.equal(workers.length, 1);
  assert.equal(workers[0].calls, 0);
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

test("a spare that fails to start frees its place and starts no other until a group needs one", async () => {
  const { pool: p, workers, text, failStarts } = pool([ok], { maxWorkers: 1, spare: 1 });
  failStarts(true);
  p.group("a");
  await tick(10);
  assert.equal(workers.length, 0);
  failStarts(false);
  assert.equal(await text("a"), "worker 0");
  p.close();
});

test("close() closes every group and spare, and fails waiting and later calls with code closed", async () => {
  const { held, route } = holding();
  const { pool: p, workers, text } = pool([route], { maxWorkers: 2, spare: 1 });
  held.add("a.example").add("b.example");
  const ac = new AbortController();
  void text("a", { signal: ac.signal }).catch(() => {});
  void text("b", { signal: ac.signal }).catch(() => {});
  const c = text("c");
  await tick();
  p.close();
  await assert.rejects(c, closedCode);
  assert.ok(workers.every((w) => w.closed), "a drained worker closes with its pool");
  ac.abort();
  assert.throws(() => p.group("a"), closedCode);
});

test("a group closed before its start ran frees the spare's place", async () => {
  const { pool: p, text } = pool([ok], { maxWorkers: 1, spare: 1, readyTimeoutMs: 200 });
  const a = p.group("a");
  void a.ready().catch(() => {});
  a.close();
  assert.equal(await text("b"), "worker 0");
  p.close();
});

test("a pool refuses a group's negative idleCloseMs", () => {
  const p = new WorkerPool({ start: () => new FakeWorker(0, ok), maxWorkers: 1 });
  assert.throws(() => p.group("a", { idleCloseMs: -1 }), { code: "unsupported" });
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
