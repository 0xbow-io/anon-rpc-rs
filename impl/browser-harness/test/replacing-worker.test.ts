import { test } from "node:test";
import assert from "node:assert/strict";
import { ReplacingWorker, type ReplaceableWorker } from "../src/host/replacing-worker.js";

type Answer = "ok" | "fail" | "hang";

// A worker whose calls answer as `route` says for the URL's host, and which
// honours its calls' signals as AnonRpcWorker does.
class FakeWorker implements ReplaceableWorker {
  ready: Promise<void>;
  closed = false;
  calls = 0;
  #becomeReady!: () => void;
  #failReady!: (e: unknown) => void;

  constructor(readonly id: number, readonly route: (host: string) => Answer, readyNow = true) {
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

  fetch = (input: RequestInfo | URL, init?: RequestInit): Promise<Response> => {
    this.calls++;
    const host = new URL(String(input)).host;
    if (this.closed) return Promise.reject(new Error("worker closed"));
    return new Promise((resolve, reject) => {
      init?.signal?.addEventListener("abort", () => reject(new DOMException("aborted", "AbortError")));
      const answer = this.route(host);
      if (answer === "ok") resolve(new Response(`worker ${this.id}`));
      else if (answer === "fail") reject(new Error(`no route to ${host}`));
    });
  };

  close(): void {
    this.closed = true;
  }
}

function harness(routes: ((host: string) => Answer)[], options: { callTimeoutMs?: number; readyTimeoutMs?: number } = {}) {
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

const ok = () => "ok" as const;
const dead = () => "fail" as const;

test("starts a worker on the first call and keeps it while calls answer", async () => {
  const { replacing, workers, text } = harness([ok]);
  assert.equal(replacing.worker, undefined);
  assert.equal(await text("https://a.example/"), "worker 0");
  assert.equal(await text("https://b.example/"), "worker 0");
  assert.equal(workers.length, 1);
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
