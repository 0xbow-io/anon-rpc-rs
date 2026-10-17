// combineSignals: the AbortSignal.any and AbortSignal.timeout stand-in.

import { test } from "node:test";
import assert from "node:assert/strict";
import { combineSignals } from "../src/host/abort.js";

test("a combined signal aborts with the first input's reason", () => {
  const a = new AbortController();
  const b = new AbortController();
  const { signal } = combineSignals([a.signal, b.signal]);
  b.abort("b went");
  a.abort("a went");
  assert.equal(signal.reason, "b went");
});

test("an input already aborted aborts the combined signal at once", () => {
  const a = new AbortController();
  a.abort("gone");
  assert.equal(combineSignals([a.signal, new AbortController().signal]).signal.reason, "gone");
});

test("the deadline aborts with a TimeoutError", (t) => {
  t.mock.timers.enable({ apis: ["setTimeout"] });
  const { signal } = combineSignals([new AbortController().signal], 15_000);
  t.mock.timers.tick(14_999);
  assert.equal(signal.aborted, false);
  t.mock.timers.tick(1);
  assert.equal((signal.reason as DOMException).name, "TimeoutError");
});

test("release detaches from the inputs and stops the deadline", (t) => {
  t.mock.timers.enable({ apis: ["setTimeout"] });
  const lifetime = new AbortController();
  const { signal, release } = combineSignals([lifetime.signal], 15_000);
  release();
  t.mock.timers.tick(15_000);
  lifetime.abort("closed");
  assert.equal(signal.aborted, false);
});
