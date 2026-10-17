// Keeps a Firefox event page loaded while a worker has work in flight.
//
// Firefox suspends an event page 30 s after its last extension event, and
// takes the iframe and worker with it. A worker's traffic runs in the page's
// sandboxed iframe and Web Worker, so Firefox does not see a boot or a call in
// progress as activity, but an extension API call does count: measured on
// Firefox 155, a call every 10 s kept the page loaded through a boot that
// crossed the limit, where without one the page was suspended at 30.0 s.
//
// Only work in flight is held: a boot until `ready` settles and a call until
// its response arrives, not while its body streams on. An idle worker still
// lets the page go, as Firefox intends, and the next use boots it afresh.

import { chromeApi } from "../chrome-types.js";

const INTERVAL_MS = 10_000;

let held = 0;
let timer: ReturnType<typeof setInterval> | undefined;
let lastTouch = -Infinity;

/** `work`, with the page held loaded until it settles. */
export async function whileHeld<T>(work: Promise<T>): Promise<T> {
  held++;
  // One interval serves every held stretch, so back-to-back calls each
  // shorter than it still touch on schedule; it stops at the first tick that
  // finds nothing held.
  timer ??= setInterval(tick, INTERVAL_MS);
  if (Date.now() - lastTouch >= INTERVAL_MS) touch();
  try {
    return await work;
  } finally {
    held--;
  }
}

function tick(): void {
  if (held > 0) return touch();
  clearInterval(timer);
  timer = undefined;
}

function touch(): void {
  lastTouch = Date.now();
  try {
    chromeApi().runtime.getPlatformInfo().catch(() => {});
  } catch {
    // Not an extension context any more: nothing left to keep loaded.
  }
}
