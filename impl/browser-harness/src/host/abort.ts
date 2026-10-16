// Waiting on work that may not honour cancellation.

/**
 * `p`, or a rejection with `signal`'s reason as soon as it aborts.
 *
 * Whatever `p` does after the abort is ignored. That is the point: a provider
 * call, a fetch, or a dial that ignores its signal and completes late cannot
 * resume a caller that has already been told to stop.
 */
export function untilAborted<T>(p: Promise<T>, signal?: AbortSignal): Promise<T> {
  if (!signal) return p;
  return new Promise<T>((resolve, reject) => {
    const onAbort = () => reject(signal.reason);
    if (signal.aborted) {
      // Still observe `p`, so its eventual rejection is never "unhandled".
      p.catch(() => {});
      onAbort();
      return;
    }
    signal.addEventListener("abort", onAbort, { once: true });
    p.then(
      (v) => {
        signal.removeEventListener("abort", onAbort);
        resolve(v);
      },
      (e) => {
        signal.removeEventListener("abort", onAbort);
        reject(e);
      },
    );
  });
}
