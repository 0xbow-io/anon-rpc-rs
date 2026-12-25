// The time the module is given, in whole Unix milliseconds. It never goes back, and it keeps
// running when the system clock is set back: `Date.now()` can only move it ahead.
export function steadyClock(wall: () => number, elapsed: () => number): () => number {
  let time = wall();
  let last = elapsed();
  return () => {
    const now = elapsed();
    time = Math.max(time + Math.max(0, now - last), wall());
    last = now;
    return Math.floor(time);
  };
}
