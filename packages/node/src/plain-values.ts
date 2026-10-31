// Plain values (SPEC §9.4) and the forwarded fetch-init entries that hold
// them (§9.1): how every JavaScript host copies a worker's `config` and a
// `fetch`'s options. `cargo xtask generate` copies this file into the React
// Native package and harness-core, and `generate --check` holds
// MODELED_INIT_KEYS to the Rust worker host's.

/** §9.4: the value domain every harness boundary carries identically. */
export type PlainValue =
  | undefined
  | null
  | boolean
  | number
  | string
  | Uint8Array
  | ArrayBuffer
  | PlainValue[]
  | { [key: string]: PlainValue };

/** §9.3: per-call options addressed to the worker, not the destination. */
export type AnonOptions = {
  // Calls under different keys should not be linkable to one another.
  isolationKey?: string;
  [key: string]: PlainValue;
};

/** §5/§9.1: the host-side fetch, which takes `anonOptions`. Assignable to `typeof fetch`. */
export type AnonFetch = (
  input: string | URL | Request,
  init?: RequestInit & { anonOptions?: AnonOptions },
) => Promise<Response>;

/** The fetch init members §9.1 models; every other own key is forwarded. */
export const MODELED_INIT_KEYS: ReadonlySet<string> = new Set(["method", "headers", "body", "redirect", "signal"]);

/**
 * §8: the properties a failed call's details never set on an error, since the
 * error has them of its own. `generate --check` holds this list to
 * anon_rpc_catalog::RESERVED_DETAIL_KEYS.
 */
export const RESERVED_DETAIL_KEYS: ReadonlySet<string> = new Set(["name", "message", "code", "stack"]);

/**
 * §8: the details of a failed call's error, each own enumerable property but
 * the reserved ones whose value is plain, copied; undefined when there are
 * none. A property that is not plain, or whose getter throws, is left out, and
 * an error whose keys cannot be listed has none.
 */
export function detailsOf(error: unknown): { [key: string]: PlainValue } | undefined {
  if (error === null || typeof error !== "object") return undefined;
  let keys: string[];
  try {
    keys = Object.keys(error);
  } catch {
    return undefined;
  }
  let out: { [key: string]: PlainValue } | undefined;
  for (const key of keys) {
    if (RESERVED_DETAIL_KEYS.has(key)) continue;
    let value: PlainValue;
    try {
      value = copyPlainValue((error as Record<string, unknown>)[key]);
    } catch {
      continue;
    }
    out ??= {};
    define(out, key, value);
  }
  return out;
}

/**
 * §8: define `details` on `error` as own properties, but the reserved ones.
 * Anything but a plain object sets none: details are diagnostics, and the
 * error must still arrive.
 */
export function applyDetails(error: Error, details: unknown): void {
  if (details === null || typeof details !== "object" || Array.isArray(details)) return;
  if (details instanceof ArrayBuffer || ArrayBuffer.isView(details)) return;
  for (const [key, value] of Object.entries(details)) {
    if (RESERVED_DETAIL_KEYS.has(key)) continue;
    Object.defineProperty(error, key, { value, writable: true, enumerable: true, configurable: true });
  }
}

/**
 * A §9.4 copy of `value`, or a `TypeError` naming where in it the first value
 * that is not plain sits. `path` prefixes that location (e.g. "config").
 */
export function copyPlainValue(value: unknown, path = "value"): PlainValue {
  return copy(value, path, new Set());
}

/**
 * §9.1: every own enumerable string-keyed init entry §9.1 does not model,
 * copied as a plain value; undefined when there are none. One that is not
 * plain throws a TypeError. Call it before anything is awaited, so a host
 * that changes its options afterwards cannot change the call.
 */
export function copyForwardedEntries(init: object | undefined): { [key: string]: PlainValue } | undefined {
  if (!init) return undefined;
  let out: { [key: string]: PlainValue } | undefined;
  for (const key of Object.keys(init)) {
    if (MODELED_INIT_KEYS.has(key)) continue;
    out ??= {};
    define(out, key, copyPlainValue((init as Record<string, unknown>)[key], `init.${key}`));
  }
  return out;
}

function copy(v: unknown, path: string, ancestors: Set<object>): PlainValue {
  switch (typeof v) {
    case "undefined":
    case "boolean":
    case "number": // delivered exactly: NaN, ±Infinity and -0 included
    case "string":
      return v;
    case "object":
      break;
    default:
      throw notPlain(path, typeof v);
  }
  if (v === null) return null;
  if (v instanceof Uint8Array) {
    // Subclasses (Node's Buffer) arrive as a plain Uint8Array of just the view.
    if (isDetached(v.buffer)) throw notPlain(path, "a Uint8Array over a detached buffer");
    return new Uint8Array(v);
  }
  if (v instanceof ArrayBuffer) {
    if (isDetached(v)) throw notPlain(path, "a detached ArrayBuffer");
    return v.slice(0); // a resizable source yields a fixed-length copy
  }
  // Ancestors, not everything seen: a value reachable twice without a cycle is
  // plain (delivered as independent copies); only a value inside itself is not.
  if (ancestors.has(v)) throw notPlain(path, "a value that contains itself");
  ancestors.add(v);
  try {
    if (Array.isArray(v)) {
      // Dense copy: holes are delivered as undefined, non-index keys dropped.
      const out: PlainValue[] = new Array(v.length);
      for (let i = 0; i < v.length; i++) out[i] = copy(v[i], `${path}[${i}]`, ancestors);
      return out;
    }
    const proto = Object.getPrototypeOf(v);
    if (proto !== Object.prototype && proto !== null) throw notPlain(path, describe(v));
    const out: { [key: string]: PlainValue } = {};
    for (const key of Object.keys(v)) {
      define(out, key, copy((v as Record<string, unknown>)[key], `${path}.${key}`, ancestors));
    }
    return out;
  } finally {
    ancestors.delete(v);
  }
}

// defineProperty, so a "__proto__" key stays an own property rather than
// setting the copy's prototype.
function define(out: object, key: string, value: PlainValue): void {
  Object.defineProperty(out, key, { value, writable: true, enumerable: true, configurable: true });
}

/** Why `signal` aborted: its reason, or an AbortError where the platform gives none (React Native). */
export function abortReason(signal: AbortSignal): unknown {
  return signal.reason === undefined ? Object.assign(new Error("The operation was aborted."), { name: "AbortError" }) : signal.reason;
}

function isDetached(b: ArrayBufferLike): boolean {
  // The host already gave these bytes away. `detached` is ES2024; an engine
  // without it copies an empty buffer.
  return (b as { detached?: boolean }).detached === true;
}

function describe(v: object): string {
  const name = (v as { constructor?: { name?: unknown } }).constructor?.name;
  return typeof name === "string" && name ? `a ${name}` : "an object with a non-plain prototype";
}

function notPlain(path: string, what: string): TypeError {
  return new TypeError(`${path} is not a plain value (§9.4): got ${what}`);
}
