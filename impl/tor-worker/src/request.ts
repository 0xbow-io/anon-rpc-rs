// What the glue checks and encodes of a call before the module takes it.
import type { HeaderList } from "./spec-types.js";

// The request body the module takes: crate::http::REQUEST_BODY_LEN_MAX.
export const REQUEST_BODY_LEN_MAX = 512 << 10;
// A header name's length crosses as a u16: crate::http::decode_headers.
const HEADER_NAME_LEN_MAX = 0xffff;
// The methods fetch takes in any case. Another method goes as it is given.
const METHODS = new Set(["DELETE", "GET", "HEAD", "OPTIONS", "POST", "PUT"]);
const REDIRECTS = new Set([301, 302, 303, 307, 308]);

export class FetchRefused extends Error {
  readonly code: string;
  constructor(code: string, message: string, details: Record<string, string> = {}) {
    super(message);
    this.code = code;
    Object.assign(this, details);
  }
}

export function methodOf(method = "GET"): string {
  const upper = method.toUpperCase();
  return METHODS.has(upper) ? upper : method;
}

/** Whether a response with `status` fails a call made with this `redirect`. The worker follows none. */
export function refusesRedirect(redirect: string | undefined, status: number): boolean {
  return redirect === "error" && REDIRECTS.has(status);
}

/** The whole request body. An abort ends the read, and the caller checks the signal after it. */
export async function collect(
  body: Uint8Array | ReadableStream<Uint8Array> | undefined,
  signal?: AbortSignal,
): Promise<Uint8Array> {
  if (body === undefined) return new Uint8Array(0);
  if (body instanceof Uint8Array) {
    if (body.length > REQUEST_BODY_LEN_MAX) throw new FetchRefused("too-large", "the request body is too large");
    return body;
  }
  const parts: Uint8Array[] = [];
  let len = 0;
  const reader = body.getReader();
  const stop = () => void reader.cancel(signal?.reason).catch(() => {});
  signal?.addEventListener("abort", stop, { once: true });
  if (signal?.aborted) stop();
  try {
    for (;;) {
      const { value, done } = await reader.read();
      if (done) break;
      len += value.length;
      if (len > REQUEST_BODY_LEN_MAX) {
        void reader.cancel().catch(() => {});
        throw new FetchRefused("too-large", "the request body is too large");
      }
      parts.push(value);
    }
  } finally {
    signal?.removeEventListener("abort", stop);
  }
  const out = new Uint8Array(len);
  let at = 0;
  for (const part of parts) {
    out.set(part, at);
    at += part.length;
  }
  return out;
}

/**
 * Each header as a u16 name length, the name, a u32 value length and the
 * value: crate::http::decode_headers.
 */
export function encodeHeaders(headers: HeaderList): Uint8Array {
  const encoder = new TextEncoder();
  const parts = headers.map(([name, value]) => [encoder.encode(name), encoder.encode(value)] as const);
  if (parts.some(([name]) => name.length > HEADER_NAME_LEN_MAX)) {
    throw new FetchRefused("too-large", "a header name is too long");
  }
  const out = new Uint8Array(parts.reduce((len, [name, value]) => len + 6 + name.length + value.length, 0));
  const view = new DataView(out.buffer);
  let at = 0;
  for (const [name, value] of parts) {
    view.setUint16(at, name.length, true);
    out.set(name, at + 2);
    view.setUint32(at + 2 + name.length, value.length, true);
    out.set(value, at + 6 + name.length);
    at += 6 + name.length + value.length;
  }
  return out;
}
