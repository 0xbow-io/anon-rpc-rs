// QUIC stream adapter: @infisical/quic's QUICStream is already a
// ReadableWritablePair of Uint8Array (web streams), so it maps almost 1:1 onto
// the core Stream. QUIC carries FIN/RESET/STOP_SENDING natively, so there is no
// §6.2 framing here — closing/cancelling/aborting the web streams drives the
// QUIC stream lifecycle directly.
import { reasonFrom, streamError } from '@kpstreams/core';
// Error a native QUIC stream's still-open halves for a LOCAL teardown, BEFORE
// @infisical/quic's force-destroy runs. A local connection/stream close is NOT a
// stream FIN: a holder that only has the stream (not the connection) must be
// able to tell the stream was cut off rather than finishing normally, so a
// pending read/write MUST reject — it must not look like a clean EOF (SPEC §9.2).
//
// @infisical/quic's force-destroy does reject them, but with a bare nullish
// reason: QUICConnection.errorLast defaults to `null` (a direct destroy passes
// `undefined`), so a parked `reader.read()` rejects with `null`. That's
// un-introspectable, and Node's default handler turns an unhandled `null` into a
// confusing process crash (kps#3; reported upstream — the library should reject
// with the Error it already builds, not bare `null`). Pre-empt it: error each
// still-open half with a proper KPS 'closed' reason so the rejection is a real,
// coded Error. The library's subsequent error(null) is then a no-op (the
// controller is already errored). Idempotent/guarded — controller methods throw
// once a half is settled.
export function errorOpenHalves(qs) {
    const s = qs;
    const err = streamError({ code: 'closed' });
    if (!s._readClosed) {
        try {
            s.readableController?.error(err);
        }
        catch { /* already settled */ }
    }
    if (!s._writeClosed) {
        try {
            s.writableController?.error(err);
        }
        catch { /* already settled */ }
    }
}
export class QuicStream {
    readable;
    writable;
    closed;
    #qs;
    constructor(qs) {
        this.#qs = qs;
        // Node's stream/web ReadableStream is the same runtime object as the global
        // ReadableStream the core type refers to; the cast bridges the lib typings.
        this.readable = qs.readable;
        this.writable = qs.writable;
        this.closed = qs.closedP.then(() => ({ ok: true }), (e) => ({ ok: false, reason: reasonFrom(e) }));
    }
    async closeWrite() {
        const w = this.writable.getWriter();
        try {
            await w.close();
        }
        finally {
            try {
                w.releaseLock();
            }
            catch { /* ignore */ }
        }
    }
    async cancelRead(reason) {
        // Drive the native readableCancel directly rather than readable.cancel():
        // the WHATWG cancel() runs cancel→close, which would surface a pending read
        // as EOF. Per §9.2 a local cancel must *error* the read (default code
        // 'cancelled'); readableCancel errors the read half with our coded reason
        // AND shuts the quiche read side (STOP_SENDING), and — operating on the
        // controller — works whether or not a reader is locked. Idempotent
        // (`_readClosed` guard) and internals-dependent (hence the exact-version pin).
        const s = this.#qs;
        try {
            s.readableCancel?.(streamError(reason ?? { code: 'cancelled' }));
        }
        catch { /* already settled */ }
    }
    async resetWrite(reason) {
        const w = this.writable.getWriter();
        try {
            await w.abort(reason?.message ?? reason?.code ?? 'reset');
        }
        catch { /* ignore */ }
        finally {
            try {
                w.releaseLock();
            }
            catch { /* ignore */ }
        }
    }
    async close() {
        // Error any still-open half first so force-destroy surfaces a proper KPS
        // 'closed' reason instead of a bare `null` (kps#3). A pending read/write
        // still rejects — a local close is not a FIN — just with a real Error.
        errorOpenHalves(this.#qs);
        const qs = this.#qs;
        try {
            await qs.destroy?.({ force: true });
        }
        catch { /* ignore */ }
    }
}
