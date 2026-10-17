// Unified listener: one public UDP port serving BOTH transports. node-datachannel
// (WebRTC) and @infisical/quic (QUIC) each bind a private loopback port; a demux
// relay on the public port routes each client to the right backend (STUN →
// WebRTC, else → QUIC) and NATs responses back out the single port. So the server
// advertises ONE address ("ip:port:certhash") for both transports — the Go
// single-port model, recovered in Node where the libs can't share a socket.
import dgram from 'node:dgram';
import { formatAddress } from '@kpstreams/core';
import { loadOrCreateIdentity } from './identity.js';
import { startWebRTCBackend } from './webrtc-backend.js';
import { startDemux } from './demux.js';
function freeUdpPort() {
    return new Promise((resolve, reject) => {
        const s = dgram.createSocket('udp4');
        s.once('error', reject);
        s.bind(0, '127.0.0.1', () => {
            const addr = s.address();
            const port = typeof addr === 'object' && addr ? addr.port : 0;
            s.close(() => resolve(port));
        });
    });
}
async function loadQUIC(optional) {
    try {
        return (await import('./quic-backend.js')).startQUICBackend;
    }
    catch (e) {
        // Only a platform without a native build serves WebRTC alone; any
        // other failure to load is a failure.
        if (optional && /Failed requiring possible native bindings/.test(String(e?.message)))
            return undefined;
        throw e;
    }
}
export async function listen(opts) {
    const id = await loadOrCreateIdentity(opts.certPath, opts.keyPath);
    const publicHost = opts.address ?? '0.0.0.0';
    const ready = [];
    const waiters = [];
    let closed = false;
    const onConnection = (conn) => {
        if (closed) {
            conn.close().catch(() => { });
            return;
        }
        const w = waiters.shift();
        if (w)
            w.resolve(conn);
        else
            ready.push(conn);
    };
    // A KPS server always serves BOTH transports on the one public port — a single
    // advertised address ("ip:port:certhash") that either a WebRTC or a QUIC client
    // can dial. The backends live on loopback behind the demux relay. QUIC
    // self-assigns its port (bind :0, report it) so there's no race; node-
    // datachannel's mux needs a real port up front, so WebRTC pre-picks a free one
    // (tiny loopback window).
    //
    // anon-rpc-rs patch: the QUIC backend is loaded only when used, since
    // @infisical/quic has native builds for Linux only. `quic: "if-available"`
    // serves WebRTC alone, on the public port itself, where it has none. The
    // relay gets the certhash digest so its binding responses carry each
    // client's real address (stun-rewrite.js).
    const startQUICBackend = await loadQUIC(opts.quic === 'if-available');
    let webrtc, quic, demux;
    if (startQUICBackend) {
        const webrtcPort = await freeUdpPort();
        webrtc = startWebRTCBackend({ identity: id, host: '127.0.0.1', port: webrtcPort, onConnection });
        quic = await startQUICBackend({ identity: id, host: '127.0.0.1', onConnection });
        demux = await startDemux({ host: publicHost, port: opts.port, webrtcPort, quicPort: quic.port, digest: id.digest });
    }
    else {
        webrtc = startWebRTCBackend({ identity: id, host: publicHost, port: opts.port, onConnection });
    }
    return {
        certhash: id.certhash,
        port: opts.port,
        address(ip) {
            return formatAddress({ ip, port: opts.port, certhash: id.certhash });
        },
        accept(o = {}) {
            const r = ready.shift();
            if (r)
                return Promise.resolve(r);
            if (closed)
                return Promise.reject(new Error('kps: listener closed'));
            if (o.signal?.aborted)
                return Promise.reject(new Error('kps: accept aborted'));
            return new Promise((resolve, reject) => {
                const onAbort = () => {
                    const i = waiters.indexOf(waiter);
                    if (i >= 0)
                        waiters.splice(i, 1);
                    reject(new Error('kps: accept aborted'));
                };
                const waiter = {
                    resolve: (c) => { o.signal?.removeEventListener('abort', onAbort); resolve(c); },
                    reject: (e) => { o.signal?.removeEventListener('abort', onAbort); reject(e); },
                };
                waiters.push(waiter);
                o.signal?.addEventListener('abort', onAbort, { once: true });
            });
        },
        async close() {
            closed = true;
            demux?.close();
            webrtc.close();
            await quic?.close();
            // Close connections that were accepted by a backend but never consumed.
            while (ready.length)
                await ready.shift().close().catch(() => { });
            while (waiters.length)
                waiters.shift().reject(new Error('kps: listener closed'));
        },
    };
}
