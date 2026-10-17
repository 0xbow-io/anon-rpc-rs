// Single-port UDP demux relay. node-datachannel and @infisical/quic each own
// their UDP socket and can't be handed an external one (unlike pion/quic-go,
// which is how the Go server shares a port). So we put a userspace relay in
// front: one public socket, and a per-client loopback "NAT" socket that forwards
// to whichever backend the client's first packet selects (STUN → WebRTC, else →
// QUIC). Each client gets its own forwarding socket so the backends see distinct
// peer addresses (node-datachannel routes post-handshake packets by source
// 4-tuple). The client only ever talks to the public address, so ICE/QUIC are
// unaffected — and because the backends live on loopback, they see clean v4
// peers regardless of the client's family.
import dgram from 'node:dgram';
import { deriveICEPwd } from '@kpstreams/core/webrtc';
import { requestedUfrag, withMappedAddress } from './stun-rewrite.js';
// STUN binding requests carry the magic cookie 0x2112A442 at bytes 4..8; QUIC
// (and anything else) does not.
/** A STUN message's transaction ID, as a map key. */
function transactionId(b) {
    return b.subarray(8, 20).toString('hex');
}
function isStun(b) {
    return b.length >= 8 && b.readUInt32BE(4) === 0x2112a442;
}
export function startDemux(opts) {
    const idleMs = opts.idleMs ?? 120_000;
    const wildcard = !opts.host || opts.host === '0.0.0.0' || opts.host === '::';
    const v6Host = opts.host.includes(':');
    // Dual-stack (udp6 + !ipv6Only) for the wildcard so one socket serves v4+v6.
    const pub = wildcard || v6Host
        ? dgram.createSocket({ type: 'udp6', ipv6Only: false, reuseAddr: true })
        : dgram.createSocket({ type: 'udp4', reuseAddr: true });
    const table = new Map();
    pub.on('message', (data, rinfo) => {
        const key = `${rinfo.address}:${rinfo.port}`;
        let e = table.get(key);
        if (!e) {
            const backendPort = isStun(data) ? opts.webrtcPort : opts.quicPort;
            const sock = dgram.createSocket('udp4'); // backends bind 127.0.0.1
            sock.on('message', (resp) => {
                const cur = table.get(key);
                if (!cur)
                    return;
                cur.last = Date.now();
                // anon-rpc-rs patch: the backend saw this client as `sock`'s
                // loopback address and says so in its binding responses; put the
                // client's real address back (stun-rewrite.js), signed with the
                // password of the request it answers. Sends stay in order.
                const password = resp.length >= 20 ? cur.passwords.get(transactionId(resp)) : undefined;
                const out = password
                    ? password.then((pwd) => withMappedAddress(resp, rinfo.address, rinfo.port, pwd))
                    : resp;
                cur.sending = cur.sending.then(() => out).then((msg) => {
                    try {
                        pub.send(msg, rinfo.port, rinfo.address);
                    }
                    catch { /* client gone */ }
                }, () => { });
            });
            sock.on('error', () => { });
            sock.bind(0, '127.0.0.1');
            e = { sock, backendPort, last: Date.now(), sending: Promise.resolve(), passwords: new Map() };
            table.set(key, e);
        }
        e.last = Date.now();
        // anon-rpc-rs patch: the backend's ICE password for the ufrag each
        // binding request names, by transaction, to re-sign the response to it.
        // A request retransmitted keeps its transaction; the oldest go first.
        if (e.backendPort === opts.webrtcPort && opts.digest) {
            const ufrag = requestedUfrag(data);
            if (ufrag) {
                if (e.passwords.size >= 64)
                    e.passwords.delete(e.passwords.keys().next().value);
                e.passwords.set(transactionId(data), deriveICEPwd(opts.digest, ufrag));
            }
        }
        try {
            e.sock.send(data, e.backendPort, '127.0.0.1');
        }
        catch { /* backend gone */ }
    });
    const gc = setInterval(() => {
        const now = Date.now();
        for (const [k, e] of table) {
            if (now - e.last > idleMs) {
                try {
                    e.sock.close();
                }
                catch { }
                ;
                table.delete(k);
            }
        }
    }, Math.min(idleMs, 30_000));
    if (typeof gc.unref === 'function')
        gc.unref();
    const demux = {
        close() {
            clearInterval(gc);
            for (const e of table.values()) {
                try {
                    e.sock.close();
                }
                catch { }
            }
            table.clear();
            try {
                pub.close();
            }
            catch { }
        },
    };
    // Resolve only once the socket is actually bound; reject bind errors
    // (EADDRINUSE / EACCES / bad address) so listen() surfaces them instead of
    // handing back a listener that isn't listening. Post-bind runtime errors are
    // then swallowed (a stray ICMP shouldn't crash the relay).
    return new Promise((resolve, reject) => {
        const onBindError = (err) => { clearInterval(gc); try {
            pub.close();
        }
        catch { } ; reject(err); };
        pub.once('error', onBindError);
        pub.bind(opts.port, wildcard ? undefined : opts.host, () => {
            pub.removeListener('error', onBindError);
            pub.on('error', () => { });
            resolve(demux);
        });
    });
}
