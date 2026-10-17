// anon-rpc-rs patch (third_party/PATCHES.md): the demux relay's STUN fix.
//
// The relay hands each client a loopback socket of its own, so the WebRTC
// backend answers a client's binding request with that socket as the
// client's XOR-MAPPED-ADDRESS. Chromium accepts the answer; Firefox never
// completes the path. These helpers put the client's real address back in a
// binding success response and recompute what covers it: MESSAGE-INTEGRITY,
// keyed by the backend's ICE password, and FINGERPRINT (RFC 5389 §15).
import { createHmac } from 'node:crypto';
import { isIPv4, isIPv6 } from 'node:net';
import { crc32 } from 'node:zlib';
const MAGIC = 0x2112a442;
const BINDING_REQUEST = 0x0001;
const BINDING_SUCCESS = 0x0101;
const USERNAME = 0x0006;
const MESSAGE_INTEGRITY = 0x0008;
const XOR_MAPPED_ADDRESS = 0x0020;
const FINGERPRINT = 0x8028;
const FINGERPRINT_XOR = 0x5354554e;
function isStunMessage(b) {
    return b.length >= 20 && b.readUInt32BE(4) === MAGIC && 20 + b.readUInt16BE(2) === b.length;
}
/** The attributes of a well-formed STUN message, in order, or undefined. */
function attributes(b) {
    const out = [];
    for (let i = 20; i < b.length;) {
        if (i + 4 > b.length)
            return undefined;
        const type = b.readUInt16BE(i);
        const length = b.readUInt16BE(i + 2);
        if (i + 4 + length > b.length)
            return undefined;
        out.push({ type, value: b.subarray(i + 4, i + 4 + length) });
        i += 4 + Math.ceil(length / 4) * 4;
    }
    return out;
}
function attribute(type, value) {
    const head = Buffer.alloc(4);
    head.writeUInt16BE(type, 0);
    head.writeUInt16BE(value.length, 2);
    return Buffer.concat([head, value, Buffer.alloc((4 - (value.length % 4)) % 4)]);
}
/** The local ufrag a binding request names (USERNAME is "local:remote" from the receiver's side). */
export function requestedUfrag(b) {
    if (!isStunMessage(b) || b.readUInt16BE(0) !== BINDING_REQUEST)
        return undefined;
    const username = attributes(b)?.find((a) => a.type === USERNAME);
    return username?.value.toString('utf8').split(':')[0] || undefined;
}
function addressBytes(ip) {
    const mapped = /^::ffff:(\d+\.\d+\.\d+\.\d+)$/i.exec(ip);
    if (mapped)
        ip = mapped[1];
    if (isIPv4(ip))
        return Buffer.from(ip.split('.').map(Number));
    if (!isIPv6(ip))
        return undefined;
    const [head, tail = ''] = ip.split('::');
    const words = (s) => (s ? s.split(':').map((w) => parseInt(w, 16)) : []);
    const h = words(head);
    const t = ip.includes('::') ? words(tail) : [];
    const all = [...h, ...new Array(8 - h.length - t.length).fill(0), ...t];
    const out = Buffer.alloc(16);
    all.forEach((w, i) => out.writeUInt16BE(w, i * 2));
    return out;
}
function xorMappedAddress(ip, port, transactionId) {
    const addr = addressBytes(ip);
    if (!addr)
        return undefined;
    const pad = Buffer.concat([Buffer.from([0x21, 0x12, 0xa4, 0x42]), transactionId]);
    const value = Buffer.alloc(4 + addr.length);
    value.writeUInt8(addr.length === 4 ? 0x01 : 0x02, 1);
    value.writeUInt16BE(port ^ (MAGIC >>> 16), 2);
    for (let i = 0; i < addr.length; i++)
        value[4 + i] = addr[i] ^ pad[i];
    return value;
}
/**
 * `b` with its XOR-MAPPED-ADDRESS set to ip:port and its MESSAGE-INTEGRITY
 * (keyed by `password`) and FINGERPRINT recomputed, if `b` is a binding
 * success response that carries one; otherwise `b` itself.
 */
export function withMappedAddress(b, ip, port, password) {
    if (!isStunMessage(b) || b.readUInt16BE(0) !== BINDING_SUCCESS)
        return b;
    const attrs = attributes(b);
    if (!attrs?.some((a) => a.type === XOR_MAPPED_ADDRESS))
        return b;
    const mapped = xorMappedAddress(ip, port, b.subarray(8, 20));
    if (!mapped)
        return b;
    const body = attrs
        .filter((a) => a.type !== MESSAGE_INTEGRITY && a.type !== FINGERPRINT)
        .map((a) => attribute(a.type, a.type === XOR_MAPPED_ADDRESS ? mapped : a.value));
    let msg = Buffer.concat([b.subarray(0, 20), ...body]);
    // Each length field counts the attribute being added, as RFC 5389 requires.
    if (attrs.some((a) => a.type === MESSAGE_INTEGRITY)) {
        msg.writeUInt16BE(msg.length - 20 + 24, 2);
        msg = Buffer.concat([msg, attribute(MESSAGE_INTEGRITY, createHmac('sha1', password).update(msg).digest())]);
    }
    if (attrs.some((a) => a.type === FINGERPRINT)) {
        msg.writeUInt16BE(msg.length - 20 + 8, 2);
        const fp = Buffer.alloc(4);
        fp.writeUInt32BE((crc32(msg) ^ FINGERPRINT_XOR) >>> 0);
        msg = Buffer.concat([msg, attribute(FINGERPRINT, fp)]);
    }
    else {
        msg.writeUInt16BE(msg.length - 20, 2);
    }
    return msg;
}
