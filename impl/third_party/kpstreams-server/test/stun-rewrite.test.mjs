// The demux relay's STUN fix (anon-rpc-rs patch, dist/stun-rewrite.js): a
// binding success response leaves with the client's real address, and its
// MESSAGE-INTEGRITY and FINGERPRINT still verify.

import { test } from "node:test";
import assert from "node:assert/strict";
import { createHmac, randomBytes } from "node:crypto";
import { crc32 } from "node:zlib";
import { requestedUfrag, withMappedAddress } from "../dist/stun-rewrite.js";

const PASSWORD = "derived-ice-password";
const COOKIE = Buffer.from([0x21, 0x12, 0xa4, 0x42]);

function attr(type, value) {
  const head = Buffer.alloc(4);
  head.writeUInt16BE(type, 0);
  head.writeUInt16BE(value.length, 2);
  return Buffer.concat([head, value, Buffer.alloc((4 - (value.length % 4)) % 4)]);
}

/** A STUN message as libjuice sends one: attributes, then MESSAGE-INTEGRITY and FINGERPRINT. */
function message(type, attrs, txid = randomBytes(12)) {
  let msg = Buffer.concat([Buffer.alloc(4), COOKIE, txid, ...attrs]);
  msg.writeUInt16BE(type, 0);
  msg.writeUInt16BE(msg.length - 20 + 24, 2);
  msg = Buffer.concat([msg, attr(0x0008, createHmac("sha1", PASSWORD).update(msg).digest())]);
  msg.writeUInt16BE(msg.length - 20 + 8, 2);
  const fp = Buffer.alloc(4);
  fp.writeUInt32BE((crc32(msg) ^ 0x5354554e) >>> 0);
  return Buffer.concat([msg, attr(0x8028, fp)]);
}

function xorMapped(bytes, port, txid) {
  const pad = Buffer.concat([COOKIE, txid]);
  const v = Buffer.alloc(4 + bytes.length);
  v[1] = bytes.length === 4 ? 1 : 2;
  v.writeUInt16BE(port ^ 0x2112, 2);
  bytes.forEach((b, i) => (v[4 + i] = b ^ pad[i]));
  return v;
}

/** The address, and whether MESSAGE-INTEGRITY and FINGERPRINT verify. */
function inspect(msg) {
  const txid = msg.subarray(8, 20);
  const out = {};
  for (let i = 20; i < msg.length; ) {
    const type = msg.readUInt16BE(i);
    const len = msg.readUInt16BE(i + 2);
    const value = msg.subarray(i + 4, i + 4 + len);
    if (type === 0x0020) {
      const pad = Buffer.concat([COOKIE, txid]);
      const addr = [...value.subarray(4)].map((b, j) => b ^ pad[j]);
      out.port = value.readUInt16BE(2) ^ 0x2112;
      out.address = value[1] === 1 ? addr.join(".") : Buffer.from(addr).toString("hex");
    }
    if (type === 0x0008) {
      const signed = Buffer.from(msg.subarray(0, i));
      signed.writeUInt16BE(i - 20 + 24, 2);
      out.integrity = createHmac("sha1", PASSWORD).update(signed).digest().equals(value);
    }
    if (type === 0x8028) {
      const covered = Buffer.from(msg.subarray(0, i));
      covered.writeUInt16BE(i - 20 + 8, 2);
      out.fingerprint = ((crc32(covered) ^ 0x5354554e) >>> 0) === value.readUInt32BE(0);
    }
    i += 4 + Math.ceil(len / 4) * 4;
  }
  assert.equal(msg.readUInt16BE(2), msg.length - 20, "length field");
  return out;
}

const response = (txid = randomBytes(12)) =>
  message(0x0101, [attr(0x0020, xorMapped([127, 0, 0, 1], 60916, txid))], txid);

test("a binding success response leaves with the client's address, still signed", () => {
  const before = response();
  assert.deepEqual(inspect(before), { address: "127.0.0.1", port: 60916, integrity: true, fingerprint: true });
  const after = withMappedAddress(before, "172.17.0.2", 37965, PASSWORD);
  assert.deepEqual(inspect(after), { address: "172.17.0.2", port: 37965, integrity: true, fingerprint: true });
  // A v4-mapped address from a dual-stack socket is an IPv4 client.
  assert.equal(inspect(withMappedAddress(response(), "::ffff:10.0.0.1", 9, PASSWORD)).address, "10.0.0.1");
  // An IPv6 client gets the longer form.
  assert.deepEqual(inspect(withMappedAddress(response(), "2001:db8::1", 9, PASSWORD)), {
    address: "20010db8000000000000000000000001",
    port: 9,
    integrity: true,
    fingerprint: true,
  });
});

test("anything but a binding success response with a mapped address passes unchanged", () => {
  const request = message(0x0001, [attr(0x0006, Buffer.from("abcd:efgh"))]);
  assert.equal(withMappedAddress(request, "172.17.0.2", 1, PASSWORD), request);
  const quic = randomBytes(40);
  assert.equal(withMappedAddress(quic, "172.17.0.2", 1, PASSWORD), quic);
});

test("a binding request names the receiver's ufrag first", () => {
  assert.equal(requestedUfrag(message(0x0001, [attr(0x0006, Buffer.from("abcd:efgh"))])), "abcd");
  assert.equal(requestedUfrag(response()), undefined);
});
