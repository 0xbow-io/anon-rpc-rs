// The relay with the anon-rpc-rs STUN patch (dist/demux.js), over real UDP
// sockets on loopback: a client's binding requests reach a stand-in WebRTC
// backend through the relay, and each answer comes back carrying the client's
// own address, signed with the ICE password of the ufrag its request named,
// even when one client endpoint uses two ufrags.

import { test } from "node:test";
import assert from "node:assert/strict";
import { createHmac, randomBytes } from "node:crypto";
import dgram from "node:dgram";
import { crc32 } from "node:zlib";
import { deriveICEPwd } from "@kpstreams/core/webrtc";
import { startDemux } from "../dist/demux.js";

const COOKIE = Buffer.from([0x21, 0x12, 0xa4, 0x42]);
const DIGEST = new Uint8Array(32).fill(7);

function attr(type, value) {
  const head = Buffer.alloc(4);
  head.writeUInt16BE(type, 0);
  head.writeUInt16BE(value.length, 2);
  return Buffer.concat([head, value, Buffer.alloc((4 - (value.length % 4)) % 4)]);
}

/** A signed, fingerprinted STUN message, as libjuice sends one. */
function message(type, txid, attrs, password) {
  let msg = Buffer.concat([Buffer.alloc(4), COOKIE, txid, ...attrs]);
  msg.writeUInt16BE(type, 0);
  msg.writeUInt16BE(msg.length - 20 + 24, 2);
  msg = Buffer.concat([msg, attr(0x0008, createHmac("sha1", password).update(msg).digest())]);
  msg.writeUInt16BE(msg.length - 20 + 8, 2);
  const fp = Buffer.alloc(4);
  fp.writeUInt32BE((crc32(msg) ^ 0x5354554e) >>> 0);
  return Buffer.concat([msg, attr(0x8028, fp)]);
}

function xorMapped(address, port, txid) {
  const pad = Buffer.concat([COOKIE, txid]);
  const v = Buffer.alloc(8);
  v[1] = 1;
  v.writeUInt16BE(port ^ 0x2112, 2);
  address.split(".").forEach((b, i) => (v[4 + i] = Number(b) ^ pad[i]));
  return v;
}

/** The mapped address, and whether MESSAGE-INTEGRITY verifies under `password`. */
function read(msg, password) {
  const out = {};
  for (let i = 20; i < msg.length; ) {
    const type = msg.readUInt16BE(i);
    const len = msg.readUInt16BE(i + 2);
    const value = msg.subarray(i + 4, i + 4 + len);
    if (type === 0x0020) {
      const pad = Buffer.concat([COOKIE, msg.subarray(8, 20)]);
      out.mapped = `${[...value.subarray(4, 8)].map((b, j) => b ^ pad[j]).join(".")}:${value.readUInt16BE(2) ^ 0x2112}`;
    }
    if (type === 0x0008) {
      const signed = Buffer.from(msg.subarray(0, i));
      signed.writeUInt16BE(i - 20 + 24, 2);
      out.signed = createHmac("sha1", password).update(signed).digest().equals(value);
    }
    i += 4 + Math.ceil(len / 4) * 4;
  }
  return out;
}

const bound = (socket) => new Promise((r) => socket.bind(0, "127.0.0.1", () => r(socket.address().port)));

test("each answer carries the client's address, signed for the ufrag its request named", async () => {
  // The backend answers as the WebRTC backend does: the sender it sees (the
  // relay's loopback socket) as the mapped address, signed with its password.
  const backend = dgram.createSocket("udp4");
  const backendPort = await bound(backend);
  backend.on("message", async (req, rinfo) => {
    const username = req.subarray(24, 24 + req.readUInt16BE(22)).toString();
    const password = await deriveICEPwd(DIGEST, username.split(":")[0]);
    const txid = req.subarray(8, 20);
    backend.send(message(0x0101, txid, [attr(0x0020, xorMapped(rinfo.address, rinfo.port, txid))], password), rinfo.port, rinfo.address);
  });
  const free = dgram.createSocket("udp4");
  const relayPort = await bound(free);
  await new Promise((r) => free.close(r));
  const demux = await startDemux({ host: "127.0.0.1", port: relayPort, webrtcPort: backendPort, quicPort: 9, digest: DIGEST });
  const client = dgram.createSocket("udp4");
  const clientPort = await bound(client);
  try {
    for (const ufrag of ["ufragone", "ufragtwo"]) {
      const password = await deriveICEPwd(DIGEST, ufrag);
      const request = message(0x0001, randomBytes(12), [attr(0x0006, Buffer.from(`${ufrag}:clientufrag`))], password);
      const answer = new Promise((r) => client.once("message", r));
      client.send(request, relayPort, "127.0.0.1");
      assert.deepEqual(read(await answer, password), { mapped: `127.0.0.1:${clientPort}`, signed: true }, ufrag);
    }
  } finally {
    demux.close();
    client.close();
    backend.close();
  }
});
