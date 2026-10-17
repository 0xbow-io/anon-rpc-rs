// The e2e's KPS peers: @kpstreams/server's WebRTC answerer, listening on its
// port directly.
//
// A browser harness dials KPS over WebRTC only (SPEC §10), so that answerer
// is all a browser can reach. The package's `listen` puts it behind a relay
// that shares one port with a QUIC backend, and that relay answers each STUN
// check with its own loopback socket as the client's mapped address
// (@kpstreams/server 0.2.1). Chromium accepts the answer; Firefox never
// completes the path, so it cannot reach a `listen` peer. The QUIC backend
// also loads @infisical/quic, whose native builds exist for Linux only.
//
// The package exports only its entry point, which imports the QUIC backend,
// so the answerer and the identity helper are loaded by file URL. The
// lockfile pins the version they come from.

import { dirname, join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { formatAddress } from "@kpstreams/core";

const dist = dirname(fileURLToPath(import.meta.resolve("@kpstreams/server")));
const load = (file) => import(pathToFileURL(join(dist, file)).href);
const [{ loadOrCreateIdentity }, { startWebRTCBackend }] = await Promise.all([
  load("identity.js"),
  load("webrtc-backend.js"),
]);

/** A KPS listener, shaped as @kpstreams/server's `listen`: `{ port, address, certPath, keyPath }`. */
export async function listen(opts) {
  const identity = await loadOrCreateIdentity(opts.certPath, opts.keyPath);
  const ready = [];
  const waiters = [];
  let closed = false;
  const webrtc = startWebRTCBackend({
    identity,
    host: opts.address ?? "0.0.0.0",
    port: opts.port,
    onConnection(conn) {
      if (closed) return void conn.close().catch(() => {});
      const waiter = waiters.shift();
      if (waiter) waiter.resolve(conn);
      else ready.push(conn);
    },
  });
  return {
    certhash: identity.certhash,
    port: opts.port,
    address: (ip) => formatAddress({ ip, port: opts.port, certhash: identity.certhash }),
    accept() {
      const conn = ready.shift();
      if (conn) return Promise.resolve(conn);
      if (closed) return Promise.reject(new Error("kps: listener closed"));
      return new Promise((resolve, reject) => waiters.push({ resolve, reject }));
    },
    async close() {
      closed = true;
      webrtc.close();
      while (ready.length) await ready.shift().close().catch(() => {});
      while (waiters.length) waiters.shift().reject(new Error("kps: listener closed"));
    },
  };
}
