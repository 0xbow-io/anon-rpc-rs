// In-process KPS peers for the tests: an echo peer and a §4.2 bundle peer, on
// this repository's patched @kpstreams/server (third_party/kpstreams-server,
// recorded in third_party/PATCHES.md).
//
// `quic` is passed to `listen`. The browser e2e passes "if-available": a
// browser dials WebRTC only, so where @infisical/quic has no native build
// (anywhere but Linux) a peer serves WebRTC alone, and on Linux it serves both
// behind the package's relay, whose binding responses the patch corrects so
// that Firefox can connect through it. The native interop test
// (kps-interop-peer.mjs) leaves the default, which requires QUIC.

import { gzipSync } from "node:zlib";
import { listen } from "../third_party/kpstreams-server/dist/index.js";

const randomPort = () => 20000 + Math.floor(Math.random() * 20000);

/** Run `serve` on every stream of every connection `listener` accepts. */
function serveStreams(listener, serve, onConnection = () => {}) {
  void (async () => {
    for (;;) {
      let conn;
      try {
        conn = await listener.accept();
      } catch {
        return; // listener closed
      }
      onConnection(conn);
      void (async () => {
        for (;;) {
          let stream;
          try {
            stream = await conn.acceptStream();
          } catch {
            return; // connection closed
          }
          serve(stream).catch(() => {});
        }
      })();
    }
  })();
}

/**
 * Echoes every stream's bytes back until the peer finishes its write half, then
 * closes, as the Go demo server does; echoes datagrams too.
 */
export async function startEchoPeer({ ip, certPath, keyPath, quic, log = console.log }) {
  const listener = await listen({ port: randomPort(), address: ip, certPath, keyPath, quic });
  serveStreams(
    listener,
    async (stream) => {
      log("  [kps] new stream");
      const reader = stream.readable.getReader();
      const writer = stream.writable.getWriter();
      try {
        for (;;) {
          const { value, done } = await reader.read();
          if (done) break;
          await writer.write(value);
        }
        await writer.close(); // FIN: the peer reads EOF after the echoed bytes
      } finally {
        await stream.close().catch(() => {});
      }
    },
    (conn) => {
      void (async () => {
        for (;;) {
          let datagram;
          try {
            datagram = await conn.receiveDatagram();
          } catch {
            return; // connection closed
          }
          await conn.sendDatagram(datagram).catch(() => {});
        }
      })();
    },
  );
  return { addr: listener.address(ip), close: () => listener.close() };
}

/**
 * Speaks the §4.2 bundle-fetch exchange: one GET per stream, the request read
 * to EOF, then the response head and bytes, then closeWrite. Its routes cover
 * every §4.2 failure mode, so a client's fall-through can be proven against a
 * real server:
 *
 *   /w.js         200 and the pinned bytes
 *   /tampered.js  200 and DIFFERENT bytes (the client must reject the hash)
 *   /missing.js   404 (a non-200 fails the resolver)
 *   /chunked.js   200, Transfer-Encoding, and the PINNED bytes: only the §4.2
 *                 abandon rule stops this one from succeeding
 *   /redirect.js  301 and a Location (redirects are never followed)
 *   /badcoding.js 200, a Content-Encoding the request did not advertise, and
 *                 the pinned bytes (§4.2: only advertised codings)
 *   /gzip.js      200, Content-Encoding: gzip, and the gzipped pinned bytes;
 *                 500 unless the request advertised gzip
 *
 * `requests` records each requested path, in order.
 */
export async function startBundlePeer(bundleBytes, { ip, certPath, keyPath, quic, log = console.log }) {
  const listener = await listen({ port: randomPort(), address: ip, certPath, keyPath, quic });
  const requests = [];
  serveStreams(listener, async (stream) => {
    const reader = stream.readable.getReader();
    const chunks = [];
    for (;;) {
      const { value, done } = await reader.read();
      if (done) break;
      chunks.push(value);
    }
    const req = Buffer.concat(chunks).toString("utf8");
    log(`  [kps-bundle] ${req.split("\r\n")[0]}`);
    const m = /^GET (\S+) HTTP\/1\.1\r\n/.exec(req);
    const hasHost = /\r\nHost: \S+/i.test(req);
    const path = m && hasHost ? m[1] : null;
    if (path) requests.push(path);

    const writer = stream.writable.getWriter();
    const send = (head, body = Buffer.alloc(0)) =>
      writer.write(Buffer.from(head)).then(() => (body.length ? writer.write(body) : undefined));

    if (path === "/w.js") {
      await send(`HTTP/1.1 200 OK\r\nContent-Type: text/javascript\r\nContent-Length: ${bundleBytes.length}\r\n\r\n`, bundleBytes);
    } else if (path === "/gzip.js") {
      // A server may only use a coding the request advertised: enforced here,
      // so a test also proves the client SENT Accept-Encoding.
      const advertised = /\r\nAccept-Encoding: ([^\r]*)/i.exec(req)?.[1] ?? "";
      if (!advertised.split(/,\s*/).includes("gzip")) {
        await send("HTTP/1.1 500 Internal Server Error\r\n\r\n", Buffer.from("gzip not advertised"));
      } else {
        const gz = gzipSync(bundleBytes);
        await send(`HTTP/1.1 200 OK\r\nContent-Type: text/javascript\r\nContent-Encoding: gzip\r\nContent-Length: ${gz.length}\r\n\r\n`, gz);
      }
    } else if (path === "/badcoding.js") {
      await send(`HTTP/1.1 200 OK\r\nContent-Encoding: x-magic\r\n\r\n`, bundleBytes);
    } else if (path === "/tampered.js") {
      const evil = Buffer.concat([Buffer.from("//evil\n"), bundleBytes]);
      await send(`HTTP/1.1 200 OK\r\nContent-Type: text/javascript\r\n\r\n`, evil);
    } else if (path === "/chunked.js") {
      await send(`HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n`, bundleBytes);
    } else if (path === "/redirect.js") {
      await send(`HTTP/1.1 301 Moved Permanently\r\nLocation: https://elsewhere.test/w.js\r\n\r\n`);
    } else {
      await send("HTTP/1.1 404 Not Found\r\n\r\n", Buffer.from("nope"));
    }
    await writer.close(); // EOF ends the body (§4.2)
    await stream.close().catch(() => {});
  });
  return { addr: listener.address(ip), requests, close: () => listener.close() };
}
