// The peers for crates/anon-rpc's KPS interop test: the e2e's echo and §4.2
// bundle peers (kps-peer.mjs), serving QUIC, on 127.0.0.1.
//
// Takes a directory for the peers' certificates and keys, which its caller
// owns. Prints one JSON line, {"echo", "bundle", "bundleHex"}, once both
// listen, and serves until its stdin closes. QUIC is required, so this runs
// where @infisical/quic has a native build (Linux), after `bun install` in impl/.

import { join } from "node:path";
import { startBundlePeer, startEchoPeer } from "./kps-peer.mjs";

const dir = process.argv[2];
if (!dir) throw new Error("usage: kps-interop-peer.mjs <directory for certificates and keys>");
const ip = "127.0.0.1";
// Logs go to stderr: stdout carries only the addresses line.
const log = (line) => process.stderr.write(`${line}\n`);
const bundleBytes = Buffer.from("anonRpcWorker.signalReady(); // kps interop\n");

const echo = await startEchoPeer({ ip, certPath: join(dir, "echo.cert"), keyPath: join(dir, "echo.key"), log });
const bundle = await startBundlePeer(bundleBytes, {
  ip,
  certPath: join(dir, "bundle.cert"),
  keyPath: join(dir, "bundle.key"),
  log,
});
process.stdout.write(`${JSON.stringify({ echo: echo.addr, bundle: bundle.addr, bundleHex: bundleBytes.toString("hex") })}\n`);

const stop = async () => {
  await Promise.all([echo.close(), bundle.close()]).catch(() => {});
  process.exit(0);
};
process.stdin.on("end", stop);
process.stdin.on("error", stop);
process.stdin.resume();
