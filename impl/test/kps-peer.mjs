// The e2e's KPS peers: @kpstreams/server's `listen`, from this repository's
// patched copy (third_party/kpstreams-server, recorded in
// third_party/PATCHES.md).
//
// Where @infisical/quic loads (Linux), a peer serves WebRTC and QUIC on one
// port behind the package's relay, whose binding responses the patch corrects
// so that Firefox can connect through it. Elsewhere it serves WebRTC alone.
// A browser dials WebRTC either way.

import { listen as listenKps } from "@kpstreams/server";

/** A KPS listener: `{ port, address, certPath, keyPath }`, as @kpstreams/server's `listen` takes. */
export const listen = (opts) => listenKps({ ...opts, quic: "if-available" });
