// Builds the harness's execution contexts:
//   - worker-runtime.js IIFE : harness code that runs as the Web Worker script
//   - iframe-boot.js   IIFE  : harness code that runs in the null-origin iframe
//   - host.js          ESM   : the published library entry — npm dependencies
//                              stay external so consumers dedupe/update them
//   - replacing-worker.js ESM : ReplacingWorker on its own, harness-core external
//   - request.js ESM          : the request and response rules, for the extension harness
//
// worker-runtime and iframe-boot sources are inlined into host.js (via
// define), because the null-origin iframe cannot load host-origin scripts and
// must be handed their source text at runtime. They MUST stay fully bundled:
// they are blob-spawned where imports cannot resolve.
//
// dist/THIRD-PARTY-LICENSES.md lists the npm packages they inline, and
// dist/inlined.json records them for a package that copies or bundles
// iframe-boot.js or host.js in turn.

import { build } from "esbuild";
import { readFile, mkdir, rm } from "node:fs/promises";
import { inlinedPackages, writeNotice, writeRecord } from "../third-party-licenses.mjs";

// Fresh dist every build: without this, renamed/deleted sources leave stale
// bundles and .d.ts files behind — and dist/types ships wholesale in the
// tarball. (tsc emits dist/types AFTER this script, in the same build script.)
const outdir = "dist";
await rm(outdir, { recursive: true, force: true });
await mkdir(outdir, { recursive: true });

const common = {
  bundle: true,
  platform: "browser",
  target: "es2022",
  logLevel: "info",
  metafile: true,
};

async function buildOne(entry, outfile, format) {
  const { metafile } = await build({ ...common, entryPoints: [entry], outfile, format });
  return [await readFile(outfile, "utf8"), metafile];
}

// Standalone bundles.
const [runtimeSrc, runtimeMeta] = await buildOne("src/worker/worker-runtime.ts", `${outdir}/worker-runtime.js`, "iife");
const [iframeSrc, iframeMeta] = await buildOne("src/iframe/iframe-boot.ts", `${outdir}/iframe-boot.js`, "iife");

// Host builds, with the runtime + iframe sources inlined.
const { metafile: hostMeta } = await build({
  ...common,
  entryPoints: ["src/host/index.ts"],
  outfile: `${outdir}/host.js`,
  format: "esm",
  packages: "external",
  // Maps embed sourcesContent, and src/ ships in the tarball, so consumers
  // debug against the real TS. The IIFE intermediates above deliberately have
  // no maps: their text is blob-spawned, where a sourceMappingURL cannot
  // resolve.
  sourcemap: true,
  define: {
    __WORKER_RUNTIME_SRC__: JSON.stringify(runtimeSrc),
    __IFRAME_BOOT_SRC__: JSON.stringify(iframeSrc),
  },
});

// ReplacingWorker alone, for a host that wants it without the harness.
// harness-core stays external, so the WorkerHashMismatchError a worker from
// host.js throws is the class this entry remembers a refusal by.
await build({
  ...common,
  entryPoints: ["src/host/replacing-worker.ts"],
  outfile: `${outdir}/replacing-worker.js`,
  format: "esm",
  packages: "external",
  sourcemap: true,
});
// The request and response rules alone, for the extension harness.
await build({
  ...common,
  entryPoints: ["src/host/request.ts"],
  outfile: `${outdir}/request.js`,
  format: "esm",
  sourcemap: true,
});

const hostInlines = inlinedPackages(".", [runtimeMeta, iframeMeta, hostMeta]);
writeRecord(".", {
  "dist/host.js": hostInlines,
  "dist/iframe-boot.js": inlinedPackages(".", [iframeMeta]),
});
writeNotice(`${outdir}/THIRD-PARTY-LICENSES.md`, hostInlines);

console.log("build complete");
