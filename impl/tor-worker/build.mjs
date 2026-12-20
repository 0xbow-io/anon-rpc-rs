// Bundles the glue and the module to one standalone IIFE:
// dist/anon-rpc-tor-worker.js. Its bytes are the §4 artifact, so the build
// takes nothing from the clock, the paths or the environment. build.sh runs
// it after building the module.

import { build } from "esbuild";
import { rm } from "node:fs/promises";

await rm("dist", { recursive: true, force: true });

await build({
  entryPoints: ["src/tor-worker.ts"],
  outfile: "dist/anon-rpc-tor-worker.js",
  bundle: true,
  format: "iife",
  platform: "browser",
  target: "es2022",
  loader: { ".deflate": "binary" },
  legalComments: "none",
  charset: "utf8",
  logLevel: "warning",
});
