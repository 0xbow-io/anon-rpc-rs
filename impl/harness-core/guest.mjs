// Bundles src/guest.ts for the anon-rpc crate's sandbox prelude and prints it.
// The prelude is one function scope, so the bundle's `var plain` stays local
// to it and never reaches the guest's global object.
import { build } from "esbuild";

const result = await build({
  entryPoints: ["src/guest.ts"],
  bundle: true,
  format: "iife",
  globalName: "plain",
  target: "es2020",
  legalComments: "none",
  charset: "utf8",
  write: false,
  logLevel: "warning",
});
process.stdout.write(result.outputFiles[0].text);
