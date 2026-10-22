// Bundles test/web-probe.ts for web with the Expo example's Metro
// config, then checks that importing @0xbow/anon-rpc-rs-react-native selected the
// web entry, which exports the browser harness's AnonRpcWorker and RpcError,
// and ReplacingWorker and WorkerPool built on the harness's.
// Needs the example's dependencies installed and the browser harness built.

import assert from "node:assert/strict";
import { mkdtempSync, readFileSync } from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import vm from "node:vm";

const example = fileURLToPath(new URL("../example/", import.meta.url));
const Metro = createRequire(join(example, "package.json"))("metro");

const loaded = await Metro.loadConfig({ cwd: example, config: join(example, "metro.config.js") });
// Expo's serializer returns the code alone; the probe needs no source map.
const serialize = loaded.serializer.customSerializer;
const config = {
  ...loaded,
  serializer: {
    ...loaded.serializer,
    customSerializer: async (...args) => {
      const bundle = await serialize(...args);
      return typeof bundle === "string" ? { code: bundle, map: "{}" } : { ...bundle, map: bundle.map ?? "{}" };
    },
  },
};
const out = join(mkdtempSync(join(tmpdir(), "anon-rpc-web-")), "probe.js");
await Metro.runBuild(config, {
  entry: fileURLToPath(new URL("web-probe.ts", import.meta.url)),
  platform: "web",
  dev: true,
  minify: false,
  out,
});
const bundle = readFileSync(out, "utf8");

assert.match(bundle, /"\.\.\/src\/index\.web\.ts"/, "the web entry is bundled");
assert.doesNotMatch(bundle, /NativeAnonRpc/, "the native module is not bundled");

const context = { console, setTimeout, clearTimeout, queueMicrotask, URL, TextEncoder, TextDecoder };
context.window = context.self = context.globalThis = context;
vm.runInNewContext(bundle, context);
assert.deepEqual({ ...context.webProbe }, { worker: true, error: true, replacing: true, pool: true, tor: "function", ambiguous: "unsupported" });
console.log("web resolution: @0xbow/anon-rpc-rs-react-native selects src/index.web.ts, with the browser harness's AnonRpcWorker and RpcError and ReplacingWorker and WorkerPool built on the harness's");
