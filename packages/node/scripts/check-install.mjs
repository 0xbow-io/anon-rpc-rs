// Installs packed packages into a scratch project, outside this repository,
// starts a Tor worker and fetches through a direct worker with them: the
// check that a prebuilt add-on works as a dependent receives it.
//
// Usage: node check-install.mjs <directory of .tgz files>

import { spawnSync } from "node:child_process";
import { mkdtempSync, readdirSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";

const packs = resolve(process.argv[2] ?? "");
const tarballs = readdirSync(packs)
  .filter((name) => name.endsWith(".tgz"))
  .map((name) => join(packs, name));
if (tarballs.length < 2) throw new Error(`expected the main and a platform package in ${packs}`);

const scratch = mkdtempSync(join(tmpdir(), "anon-rpc-node-install-"));
writeFileSync(join(scratch, "package.json"), JSON.stringify({ name: "scratch", private: true, type: "module" }));
writeFileSync(
  join(scratch, "check.mjs"),
  `import { createServer } from "node:http";
import { join } from "node:path";
import { AnonRpcWorker } from "@0xbow/anon-rpc-rs-node";

// The add-on has its Tor client: a Tor worker starts, and closes before it bootstraps.
const tor = AnonRpcWorker.tor({ stateDir: join(import.meta.dirname, "tor-state"), cacheDir: join(import.meta.dirname, "tor-cache") });
tor.close();
await tor.ready.then(
  () => Promise.reject(new Error("a closed Tor worker became ready")),
  (error) => (error.code === "closed" ? undefined : Promise.reject(error)),
);

const server = createServer((_request, response) => response.end("ok"));
await new Promise((ready) => server.listen(0, "127.0.0.1", ready));
const worker = AnonRpcWorker.direct();
const response = await worker.fetch(\`http://127.0.0.1:\${server.address().port}/\`);
const body = await response.text();
worker.close();
server.close();
if (response.status !== 200 || body !== "ok") throw new Error(\`fetched \${response.status} \${body}\`);
console.log(\`started a Tor worker and fetched \${response.status} through a direct worker on \${process.platform}-\${process.arch}\`);
`,
);

function run(command, args, options = {}) {
  const result = spawnSync(command, args, { cwd: scratch, stdio: "inherit", ...options });
  if (result.status !== 0) throw new Error(`${command} ${args.join(" ")} exited ${result.status}`);
}

const install = ["install", "--no-audit", "--no-fund", ...tarballs];
if (process.platform === "win32") {
  // npm is a batch file on Windows, which only a shell runs. A shell joins
  // separate arguments unquoted, so pass one quoted command line.
  run(["npm", ...install.map((arg) => `"${arg}"`)].join(" "), [], { shell: true });
} else {
  run("npm", install);
}
run(process.execPath, ["check.mjs"]);
