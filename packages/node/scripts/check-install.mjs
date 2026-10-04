// Installs packed packages into a scratch project, outside this repository,
// and fetches through the passthrough worker fixture with them: the check
// that a prebuilt add-on works as a dependent receives it.
//
// Usage: node check-install.mjs <directory of .tgz files>

import { spawnSync } from "node:child_process";
import { mkdtempSync, readdirSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const packs = resolve(process.argv[2] ?? "");
const tarballs = readdirSync(packs)
  .filter((name) => name.endsWith(".tgz"))
  .map((name) => join(packs, name));
if (tarballs.length < 2) throw new Error(`expected the main and a platform package in ${packs}`);

const fixture = fileURLToPath(
  new URL("../../../crates/anon-rpc/src/tests/fixtures/passthrough-worker.js", import.meta.url),
);
const scratch = mkdtempSync(join(tmpdir(), "anon-rpc-node-install-"));
writeFileSync(join(scratch, "package.json"), JSON.stringify({ name: "scratch", private: true, type: "module" }));
writeFileSync(
  join(scratch, "check.mjs"),
  `import { readFileSync } from "node:fs";
import { createServer } from "node:http";
import { AnonRpcWorker } from "@0xbow-io/anon-rpc-rs-node";

const server = createServer((_request, response) => response.end("ok"));
await new Promise((ready) => server.listen(0, "127.0.0.1", ready));
const worker = AnonRpcWorker.bundle(readFileSync(${JSON.stringify(fixture)}), { allowPrivateNetworks: true });
const response = await worker.fetch(\`http://127.0.0.1:\${server.address().port}/\`);
const body = await response.text();
worker.close();
server.close();
if (response.status !== 200 || body !== "ok") throw new Error(\`fetched \${response.status} \${body}\`);
console.log(\`fetched \${response.status} through the passthrough worker on \${process.platform}-\${process.arch}\`);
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
