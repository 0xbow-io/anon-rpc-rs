// Builds the add-on with cargo and copies it to native/ under the name the
// package loads: `node scripts/build.mjs [--release] [--target TRIPLE]`.

import { spawnSync } from "node:child_process";
import { copyFileSync, mkdirSync, readFileSync, renameSync } from "node:fs";
import { homedir } from "node:os";
import { join, sep } from "node:path";
import { fileURLToPath } from "node:url";

const pkg = JSON.parse(readFileSync(new URL("../package.json", import.meta.url), "utf8"));
const PLATFORMS = {
  "aarch64-apple-darwin": "darwin-arm64",
  "x86_64-apple-darwin": "darwin-x64",
  "x86_64-unknown-linux-gnu": "linux-x64-gnu",
  "aarch64-unknown-linux-gnu": "linux-arm64-gnu",
  "x86_64-pc-windows-msvc": "win32-x64-msvc",
};

function run(command, args, options = {}) {
  const result = spawnSync(command, args, { encoding: "utf8", maxBuffer: 1 << 28, ...options });
  if (result.status !== 0) {
    process.stderr.write(result.stderr ?? "");
    throw new Error(`${command} ${args.join(" ")} exited with ${result.status}`);
  }
  return result.stdout;
}

const args = process.argv.slice(2);
const release = args.includes("--release");
const at = args.indexOf("--target");
const target = at >= 0 ? args[at + 1] : /^host: (.+)$/m.exec(run("rustc", ["-vV"]))[1];
const platform = PLATFORMS[target];
if (!pkg.addon.targets.includes(target) || !platform) {
  throw new Error(`${target} is not one of the add-on's targets: ${pkg.addon.targets.join(", ")}`);
}

const manifest = fileURLToPath(new URL("../../../crates/anon-rpc-node/Cargo.toml", import.meta.url));
const cargo = ["build", "--manifest-path", manifest, "--lib", "--message-format=json-render-diagnostics"];
if (release) cargo.push("--release");
if (at >= 0) cargo.push("--target", target);
// The standard library's panic messages name its sources, which a toolchain
// with the rust-src component has under the builder's home directory.
const sysroot = run("rustc", ["--print", "sysroot"], { cwd: fileURLToPath(new URL("../../../", import.meta.url)) }).trim();
cargo.push("--config", `target.'cfg(all())'.rustflags=['--remap-path-prefix=${sysroot}=/rust']`);
const output = run("cargo", cargo, { stdio: ["ignore", "pipe", "inherit"] });
const library = output
  .split("\n")
  .filter((line) => line.startsWith("{"))
  .map((line) => JSON.parse(line))
  .filter((message) => message.reason === "compiler-artifact" && message.target.kind.includes("cdylib"))
  .flatMap((message) => message.filenames)
  .find((file) => /\.(dylib|so|dll)$/.test(file));
if (!library) throw new Error("cargo built no add-on library");
if (release && readFileSync(library).includes(join(homedir(), sep))) {
  throw new Error(`${library} holds the path of your home directory; build it without RUSTFLAGS set`);
}

const native = new URL("../native/", import.meta.url);
mkdirSync(native, { recursive: true });
// A copy beside the destination, then a rename: a process that has the old
// add-on loaded keeps its file, which an overwrite in place would change.
const destination = new URL(`${pkg.addon.binaryName}.${platform}.node`, native);
const staged = new URL(`${pkg.addon.binaryName}.${platform}.node.${process.pid}`, native);
copyFileSync(library, staged);
renameSync(staged, destination);
