// Packs this package for publishing, after scripts/build-native.sh: writes
// the tarball here, with each `file:` dependency pinned to the version of
// the package it names, which has to be published first.
import { execFileSync } from "node:child_process";
import { cpSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const root = resolve(dirname(fileURLToPath(import.meta.url)), "..");
const npm = (args, cwd) =>
  execFileSync("npm", [...args, "--ignore-scripts"], { cwd, encoding: "utf8", stdio: ["ignore", "pipe", "inherit"] });
const readJson = (path) => JSON.parse(readFileSync(path, "utf8"));

const manifest = readJson(join(root, "package.json"));
for (const [name, spec] of Object.entries(manifest.dependencies ?? {})) {
  if (!spec.startsWith("file:")) continue;
  const dependency = readJson(join(root, spec.slice("file:".length), "package.json"));
  if (dependency.name !== name) {
    throw new Error(`${spec} holds ${dependency.name}, not ${name}`);
  }
  manifest.dependencies[name] = dependency.version;
}

// npm 12 keys the report by package name; earlier versions return an array.
const [{ files }] = Object.values(JSON.parse(npm(["pack", "--dry-run", "--json"], root)));
if (!files.some(({ path }) => path.startsWith("native/ios/")) || !files.some(({ path }) => path.startsWith("native/android/"))) {
  throw new Error("native/ is incomplete: run scripts/build-native.sh first");
}
const stage = mkdtempSync(join(tmpdir(), "anon-rpc-pack-"));
try {
  for (const { path } of files) cpSync(join(root, path), join(stage, path));
  writeFileSync(join(stage, "package.json"), `${JSON.stringify(manifest, null, 2)}\n`);
  process.stdout.write(npm(["pack", "--pack-destination", root], stage));
} finally {
  rmSync(stage, { recursive: true, force: true });
}
