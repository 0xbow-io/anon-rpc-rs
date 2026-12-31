#!/usr/bin/env node

// Installs the tools that downloads.json pins and puts them on the PATH of the
// job's later steps:
//
//   node tools/ci/install.mjs <tool>...
//
// To bump a tool, change its version, URLs and SHA-256 hashes together. Take
// each hash from the release: GitHub shows one for every asset.

import { execFile } from "node:child_process";
import { createHash } from "node:crypto";
import { appendFileSync, createReadStream, existsSync, readFileSync } from "node:fs";
import { chmod, mkdir, readdir, rename, rm } from "node:fs/promises";
import { homedir } from "node:os";
import { join, resolve } from "node:path";
import { pipeline } from "node:stream/promises";
import { promisify } from "node:util";

const run = promisify(execFile);
const downloads = JSON.parse(readFileSync(resolve(import.meta.dirname, "downloads.json"), "utf8"));
const platform = `${process.platform}-${process.arch}`;
const home = process.env.CI_TOOLS_DIR ?? join(homedir(), ".ci-tools");

// A transfer slower than 200 kB/s for 10 seconds is dropped and tried again,
// so a stalled mirror costs seconds and not the job.
const TRANSFER = [
  "--fail", "--location", "--silent", "--show-error", "--proto", "=https", "--proto-redir", "=https",
  "--connect-timeout", "10", "--speed-limit", "200000", "--speed-time", "10",
  "--retry", "4", "--retry-all-errors", "--retry-delay", "1",
];

/** The SHA-256 of a file, in hex. */
async function sha256(file) {
  const hash = createHash("sha256");
  await pipeline(createReadStream(file), hash);
  return hash.digest("hex");
}

/** Unpacks `file` in the directory it's in, or names a bare binary `name`. */
async function unpack(name, file, cwd) {
  // Each command runs beside the file and takes a bare name: on Windows, tar
  // reads `C:` as a host and unzip reads a backslash as an escape.
  if (file.endsWith(".zip")) await run("unzip", ["-q", file], { cwd });
  else if (/\.tar\.\w+$/u.test(file)) await run("tar", ["-xf", file], { cwd });
  else return rename(join(cwd, file), join(cwd, name));
  await rm(join(cwd, file));
}

/** Downloads, checks and unpacks a tool, unless this machine has it. */
async function install(name) {
  const tool = downloads[name];
  const build = tool?.[platform];
  if (!build) throw new Error(`tools/ci/downloads.json has no ${name} for ${platform}`);
  const target = join(home, `${name}-${tool.version}`);
  if (!existsSync(target)) {
    const staging = `${target}.partial`;
    await rm(staging, { recursive: true, force: true });
    await mkdir(staging, { recursive: true });
    const file = build.url.split("/").at(-1);
    await run("curl", [...TRANSFER, "--output", file, build.url], { cwd: staging });
    const found = await sha256(join(staging, file));
    if (found !== build.sha256) throw new Error(`${name}: ${build.url} has SHA-256 ${found}, expected ${build.sha256}`);
    await unpack(name, file, staging);
    const bin = join(staging, build.bin);
    for (const entry of await readdir(bin, { withFileTypes: true })) {
      if (entry.isFile()) await chmod(join(bin, entry.name), 0o755);
    }
    await rename(staging, target);
  }
  const path = join(target, build.bin);
  if (process.env.GITHUB_PATH) appendFileSync(process.env.GITHUB_PATH, `${path}\n`);
  console.log(`${name} ${tool.version}: ${path}`);
}

const names = process.argv.slice(2);
if (names.length === 0) throw new Error("usage: node tools/ci/install.mjs <tool>...");
await mkdir(home, { recursive: true });
await Promise.all(names.map(install));
