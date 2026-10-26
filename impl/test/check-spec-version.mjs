// Version-invariant guard for a package, run as part of its `npm test` (and
// therefore its prepublishOnly gate and CI):
//
//   node ../test/check-spec-version.mjs <package directory>
//
//   1. The package's release version >= the spec version: the package must
//      never look behind the spec it implements. (Not ==: a package release
//      without a spec change bumps the package past the spec.) A pre-release,
//      such as 0.4.0-alpha.7, is compared by its release version, 0.4.0: it
//      is a release of that line and implements that spec.
//   2. The README's "Implements the anon-rpc specification version **X**"
//      claim matches SPEC.md exactly, so the statement cannot go stale.

import { readFile } from "node:fs/promises";
import { resolve } from "node:path";

const dir = resolve(process.argv[2] ?? ".");
const fail = (msg) => {
  console.error(`❌ spec-version check: ${msg}`);
  process.exit(1);
};

const pkg = JSON.parse(await readFile(resolve(dir, "package.json"), "utf8"));
const spec = await readFile(new URL("../../SPEC.md", import.meta.url), "utf8");
const readme = await readFile(resolve(dir, "README.md"), "utf8");

const specVersion = spec.match(/^- \*\*Version:\*\* (\d+\.\d+\.\d+)$/m)?.[1];
if (!specVersion) fail("could not parse the Version header from SPEC.md");

/** The release version of `version`, as numbers, or a failure if it has none. */
const release = (version) => {
  const match = /^(\d+)\.(\d+)\.(\d+)(?:-[0-9A-Za-z.-]+)?$/.exec(version);
  if (!match) fail(`${version} is not a semantic version`);
  return match.slice(1, 4).map(Number);
};
const cmp = (a, b) => {
  const [pa, pb] = [release(a), release(b)];
  for (let i = 0; i < 3; i++) if (pa[i] !== pb[i]) return pa[i] - pb[i];
  return 0;
};

if (cmp(pkg.version, specVersion) < 0) {
  fail(`package ${pkg.version} < spec ${specVersion}: bump the package version to at least the spec version`);
}

const claimed = readme.match(/specification.*?\n?version \*\*(\d+\.\d+\.\d+)\*\*/)?.[1];
if (!claimed) fail("README does not state the implemented spec version");
if (claimed !== specVersion) {
  fail(`README claims spec ${claimed} but SPEC.md is ${specVersion}: update the README (and implement the delta!)`);
}

console.log(`✓ spec-version check: ${pkg.name} ${pkg.version} >= spec ${specVersion}, README claim matches`);
