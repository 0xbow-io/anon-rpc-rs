// Site smoke test: checks the BUILT site (dist/public/) as GitHub Pages will
// serve it, then drives the demo end-to-end with Playwright against an anvil
// chain — a specifier deployed by anon-rpc-specifier, a local resolver, and
// the real harness boot inside the page. This is the test that catches "the
// bundle resolves the wrong artifact" regressions, which typecheck and the
// harness e2e cannot see.
//
// Skips gracefully when Foundry is absent (anvil is the chain).

import { spawn, execSync } from "node:child_process";
import { rmSync } from "node:fs";
import { mkdtemp, readFile, readdir, stat, writeFile } from "node:fs/promises";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { extname, join } from "node:path";
import { fileURLToPath } from "node:url";
import JSON5 from "json5";
import { chromium } from "playwright";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { fromMarkdown } from "mdast-util-from-markdown";
import { DOCS, REPO } from "../pages.mjs";

const HERE = fileURLToPath(new URL(".", import.meta.url)); // impl/site/test/
const SITE = fileURLToPath(new URL("..", import.meta.url)); // impl/site/
const IMPL = fileURLToPath(new URL("../..", import.meta.url)); // impl/

// Anvil's well-known dev key #0 and dev account #1 as the watched address.
const ANVIL_KEY = "0xac0974bec39a17e36ba4a6b4d238ff944bacb478cbed5efcae784d7bf4f2ff80";
const WATCH = "0x70997970C51812dc3A010C7d01b50e0d17dc79C8";

const cleanups = [];
const cleanup = () => cleanups.splice(0).reverse().forEach((f) => { try { f(); } catch {} });
process.on("exit", cleanup);
const fail = (m) => { console.error("❌ " + m); cleanup(); process.exit(1); };
const ok = (m) => console.log("  ✓ " + m);

try {
  execSync("anvil --version", { stdio: "ignore" });
} catch {
  // In CI a skip would mask a broken foundry install as green: fail instead.
  if (process.env.CI) fail("foundry is required in CI (anvil not found)");
  console.log("⚠ foundry not installed — skipping site smoke test (https://getfoundry.sh)");
  process.exit(0);
}

// Vocs's full-static build writes the deployable site here.
const OUT = `${SITE}dist/public`;
// GitHub Pages serves the project site under the repository's name.
const BASE = "/anon-rpc-rs/";
const PUBLIC = "https://0xbow-io.github.io/anon-rpc-rs/";

const decode = (s) =>
  s.replace(/&(amp|lt|gt|quot|#x27|#39);/g, (_, e) => ({ amp: "&", lt: "<", gt: ">", quot: '"', "#x27": "'", "#39": "'" })[e]);
/** The text a fragment of HTML shows. */
const textOf = (html) => decode(html.replace(/<!-- -->/g, "").replace(/<[^>]*>/g, "")).trim();
/** The text of an mdast node, as a heading's content renders. */
const mdText = (node) => node.value ?? (node.children ?? []).map(mdText).join("");
const htmlOf = (route) => readFile(`${OUT}/${route ? `${route}/` : ""}index.html`, "utf8");
const adoptersFile = JSON5.parse(await readFile(`${IMPL}../adopters.json5`, "utf8"));

const build = (cwd, env = {}) =>
  new Promise((resolve, reject) => {
    const p = spawn("npm", ["run", "build"], { cwd, stdio: "ignore", env: { ...process.env, ...env } });
    p.on("exit", (c) => (c === 0 ? resolve() : reject(new Error(`build in ${cwd} failed`))));
  });

// adopters.json5 lists no wallet yet, so the published /adopters/ renders none.
// Build the site once from a copy with a wallet added, check that entry, then
// rebuild it from the committed file. Only the site's pages read
// ANON_RPC_ADOPTERS.
{
  const target = adoptersFile.workers.at(-1);
  const wallet = {
    id: "smoke-wallet",
    label: "Smoke Test Wallet",
    kind: "wallet",
    url: "https://wallet.example/",
    note: "A wallet that exists only in the site smoke test.",
    workers: [target.id],
  };
  const dir = await mkdtemp(join(tmpdir(), "anon-rpc-site-"));
  cleanups.push(() => rmSync(dir, { recursive: true, force: true }));
  const file = join(dir, "adopters.json5");
  await writeFile(file, JSON.stringify({ ...adoptersFile, walletsAndApps: [wallet] }));
  await build(SITE, { ANON_RPC_ADOPTERS: file });

  const html = await htmlOf("adopters");
  const text = textOf(html);
  if (!html.includes(`id="adopter-${wallet.id}"`)) fail(`/adopters/ has no entry for ${wallet.id}`);
  if (!/data-v-badge="true"[^>]*>Wallet</.test(html)) fail("/adopters/ omits the Wallet badge for a listed wallet");
  for (const field of [wallet.label, wallet.note]) {
    if (!text.includes(field)) fail(`/adopters/ omits ${JSON.stringify(field)} for a listed wallet`);
  }
  if (!html.includes(`href="${wallet.url}"`)) fail(`/adopters/ does not link the wallet to ${wallet.url}`);
  if (text.includes("No wallets or apps are listed")) fail("/adopters/ shows its empty state beside a wallet");
  // The wallet names the worker it ships, linked to that worker's entry.
  const name = target.label.split(/:\s+/)[0];
  const page = new URL(`${BASE}adopters/`, "http://localhost");
  const ships = [...html.matchAll(/<a [^>]*href="([^"]*)"[^>]*>([\s\S]*?)<\/a>/g)]
    .filter(([, , inner]) => textOf(inner) === name)
    .map(([, href]) => new URL(decode(href), page))
    .find((u) => u.hash === `#worker-${target.id}` && u.pathname.replace(/\/?$/, "/") === page.pathname);
  if (!ships) fail(`/adopters/ does not link the wallet's ${name} to #worker-${target.id}`);
  ok(`/adopters/ lists a wallet, given one, with its link, badge, note and the worker it ships`);
}
await build(SITE);

// The failure mode this test exists for: harness build-time defines must not
// leak into the site bundle as bare identifiers. Vite hashes output names, so
// scan every built JS file.
const jsFiles = (await readdir(OUT, { recursive: true })).filter((f) => f.endsWith(".js"));
if (jsFiles.length === 0) fail("no JS files in the built site");
for (const f of jsFiles) {
  const bundleJs = await readFile(`${OUT}/${f}`, "utf8");
  for (const ident of ["__IFRAME_BOOT_SRC__", "__WORKER_RUNTIME_SRC__"]) {
    if (bundleJs.includes(ident)) fail(`site bundle ${f} contains unresolved build-time define ${ident}`);
  }
}
ok(`site bundles have no unresolved build-time defines (${jsFiles.length} JS file${jsFiles.length === 1 ? "" : "s"})`);

// The extension download. This is a build artifact emitted by a plugin rather
// than a file in public/, so nothing else would notice it going missing — and
// the failure mode is a dead link on a published page.
{
  const html = await htmlOf("demo");
  if (!new RegExp(`href="${BASE}anon-rpc-demo-extension\\.zip"[^>]*\\bdownload\\b`).test(html)) {
    fail("/demo/ has no download link for the demo extension");
  }
  if (!/Download extension \(\d+ KB\)/.test(html)) fail("/demo/ download link does not state the archive size");
  // Unzipping is a step a reader will otherwise skip and then wonder why
  // Chrome rejects the file, so the page must say so.
  if (!/Unzip it/i.test(html)) fail("/demo/ does not tell the reader to unzip before loading");
  if (!/chrome:\/\/extensions/.test(html)) fail("/demo/ does not say where to load it");

  // The link has to resolve to a real, valid archive at that path.
  const zip = await readFile(`${OUT}/anon-rpc-demo-extension.zip`).catch(() => null);
  if (!zip) fail("the demo extension archive was not emitted into the site build");
  if (zip.readUInt32LE(0) !== 0x04034b50) fail("emitted archive does not start with a zip local header");
  let eocd = -1;
  for (let i = zip.length - 22; i >= 0; i--) {
    if (zip.readUInt32LE(i) === 0x06054b50) { eocd = i; break; }
  }
  if (eocd < 0) fail("emitted archive has no end-of-central-directory record");
  ok(`/demo/ links a valid ${(zip.length / 1024).toFixed(0)} KB extension archive with install steps`);
}

// Every document page is its repository file rendered: the title is the
// file's first heading, the end of the file made it onto the page, and the
// edit link opens the file itself rather than the generated copy.
for (const [route, file] of Object.entries(DOCS)) {
  const tree = fromMarkdown(await readFile(`${REPO}/${file}`, "utf8"));
  const headings = tree.children.filter((n) => n.type === "heading").map(mdText);
  const html = await htmlOf(route);
  const content = html.slice(html.indexOf('id="vocs-content"'));
  const rendered = [...content.matchAll(/<h([1-6])[^>]*>([\s\S]*?)<\/h\1>/g)].map(([, , h]) => textOf(h));
  const h1 = content.match(/<h([1-6])[^>]*>([\s\S]*?)<\/h\1>/);
  if (h1?.[1] !== "1" || textOf(h1[2]) !== headings[0]) fail(`/${route}/ h1 is ${JSON.stringify(h1?.[0])}, want ${JSON.stringify(headings[0])}`);
  if (!rendered.includes(headings.at(-1))) fail(`/${route}/ is missing ${file}'s last heading, ${JSON.stringify(headings.at(-1))}`);
  const edit = html.match(/data-v-edit-link[^>]*href="([^"]*)"/)?.[1];
  const want = `https://github.com/0xbow-io/anon-rpc-rs/edit/main/${file}`;
  if (edit !== want) fail(`/${route}/ edit link is ${edit}, want ${want}`);
  const fenced = JSON.stringify(tree).includes('"type":"code","lang":"');
  if (fenced && !html.includes('class="shiki')) fail(`/${route}/ code blocks are not syntax-highlighted`);
}
ok(`${Object.keys(DOCS).length} document pages render their source, first heading to last, with highlighted code and edit links to it`);

// Each page's footer links the pages either side of it in the sidebar.
{
  const html = await htmlOf("networks");
  const pager = html.slice(html.indexOf("data-v-pagination"));
  const links = [...pager.matchAll(/<a [^>]*href="([^"]*)"/g)].slice(0, 2).map((m) => m[1]);
  const want = [`${BASE}wallets`, `${BASE}worker-isolation`];
  if (links.join() !== want.join()) fail(`/networks/ footer links [${links}], want the sidebar's neighbours [${want}]`);
  ok("page footers link the previous and next pages in the sidebar");
}

// The landing page lists the packages README.md's table lists, by the names it
// gives them, each linked to its page.
{
  const readme = await readFile(`${REPO}/README.md`, "utf8");
  const entries = [...readme.matchAll(/^\| \[[^\]]+\]\(((?:crates|packages|impl)\/[^)]+)\) \| `([^`]+)` \|/gm)]
    .map(([, path, name]) => ({ name, route: path.replace(/\/$/, "") }));
  if (entries.length === 0) fail("README.md lists no packages or crates");
  const html = await htmlOf("");
  for (const { name, route } of entries) {
    const links = [...html.matchAll(new RegExp(`<a [^>]*href="${BASE}${route}/"[^>]*>([\\s\\S]*?)</a>`, "g"))];
    if (!links.some(([, inner]) => textOf(inner) === name)) fail(`the landing page does not link ${name} to ${BASE}${route}/`);
  }
  ok(`the landing page links all ${entries.length} packages and crates from README.md (${entries.map((e) => e.name).join(", ")})`);
}

// The wallet guide's quick start is generated per known worker: every
// deployment in adopters.json5 must have a tab and a code panel carrying
// its own address, or the guide is advertising a stale one.
{
  const known = adoptersFile.workers;
  const html = await htmlOf("wallets");
  if (html.includes("WORKER_PICKER")) fail("/wallets/ still contains the picker markers");
  for (const w of known) {
    if (!html.includes(`data-title="${w.id}"`)) fail(`/wallets/ picker has no tab for ${w.id}`);
    if (!html.includes(w.specifier)) fail(`/wallets/ picker is missing ${w.id}'s specifier address`);
    const gateway = w.exampleConfig?.gateways?.[0];
    if (gateway && !html.includes(gateway)) fail(`/wallets/ ${w.id} sample is missing its config gateway`);
  }
  // Without JavaScript the first worker's sample must still be on the page.
  const open = html.match(/<div (?:(?!hidden="")[^>])*data-v-code-group-panel="true"[^>]*>([\s\S]*?)<\/div>/)?.[1] ?? "";
  if (!open.includes(known[0].specifier)) fail(`/wallets/ should open on ${known[0].id}'s sample`);
  ok(`/wallets/ quick start tabs all ${known.length} known workers, opening on ${known[0].id}`);
}

// The adopters directory is the third consumer of adopters.json5. It is the
// page that advertises addresses to strangers, so a missing or stale entry here
// is worse than on the other two: assert every field it publishes.
{
  const html = await htmlOf("adopters");
  const text = textOf(html.slice(html.indexOf('id="vocs-content"')).replace(/<script[\s\S]*?<\/script>/g, ""));
  for (const w of adoptersFile.workers) {
    if (!html.includes(`id="worker-${w.id}"`)) fail(`/adopters/ has no entry for ${w.id}`);
    const [name, ...tagline] = w.label.split(/:\s+/);
    for (const field of [name, tagline.join(": "), w.note, w.exampleConfigNote].filter(Boolean)) {
      if (!text.includes(field)) fail(`/adopters/ is missing ${w.id}'s ${JSON.stringify(field)}`);
    }
    // A specifier links to the explorer of the chain it is published on.
    const explorer = (w.chainId ?? 1) === 1 ? "https://etherscan.io" : "https://sepolia.etherscan.io";
    if (!html.includes(`${explorer}/address/${w.specifier}#readContract`)) fail(`/adopters/ is missing ${w.id}'s specifier link`);
    if (w.chainId === 11155111 && !text.includes("Sepolia testnet")) fail(`/adopters/ does not badge ${w.id} as a Sepolia testnet deployment`);
    if (!html.includes(`href="${BASE}demo/?worker=${w.id}"`)) fail(`/adopters/ has no demo link for ${w.id}`);
    const gateway = w.exampleConfig?.gateways?.[0];
    if (gateway && !html.includes(gateway)) fail(`/adopters/ omits ${w.id}'s config gateway`);
    if (w.url && !html.includes(`href="${w.url}"`)) fail(`/adopters/ does not link ${w.id}'s heading to ${w.url}`);
    // A worker that does not anonymize must be labelled as such on this page.
    const badge = w.kind === "reference" ? "Reference worker" : "Anonymizing network";
    if (!text.includes(badge)) fail(`/adopters/ is missing the "${badge}" badge for ${w.id}`);
  }
  if (adoptersFile.walletsAndApps.length === 0 && !text.includes("No wallets or apps are listed")) {
    fail("/adopters/ has no adopters and no empty state saying so");
  }
  const listed = [...html.matchAll(/id="adopter-([\w-]+)"/g)].map(([, id]) => id);
  if (listed.join() !== adoptersFile.walletsAndApps.map((a) => a.id).join()) {
    fail(`/adopters/ wallet list doesn't match adopters.json5 (got [${listed}])`);
  }
  // Two distinct calls to action: integrate (for those who haven't), and get
  // listed (for those who have) — the latter pointing at the file, which
  // documents its own fields in comments.
  for (const heading of ["Become an adopter", "Get listed on this page"]) {
    if (!text.includes(heading)) fail(`/adopters/ is missing the "${heading}" section`);
  }
  if (!html.includes("https://github.com/0xbow-io/anon-rpc-rs/edit/main/adopters.json5")) {
    fail("/adopters/ doesn't link the file to open a PR against");
  }

  ok(`/adopters/ lists ${adoptersFile.workers.length} networks and ${adoptersFile.walletsAndApps.length} wallets/apps`);
}

// anvil
const anvilPort = 21000 + Math.floor(Math.random() * 9000);
const anvil = spawn("anvil", ["--port", String(anvilPort)], { stdio: "ignore" });
cleanups.push(() => anvil.kill("SIGKILL"));
const rpc = `http://127.0.0.1:${anvilPort}`;
for (let i = 0; ; i++) {
  try {
    const r = await fetch(rpc, {
      method: "POST",
      headers: { "content-type": "application/json" },
      body: '{"jsonrpc":"2.0","id":1,"method":"eth_chainId","params":[]}',
    });
    if (r.ok) break;
  } catch {}
  if (i > 50) fail("anvil didn't start");
  await new Promise((r) => setTimeout(r, 100));
}

// Local resolver serving the worker bundle (CORS for the page origin).
const workerBundle = await readFile(`${IMPL}passthrough-worker/dist/passthrough-worker.js`);
const resolver = createServer((_q, res) => {
  res.writeHead(200, { "content-type": "text/javascript", "access-control-allow-origin": "*" });
  res.end(workerBundle);
});
await new Promise((r) => resolver.listen(0, "127.0.0.1", r));
cleanups.push(() => resolver.close());
const resolverUrl = `http://127.0.0.1:${resolver.address().port}/w.js`;

// Deploy the specifier with anon-rpc-specifier, which checks the resolver
// and reads the contract back before it succeeds.
const out = await new Promise((resolve, reject) => {
  const p = spawn(
    "cargo",
    [
      "run", "--locked", "-q", "-p", "anon-rpc-specifier", "--",
      "--json", "publish",
      "--bundle", `${IMPL}passthrough-worker/dist/passthrough-worker.js`,
      "--resolver", resolverUrl,
      "--rpc-url", rpc,
      "--chain-id", "31337",
    ],
    { cwd: `${IMPL}..`, env: { ...process.env, PRIVATE_KEY: ANVIL_KEY } },
  );
  let o = "";
  let e = "";
  p.stdout.on("data", (b) => (o += b));
  p.stderr.on("data", (b) => (e += b));
  p.on("exit", (code) => (code === 0 ? resolve(o) : reject(new Error(`publish failed:\n${o}${e}`))));
});
const specifier = JSON.parse(out).deployment?.address;
if (!specifier) fail("no specifier deployed");
ok(`specifier on anvil: ${specifier}`);

// Serve the built site as GitHub Pages will: under the repository's name, a
// directory resolving to its index.html (and redirected to its trailing
// slash), and no fallback page for anything else.
const TYPES = {
  ".html": "text/html", ".css": "text/css", ".js": "text/javascript", ".svg": "image/svg+xml",
  ".png": "image/png", ".json": "application/json", ".txt": "text/plain", ".xml": "application/xml",
  ".zip": "application/zip", ".map": "application/json",
};
const site = createServer(async (req, res) => {
  const url = new URL(req.url, "http://localhost");
  try {
    if (!url.pathname.startsWith(BASE)) throw new Error("outside the base path");
    let path = `${OUT}/${decodeURIComponent(url.pathname.slice(BASE.length))}`;
    if ((await stat(path)).isDirectory()) {
      if (!path.endsWith("/")) {
        res.writeHead(301, { location: `${url.pathname}/${url.search}` });
        res.end();
        return;
      }
      path += "index.html";
    }
    const body = await readFile(path);
    res.writeHead(200, { "content-type": TYPES[extname(path)] ?? "application/octet-stream" });
    res.end(body);
  } catch {
    res.writeHead(404);
    res.end("not found");
  }
});
await new Promise((r) => site.listen(0, "127.0.0.1", r));
cleanups.push(() => site.close());
const origin = `http://127.0.0.1:${site.address().port}`;
const siteUrl = `${origin}${BASE.slice(0, -1)}`;

// Every link and asset on every built page, and every link in the pages'
// Markdown copies for LLMs, resolves in the build: one that leaves the base
// path, names a missing file or names a missing #fragment is a dead link on the
// published site. Links to the published site's own URL are checked against
// the build too.
{
  const pages = (await readdir(OUT, { recursive: true })).filter(
    (f) => f.endsWith(".html") || /^llms(-full)?\.txt$/.test(f) || /^assets\/md\/.*\.md$/.test(f),
  );
  const targets = new Map(); // URL without fragment → { fragments, from }
  for (const file of pages) {
    const html = await readFile(`${OUT}/${file}`, "utf8");
    const pageUrl = new URL(`${BASE}${file.replace(/(^|\/)index\.html$/, "$1")}`, origin);
    const refs = file.endsWith(".html")
      ? [
          ...[...html.matchAll(/<(?:a|link|script|img|source|iframe)\b[^>]*?\s(?:href|src)="([^"]*)"/g)].map((m) => m[1]),
          ...[...html.matchAll(/<meta [^>]*content="([^"]*)"[^>]*>/g)]
            .filter(([tag]) => /(og|twitter):image/.test(tag))
            .map((m) => m[1]),
        ].map(decode)
      : // Markdown has no element ids, so these are checked by path alone.
        [...html.matchAll(/\]\(([^)\s#][^)\s]*)\)/g)].map((m) => m[1].split("#")[0]);
    for (const ref of refs) {
      if (/^(mailto|javascript|data):/.test(ref)) continue;
      if (/^https?:/.test(ref) && !ref.startsWith(PUBLIC)) continue;
      if (ref.startsWith("/") && !ref.startsWith(BASE)) fail(`${file} links ${ref}, outside ${BASE}`);
      const url = new URL(ref.startsWith(PUBLIC) ? `${BASE}${ref.slice(PUBLIC.length)}` : ref, pageUrl);
      const key = url.origin + url.pathname;
      const entry = targets.get(key) ?? { fragments: new Set(), from: file };
      if (url.hash) entry.fragments.add(decodeURIComponent(url.hash.slice(1)));
      targets.set(key, entry);
    }
  }
  let fragments = 0;
  for (const [url, { fragments: ids, from }] of targets) {
    const res = await fetch(url);
    if (!res.ok) fail(`${from} links ${url}, which is ${res.status}`);
    if (!ids.size) continue;
    const body = await res.text();
    for (const id of ids) {
      if (!body.includes(`id="${id}"`)) fail(`${from} links ${url}#${id}, which names no element there`);
      fragments++;
    }
  }
  ok(`all ${targets.size} links and assets in ${pages.length} pages and Markdown copies resolve under ${BASE}, and all ${fragments} fragments name an element`);
}

// Drive the site.
const browser = await chromium.launch({ args: ["--no-sandbox"] });
cleanups.push(() => browser.close());
const page = await browser.newPage();
page.on("pageerror", (e) => console.log("  [page:error]", e.message));

// Hermetic: only local servers are reachable. The page otherwise probes live
// public RPC endpoints; a CI test must not depend on them.
await page.route("**/*", (route) => {
  const host = new URL(route.request().url()).hostname;
  return host === "127.0.0.1" || host === "localhost" ? route.continue() : route.abort();
});

// The quick start's tabs switch the sample between the known workers.
{
  const known = adoptersFile.workers;
  await page.goto(`${siteUrl}/wallets/`);
  const tabs = page.locator("[data-v-code-group-tab]");
  await tabs.first().waitFor();
  const titles = await tabs.allTextContents();
  if (titles.join() !== known.map((w) => w.id).join()) fail(`/wallets/ picker tabs are [${titles}], want one per worker`);
  const last = known.at(-1);
  await tabs.last().click();
  const shown = await page.locator("[data-v-code-group-panel]:not([hidden]):not([inert])").textContent();
  if (!shown?.includes(last.specifier)) fail(`/wallets/ ${last.id} tab does not show its address`);
  ok(`/wallets/ shows ${titles.length} worker tabs, and switching shows each worker's sample`);
}

// Search finds the specification by its headings, and its results stay on
// the project site.
{
  const heading = "Worker identity and integrity";
  await page.goto(`${siteUrl}/spec/`);
  await page.waitForLoadState("networkidle");
  await page.keyboard.press("Control+k");
  await page.fill('input[placeholder="Search..."]', heading);
  const result = page.locator('[role="option"] a').first();
  await result.waitFor({ timeout: 10000 });
  const href = await result.getAttribute("href");
  if (!href?.startsWith(BASE)) fail(`search result for "${heading}" links ${href}, outside ${BASE}`);
  await result.click();
  const opened = new URL(href, siteUrl).href;
  await page.waitForURL(opened, { timeout: 10000 }).catch(() => fail(`search result for "${heading}" opened ${page.url()}, want ${opened}`));
  ok(`search finds "${heading}" and opens ${href}`);
}

// The demo binds to its markup once the page has hydrated: wait for that
// after every navigation, or a check reads the markup before the demo does.
const demoMounted = (p) =>
  p.waitForFunction(() => document.getElementById("preset")?.options.length, null, { timeout: 15000 });

// The demo is reached from the landing page, the way a reader gets there.
await page.goto(`${siteUrl}/`);
await page.click('a:has(div:text-is("Try the live demo"))');
await demoMounted(page);
ok("the landing page's demo link opens the demo");

// Fresh visit: watch address prefills with the beacon deposit contract.
if ((await page.inputValue("#watch")) !== "0x00000000219ab540356cBB839Cbe05303d7705Fa") {
  fail("watch address did not prefill with the beacon deposit contract");
}
ok("watch address prefilled with the default");

// The demo's preset picker is driven by the same adopters.json5 as the
// wallet guide: every entry, plus the two demo-only options — "custom" for a
// published specifier pasted in by hand, "local" for a dropped file.
{
  const known = JSON5.parse(await readFile(`${IMPL}../adopters.json5`, "utf8")).workers;
  const options = await page.$$eval("#preset option", (os) => os.map((o) => o.value));
  const want = [...known.map((w) => w.id), "custom", "local"];
  if (options.join(",") !== want.join(",")) {
    fail(`demo presets don't match adopters.json5 (got ${options}, want ${want})`);
  }
  ok(`demo preset picker lists the known workers (${options.join(", ")})`);

  // Every /adopters/ entry links here as `?worker=<id>`; the link is only worth
  // publishing if it actually arrives on that worker. Run in a throwaway
  // context so the preset it persists can't leak into the boot test below, and
  // aim at a worker that is not the default, so selection is provable.
  const target = known[known.length - 1];
  const ctx = await browser.newContext();
  const linked = await ctx.newPage();
  await linked.route("**/*", (route) => {
    const host = new URL(route.request().url()).hostname;
    return host === "127.0.0.1" || host === "localhost" ? route.continue() : route.abort();
  });
  await linked.goto(`${siteUrl}/demo/?worker=${target.id}`);
  await demoMounted(linked);
  const got = {
    preset: await linked.inputValue("#preset"),
    specifier: await linked.inputValue("#specifier"),
  };
  if (got.preset !== target.id || got.specifier !== target.specifier) {
    fail(`?worker=${target.id} did not select it (got ${JSON.stringify(got)})`);
  }
  const config = await linked.inputValue("#config");
  if (target.exampleConfig === undefined ? config !== "" : JSON.stringify(JSON.parse(config)) !== JSON.stringify(target.exampleConfig)) {
    fail(`?worker=${target.id} did not fill in its example config (got ${JSON.stringify(config)})`);
  }
  ok(`/demo/?worker=<id> selects that worker and its example config (${target.id})`);

  // The config field is one textarea of arbitrary JSON for every preset: an
  // entry's example config is its starting value, and anything without one
  // starts blank — including "custom", and including a switch away from a
  // worker that had one (a leftover config would be sent to the next worker).
  for (const id of [...known.map((w) => w.id), "custom"]) {
    await linked.selectOption("#preset", id);
    const shown = await linked.inputValue("#config");
    const example = known.find((w) => w.id === id)?.exampleConfig;
    // Compared parsed, not as text: the box is free to format the JSON however
    // reads best, so long as it is that entry's config and nothing else.
    if (example === undefined) {
      if (shown !== "") fail(`demo config box for ${id} should be blank, got ${JSON.stringify(shown)}`);
    } else if (JSON.stringify(JSON.parse(shown)) !== JSON.stringify(example)) {
      fail(`demo config box for ${id} doesn't hold its example config (got ${JSON.stringify(shown)})`);
    }
  }
  // Unparseable JSON must be refused before a worker is ever constructed,
  // rather than surfacing later as an opaque startup failure.
  await linked.fill("#config", "{ not json");
  await linked.fill("#specifier", target.specifier);
  await linked.fill("#bootstrap", rpc);
  await linked.fill("#worker-rpc", rpc);
  await linked.click("#toggle");
  const detail = await linked.textContent("#detail");
  if (!/config must be valid JSON/.test(detail ?? "")) {
    fail(`invalid config JSON was not reported (status: ${detail})`);
  }
  await ctx.close();
  ok("demo config box holds each preset's example JSON, and rejects invalid JSON");
}

await page.fill("#bootstrap", rpc);
await page.click("#copy");
{
  const got = await page.inputValue("#worker-rpc");
  if (got !== rpc) {
    fail(`copy button didn't copy the bootstrap URL (worker-rpc: ${JSON.stringify(got)}, bootstrap: ${JSON.stringify(await page.inputValue("#bootstrap"))})`);
  }
}
ok("copy button fills worker RPC from bootstrap");
await page.fill("#specifier", specifier);
await page.fill("#watch", WATCH);

await page.click("#toggle");
await page.waitForSelector(".pill.live", { timeout: 30000 }).catch(async () => {
  fail(`worker never went live — status: ${await page.textContent("#detail")}`);
});
ok("worker booted: specifier read + hash-verified bundle running");

await page.waitForFunction(
  () => document.getElementById("balance")?.textContent?.includes("10,000"),
  null,
  { timeout: 15000 },
);
ok("balance displayed through the sandboxed worker");

// Once watching, the status line reports the last request's outcome + timing.
const detail = await page.textContent("#detail");
if (!/request OK in \d+ ms/.test(detail ?? "")) {
  fail(`status detail missing request timing — got: ${detail}`);
}
ok(`status shows request outcome (${detail.trim()})`);

/* --- the §13 log drawer -------------------------------------------------- */

// The drawer is the only place the worker's own §13 output can surface on this
// page, so "it renders" is the assertion that matters. The worker in this test
// is the passthrough template, which logs only on failure — so the rows here
// are the demo's own, and a worker row is not something this run can require.
{
  const drawerOpen = await page.evaluate(() =>
    document.getElementById("log-drawer")?.classList.contains("open"),
  );
  if (drawerOpen) fail("log drawer starts expanded; it should be collapsed until asked for");

  // The collapsed bar advertises what is inside: latest line and a count.
  const count = Number(await page.textContent("#log-count"));
  if (!(count > 0)) fail(`log drawer counted ${count} entries after a successful watch`);
  const latest = (await page.textContent("#log-latest")) ?? "";
  if (!/eth_getBalance OK/.test(latest)) {
    fail(`collapsed drawer does not show the latest line — got: ${latest}`);
  }

  await page.click("#log-toggle");
  await page.waitForFunction(
    () => (document.querySelector("#log-drawer .log-body")?.clientHeight ?? 0) > 0
      && document.getElementById("log-drawer")?.classList.contains("open"),
    null,
    { timeout: 5000 },
  );
  if ((await page.getAttribute("#log-toggle", "aria-expanded")) !== "true") {
    fail("log drawer did not report itself expanded to assistive tech");
  }

  const rows = await page.$$eval("#log .log-row", (els) =>
    els.map((e) => ({
      src: e.querySelector(".log-src")?.textContent,
      at: e.querySelector(".log-at")?.textContent,
      msg: e.querySelector(".log-msg")?.textContent,
    })),
  );
  if (rows.length !== count) fail(`drawer shows ${rows.length} rows but counted ${count}`);
  if (!rows.every((r) => /^\+\d+\.\d+s$/.test(r.at ?? ""))) {
    fail(`every row needs an elapsed stamp — got: ${JSON.stringify(rows.map((r) => r.at))}`);
  }
  if (!rows.some((r) => r.src === "demo" && /worker ready in \d+ ms/.test(r.msg ?? ""))) {
    fail(`boot was not logged — rows: ${JSON.stringify(rows)}`);
  }
  if (!rows.some((r) => r.src === "demo" && /eth_getBalance OK/.test(r.msg ?? ""))) {
    fail(`the balance query was not logged — rows: ${JSON.stringify(rows)}`);
  }
  ok(`log drawer opens with ${rows.length} timestamped rows, boot and query among them`);
}

// Change the balance onchain; the next poll must reflect it.
await fetch(rpc, {
  method: "POST",
  headers: { "content-type": "application/json" },
  body: JSON.stringify({
    jsonrpc: "2.0",
    id: 2,
    method: "anvil_setBalance",
    params: [WATCH, "0x" + (99995n * 10n ** 17n).toString(16)], // 9999.5 ETH
  }),
});
await page.waitForFunction(
  () => document.getElementById("balance")?.textContent?.includes("9,999.5"),
  null,
  { timeout: 20000 },
);
const delta = await page.textContent("#delta");
if (!delta?.includes("0.5")) fail(`expected a 0.5 delta, got: ${delta}`);
ok(`balance change detected on next poll (${delta.trim()})`);

// RPC URLs persist only after proven use (worker booted + balance fetched);
// specifier/watch persist as typed. After the successful run above, a reload
// must restore all four.
await page.reload();
await demoMounted(page);
if (
  (await page.inputValue("#bootstrap")) !== rpc ||
  (await page.inputValue("#worker-rpc")) !== rpc ||
  (await page.inputValue("#specifier")) !== specifier ||
  (await page.inputValue("#watch")) !== WATCH
) {
  fail("settings did not persist across reload after successful use");
}
ok("all settings persist across reload after successful use");

/* --- running a worker that was never published --------------------------- */

// Drop the passthrough bundle straight onto the page. The point of the case is
// what it does NOT need: the bootstrap RPC field is emptied first, so if the
// page consulted a chain at all the boot would fail. §4 still runs — the page
// pins the hash it computed and the harness verifies the bytes against it.
{
  await page.reload();
  await demoMounted(page);
  const b64 = workerBundle.toString("base64");
  const expectHash =
    "0x" + Buffer.from(keccak_256(new Uint8Array(workerBundle))).toString("hex");

  const dt = await page.evaluateHandle((data) => {
    const bytes = Uint8Array.from(atob(data), (c) => c.charCodeAt(0));
    const t = new DataTransfer();
    t.items.add(new File([bytes], "unpublished-worker.js", { type: "text/javascript" }));
    return t;
  }, b64);
  await page.dispatchEvent("body", "drop", { dataTransfer: dt });

  await page.waitForSelector("#confirm-veil", { state: "visible", timeout: 10000 });
  const shownHash = (await page.textContent("#confirm-hash"))?.trim();
  if (shownHash !== expectHash) {
    fail(`confirmation shows ${shownHash}, expected keccak256 ${expectHash}`);
  }
  const shownName = (await page.textContent("#confirm-name"))?.trim();
  if (shownName !== "unpublished-worker.js") fail(`confirmation shows the wrong name: ${shownName}`);
  ok(`dropped file is hashed and confirmed before it runs (${expectHash.slice(0, 18)}…)`);

  // Cancelling must leave nothing behind.
  await page.click("#confirm-cancel");
  await page.waitForSelector("#confirm-veil", { state: "hidden", timeout: 5000 });
  if ((await page.inputValue("#specifier")) !== specifier) {
    fail("cancelling the confirmation still changed the specifier");
  }
  ok("cancelling leaves the page as it was");

  // Drop again and accept.
  const dt2 = await page.evaluateHandle((data) => {
    const bytes = Uint8Array.from(atob(data), (c) => c.charCodeAt(0));
    const t = new DataTransfer();
    t.items.add(new File([bytes], "unpublished-worker.js", { type: "text/javascript" }));
    return t;
  }, b64);
  await page.dispatchEvent("body", "drop", { dataTransfer: dt2 });
  await page.waitForSelector("#confirm-veil", { state: "visible", timeout: 10000 });
  await page.click("#confirm-run");
  await page.waitForSelector("#confirm-veil", { state: "hidden", timeout: 5000 });

  if ((await page.inputValue("#preset")) !== "local") fail("accepting did not select the local preset");
  const localAddr = await page.inputValue("#specifier");
  if (localAddr.toLowerCase() !== expectHash.slice(0, 42).toLowerCase()) {
    fail(`local specifier address should derive from the hash — got ${localAddr}`);
  }

  // The proof: no chain. An empty bootstrap URL would fail validation for any
  // published worker, and is simply unused here.
  await page.fill("#bootstrap", "");
  await page.fill("#worker-rpc", rpc);
  await page.fill("#watch", WATCH);
  await page.click("#toggle");
  await page.waitForSelector(".pill.live", { timeout: 30000 }).catch(async () => {
    fail(`local worker never went live — status: ${await page.textContent("#detail")}`);
  });
  await page.waitForFunction(
    () => /\d/.test(document.getElementById("balance")?.textContent ?? ""),
    null,
    { timeout: 15000 },
  );
  ok("dropped worker ran with no bootstrap RPC and no specifier contract");

  // And it is genuinely §4: the drawer records the hash the page pinned.
  const rows = await page.$$eval("#log .log-row .log-msg", (els) => els.map((e) => e.textContent ?? ""));
  if (!rows.some((m) => m.includes(expectHash))) {
    fail(`the pinned hash was not logged — rows: ${JSON.stringify(rows)}`);
  }
  ok("the local run pinned the file's own keccak256");
}

console.log("\n✅ site smoke test passed");
cleanup();
process.exit(0);
