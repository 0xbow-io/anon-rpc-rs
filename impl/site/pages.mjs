// Writes src/pages, the tree Vocs routes from: one page per repository
// document, the adopters directory built from adopters.json5, and the pages
// committed under src/content. The repository's Markdown stays the only
// source of every document page; src/pages is gitignored and rewritten on
// every build.

import { cpSync, existsSync, mkdirSync, readFileSync, rmSync, statSync, writeFileSync } from "node:fs";
import { dirname, join, posix, resolve } from "node:path";
import { slug } from "github-slugger";
import JSON5 from "json5";
import { fromMarkdown } from "mdast-util-from-markdown";
import { gfmFromMarkdown, gfmToMarkdown } from "mdast-util-gfm";
import { mdxToMarkdown } from "mdast-util-mdx";
import { toMarkdown } from "mdast-util-to-markdown";
import { gfm } from "micromark-extension-gfm";

export const REPO = resolve(import.meta.dirname, "../..");
const PAGES_DIR = resolve(import.meta.dirname, "src/pages");
const CONTENT_DIR = resolve(import.meta.dirname, "src/content");
const GITHUB = "https://github.com/0xbow-io/anon-rpc-rs";
const ADOPTERS = "adopters.json5";

/** Every document route, and the repository file its page is generated from. */
export const DOCS = {
  spec: "SPEC.md",
  wallets: "docs/integrate-wallet.md",
  networks: "docs/integrate-network.md",
  "worker-isolation": "docs/worker-isolation.md",
  "crates/anon-rpc": "crates/anon-rpc/README.md",
  "crates/anon-rpc-specifier": "crates/anon-rpc-specifier/README.md",
  ...Object.fromEntries(
    ["swift", "kotlin", "react-native", "flutter", "node"].map((p) => [`packages/${p}`, `packages/${p}/README.md`]),
  ),
  impl: "impl/README.md",
  ...Object.fromEntries(
    ["browser-harness", "browser-extension-harness", "passthrough-worker", "test-worker", "demo-extension"].map(
      (p) => [`impl/${p}`, `impl/${p}/README.md`],
    ),
  ),
};

/** Repository files and the route that renders each, for link rewriting. */
const ROUTE_OF = new Map([...Object.entries(DOCS).map(([route, file]) => [file, route]), [ADOPTERS, "adopters"]]);

/** Every file a page is generated from, so `vite dev` can regenerate on change. */
export const SOURCES = [...Object.values(DOCS), ADOPTERS].map((f) => join(REPO, f));

/**
 * The repository file behind each generated page, keyed by its path in
 * src/pages: what the page's edit link opens.
 */
export const EDIT_SOURCES = {
  ...Object.fromEntries(Object.entries(DOCS).map(([route, file]) => [`${route}/index.md`, file])),
  "adopters/index.mdx": ADOPTERS,
};

// The smoke test builds the site from a copy of adopters.json5 with a wallet
// added, since the committed file lists none yet.
const readAdopters = () =>
  JSON5.parse(readFileSync(process.env.ANON_RPC_ADOPTERS ?? join(REPO, ADOPTERS), "utf8"));

const parse = (md) => fromMarkdown(md, { extensions: [gfm()], mdastExtensions: [gfmFromMarkdown()] });
// Vocs compiles every page as MDX, so text is serialized with MDX's escapes:
// a `{` or `<` in prose must not open an expression or a tag.
const serialize = (tree) => toMarkdown(tree, { extensions: [gfmToMarkdown(), mdxToMarkdown()] });

/**
 * Where a link in `from` (a repository path) points on the site. A routed
 * file, a directory holding a routed README.md, or adopters.json5 becomes its
 * route; any other repository path becomes its GitHub URL; a path that does
 * not exist is an error.
 */
export function rewriteUrl(url, from) {
  if (/^[a-z][a-z\d+.-]*:/i.test(url) || url.startsWith("#")) return url;
  const at = url.indexOf("#");
  const hash = at === -1 ? "" : url.slice(at);
  const target = posix.normalize(posix.join(posix.dirname(from), decodeURI(at === -1 ? url : url.slice(0, at))));
  const path = target.replace(/\/$/, "");
  if (path.startsWith("..")) throw new Error(`${from}: link "${url}" leaves the repository`);
  const route = ROUTE_OF.get(path) ?? ROUTE_OF.get(posix.join(path, "README.md"));
  if (route) return `/${route}/${hash}`;
  const file = join(REPO, path);
  if (!existsSync(file)) throw new Error(`${from}: link "${url}" names ${path}, which does not exist`);
  return `${GITHUB}/${statSync(file).isDirectory() ? "tree" : "blob"}/main/${path}${hash}`;
}

function rewriteLinks(node, from) {
  if (node.type === "link" || node.type === "definition") node.url = rewriteUrl(node.url, from);
  for (const child of node.children ?? []) rewriteLinks(child, from);
}

// Rust samples follow rustdoc, since a crate README is also its doctested
// crate documentation: test flags follow the language ("rust,no_run"), and
// lines starting with "# " compile but are hidden from readers.
function rustdocSamples(node) {
  if (node.type === "code" && /^rust(,|$)/.test(node.lang ?? "")) {
    node.lang = "rust";
    node.value = node.value
      .split("\n")
      .filter((line) => !/^\s*#(\s|$)/.test(line))
      .join("\n");
  }
  for (const child of node.children ?? []) rustdocSamples(child);
}

const plainText = (node) => node.value ?? (node.children ?? []).map(plainText).join("");

// Every document cites the specification by section number ("§4.1"). On the
// site each citation links to that section of /spec/, under the id Vocs gives
// its heading; a number with no section fails the build.
let specSections;
function sectionLinks(node, file) {
  specSections ??= new Map(
    parse(readFileSync(join(REPO, DOCS.spec), "utf8"))
      .children.filter((n) => n.type === "heading")
      .map((n) => [plainText(n).match(/^(\d+(?:\.\d+)*)\.?\s/)?.[1], slug(plainText(n))])
      .filter(([number]) => number),
  );
  if (node.type === "link" || node.type === "heading" || !node.children) return;
  node.children = node.children.flatMap((child) => {
    if (child.type !== "text") {
      sectionLinks(child, file);
      return [child];
    }
    return child.value.split(/(§\d+(?:\.\d+)*)/).map((part, i) => {
      if (i % 2 === 0) return text(part);
      const id = specSections.get(part.slice(1));
      if (!id) throw new Error(`${file}: ${part} names no section of ${DOCS.spec}`);
      return link(`${file === DOCS.spec ? "" : "/spec/"}#${id}`, text(part));
    }).filter((n) => n.type !== "text" || n.value);
  });
}

// A GitHub alert ("> [!NOTE]") is a blockquote whose first line names its
// kind. On the site it becomes the Vocs callout of the same kind.
const CALLOUTS = { NOTE: "note", TIP: "tip", IMPORTANT: "info", WARNING: "warning", CAUTION: "danger" };
function alert(node) {
  if (node.type !== "blockquote") return node;
  const first = node.children[0]?.children?.[0];
  const kind = first?.type === "text" && first.value.match(/^\[!(NOTE|TIP|IMPORTANT|WARNING|CAUTION)\]\n/);
  if (!kind) return node;
  first.value = first.value.slice(kind[0].length);
  const body = serialize({ type: "root", children: node.children }).trimEnd();
  return { type: "html", value: `:::${CALLOUTS[kind[1]]}\n${body}\n:::` };
}

/** A config object as it would be written in the sample: JS literal, 2-space. */
function configLiteral(config) {
  if (config === undefined) return "undefined";
  return JSON.stringify(config, null, 2)
    // Quoted keys are noise in a TypeScript sample; ours are all identifiers.
    .replace(/^(\s*)"([A-Za-z_$][\w$]*)":/gm, "$1$2:")
    // Re-indent to sit inside the object literal in the snippet.
    .replace(/\n/g, "\n  ");
}

// The wallet guide's quick start is one code sample per known worker, behind a
// row of tabs. The markdown carries a single static sample (what GitHub readers
// see); here it becomes the template for the rest, substituting the address and
// config of the worker it already names. Anchoring on that worker's own values
// means a drifted sample fails the build rather than silently publishing a
// stale address.
const PICKER_START = "<!--WORKER_PICKER:START-->";

// The chains a specifier may be published on. An entry's `chainId` defaults to
// mainnet; one not listed here fails the build rather than rendering a wrong
// explorer link or a missing testnet badge.
const CHAINS = {
  1: { name: "mainnet", explorer: "https://etherscan.io" },
  11155111: { name: "Sepolia", explorer: "https://sepolia.etherscan.io", testnet: true },
};

function chainOf(w) {
  const chain = CHAINS[w.chainId ?? 1];
  if (!chain) throw new Error(`adopters.json5 entry "${w.id}" has unknown chainId ${w.chainId}`);
  return chain;
}

/** A testnet entry's caveat: the bootstrap RPC must answer for that chain. */
function testnetNote(w) {
  const chain = chainOf(w);
  return chain.testnet
    ? `Published on the ${chain.name} testnet: rpcProvider must answer for ${chain.name}, or the specifier read finds no contract.`
    : undefined;
}
const PICKER_END = "<!--WORKER_PICKER:END-->";

function workerPicker(region, workers) {
  const base = workers[0];
  const template = region.find((n) => n.type === "code" && n.lang === "ts")?.value;
  if (template === undefined) throw new Error("WORKER_PICKER region has no ```ts code sample");
  // `config:` here is the harness's own WorkerInit field (§7.1): the API name
  // stays put; only the value substituted into it comes from exampleConfig.
  const chainComment = (w) => `specifier contract, on ${chainOf(w).name}.`;
  const chainField = (w) => `specifierChainId: ${w.chainId ?? 1},`;
  const anchors = [
    `"${base.specifier}"`,
    `config: ${configLiteral(base.exampleConfig)},`,
    chainComment(base),
    chainField(base),
  ];
  for (const anchor of anchors) {
    if (!template.includes(anchor)) {
      throw new Error(
        `WORKER_PICKER sample no longer matches adopters.json5 entry "${base.id}": ` +
          `expected to find ${JSON.stringify(anchor)}. Update the sample or the JSON.`,
      );
    }
  }
  // The first worker in the file is the tab that opens, and the one the
  // markdown's static sample shows: GitHub and the site agree on the default.
  const samples = workers.map((w) => {
    const code = template
      .replace(anchors[0], `"${w.specifier}"`)
      .replace(anchors[1], `config: ${configLiteral(w.exampleConfig)},`)
      .replace(anchors[2], chainComment(w))
      .replace(anchors[3], chainField(w));
    return `\`\`\`ts [${w.id}]\n${code}\n\`\`\``;
  });
  // What each worker is (and isn't) follows the samples, a line per tab.
  const notes = {
    type: "list",
    spread: false,
    children: workers.map((w) => ({
      type: "listItem",
      spread: false,
      children: [
        {
          type: "paragraph",
          children: [
            { type: "strong", children: [{ type: "inlineCode", value: w.id }] },
            { type: "text", value: `: ${[w.note, testnetNote(w), w.exampleConfigNote].filter(Boolean).join(" ")}` },
          ],
        },
      ],
    })),
  };
  return [{ type: "html", value: `:::code-group\n\n${samples.join("\n\n")}\n\n:::` }, notes];
}

/** A repository Markdown file as a Vocs page. */
export function renderDoc(file, workers) {
  const tree = parse(readFileSync(join(REPO, file), "utf8"));
  rewriteLinks(tree, file);
  rustdocSamples(tree);
  sectionLinks(tree, file);
  const children = [];
  for (let i = 0; i < tree.children.length; i++) {
    const node = tree.children[i];
    if (node.type === "html" && node.value.trim() === PICKER_START) {
      const end = tree.children.findIndex((n, j) => j > i && n.type === "html" && n.value.trim() === PICKER_END);
      if (end === -1) throw new Error(`${file}: ${PICKER_START} has no ${PICKER_END}`);
      children.push(...workerPicker(tree.children.slice(i + 1, end), workers));
      i = end;
    } else if (!(node.type === "html" && /^<!--[\s\S]*-->$/.test(node.value.trim()))) {
      // HTML comments are notes for the Markdown's editors, and MDX has no
      // syntax for them.
      children.push(alert(node));
    }
  }
  return serialize({ ...tree, children });
}

// ---------------------------------------------------------------------------
// The adopters directory (/adopters/): adopters.json5 rendered as a directory
// rather than a code sample.
// ---------------------------------------------------------------------------

const text = (value) => ({ type: "text", value });
const strong = (value) => ({ type: "strong", children: [text(value)] });
const code = (value) => ({ type: "inlineCode", value });
const para = (...children) => ({ type: "paragraph", children });
const heading = (depth, ...children) => ({ type: "heading", depth, children });
const link = (url, ...children) => ({ type: "link", url, children });
const jsx = (name, attributes, children) => ({
  type: "mdxJsxTextElement",
  name,
  attributes: Object.entries(attributes).map(([name, value]) => ({ type: "mdxJsxAttribute", name, value })),
  children,
});
const list = (...items) => ({
  type: "list",
  spread: false,
  children: items.map((children) => ({ type: "listItem", spread: false, children: [para(...children)] })),
});

// "tor-js — fetch over Tor" carries two things the entry wants apart: the name
// a worker calls itself, and its one-line tagline. The dropdown label is the
// only place both are written, so it stays the single source and is split here.
function splitLabel(label) {
  const [name, ...rest] = label.split(/:\s+/);
  return { name, tagline: rest.join(": ") };
}

function workerEntry(w) {
  const { name, tagline } = splitLabel(w.label);
  // A worker that does not anonymize must say so at a glance, not only in the
  // paragraph underneath it: this page is read by people shopping for one.
  const badge =
    w.kind === "reference"
      ? jsx("Badge", { variant: "warning" }, [text("Reference worker")])
      : jsx("Badge", { variant: "success" }, [text("Anonymizing network")]);
  // Likewise a testnet deployment: the address does nothing on mainnet.
  const chain = chainOf(w);
  const testnet = chain.testnet ? [text(" "), jsx("Badge", { variant: "warning" }, [text(`${chain.name} testnet`)])] : [];
  return [
    // An entry's anchor is its id, which stays put when its label changes.
    heading(3, jsx("span", { id: `worker-${w.id}` }, []), w.url ? link(w.url, text(name)) : text(name)),
    para(badge, ...testnet, ...(tagline ? [text(" "), strong(tagline)] : [])),
    para(text(w.note ?? "")),
    ...(w.exampleConfigNote
      ? [{ type: "mdxJsxFlowElement", name: "Callout", attributes: [{ type: "mdxJsxAttribute", name: "variant", value: "warning" }], children: [para(text(w.exampleConfigNote))] }]
      : []),
    list([text("Specifier: "), link(`${chain.explorer}/address/${w.specifier}#readContract`, code(w.specifier))]),
    // Labelled "Example config" rather than "Config": §7.1 config is opaque to
    // the harness and defined by the network, so what is listed here is one
    // set of values known to work, not the shape a wallet is obliged to send.
    ...(w.exampleConfig
      ? [para(text("Example config:")), { type: "code", lang: "json", value: JSON.stringify(w.exampleConfig, null, 2) }]
      : []),
    // A query string is not a page the dead-link check can find on disk, so
    // the demo link is a Vocs Link rather than Markdown, marked as Vocs marks
    // a Markdown link so that it is styled as one.
    para(
      jsx("Link", { to: `/demo/?worker=${w.id}`, "data-v": "true", "data-v-link": "true" }, [text("Try it in the demo →")]),
      text(" · "),
      link("/wallets/", text("Use it in code →")),
    ),
  ];
}

function adopterEntry(a, workers) {
  const ships = (a.workers ?? []).map((id) => workers.find((w) => w.id === id)).filter(Boolean);
  return [
    heading(3, jsx("span", { id: `adopter-${a.id}` }, []), a.url ? link(a.url, text(a.label)) : text(a.label)),
    para(jsx("Badge", { variant: "note" }, [text(a.kind === "app" ? "App" : "Wallet")])),
    para(text(a.note ?? "")),
    ...(ships.length
      ? [
          list([
            text("Uses: "),
            ...ships.flatMap((w, i) => {
              const { name } = splitLabel(w.label);
              return [...(i ? [text(", ")] : []), link(`#worker-${w.id}`, text(name))];
            }),
          ]),
        ]
      : []),
  ];
}

/** The /adopters/ page for an adopters.json5 file's contents. */
function renderAdopters({ workers, walletsAndApps = [] }) {
  // An empty list is stated plainly rather than dressed up: anon-rpc is a
  // proposed standard, and pretending otherwise would be the wrong first
  // impression for the people this page is asking to be the first entry.
  const hosts = walletsAndApps.length
    ? walletsAndApps.flatMap((a) => adopterEntry(a, workers))
    : [
        para(
          strong("No shipping integrations listed yet."),
          text(" anon-rpc is a proposed standard, and the first wallet or app to ship it belongs here."),
        ),
        para(
          text("If you are building one, the integration is one class and one package: "),
          link("/wallets/", text("read the wallet integration guide")),
          text(", then add yourself below."),
        ),
      ];
  return serialize({
    type: "root",
    children: [
      { type: "mdxjsEsm", value: 'import { Badge, Callout, Link } from "vocs"' },
      heading(1, text("Adopters")),
      para(
        text("anon-rpc has two sides. An "),
        strong("anonymizing network"),
        text(" publishes its client as a hash-pinned worker and points a specifier contract at it. A "),
        strong("wallet or app"),
        text(" passes that specifier address to a harness and gets back an anonymized "),
        code("fetch"),
        text("."),
      ),
      heading(2, text("Anonymizing networks")),
      para(
        text(
          "Each entry is live on Ethereum mainnet unless badged as a testnet; a Reference worker badge marks one that demonstrates the mechanism without anonymizing. The specifier address is everything a wallet needs: paste it into a harness, and the harness fetches, hash-verifies, and sandboxes the pinned client code for you.",
        ),
      ),
      ...workers.flatMap(workerEntry),
      heading(2, text("Wallets and apps")),
      para(text("Wallets and apps that use an anonymized "), code("fetch"), text(" in production.")),
      ...hosts,
      heading(2, text("Become an adopter")),
      list(
        [
          link("/networks/", text("I run an anonymizing network →")),
          text(
            " Publish your client as a hash-pinned worker and point a specifier contract at it. The guide covers the capability API, the bundle, and hosting the bytes. Every wallet that uses anon-rpc can then reach you by address alone.",
          ),
        ],
        [
          link("/wallets/", text("I build a wallet or app →")),
          text(" Construct a worker from a specifier address and get back an anonymized "),
          code("fetch"),
          text(". One class, one package, and switching networks later is a change of address."),
        ],
      ),
      heading(2, text("Get listed on this page")),
      para(
        text("Add your entry to "),
        link(`${GITHUB}/edit/main/${ADOPTERS}`, code(ADOPTERS)),
        text(" and open a pull request; the file documents its own fields in comments."),
      ),
    ],
  });
}

function write(path, contents) {
  mkdirSync(dirname(path), { recursive: true });
  writeFileSync(path, contents);
}

/** Rewrite src/pages from its sources. */
export function writePages() {
  const adopters = readAdopters();
  rmSync(PAGES_DIR, { recursive: true, force: true });
  // The committed pages sit at the same depth as their copies, so their
  // relative imports resolve from either place.
  cpSync(CONTENT_DIR, PAGES_DIR, { recursive: true });
  for (const [route, file] of Object.entries(DOCS)) {
    write(join(PAGES_DIR, route, "index.md"), renderDoc(file, adopters.workers));
  }
  write(join(PAGES_DIR, "adopters/index.mdx"), renderAdopters(adopters));
}
