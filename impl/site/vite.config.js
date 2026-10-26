// Vite build for the GitHub Pages site: a Vocs documentation site (see
// vocs.config.ts) with the live demo as a client component.
//
// Note: Vite does NOT read tsconfig `paths`, so the typecheck-only mapping of
// @0xbow/anon-rpc-rs-browser-harness to the harness SOURCE (tsconfig.json)
// cannot leak into the bundle — the bundler resolves the real package
// exports: the BUILT dist/host.js with its define-injected iframe/
// worker-runtime sources. The site smoke test still verifies the built bundle
// contains no unresolved defines, whatever the bundler.

import react from "@vitejs/plugin-react";
import { defineConfig } from "vite";
import { cpSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import JSON5 from "json5";
import { vocs } from "vocs/vite";
import { SOURCES, writePages } from "./pages.mjs";

/**
 * `import data from "…/adopters.json5"`. Vite handles .json natively but treats
 * an unknown extension as a static asset, so this must run before the asset
 * plugin ("pre") and hand back a module instead of a URL.
 */
function json5Modules() {
  return {
    name: "json5",
    enforce: "pre",
    load(id) {
      const file = id.split("?")[0];
      if (!file.endsWith(".json5")) return;
      const data = JSON5.parse(readFileSync(file, "utf8"));
      return `export default ${JSON.stringify(data)};`;
    },
  };
}

/**
 * Generates src/pages (pages.mjs) before Vocs routes from it, and again in
 * `vite dev` whenever one of its sources changes.
 */
function sitePages() {
  return {
    name: "site-pages",
    enforce: "pre",
    config() {
      writePages();
    },
    configureServer(server) {
      server.watcher.add([...SOURCES, resolve(import.meta.dirname, "src/content")]);
      server.watcher.on("change", (file) => {
        if (!SOURCES.includes(file) && !file.startsWith(resolve(import.meta.dirname, "src/content"))) return;
        // A dead link or picker drift fails a build; in dev it is reported,
        // and the next save regenerates the pages.
        try {
          writePages();
        } catch (error) {
          server.config.logger.error(error.message);
        }
      });
    },
  };
}

/**
 * Vocs 2.10 builds its "Skip to content" link from the router path, which
 * excludes the base path, so on a project site the link leaves the site.
 * This prefixes it with the base path.
 */
function skipLinkBasePath() {
  let base;
  const href = "href: `${path.split('#')[0]}#vocs-content`";
  return {
    name: "skip-link-base-path",
    configResolved(config) {
      base = config.base.replace(/\/$/, "");
    },
    transform(code, id) {
      if (!id.endsWith("/vocs/dist/react/internal/SkipToContent.client.js")) return;
      if (!code.includes(href)) throw new Error(`${id} no longer builds its href as skipLinkBasePath() expects`);
      return code.replace(href, href.replace("href: `", `href: \`${base}`));
    },
  };
}

/**
 * Vocs writes the pages' Markdown copies (llms.txt, llms-full.txt and
 * assets/md/) with root-relative links that leave out the base path, so on a
 * project site they resolve outside it. This adds the base path once every
 * build step has written them. llms.txt links each page's copy at the page's
 * path plus ".md", which a server maps to assets/md/; GitHub Pages serves
 * files only, so each copy is also written there. The rewrite invalidates the
 * hashes in markdown-manifest.json, which only a deploy adapter reads, so the
 * manifest is removed.
 */
function markdownBasePath() {
  return {
    name: "markdown-base-path",
    buildApp: {
      order: "post",
      handler(builder) {
        const { base, root } = builder.config;
        const out = resolve(root, "dist/public");
        const files = [
          "llms.txt",
          "llms-full.txt",
          ...readdirSync(join(out, "assets/md"), { recursive: true })
            .filter((f) => f.endsWith(".md"))
            .map((f) => join("assets/md", f)),
        ];
        for (const file of files) {
          const md = readFileSync(join(out, file), "utf8");
          writeFileSync(join(out, file), md.replace(/\]\(\/(?!\/)/g, `](${base}`));
          if (file.startsWith("assets/md/")) cpSync(join(out, file), join(out, file.slice("assets/md/".length)));
        }
        rmSync(join(out, "markdown-manifest.json"), { force: true });
      },
    },
  };
}

/** The demo, packaged as an extension: name, bytes, and where it comes from. */
const EXTENSION_ZIP = "anon-rpc-demo-extension.zip";
const EXTENSION_SRC = resolve(import.meta.dirname, `../demo-extension/dist/${EXTENSION_ZIP}`);
// The archive's size for the download card (src/demo/Demo.client.tsx).
const EXTENSION_MODULE = "virtual:anon-rpc-demo-extension";

/**
 * Serves the demo extension's archive and states its size to the download card.
 *
 * The archive is built by the `demo-extension` workspace, which comes before
 * this one in the root build. Vite is told to emit it rather than being pointed
 * at `public/`: it is a build artifact, and a generated file living in a
 * tracked directory shows up as a dirty tree after every build.
 */
function demoExtension() {
  const read = () => {
    try {
      return readFileSync(EXTENSION_SRC);
    } catch {
      return undefined;
    }
  };

  return {
    name: "demo-extension",

    buildStart() {
      // A build that silently ships a dead download link is worse than a
      // failed one. `vite dev` is exempt: it has no buildStart-time need for
      // the artifact, and the middleware below explains its absence.
      if (this.meta.watchMode) return;
      if (!read()) {
        throw new Error(
          `${EXTENSION_SRC} is missing — run \`npm run build --workspaces\` so the ` +
            "demo-extension workspace builds before the site.",
        );
      }
    },

    resolveId(id) {
      if (id === EXTENSION_MODULE) return `\0${EXTENSION_MODULE}`;
    },

    load(id) {
      if (id !== `\0${EXTENSION_MODULE}`) return;
      const bytes = read()?.length;
      return `export const size = ${JSON.stringify(bytes ? `${(bytes / 1024).toFixed(0)} KB` : "not built")};`;
    },

    generateBundle() {
      // Only the browser build is the published site.
      if (this.environment.name !== "client") return;
      const source = read();
      if (source) this.emitFile({ type: "asset", fileName: EXTENSION_ZIP, source });
    },

    configureServer(server) {
      server.middlewares.use(`${server.config.base}${EXTENSION_ZIP}`, (_req, res) => {
        const source = read();
        if (!source) {
          res.statusCode = 404;
          res.end("demo-extension has not been built; run `npm run build -w anon-rpc-demo-extension`");
          return;
        }
        res.setHeader("content-type", "application/zip");
        res.end(source);
      });
    },
  };
}

export default defineConfig({
  plugins: [sitePages(), json5Modules(), demoExtension(), skipLinkBasePath(), markdownBasePath(), react(), vocs()],
});
