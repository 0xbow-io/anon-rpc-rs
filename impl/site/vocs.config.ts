import { defineConfig } from "vocs/config";
import { EDIT_SOURCES } from "./pages.mjs";

const SITE = "https://0xbow-io.github.io/anon-rpc-rs";
const GITHUB = "https://github.com/0xbow-io/anon-rpc-rs";

export default defineConfig({
  title: "anon-rpc-rs",
  description:
    "anon-rpc lets a wallet or app make anonymized RPC requests by running hash-pinned client code in a sandboxed worker. anon-rpc-rs adds a Rust host with native Tor and platform packages.",
  // GitHub Pages serves files only.
  renderStrategy: "full-static",
  basePath: "/anon-rpc-rs",
  baseUrl: SITE,
  // Written out in full rather than closing over SITE: Vocs may send config
  // functions to the browser as source text.
  head: (path) => {
    // Vocs's default canonical URL appends the base path to baseUrl, which
    // already ends in it. The not-found page has no URL of its own.
    const url = path === "/404" ? false : `https://0xbow-io.github.io/anon-rpc-rs${path.replace(/\/?$/, "/")}`;
    return {
      // Vocs points <base> at baseUrl, which would send every root-absolute
      // asset and page URL to the production host; the base path already
      // places them.
      base: false,
      canonical: url,
      meta: { ogUrl: url },
    };
  },
  checkDeadlinks: true,
  // The Markdown copies of pages (`/<page>.md`, llms.txt, llms-full.txt)
  // render these components as text, and a component without a rendering
  // fails the build.
  markdown: {
    output: {
      validation: "fail",
      components: [
        {
          module: "vocs",
          export: "Link",
          render: ({ to }, { renderChildren }) => [{ type: "link", url: String(to), children: renderChildren() as never }],
        },
        {
          module: "./src/demo/Demo.client",
          export: "Demo",
          render: () => [
            {
              type: "paragraph",
              children: [
                { type: "text", value: "The demo is interactive and runs in a browser: open " },
                {
                  type: "link",
                  url: "https://0xbow-io.github.io/anon-rpc-rs/demo/",
                  children: [{ type: "text", value: "the live demo" }],
                },
                { type: "text", value: "." },
              ],
            },
          ],
        },
      ],
    },
  },
  ogImageUrl: `${SITE}/og.png`,
  editLink: {
    // Vocs sends this function to the browser as source text, so it cannot
    // close over EDIT_SOURCES: the table is written into its body instead. A
    // page without an entry is one committed under src/content.
    link: new Function(
      "filePath",
      `return ${JSON.stringify(`${GITHUB}/edit/main/`)} + (${JSON.stringify(EDIT_SOURCES)}[filePath] ?? "impl/site/src/content/" + filePath);`,
    ) as (filePath: string) => string,
    text: "Edit on GitHub",
  },
  socials: [{ icon: "github", link: GITHUB }],
  sidebar: [
    {
      text: "Guides",
      items: [
        { text: "Wallets and apps", link: "/wallets" },
        { text: "Anonymizing networks", link: "/networks" },
        { text: "Worker isolation", link: "/worker-isolation" },
      ],
    },
    { text: "Specification", link: "/spec" },
    {
      text: "Platforms",
      items: [
        { text: "Swift", link: "/packages/swift" },
        { text: "Kotlin", link: "/packages/kotlin" },
        { text: "React Native", link: "/packages/react-native" },
        { text: "Flutter", link: "/packages/flutter" },
        { text: "Node", link: "/packages/node" },
        { text: "Browser harness", link: "/impl/browser-harness" },
        { text: "Browser extension harness", link: "/impl/browser-extension-harness" },
        { text: "Rust crate", link: "/crates/anon-rpc" },
      ],
    },
    {
      text: "Tools",
      items: [{ text: "anon-rpc-specifier", link: "/crates/anon-rpc-specifier" }],
    },
    {
      text: "Reference implementation",
      items: [
        { text: "Overview", link: "/impl" },
        { text: "Passthrough worker", link: "/impl/passthrough-worker" },
        { text: "Test worker", link: "/impl/test-worker" },
        { text: "Demo extension", link: "/impl/demo-extension" },
      ],
    },
    { text: "Adopters", link: "/adopters" },
    { text: "Live demo", link: "/demo" },
  ],
});
