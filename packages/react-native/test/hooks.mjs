// Loads the package's TypeScript sources and the tests into Node, for
// `node --import ./test/hooks.mjs --test`: it finds a file from a relative
// import that names no extension, as a bundler does, resolves the package's
// own name to its `main` entry, and puts test/react-native.ts in place of
// React Native.
import { registerHooks } from "node:module";

const STAND_INS = new Map([
  ["react-native", new URL("react-native.ts", import.meta.url).href],
  ["@0xbow/anon-rpc-rs-react-native", new URL("../src/index.ts", import.meta.url).href],
]);
const SOURCES = [new URL("../src/", import.meta.url).href, new URL("./", import.meta.url).href];
const isSource = (url = "") => SOURCES.some((directory) => url.startsWith(directory)) && url.endsWith(".ts");

registerHooks({
  resolve(specifier, context, nextResolve) {
    const standIn = isSource(context.parentURL) ? STAND_INS.get(specifier) : undefined;
    const relative = isSource(context.parentURL) && specifier.startsWith(".") ? `${specifier}.ts` : specifier;
    const resolved = nextResolve(standIn ?? relative, context);
    return isSource(resolved.url) ? { ...resolved, format: "module-typescript" } : resolved;
  },
});
