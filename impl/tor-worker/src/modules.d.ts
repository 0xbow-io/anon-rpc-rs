// The module's deflated bytes (pack.mjs), which esbuild's binary loader inlines.
declare module "*.wasm.deflate" {
  const bytes: Uint8Array<ArrayBuffer>;
  export default bytes;
}
