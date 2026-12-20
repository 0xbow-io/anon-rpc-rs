// The module's bytes, which esbuild's binary loader inlines.
declare module "*.wasm" {
  const bytes: Uint8Array;
  export default bytes;
}
