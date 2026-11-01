// Links the package from its source directory, which Metro and TypeScript
// also resolve it to. It is not installed: Bun copies a `file:..` package
// into node_modules, and that directory holds this app, so the copy nests
// itself until CocoaPods fails on its path length.
const path = require("path");

module.exports = {
  dependencies: {
    "@0xbow/anon-rpc-rs-react-native": { root: path.join(__dirname, "..") },
  },
};
