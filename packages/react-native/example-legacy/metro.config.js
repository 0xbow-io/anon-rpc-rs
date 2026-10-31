// Resolves the linked anon-rpc-rs packages and the example's App.tsx from
// this repository, with one copy of React Native: this app's, not the
// package's development copy or the example's.
const path = require("path");
const { getDefaultConfig } = require("expo/metro-config");

const config = getDefaultConfig(__dirname);
const repository = path.resolve(__dirname, "../../..");
const escape = (dir) => dir.replace(/[.*+?^${}()|[\]\\/]/g, "\\$&");
const foreignModules = ["packages/react-native/node_modules", "packages/react-native/example/node_modules"];

config.watchFolders = [path.join(repository, "packages/react-native"), path.join(repository, "impl")];
config.resolver.nodeModulesPaths = [path.join(__dirname, "node_modules")];
config.resolver.extraNodeModules = { "@0xbow/anon-rpc-rs-react-native": path.join(repository, "packages/react-native") };
config.resolver.blockList = foreignModules.map((dir) => new RegExp(`^${escape(path.join(repository, dir))}/.*`));

module.exports = config;
