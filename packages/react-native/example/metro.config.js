// Resolves the linked anon-rpc-rs packages from this repository, with one copy
// of React Native: the example's, not the package's development copy.
const path = require("path");
const { getDefaultConfig } = require("expo/metro-config");

const config = getDefaultConfig(__dirname);
const repository = path.resolve(__dirname, "../../..");
const packageModules = path.join(repository, "packages/react-native/node_modules");

config.watchFolders = [path.join(repository, "packages/react-native"), path.join(repository, "impl")];
config.resolver.nodeModulesPaths = [path.join(__dirname, "node_modules")];
config.resolver.extraNodeModules = { "@0xbow/anon-rpc-rs-react-native": path.join(repository, "packages/react-native") };
config.resolver.blockList = [new RegExp(`^${packageModules.replace(/[.*+?^${}()|[\]\\/]/g, "\\$&")}/.*`)];

module.exports = config;
