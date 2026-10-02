// For the JS unit tests only; apps compile the package with their own preset.
module.exports = {
  presets: [["@babel/preset-env", { targets: { node: "current" } }], "@babel/preset-typescript"],
};
