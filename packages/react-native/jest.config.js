module.exports = {
  testEnvironment: "node",
  testMatch: ["<rootDir>/test/**/*.test.ts"],
  // Tests import the package by name, through its `main` entry.
  moduleNameMapper: { "^@0xbow-io/anon-rpc-rs-react-native$": "<rootDir>" },
};
