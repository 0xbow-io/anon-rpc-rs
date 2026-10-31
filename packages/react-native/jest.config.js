module.exports = {
  testEnvironment: "node",
  testMatch: ["<rootDir>/test/**/*.test.ts"],
  // The example apps install this package into their own node_modules.
  modulePathIgnorePatterns: ["<rootDir>/example", "<rootDir>/example-legacy"],
  // Tests import the package by name, through its `main` entry.
  // React Native itself stays out: test/react-native.ts stands in for it.
  moduleNameMapper: {
    "^@0xbow/anon-rpc-rs-react-native$": "<rootDir>",
    "^react-native$": "<rootDir>/test/react-native.ts",
  },
};
