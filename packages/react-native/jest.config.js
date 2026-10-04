module.exports = {
  testEnvironment: "node",
  testMatch: ["<rootDir>/test/**/*.test.ts"],
  // Tests import the package by name, through its `main` entry.
  // React Native itself stays out: test/react-native.ts stands in for it.
  moduleNameMapper: {
    "^@0xbow-io/anon-rpc-rs-react-native$": "<rootDir>",
    "^react-native$": "<rootDir>/test/react-native.ts",
  },
};
