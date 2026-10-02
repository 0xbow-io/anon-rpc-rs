# anon-rpc-rs

[![ci](https://github.com/0xbow-io/anon-rpc-rs/actions/workflows/ci.yml/badge.svg)](https://github.com/0xbow-io/anon-rpc-rs/actions/workflows/ci.yml)

A Rust implementation of [anon-rpc](https://github.com/ethereum/anon-rpc), a
standard that lets a wallet or application make anonymized RPC requests by
running hash-pinned client code inside a sandboxed worker and
granting it a small, explicit, transport-neutral capability API.

anon-rpc-rs is a fork of anon-rpc. It keeps the standard's specification and
its JavaScript browser harness, and adds a native host written in Rust.

- [SPEC.md](SPEC.md) — the normative specification (design rationale in its
  Appendix A; version history in [CHANGELOG.md](CHANGELOG.md)).
- Integration guides: [for wallets & apps](docs/integrate-wallet.md) ·
  [for anonymizing networks](docs/integrate-network.md).
- [impl/](impl/) — a working reference prototype (browser harness + conforming
  worker, with a real KPS transport bridged across the sandbox boundary).
- [crates/anon-rpc](crates/anon-rpc/) — a Rust crate that sends a client's HTTP requests over a native Arti Tor client.
- [crates/anon-rpc-specifier](crates/anon-rpc-specifier/) — `anon-rpc-specifier`, the CLI that publishes and manages a worker's on-chain specifier.
- [packages/swift](packages/swift/) — `AnonRpc`, the Swift package for iOS and macOS apps.
- [packages/kotlin](packages/kotlin/) — `io.anonrpc:anon-rpc`, the Android library.
- [packages/react-native](packages/react-native/) — `@0xbow-io/anon-rpc-rs-react-native`, the React Native and Expo module for iOS, Android and the web.
- [packages/flutter](packages/flutter/) — `anon_rpc`, the Dart package for Flutter apps on iOS, Android and macOS.
- [packages/node](packages/node/) — `@0xbow-io/anon-rpc-rs-node`, the Node package.
