# anon-rpc-rs

[![ci](https://github.com/0xbow-io/anon-rpc-rs/actions/workflows/ci.yml/badge.svg)](https://github.com/0xbow-io/anon-rpc-rs/actions/workflows/ci.yml)

anon-rpc-rs is a fork of [anon-rpc](https://github.com/ethereum/anon-rpc), a standard for making anonymized RPC requests from a wallet or application. The application runs hash-pinned client code, the worker, in a sandbox with a small capability API. This fork extends the specification, keeps the JavaScript browser harness, and adds a native host written in Rust, with packages for Node, iOS, macOS, Android, React Native, and Flutter.

The [specification](SPEC.md) adds these to upstream's:

- `WorkerInit.expectedWorkerHash` (§5): a host can require the bundle hash it has reviewed.
- `ReplacingWorker` (§5.1): a `fetch` that replaces its worker when the worker's route stops carrying calls, by a route-health rule judged per isolation key, under which a keyed Tor exit failure counts for nothing. It bounds each call and its body by one deadline and starts no worker after a refused bundle hash.
- `WorkerPool` (§5.2): one replacing worker per isolation group, under a budget of live workers.
- Details of a failed call (§8): the worker error's plain-valued properties, such as tor-js's `torKind`, reach the host.
- Forwarded entries (§9.1): a harness never logs them, a host API without `init` takes them as a map, and replacing workers and pools pass them on.
- One empty `user-agent` header on every call (§9.1), replacing any the host set, so a call does not name the library or the platform.
- A security note that `anonOptions.isolationKey` states an intent, not a guarantee (§14), and the rationale for per-call options (Appendix A).

## Packages

| Package | Name | Runs on |
| --- | --- | --- |
| [Browser harness](impl/browser-harness/) | `@0xbow/anon-rpc-rs-browser-harness` | Web pages |
| [Browser extension harness](impl/browser-extension-harness/) | `@0xbow/anon-rpc-rs-browser-extension-harness` | Manifest V3 browser extensions |
| [Node](packages/node/) | `@0xbow/anon-rpc-rs-node` | Node 22.13 or later, on macOS, Linux, and Windows |
| [React Native](packages/react-native/) | `@0xbow/anon-rpc-rs-react-native` | iOS, Android, and web, with React Native or Expo |
| [Swift](packages/swift/) | `AnonRpc` | iOS 15 or later and macOS 13 or later |
| [Kotlin](packages/kotlin/) | `io.0xbow:anon-rpc-rs` | Android 6.0 (API level 23) or later |
| [Flutter](packages/flutter/) | `anon_rpc_rs` | iOS, Android, and macOS |
| [Rust](crates/anon-rpc/) | `anon-rpc` | Rust applications |
| [Specifier CLI](crates/anon-rpc-specifier/) | `anon-rpc-specifier` | macOS, Linux, and Windows |

The native packages run the worker in an embedded sandbox, or send every request over an [Arti](https://gitlab.torproject.org/tpo/core/arti) Tor client in your process. The specifier CLI manages the onchain contract that pins a worker's code by hash.

## Install

Each GitHub release carries every package in the [Packages](#packages) table except the Rust crate, which installs from the release's git tag. The repository is private, so download assets with the [GitHub CLI](https://cli.github.com/), signed in to an account that can read it:

```sh
gh release download v0.4.0-beta.1 --repo 0xbow-io/anon-rpc-rs --pattern 'ASSET_NAME'
```

Replace `ASSET_NAME` with the filename of an asset. Each package's README lists the assets it needs and how to depend on them.

## Documentation

- [Specification](SPEC.md) and its [changelog](CHANGELOG.md)
- [Releases](RELEASES.md): changes to the native packages by release
- [Integrate a wallet or app](docs/integrate-wallet.md)
- [Integrate an anonymizing network](docs/integrate-network.md)
- [Worker isolation outside the browser](docs/worker-isolation.md)
- [Reference implementation](impl/): the browser harnesses, example workers, a demo extension, and the documentation site

### Documentation site

The `pages` workflow deploys the site and its live demo to GitHub Pages only from a public repository. To run the site locally, build the workspace and start the development server:

```sh
bun install --frozen-lockfile --cwd impl
npm --prefix impl run build
npm --prefix impl run dev -w anon-rpc-site
```

The site serves at `http://localhost:5173/anon-rpc-rs/`.

## License

anon-rpc-rs is licensed under the [MIT License](LICENSE). Each package also includes the license notices of the third-party code it contains, in `THIRD-PARTY-LICENSES.md`.
