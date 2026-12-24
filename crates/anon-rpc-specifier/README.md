# anon-rpc-specifier

`anon-rpc-specifier` publishes and manages the onchain half of [SPEC.md §4](../../SPEC.md): `WorkerSpecifier`, a contract that pins a worker bundle by keccak256 hash and lists resolvers that serve it. One binary hashes bundles, checks resolvers, uploads bundles to GitHub, deploys and updates specifiers, and verifies their source. It doesn't need Node, Foundry, or a Tor client.

Every command runs unattended: nothing reads stdin or waits on a prompt. With `--json`, stdout carries exactly one JSON object.

## Install

With the Rust toolchain:

```sh
cargo install --locked --git https://github.com/0xbow-io/anon-rpc-rs --tag v0.4.0-beta.4 anon-rpc-specifier
```

To install a prebuilt binary, download the archive for your target from the repository's `v<version>` release, check it against the release's `SHA256SUMS`, and put the `anon-rpc-specifier` binary on your `PATH`. The following commands download and check the archive for an Apple silicon Mac:

```sh
curl -fL --create-dirs --output-dir vendor --remote-name-all \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.4.0-beta.4/anon-rpc-rs-specifier-0.4.0-beta.4-aarch64-apple-darwin.tar.gz \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.4.0-beta.4/SHA256SUMS
(cd vendor && shasum -a 256 --check --ignore-missing SHA256SUMS)
```

Release archives, `anon-rpc-rs-specifier-<version>-<target>.tar.gz` (`.zip` on Windows), exist for `aarch64-apple-darwin`, `x86_64-apple-darwin`, `x86_64-unknown-linux-gnu` and `aarch64-unknown-linux-gnu` (both glibc 2.28 or later), and `x86_64-pc-windows-msvc`.

## Trust model

The owner can update the contract at any time, so one stable address can track worker versions. Whoever holds the owner key therefore decides the code that every host pinned to that address runs: keep it as secure as a release signing key. To freeze the current worker permanently, run `renounce`.

## Settings

| Setting | Flag | Variable |
| --- | --- | --- |
| JSON-RPC endpoint | `--rpc-url` | `RPC_URL` |
| Chain the transaction is for | `--chain-id` | `CHAIN_ID` |
| Signing key | | `PRIVATE_KEY` |
| Etherscan v2 API key | | `ETHERSCAN_API_KEY` |

A flag overrides the environment, which overrides the dotenv file: `--env-file <path>`, or `./.env` when it exists. The file holds `KEY=value` lines with uppercase keys; `#` starts a comment at the start of a line or after whitespace, and a single- or double-quoted value keeps its `#`. An unterminated quote runs to the end of the line, and a key's last line wins. A variable set but empty counts as unset, and a variable set in the environment hides the file's even when empty. No output contains `PRIVATE_KEY` or `ETHERSCAN_API_KEY`, or a private key's hex without its `0x`.

## Commands

Addresses print checksummed, hashes as `0x`-prefixed hex, and wei amounts as decimal strings.

- `hash <bundle>`: the bundle's keccak256. Result: `hash`, `bytes`.
- `check-resolvers --bundle <path> --resolver <r>...` or `check-resolvers --address <specifier>`: fetches each `http:` or `https:` resolver, up to 64 MiB, and compares its bytes with the bundle's hash or the specifier's `workerHash()`, up to 4 attempts 3 seconds apart. The retries give a CDN time to see a bundle after its push. Any other resolver, such as a `kps:` string, fails at once, so `deploy`, `set-worker` or `publish` with one needs `--skip-resolver-check`. Result: `hash`, `resolvers` (one verdict per resolver: `resolver`, `ok`, `attempts`, and `error` when it failed), and `address` with `--address`.
- `read <address>`: reads the specifier. Result: `address`, `hash`, `resolvers`, `owner`.
- `deploy --bundle <path> --resolver <r>... [--skip-resolver-check]`: checks the resolvers, then deploys. Result: `address`, `transaction`, `chainId`, `owner`, `hash`, `resolvers`, `resolverCheck` (the verdicts, or `"skipped"`).
- `set-worker <address> --bundle <path> --resolver <r>... [--skip-resolver-check]`: checks the resolvers, then points the specifier at the bundle. Result: `address`, `transaction`, `hash`, `resolvers`, `resolverCheck`.
- `transfer-ownership <address> <new-owner>`: refuses the zero address. Result: `address`, `transaction`, `owner`.
- `renounce <address> --irreversible`: freezes the specifier; refused without `--irreversible`. Result: `address`, `transaction`, `owner` (the zero address).
- `verify <address> --tx <deploy-tx> --verifier <sourcify|etherscan> [--verifier-url <url>]`: submits the committed standard-JSON input of [`contract/`](contract/) to Sourcify or to Etherscan's v2 API (`ETHERSCAN_API_KEY`), with the constructor arguments taken from the deploy transaction, and waits up to 5 minutes for the verdict. Result: `address`, `transaction`, `chainId`, `verifier`, `status` (`verified` or `already-verified`).
- `upload-github <bundle> [--remote origin] [--branch keccak] [--dry-run]`: commits the bundle to the orphan branch at `<hash[0:2]>/<hash[2:]>` and pushes it, without touching the working tree, the index, or the checked-out branch. The remote must be a GitHub remote, and the raw URL of that path contains the bundle's hash, so a host rejects any other bytes it serves. Result: `url`, `hash`, `alreadyPresent`, `remote`, `branch`, `commit`.
- `publish --bundle <path> [--resolver <r>...] [--github [--remote <r>] [--branch <b>]] [--skip-resolver-check] [--verify <sourcify|etherscan> [--verifier-url <url>]]`: `upload-github` when asked, adding its URL to the resolvers; `deploy`; then `verify` when asked. Result: `upload` (with `--github`), `deployment` (the `deploy` result), `verification` (with `--verify`). A failed verification exits 5 with `upload` and `deployment` in the error's `result`.

Every command that sends a transaction requires `--chain-id` and fails when the endpoint serves another chain. It also checks that the sender's balance covers the estimated cost, waits up to 5 minutes for the receipt, and reads the contract back afterward.

Every state-changing command takes `--dry-run`, which runs every check that does not depend on a withheld step and sends nothing. Its result has `dryRun: true`, `chainId`, `sender`, and `transaction` (the plan: `from`, `to`, `gas`, `feePerGas`, `estimatedCost`, `balance`). It also has `deferred`, the checks that need the withheld step: a resolver that the dry run did not upload, the read-back, and the verification. `upload-github --dry-run` sends no transaction: it returns the `upload-github` result without `commit`, plus `planned.push`, the `git push` command it withholds. The sender is the address of `PRIVATE_KEY`, or `--from <address>` in a dry run without a key.

`git` runs without a terminal: a missing credential or an unknown SSH host key fails the command, and nothing prompts.

## Errors and exit codes

With `--json`, a failure prints `{"error": {"kind", "message"}}`, plus `result` when the command completed part of its work, such as the per-resolver verdicts or a deployment.

| Exit | Kinds | Meaning |
| --- | --- | --- |
| 0 | | success |
| 2 | `usage`, `config` | invalid command line, missing or wrong setting, chain ID mismatch |
| 3 | `resolver` | a resolver did not serve the bundle's bytes |
| 4 | `chain`, `transaction`, `readback` | RPC failure, failed estimate or insufficient balance; a reverted or unconfirmed transaction; the contract does not hold what was sent |
| 5 | `verification` | source verification failed |
| 6 | `git` | a `git` command failed |
| 1 | `io` | anything else, such as an unreadable bundle |

## How it works

The binary depends only on crates in this repository. The library target, `anon_rpc_specifier`, holds the pure codecs that the binary, the fuzz targets and the benchmarks share. It covers the ABI of the `WorkerSpecifier` calls, EIP-55 addresses, 256-bit quantities, RLP, transaction signing, JSON-RPC bodies and replies, and Etherscan's form encoding. The binary adds the command line, the HTTP client, and the command flows.

The HTTP client runs on `poll-loop`, with `tls-stream` for HTTPS and `http1` for the protocol, under a thread-parking `block_on`. Each exchange gets 60 seconds and a 16 MiB body, a resolver fetch gets 64 MiB, and a GET follows up to 20 redirects with the fetch standard's method rules. The client keeps one idle connection and reuses it for the next request to the same origin, so the receipt polls of a transaction share a connection.

JSON-RPC requests match the bytes `alloy` 2 sent before this tool stopped using it: the same methods in the same order, the same parameters and key order, and lowercase addresses. A transaction estimates its gas at the `pending` block and its fees from `eth_feeHistory` over 10 blocks at reward percentile 20. The fee cap is twice the newest base fee plus the median priority fee, which is at least 1 wei. When the node cannot estimate EIP-1559 fees, the transaction falls back to a legacy one at `eth_gasPrice`. The receipt poll runs every 250 milliseconds against a local node and every 7 seconds otherwise, until the 5-minute timeout.

Signing uses RFC 6979 nonces with a low `s`, as `alloy` did. `ecc-k256` can also verify each signature before it returns it, a check against faults injected during signing. The tool skips that check: `alloy` never made it, and with it a signature took more instructions than `alloy` spends on one. The key's hex is decoded in constant time.

A reply is checked as JSON in one pass, then read in place: the tool finds its `result` member without building a tree. Hex in a reply is public data, so the tool decodes it eight digits at a time rather than in constant time.

Some inputs that `alloy` accepted fail here. An `eth_call` result needs its `0x` prefix, and a reply must fit in 16 MiB and arrive within 60 seconds. A fee whose arithmetic overflows 128 bits sends a legacy transaction at `eth_gasPrice` instead. Receipts, transactions and blocks are read only for the fields the tool uses, so a node that omits other fields still works.

## Benchmarks

The workspace in `bench/` runs three workloads through this tool's codecs and through `alloy` 2.7.0, which the tool used before:

- `read`: decode the three `eth_call` results of `read`, a `bytes32`, a `string[]` of three resolvers, and an address.
- `sign`: encode and sign an EIP-1559 `setWorker` transaction with a parsed key.
- `rpc`: write the `owner()` `eth_call` request, then read a reply that holds the `string[]` result as hex. On the `alloy` side this is its typed request writer and reply reader, without the JSON tree that the `anon-rpc` transport added in the old build.

With no arguments, the bench prints each workload's allocations, peak heap and time. Given a workload, a side (`ours` or `theirs`) and a count, it runs that workload the given number of times and exits, so `/usr/bin/time -l` can count retired instructions. Run it with a count of zero and of `N`, and divide the difference by `N`:

```sh
cd crates/anon-rpc-specifier/bench
cargo build --release && cargo build --profile o3
/usr/bin/time -l target/release/codecs sign ours 2000
```

The `release` profile is the repository's, as the tool builds: `opt-level = "z"`, LTO and one codegen unit, with the root rows of 3 for the crates here, JSON, the hashes, the field, ECDSA and HMAC among them. `alloy`'s hash crates take 3 too. The `o3` profile is the same at `opt-level = 3` throughout. On 2026-12-24, on an Apple M5 Max with 128 GiB under macOS 27.3, three counts of each gave these instructions per run:

| Workload | Ours, release | `alloy`, release | Ours, `o3` | `alloy`, `o3` |
| --- | --- | --- | --- | --- |
| `read` | 4,492 to 4,660 | 7,800 to 7,836 | 3,796 to 3,801 | 5,086 to 5,192 |
| `rpc` | 16,059 to 16,130 | 21,460 to 21,493 | 14,482 to 14,510 | 16,175 to 16,262 |
| `sign` | 328,787 to 329,322 | 919,769 to 920,979 | 231,884 to 231,963 | 607,787 to 609,809 |

Both profiles allocate the same:

| Workload | Our allocations | Our peak heap bytes | `alloy` allocations | `alloy` peak heap bytes |
| --- | --- | --- | --- | --- |
| `read` | 4 | 266 | 5 | 330 |
| `rpc` | 5 | 768 | 7 | 1,678 |
| `sign` | 2 | 658 | 4 | 1,206 |

With the signature check that `ecc-k256` offers, one count of `sign` gave 1,325,783 instructions at `z` and 824,621 at 3. Both are more than `alloy` at the same profile, so the tool signs without the check.

## The contract

[`contract/`](contract/) is a Foundry project: `forge test --root crates/anon-rpc-specifier/contract`. `contract/artifacts/WorkerSpecifier.json` holds the solc version, the ABI, the creation bytecode, and the standard-JSON input this tool deploys and verifies; `cargo xtask generate` renders it with `forge build`.

## Tests

```sh
cargo test -p anon-rpc-specifier
```

The tests run the binary with only `git` on its `PATH`. The ones that send transactions need Foundry's `anvil` on the test's `PATH`; they skip without it, and fail without it when `CI` is set. `tests/cli.rs` also runs the vectors in [`vectors/`](vectors/). `dotenv.json` holds `.env` lines and the `CHAIN_ID` a dry run reads from each. `github-remotes.json` holds remote URLs and the raw URL `upload-github` derives from each.

`tests/vectors.rs` checks the codecs against `vectors/codecs.json`, which `alloy` 2.7.0 wrote. It holds the four transactions that the `alloy` build of this tool signed on `anvil`, legacy transactions, ABI encodings, quantities, and EIP-55 addresses. To write the file again, run `cargo run --example vectors` in `fuzz/`.

The workspace in `fuzz/` compares the codecs with `alloy` 2.7.0, with `serde_json` as `anon-rpc` read JSON-RPC replies, and with the `url` crate's form encoder. Its targets are `abi`, `tx`, `text`, `u256`, `rpc` and `form`. Each target fails on any difference, with two exceptions. A reply that repeats a key, which `serde_json` reads with the last value, is invalid JSON here. Hex data without its `0x` prefix, which `alloy` reads, is refused here. The `rpc` target compares fees only where the `alloy` arithmetic stays within 128 bits. Run a target from `fuzz/`:

```sh
cargo +nightly fuzz run --fuzz-dir . -O tx
```

`cargo run --example replay` in `fuzz/` runs the committed corpus through every check and prints the counts; `random=<n>` adds `n` random inputs per target.
