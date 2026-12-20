# anon-rpc-specifier

`anon-rpc-specifier` publishes and manages the onchain half of [SPEC.md §4](../../SPEC.md): `WorkerSpecifier`, a contract that pins a worker bundle by keccak256 hash and lists resolvers that serve it. One binary hashes bundles, checks resolvers, uploads bundles to GitHub, deploys and updates specifiers, and verifies their source. It doesn't need Node, Foundry, or a Tor client.

Every command runs unattended: nothing reads stdin or waits on a prompt. With `--json`, stdout carries exactly one JSON object.

## Install

With the Rust toolchain:

```sh
cargo install --locked --git https://github.com/0xbow-io/anon-rpc-rs --tag v0.4.0-beta.3 anon-rpc-specifier
```

To install a prebuilt binary, download the archive for your target from the repository's `v<version>` release, check it against the release's `SHA256SUMS`, and put the `anon-rpc-specifier` binary on your `PATH`. The following commands download and check the archive for an Apple silicon Mac:

```sh
curl -fL --create-dirs --output-dir vendor --remote-name-all \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.4.0-beta.3/anon-rpc-rs-specifier-0.4.0-beta.3-aarch64-apple-darwin.tar.gz \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.4.0-beta.3/SHA256SUMS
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
- `check-resolvers --bundle <path> --resolver <r>...` or `check-resolvers --address <specifier>`: fetches each resolver (`http:`, `https:` or `kps:`, up to 64 MiB) and compares its bytes with the bundle's hash or the specifier's `workerHash()`, up to 4 attempts 3 seconds apart. The retries give a CDN time to see a bundle after its push. Result: `hash`, `resolvers` (one verdict per resolver: `resolver`, `ok`, `attempts`, and `error` when it failed), and `address` with `--address`.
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

## The contract

[`contract/`](contract/) is a Foundry project: `forge test --root crates/anon-rpc-specifier/contract`. `contract/artifacts/WorkerSpecifier.json` holds the solc version, the ABI, the creation bytecode, and the standard-JSON input this tool deploys and verifies; `cargo xtask generate` renders it with `forge build`.

## Tests

```sh
cargo test -p anon-rpc-specifier
```

The tests run the binary with only `git` on its `PATH`. The ones that send transactions need Foundry's `anvil` on the test's `PATH`; they skip without it, and fail without it when `CI` is set. `tests/cli.rs` also runs the vectors in [`vectors/`](vectors/). `dotenv.json` holds `.env` lines and the `CHAIN_ID` a dry run reads from each. `github-remotes.json` holds remote URLs and the raw URL `upload-github` derives from each.
