# anon-rpc-bench

`anon-rpc-bench` measures anon-rpc on stock browsers, devices, and the live networks. It's a workspace tool that isn't published. Each lane answers one question and ends in `pass`, `fail`, or `bench-broken`, and the exit code is 0, 1, or 2 for the worst of them. A missing report is `bench-broken`.

To see every lane and its options, run the bench with no arguments:

```bash
cargo run -p anon-rpc-bench --release
```

## Run a pass

A pass needs a built frontend site with the check screen, the frontend's checkout for its installed harness, and a directory for results outside the repository, since `target/` gets cleaned. To check a change against a base build, run the following command, replacing `SITE`, `BASE_SITE`, `FRONTEND`, and `RESULTS` with those paths:

```bash
cargo run -p anon-rpc-bench --release -- pass --kind per-change --tip SITE --base BASE_SITE --frontend FRONTEND --out RESULTS
```

Each run writes `manifest.jsonl` with its commits, tarball hashes, and browser versions, `verdicts.jsonl`, and one JSONL file per lane, with busy cores on each sample. A load that doesn't fill also keeps its console, page text, and last fetches for debugging, so treat results from a device with a real wallet as private.

`explore` checks direct traffic per engine. Firefox's BiDi events carry no request bodies, so on Firefox a POST to an allowed RPC host passes on its host alone, and Chrome checks the RPC methods. iOS Safari reports only whether APYs show.

`--kind release` adds iOS Safari, Android Chrome, the native app lanes, and the fault windows. Those need a booted simulator and an emulator with the app's check-screen build installed, named by `IOS_SIMULATOR` and `ANDROID_SERIAL`. The network drop lane refuses `emulator-5554` unless you pass `--allow-shared`, because airplane mode cuts the whole device.

## The app's values

`frontend.json` holds what belongs to the app under test: its settings key, gateway, the page text that means APYs show, and the traffic it may send directly. To test another app, pass `--config FILE`.

## Arti in process

The `arti` lane compiles Arti, so it's behind a feature:

```bash
cargo run -p anon-rpc-bench --release --features arti -- arti --samples 8 --at-once 4 --out RESULTS
```
