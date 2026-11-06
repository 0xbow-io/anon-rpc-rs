# anon-rpc-bench

`anon-rpc-bench` measures anon-rpc on stock browsers, devices, and the live networks. It's an unpublished workspace tool. The work is split into lanes: each lane runs one check and reports `pass`, `fail`, or `bench-broken`, and a lane that produces no report counts as `bench-broken`. When the run finishes, the process exits with the code for the worst verdict: 0 for `pass`, 1 for `fail`, or 2 for `bench-broken`.

To see every lane and its options, run the bench with no arguments:

```bash
cargo run -p anon-rpc-bench --release
```

## Run a pass

Before you run a pass, build the frontend site with the check screen and choose a results directory outside the repository, because `target/` gets cleaned. The bench also needs the frontend's checkout, where it finds the installed harness. To check a change against a base build, run the following command, where `SITE` and `BASE_SITE` are the two built sites, `FRONTEND` is the checkout, and `RESULTS` is the results directory:

```bash
cargo run -p anon-rpc-bench --release -- pass --kind per-change --tip SITE --base BASE_SITE --frontend FRONTEND --out RESULTS
```

Each run writes `manifest.jsonl`, which records its commits, tarball hashes, and browser versions. It also writes `verdicts.jsonl` and one JSONL file per lane, which includes how many cores were busy during each sample. If a page load never shows its APYs, the bench saves that page's console output, text, and last fetches for debugging. Because those come from the page, treat results from a device with a real wallet as private.

`explore` checks which traffic goes direct, but what it can see depends on the engine. On Chrome, the bench checks the RPC methods in a POST to an allowed RPC host. Firefox's BiDi events don't include request bodies, so on Firefox the same POST passes based on its host alone. On iOS Safari, the bench can only tell whether the APYs show.

`--kind release` adds iOS Safari, Android Chrome, the native app lanes, and the fault windows. For those lanes, you need a booted simulator and an emulator with the app's check-screen build installed, and you choose them by setting `IOS_SIMULATOR` and `ANDROID_SERIAL`. The network drop lane uses airplane mode, which cuts the network for the whole device, so it refuses `emulator-5554` unless you pass `--allow-shared`.

## The app's values

`frontend.json` contains the values specific to the app under test: its settings key, its gateway, the page text that means APYs show, and the traffic it's allowed to send directly. To test another app, pass `--config FILE`.

## Arti in process

The `arti` lane runs an Arti client inside the bench process. It's behind a Cargo feature because it's the only lane that compiles Arti:

```bash
cargo run -p anon-rpc-bench --release --features arti -- arti --samples 8 --at-once 4 --out RESULTS
```
