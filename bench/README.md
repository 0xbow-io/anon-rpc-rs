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

`frontend.json` contains the values specific to the app under test: its settings key, its gateway, the page text that means APYs show, and the traffic it's allowed to send directly. To test another app, pass `--config FILE`. The bench builds `frontend.json` in, so a run works from any directory. A GET to a port in `direct_ports` is a mixnet entry: Nym's gateways take the client's WebSocket on that port.

## Tor in process

The `tor` lane runs anon-rpc's native Tor client inside the bench process:

```bash
cargo run -p anon-rpc-bench --release -- tor --samples 8 --at-once 4 --out RESULTS
```

## Known-answer vectors

The JSON files in `vectors/` hold known-answer cases for the bench's parsers and lane verdicts, and `cargo test -p anon-rpc-bench` checks every case. Each module with vectors has one runner. The cases for a read limit give a length rather than the bytes, and the runner generates that many.

## How the bench works

The modules outside `src/lanes/` are the parts that every lane shares.

No two threads share mutable state. Each piece of state has one owner thread, and other threads reach it through a handle that sends to a bounded channel, whose capacity is a named `*_MAILBOX_CAPACITY` constant. A handle that needs an answer waits on a reply channel of its own, and an owner never waits on the threads that send to it.

### Browsers

`browser.rs` drives stock browsers over their own debugging protocols: Chrome and Android Chrome over CDP, Firefox over WebDriver BiDi, and iOS Safari through `safaridriver`.

- The simulator that `IOS_SIMULATOR` names runs one Safari session at a time. The device that `ANDROID_SERIAL` names runs one Chrome page at a time. Samples queue for each, and a turn owner for each device grants turns in the order they were asked for.
- `Ice::Loopback` lets WebRTC reach loopback, for a lane with a relay in front of its gateway. It changes which candidates a browser offers, so only those lanes pass it when they launch a browser.
- `launch_binary` takes another build in place of the stock one. On macOS, a Playwright build of Firefox finds its profile folder through `MOZ_APP_DATA`.
- On CDP, child frames and workers log, and send requests, on sessions of their own. The bench attaches to them and files what they capture under their page's root session. BiDi runs one page per browser when it captures, so its captures share one key. One thread for each browser owns what it captures: the connection's reader thread sends it each event, and a page asks it for its requests and console lines.
- CDP doesn't report a WebSocket handshake as a request, but BiDi reports it as a GET, so the bench records a CDP WebSocket as a GET too.
- Android Chrome has one profile and opens with a tab, which the bench uses. A page on the device reaches the host's loopback through `adb reverse`.
- WebDriver classic lacks a preload, so on Safari the bench writes the settings on an app-free page before the app's page loads. That page is `robots.txt`, a small static file on every site, because the server answers an unknown path with `index.html`, which starts the app. WebDriver has one focus per session, so one thread owns each Safari session. It runs the session's window commands one at a time, and it tracks the window that has focus and the windows whose settings are written.
- Closing a browser removes its profile on another thread, because deleting a profile is slow and the sample doesn't need to wait for it. A browser's helper processes can still write after it exits, so the removal retries, and `sweep_profiles` removes any profile that's left when the process exits.
- Some servers ignore `Connection: close`, so a stated `Content-Length` ends an HTTP read. A response longer than `RESPONSE_LEN_MAX` ends the read with an error.

### Debugging connections

`conn.rs` holds one browser's debugging connection. CDP and WebDriver BiDi both send JSON with an `id` for a reply and no `id` for an event. One owner thread writes every command, numbers it, and holds the reply channel of each caller that waits. A reader thread passes each reply and ping to the owner, and it handles events where they arrive. Any number of sample threads can call at once, and a caller that times out tells the owner to forget its call. The reader thread sends its own commands without waiting, because it's the thread that a reply arrives on. A reply's error comes in CDP's shape, `error.message`, or in BiDi's, `type: "error"` with `error` and `message`.

`ws.rs` is a WebSocket client over a blocking `TcpStream`, with only what CDP and BiDi need: text frames to a loopback or forwarded port. It keeps the fragments of a text message across a ping that arrives between them. It checks a frame's stated length against `MESSAGE_LEN_MAX`, then grows the payload buffer only as bytes arrive. A peer that states a long frame and sends a short one costs only the bytes it sent.

### Sites and reports

`serve.rs` serves a built site the way a single-page app's host does: a file, `<path>.html`, `<path>/index.html`, or else the site's `index.html`. The `routes` of a `Site` map a path to a content type and a body, for the files that the bench generates. `serve_reports` takes what a page posts and passes on each body. A request head longer than `REQUEST_HEAD_LEN_MAX` ends the connection with an error, and so does a stated body longer than `POSTED_LEN_MAX`, before any of it is read.

### Gateway relay

`relay.rs` puts a UDP relay in front of a tor-js gateway, one for each sample, so a fault cuts one sample's gateway and nothing else. KPS pins a gateway by its certificate hash, not its address, so the worker dials the relay's `address` unchanged. One owner thread holds the relay's state: whether it's cut, its flows, and its counts. A thread for each socket passes every datagram it reads to the owner, which forwards or drops it, so a drop applies to the datagrams that arrive after it. A drop works in one of two modes:

- `DropMode::Restart`: no flow from before the drop forwards again, as when the gateway restarts and loses its peers.
- `DropMode::Partition`: every flow resumes.

### Plans and statistics

`plan.rs` fixes a sampling plan before the first sample. `samples_for` gives the fewest samples that prove a target at 95% confidence with a given number of failures allowed. `sign_test` gives the two-sided chance of a split at least as lopsided as the one seen, if neither arm is better. Both sum binomial terms in logs, because the first term underflows a float when the sample count is large.

`stats.rs` summarizes a JSONL file, grouped by the fields named, for `summarize`.

`busy.rs` reads busy cores from `iostat` over a window. It drops the first report, which averages since boot. A reader thread sends each sample to the thread that keeps them, and `Busy::since` asks that thread for a window's mean. The idle percent is the fourth column from the end of a line, after user and system and before three load averages, and header lines have no numbers there.

### Results

`env.rs` holds what every lane shares: the config, the busy-core sampler, the slots that run samples at once, and the thread that writes the results directory. `Env::record` waits until that thread appends the line to its file, so a run that stops early keeps its samples. When it can't write, it exits instead of panicking, because a panic leaves its sample's slot held and hangs the run. `Slots` runs at most `--at-once` samples in all and at most a cap for each key, such as a provider's network. Its owner thread grants slots in the order the samples were queued for each key. A key at its cap holds up only its own samples. `at_once` hands each task from the calling thread to the next worker that asks for one. `owned` and `gathered` give a lane's results one owner thread, and each sample sends its result there.

`verdict.rs` gives each cell a verdict, and a run with no outcomes exits as `bench-broken`. `record.rs` writes the manifest: each checkout's commit and whether its tree is clean, the SHA-256 of the anon-rpc tarballs that a frontend vendors, and the installed browsers' versions.

### Page scripts

`js.rs` holds the JavaScript that runs inside a page:

- `TRANSPORT_SAMPLE` builds a page's shape of public calls through the harness, as the frontend builds it, and adds no retry of its own. `current` is the pool or replacing worker that the frontend uses, and `simple` replaces a worker only when it has died. The script wraps the harness's `start`, so the bench sees each worker and every call without changing the harness.
- `STORAGE_SNAPSHOT` reads the harness's stored records, which hold the guard state, as a size and a hash for each key, along with its Web Locks and whether APYs show.
- `COUNT_HOST_WASM` counts WebAssembly instantiations in the top document. The count stays at zero on a healthy page, because a worker's iframe and Web Worker have documents of their own.

## How the lanes decide

Each lane lives in `src/lanes/`. This section records why each lane's thresholds and order are what they are.

### Shared limits

- `LOAD_DEADLINE_*_S` is the longest a single load gets before it counts as a failure to fill. These values bound a sample. They aren't targets.
- `PROVIDER_CAP_*` is the most samples of one provider that run at once without changing what they measure. On 2026-11-05, tor-js and Nym held their load times at 4 at once. Nox's KPS anchors fail topology fetches under load: 22 of 64 loads filled at 16 at once. A Nox `target` run needs 1 at once, because 2 of 16 loads failed at 2.
- A poll that evaluates script in a page allows `EVAL_ERRORS_MAX` errors in a row, because a document can't evaluate while it navigates.

### One load

`load` runs one cold load of a page and ends it when the page settles or its deadline passes. Its results line has these fields:

- `start_s`: from launch to a running browser with an empty page.
- `app_s`: from navigation to the app's first screen. That screen needs no network beyond this machine, so it shows what load on the host costs.
- `fill_s`: from navigation to the first APY.
- `full_s`: from navigation to all of the first screen's APYs.
- `closed_s`: from navigation to "worker closed" showing.
- `text` and `resources`: the page's text and what it fetched, saved only for a load that didn't fill.

A throttled load slows the page until "worker closed" shows and then lets it run, which reproduces a slow moment that causes the failure and then passes. A log line saying that no gateway connected explains only a load that then didn't fill, because the worker carries on after it. Nobody knows whether the limit behind a KPS anchor failure applies per address or to every user. A run reports those failures by name and still counts them against the claim. An endpoint's rate limit isn't the app's failure.

### explore

`explore` asks whether `/explore` shows APYs and whether the page sends only the traffic it may send directly. `MIN_FULL_PERCENT_*` is the share of loads that must fill. A per-change pass catches large regressions, and Nym draws a dead worker about one time in eight, so Nym's share is lower.

### e2e

`e2e` asks whether calls and the settings Test work, per provider and engine. The app's check screen, which a build adds for this purpose, sends three calls through the app's group fetch and three through a draft fetch, then runs the settings Test. `MIN_CALLS_*` sits at the worst result seen on healthy builds in 15 cells. The lane is a smoke check that catches a path that stopped working, and a rate belongs to the `target` lane. A missing report is `bench-broken`.

### compare

`compare` asks whether a change helped or hurt. Each pair of loads, one per build, is queued together. The order alternates, so neither build always starts first, and failures that cluster in time tend to land on both. The queue starts a pair's two loads as slots free up, so they can start apart. A load that didn't fill counts as slower than one that did, and a pair with a load that couldn't run is left out. The lane fails when the tip loses more than one in `LOST_FRACTION_DIVISOR` of the base's fills, or is slower with a split that a sign test puts below `SLOWER_P_MAX`. Both thresholds are fixed before the first sample. When most of the requested pairs couldn't run, the result is `bench-broken`. `--throttle N` slows the browser's CPU N times for every load, as in `feed`, to stand in for a slower device.

### feed

`feed` asks whether the statistics feed's retry recovers from "worker closed". The failure has to happen for the lane to say anything, so a run where it never showed is `bench-broken`.

### two-tab

`two-tab` asks whether two tabs of one profile share Tor guards and keep their APYs. The second tab must not overwrite the guard record that the first tab holds. The bench snapshots tab A after its guard record exists and has stopped changing. A lone tab writes the record as its first circuits settle, so an earlier snapshot reads tab A's write as tab B's. After tab B fills, it runs for the `--hold` time so that a late write would show.

### target

`target` asks whether a provider meets a production target: at least `--target` of loads show APYs within `--deadline`, at 95% confidence. The plan is fixed before the first load: the failures allowed, and the fewest loads that prove the target with that many. A run stops at the first failure over the allowance, because it can't pass from there, and never stops on a run of passes. It also stops after `GATEWAY_DOWN_LOADS_STOP` loads where no gateway connected. Loads at once share one window of time, so a result covers that window.

A failure with a rate limit in its text is the endpoint's, so the bench counts it apart, and it voids the run instead of failing the app. A load where no gateway connected counts neither way, so it voids a claim. A load with KPS anchor failures also counts as failed. When more than one in `BROKEN_SHARE_DIVISOR` planned loads couldn't run, the run is void. `--loads` runs exactly that many loads and makes no claim about the target.

### transport

`transport` runs the harness alone, with no app, to see what its layers do on the live networks and under a fault that one sample owns. The bundler takes the frontend's installed copy of the harness, so the run tests the tarball that the frontend pins. `Shape::PAGE` is a page load's shape: two feeds, two chain reads, and prices, repeated at a fixed gap. A cell's `min_answered` is the share of calls that must answer; for a gateway fault, it's the share of calls sent after the fault ends. Samples are interleaved, so paired setups run together. `WINDOW_CAP_*` is higher than the load caps, because a sample holds a window open and mostly waits. Only worker starts compete, and a slow start doesn't change what a window measures. When most samples are missing, the result is `bench-broken`, and a gateway fault's run fails when any sample didn't recover.

The presets in `PRESETS` each answer one question:

- `gateway`: whether `current` and `simple` differ under a gateway drop, and whether a keyed worker recovers.
- `partition`: the same question, with flows that survive the drop.
- `outage`: a statistics host fails for a while, and a healthy worker can retire on it.
- `budget`: more groups than the worker budget.
- `long`: past the idle closes, then steady.
- `nox-burst`: a burst of chain reads, with Nox's exit tunnels at the frontend's open timeout.
- `sample`: one page-shaped sample per provider, to set against page loads.

A cell with a relay runs on Chrome only, because a relay needs loopback WebRTC, which Firefox refuses even with its preferences set.

### app-drop

`app-drop` follows the app's own path under a gateway drop on tor-js, including its key move. The check screen sends a call at a fixed interval through the app's Tor fetch, and a relay that the sample owns cuts its gateway. The lane passes when the app answers again within `ANSWER_AFTER_DROP_S_MAX` and at least `ANSWERED_SHARE_MIN` of the calls after the drop answer. The screen counts its calls from its own start, a little after the bench's clock starts, so a first answer after the drop reads early by that much.

### native

`native` runs anon-rpc's native Tor client through the app's Release build on the simulator and the emulator: calls and the settings Test, Explore, and a network drop. These checks reuse a build that carries the check screen, so they don't need a fresh build. iOS posts its reports to `IOS_REPORT_PORT`. An Android Release build blocks cleartext, so its reports come from logcat, where Hermes quotes each argument and logcat cuts long lines. When logcat cuts a drop report, the bench keeps the calls that arrived whole and reports `bench-broken`, because later failures may be missing.

On Android, Explore taps through the landing screen, which leads with one of `LANDING_LINKS` until it's dismissed, and then reads the screen until it shows an APY. Reading the screen's text proves more than a screenshot does. The drop check uses airplane mode, which cuts the whole device, so other users of a shared emulator would feel it. `DROP_AFTER_S` leaves room past the slowest recovery seen after a drop, so the window can tell a slow recovery from a stuck one.

### tor

`tor` runs anon-rpc's native Tor client in this process, with no device. It starts a cold client, bootstraps it, and sends a page's shape of calls through a replacing worker, the way the app's native path sends them. It answers how often that works. The binding and the app's path are questions for the device lanes.

### pass

`pass` runs one of two passes: a per-change pass that catches large regressions, and a release pass that answers every question. Lanes in a stage run together, and `Slots` keeps each provider under its cap across all of them. A finished lane adds its outcomes after it runs, so lanes in a stage overlap.

Before anything else, the pass runs one known-good load per provider. A machine or a browser that can't run the bench reports that. A provider whose network is down loses its cells at the cost of one load, without blaming the app. `E2E_DEADLINE` is longer than the slowest report seen, from tor-js on Firefox. The per-change pass leaves Nym on Firefox out of `explore`, because that cell takes the longest, so it waits for a release.

The phones run one page each, so the device stage runs after the desktop stage; otherwise, a cell waiting for its device would hold a provider's slot. The native screens post to the port that the iOS Safari cells used, so the native checks follow those cells. `RELEASE_WINDOWS_LONGEST_FIRST` starts the longest fault windows first, so the short windows fill in around them. `--skip-devices` skips the phones, for a run beside another run that's using them. The native app lanes run unless `--providers` is given, and they don't depend on the providers chosen.
