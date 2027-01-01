# anon-rpc-nym-native

`anon-rpc-nym-native` runs the first-party sans-I/O Nym client, [`anon-rpc-nym`](../anon-rpc-nym/), on the poll loop. It's the native Nym seam behind `AnonRpcWorker::nym` in `anon-rpc`. The crate depends only on first-party crates.

## Use it

Start a client on a poll-loop `Net`, bootstrap it, and open streams:

```rust,ignore
let net: Arc<dyn Net> = Arc::new(Runtime::start(config)?);
let nym = Nym::start(net, tls, Config::default(), Dirs::platform()?)?;
nym.bootstrap().await?;
let stream = nym.connect("public-eth.nownodes.io", 443).await?;
```

The handle has these methods:

| Method | What it does |
| --- | --- |
| `Nym::start(net, tls, config, dirs)` | Spawns the client with the signed directory and file storage under `dirs`. |
| `Nym::start_with(..., directory)` | The same with a `Directory` that you give it. The simulation uses this. |
| `isolated()` | A handle with a new isolation key. Its streams use a tunnel of their own: another identity, exit and gateway session. |
| `bootstrap()` | Resolves when the key's exit has forwarded a packet, or with the failure that stopped it. |
| `boot_waiting()` | The failure that a boot is retrying after, or `None`. |
| `connect(host, port)` | A `NymStream`, a poll-loop `ByteStream`, to `host:port`. |
| `events()` | Progress text, `Ready`, and `Blocked` with its failure. |
| `close()` | Closes every tunnel, stores the choices, and ends the client. Dropping every handle does the same. |
| `ended()` | Whether the client has ended. |

## How the client works

One task, `Client`, owns the directory, the stored choices and a table of tunnels, one for each isolation key. Each tunnel is a task that owns its gateway socket, the sans-I/O core, a userspace TCP/IP stack from [`tcpip`](../../libs/tcpip/), its streams and its names. They exchange messages through bounded `channel` mailboxes and share nothing.

- **Boot.** The client checks the directory, dials the install's gateway, and asks an exit for an address. Some exits accept a client and then forward nothing, so a tunnel is ready only when a DNS answer has come back through the exit. The query asks for the host that the first request wants, so the boot and the first lookup are one round trip.
- **Expired directory.** A stored directory that expired within `AGED_S_MAX` still gives the address and the key of the install's gateway. The client opens the gateway link with it while the next directory downloads, and sends no packet until that directory is checked.
- **Slow directory pages.** When a directory request gets no answer within `DIRECTORY_AGAIN_MS`, the client asks for the same page again, up to `DIRECTORY_AGAIN_MAX` times in one download.
- **Gateways.** The client sends its proof and its bandwidth claim as soon as the gateway has proved its key, and sends packets right behind them. A dial that takes longer than `DIAL_HEDGE_MS` gets a second attempt beside it, and both end at `DIAL_MS_MAX`. During the boot, another gateway replaces one that answers neither attempt of a dial, that refuses two dials, that hangs up `REDIALS_MAX` times without delivering a packet, or that delivers almost nothing for `GATEWAY_PROOF_MS`.
- **Exits.** An exit that forwards nothing within 1.5 to 12 seconds is replaced, up to `EXITS_TRIED_MAX` in one boot. The client avoids it for an hour, also after a restart, unless no other exit is left. The wait doubles with each exit from the third on, because several silent exits in a row point to a slow link. It starts at half as long again as the exit took to answer the connect request, and it runs past 1.5 seconds while few acknowledgements arrive, so a slow mixnet doesn't cost an exit its place.
- **Names.** Lookups go through the tunnel as plain DNS to 1.1.1.1, then 8.8.8.8 when no answer comes within 1.1 seconds. An answer counts only when its source address, id and question match. The exit can read a lookup, and it sees the same host name in the TLS handshake that follows. TLS to the destination rejects a forged address.
- **Clients.** At `clients_max` tunnels, a new key closes the one that has been idle longest. A request waits up to `LIMIT_WAIT_MS` for one to become idle, and then fails with `ClientLimit`. After a wait of `TURN_MS`, the tunnel in use for longest takes no new request for up to `TURN_DRAIN_MS_MAX`, so that it becomes idle and its place goes to the key that waits. A tunnel is idle when it has no lookup, no request that has yet to open its stream, and each of its streams rests, which means that the app keeps the stream and has written nothing since `ByteStream::rest`. A tunnel closes after `IDLE_CLOSE_MS` of idle time, and its resting streams end with `NetError::Unsent`, which tells the caller that nothing written since `rest` was sent.
- **Spare tunnel.** After two keys have started, the client keeps one booted tunnel that no key has used, as long as the last key started within `SPARE_DEMAND_MS`. The next new key takes it and skips the boot. At `clients_max` tunnels, the spare replaces the tunnel that served the fewest calls, once that tunnel has been idle for `SPARE_IDLE_MS`. The spare sends cover traffic like any other tunnel, and it closes after `IDLE_CLOSE_MS` when no key takes it. With `clients_max` at 1, the client keeps no spare.
- **Storage.** `nym-choices` in the state directory holds the gateway and the exits to avoid, and `nym-directory` in the cache directory holds the checked directory. The client's identity is new for every tunnel and is never stored. A damaged file is dropped.

`bounds.rs` gives every limit.

## Checks

To run the seeded simulation, use the following command. Every canary in `anon_rpc_nym_native::sim::CANARIES` must fail its scenario:

```sh
cargo test --release -p anon-rpc-nym-native --features sim --test sim -- --nocapture
```

The live check runs through the worker, against the Nym mixnet and public RPC providers:

```sh
cargo test --release -p anon-rpc --test live nym -- --ignored --nocapture
```
