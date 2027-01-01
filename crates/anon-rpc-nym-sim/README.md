# anon-rpc-nym-sim

The deterministic simulator for [`anon-rpc-nym`](../anon-rpc-nym/). It runs the client against a model of the Nym mixnet: gateways, mix nodes that peel real Sphinx packets, and exits with a TCP server and a DNS resolver behind them. A seed fixes every random choice and every delay, so a failing seed replays exactly.

`Faults` loses, duplicates, reorders and delays packets, and `Manner` makes an exit misbehave: it accepts a client and forwards nothing, never answers, refuses, asks for reply blocks as a stranger, loses a lookup, or forges a DNS answer. The seeds also rotate keys, exhaust reply blocks and leave the client idle.

To run the seeds, use the following command:

```sh
cargo test --release -p anon-rpc-nym-sim --test seeds -- --nocapture
```

Each name in `anon_rpc_nym::sim::CANARIES` is a bug that the `sim` feature can switch on. The test fails if any of them goes unnoticed. The driver's simulation in [`anon-rpc-nym-native`](../anon-rpc-nym-native/) uses the same model.
