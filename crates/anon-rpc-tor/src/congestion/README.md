# Congestion and flow control

The `congestion` module holds the client side of Tor's circuit and stream flow control as plain state machines. The circuit and stream layers call them on each event and act on what they return. The caller supplies the time: every call that depends on time takes `now_us`, the caller's monotonic time in microseconds.

It follows torspec's [congestion control](https://spec.torproject.org/tor-spec/congestion-control.html) and [flow control](https://spec.torproject.org/tor-spec/flow-control.html) pages, which carry proposals 324, 289, and 344. Arti 0.49 (`tor-proto`, `tor-cell`, `tor-netdir`, and `tor-circmgr`) is the reference wherever the spec leaves a choice open. The fuzz targets compare this module against a copy of Arti's code.

## Parts

The module has these parts:

- `params`: the consensus parameters. `NetParams::from_pairs` takes the name and value pairs of the consensus `params` line, clamps each value to Arti's bounds, and keeps the last value of a repeated name. `CircuitParams::new` derives an exit or onion circuit's settings from them, picking Vegas when `cc_alg` is 2 and the fixed window otherwise, as Arti's `tor-circmgr` does.
- `negotiate`: the ntor v3 extensions. `request_message` writes the client's message (a `CcRequest` when congestion control is on, an empty list when it's off). `accept_reply` reads the relay's reply and takes its `CcResponse` increment when that value is within one of the consensus `cc_sendme_inc`.
- `CongestionControl`: one circuit hop. It runs the fixed window (1000 cells, SENDME every 100) or Vegas, with the round-trip estimator in `rtt` and the queue of SENDME tags in `sendme`.
- `flow::StreamFlow`: one stream. Without congestion control it runs the stream window (500 cells, SENDME every 50). With congestion control it runs XON and XOFF, with the side-channel checks Arti applies to a client and the rate limit from the relay's XON.
- `bucket::TokenBucket`: the byte-rate limit for a stream, with Arti's refill arithmetic in microseconds.

## Drive a circuit hop

Call `CongestionControl` from the circuit layer as follows:

1. Before sending a DATA cell, check `can_send`.
2. After encrypting the cell, call `data_sent` with the cell's SENDME tag from `ClientCrypt::encrypt` and the send time. It returns `true` when it kept the tag, because the relay acknowledges that cell with a SENDME.
3. For each DATA cell that arrives on the hop, call `data_received`. When it returns `true`, send a circuit SENDME v1 that carries the arriving cell's tag: 20 bytes from a tor1 hop, 16 from a CGO hop. The window counts that SENDME as sent.
4. For each circuit SENDME that arrives, call `sendme_received` with its message body, the channel's state in `Signals`, and the arrival time. An error is a protocol violation, so close the circuit.

`uses_stream_sendme` tells the stream layer which kind of stream flow control the circuit's streams run.

## Drive a stream

Call `StreamFlow` from the stream layer as follows:

1. Before writing application bytes into a DATA cell, call `admit` with the time and the byte count. It grants some bytes, gives the time to try again, or blocks until the relay changes the rate.
2. Before sending a DATA cell, check `can_send_data`, then call `data_sent` with the payload length.
3. When the application reads a DATA cell from the stream's queue, call `data_received`. When it returns `true`, send a stream SENDME. Arti counts the stream window when the application reads a cell, not when the cell arrives, and so does this module.
4. Pass each arriving stream SENDME, XON, and XOFF to `sendme_received`, `xon_received`, or `xoff_received`. An error is a protocol violation.
5. When the stream's queue grows, call `maybe_xoff` with its length and send any XOFF it returns. While `drain_rate_wanted` is `true`, call `drain_rate` with the rate the queue drained at once it empties, and send any XON it returns.

A rate from XON or XOFF takes effect at the next `admit`, because Arti's stream writer applies a new rate when it next writes. If an `admit` call is blocked, call it again after the XON arrives.

## Choices where Arti and the spec differ

This module follows Arti in these places:

- Vegas ends its update without the spec's final clamps of `cwnd` to `cc_cwnd_min` and `cc_cwnd_max`. The increase and decrease steps still stay within those bounds.
- A reply with an extension other than `CcResponse` is refused. The spec tells the client to ignore unknown fields, but Arti refuses them.
- A circuit SENDME must carry a tag. Arti refuses one without, because it doesn't support the relay versions that omit the tag.
- The side-channel limits use Arti's cell sizes. The client refuses an XOFF until it has sent half of `min(cc_xoff_client, cc_xoff_exit)` cells of 488 bytes. It refuses an advisory XON, one that doesn't follow an XOFF, until it has sent the smaller of that amount and half of `cc_xon_rate` cells of 498 bytes. It also refuses an XOFF that arrives more often than once per its amount of data sent, and an advisory XON that arrives more often than once per half of `cc_xon_rate` cells.

## Divergences from Arti

This module refuses some inputs that Arti accepts:

- A reply that repeats `CcResponse`. Arti checks and applies each one in turn, so the last one wins, while the spec tells the client to use the first. The module refuses the reply rather than pick one.
- A send when 16384 SENDME tags are already waiting. Arti's queue has no bound. `can_send` returns `false` at the bound, and `data_sent` returns `ExpectedSendmesFull`.
- A consensus `params` line with more than 1024 entries, which `from_pairs` refuses with `TooManyParams`.

Arti's window and Vegas arithmetic uses 32-bit integers that overflow on extreme consensus values or long-running counters. This module widens or saturates the same expressions, so it agrees with Arti wherever Arti doesn't overflow. In Vegas's steady-state step, `bdp + cc_vegas_delta - cc_cwnd_inc` can fall below zero. Arti wraps that value, and the module sets the window to `cc_cwnd_min` instead.

Some refusals name a different reason than Arti does. A SENDME tag that isn't 16 or 20 bytes long is a decoding error in Arti and a tag mismatch here. In a window-mode stream, Arti's `maybe_send_xon` and `maybe_send_xoff` return an internal error, while `maybe_xoff` and `drain_rate` return nothing to send.

## Checks

The known-answer tests in `tests/congestion_kat.rs` drive the public API through vectors in `tests/vectors/congestion_*.txt`. Each vector file names the Arti or C tor test it comes from.

Three fuzz targets in `fuzz/` compare this module with a copy of Arti's code in `fuzz/oracle/`:

- `congestion` builds a circuit from random consensus parameters and an optional negotiated increment, then runs sends, arrivals, SENDMEs with right, wrong, missing, and malformed tags, channel signals, and clock steps. After each step it compares the window, Vegas state, in-flight count, fullness, round-trip estimates, and every decision and refusal.
- `congestion_negotiate` compares the request message and the outcome of `accept_reply` for random replies.
- `congestion_flow` runs stream sends, SENDMEs, XON and XOFF messages, XON and XOFF decisions, and rate-limited writes, and compares each result with Arti's stream flow control and its rate-limited writer.

An input that makes Arti's copy panic on integer overflow proves nothing about this module, so the targets stop comparing at that point.

## Benchmark

The `congestion` benchmark in the fuzz workspace times this module and the copy of Arti's code on the same inputs: fixed-window and Vegas sends with their SENDMEs, cell arrivals, round-trip samples, the consensus `params` line from `tests/vectors/congestion_params.txt` turned into circuit settings, and token bucket writes. It reports nanoseconds and allocations per operation for each side. To run it, run this command in `crates/anon-rpc-tor/fuzz`:

```sh
cargo bench --bench congestion
```
