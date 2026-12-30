# Path selection, guards and circuit build timeouts

The `path` module picks the relays for each circuit, keeps the guard list,
learns how long circuits take to build, and keeps the vanguards-lite second
layer for onion-service circuits. Like the rest of the client, it is sans-I/O:
the caller passes the time, the directory and a `Drbg`, and stores the text the
module encodes.

The module transcribes these specifications, with Arti 0.49 as the reference
for every choice the specifications leave open:

| Part | Specification | Arti 0.49 reference |
| --- | --- | --- |
| Weighted selection (`weights.rs`, `select.rs`) | path-spec, "Choosing relays by bandwidth" and "Path restrictions" | `tor-netdir` weights, `tor-relay-selection` |
| Paths (`build.rs`) | path-spec, "Choosing a path"; proposal 333 | `tor-circmgr` path builders |
| Guards (`guard.rs`, `manager.rs`) | guard-spec | `tor-guardmgr` |
| Vanguards-lite (`vanguard.rs`) | proposal 333, vanguards-spec | `tor-guardmgr` vanguards |
| Timeouts (`cbt.rs`, `fixed.rs`) | path-spec, "Learning when to give up on circuit construction" | `tor-circmgr` `timeouts/pareto.rs` |
| State (`state.rs`) | none: the format is this client's | none |

## Draws and parity with Arti

All randomness comes from `Drbg`. The `random.rs` functions mirror the `rand`
0.10 algorithms that Arti calls: `choose`, `WeightedIndex`, uniform ranges and
the shuffle. Given the same bytes, this module makes the selection Arti makes. The fuzz targets wrap `Drbg` in a `rand_core`
adapter and compare picks byte for byte.

Arti draws guard sampling, the primary-guard choice, guard lifetimes, retry
delays and vanguard replenishment from the thread generator, so those cannot
match byte for byte. The `path_guard` target instead gives both managers the
same sample and compares every decision after it. To pick several relays in
one call, Arti runs Efraimidis-Spirakis over `f64` keys, which needs
floating-point logarithms, and `core` has none. This module draws one relay at
a time without replacement, with the same weights, and then shuffles. Both yield the same distribution, and the bench's
`select_n_distribution` case measures it against Arti's on a real consensus.

## Selection

Bandwidth weights follow Arti exactly. They come from the consensus
`bandwidth-weights` table by position and flag, with missing entries as 1 and
negative entries as 0. The `bwweightscale` divisor and a shift keep every
product within 64 bits.
Family exclusion uses family IDs when the consensus enables `use-family-ids`,
plus the /16 IPv4 and /32 IPv6 subnet rule, as Arti 0.49 does.

`Directory::has_enough_paths` answers Arti's `have_enough_paths`. For each of
the guard, middle and exit roles it takes the role-weighted fraction of relays
that have a microdescriptor. The product of the three must reach the
consensus's `min_paths_for_circs_pct`, 60 by default and clamped to 25 through
95. With no exits it uses the middle fraction for the exit role, as Arti does.
The fractions are 32-bit fixed point, so the test is exact integer arithmetic.

A selector marks the permitted relays in a bitmap instead of collecting
candidate pairs. One weighted pick then walks the bitmap twice. A many-relay
pick builds a Fenwick tree over the permitted weights, so each draw costs a
tree descent, not a pass over every relay.

## Circuit build timeouts

The estimate is Arti's Pareto fit. It takes `xm` from the top histogram modes
and the shape from the mean logarithm of each time over `xm`. The close and
abandon quantiles follow from both. Floating point is out, so `fixed.rs` works
in 64-bit binary fractions. A sum of logarithms is the logarithm of one
product, so the history is multiplied in exact pairs into a normalized
mantissa and a running exponent. Only that product and `xm` take a
logarithm. The
quantile ratios are computed when the parameters change.

When more than `cbtmaxtimeouts` (18) of the last `cbtrecentcount` (20)
builds time out, the history is cleared and builds use the fallback
until it fills again, as in Arti's `timeouts/pareto.rs`.

## Persistent state

Guard state is line-oriented text:

```text
anon-rpc-tor-guards 1
g <ed25519 hex> <rsa hex> <added_s> <confirmed_s|-> <unlisted_s|-> <a.b.c.d:port> <ipv6 hex:port|->
c <ed25519 hex> <rsa hex>
```

Sampled guards come first, in sample order; confirmed guards follow, in
confirmation order. Timeout state, in `build-times`, is `anon-rpc-tor-cbt 1`
and one `t <ms>` line per history entry, oldest first. Each entry is a whole
build, from `CREATE2` to the last hop. An older `circuit-timeouts` file held
the time of the last hop alone, and the client leaves it unread. A timeout
file that doesn't decode loads as an empty history and the client learns
again: it's a cache of measurements, so it never stops a start. A guard
file that doesn't decode stops bootstrap with `PersistentStateCorrupted`;
the native worker then moves the state aside once and starts again with
new guards, and the browser worker reads the file first and starts with
new guards when it doesn't decode. Both formats are canonical: lowercase
hex, no leading zeros, a final newline, and nothing else. A decoder refuses any
other text with a typed error, so `encode(decode(text))` returns `text` for
every accepted input. Arti keeps a sparse histogram and reloads it in random
order; this format keeps the ordered history, so a reload loses nothing.

## Bounds

| Name | Bounds |
| --- | --- |
| `RELAYS_MAX` | relays in a directory |
| `FAMILY_IDS_MAX` | family IDs per relay |
| `PORT_RANGES_MAX` | ranges per port policy |
| `PICK_MAX` | relays one call picks |
| `SAMPLE_MAX`, `PRIMARY_MAX` | sampled and primary guards |
| `L2_POOL_MAX` | vanguards-lite pool |
| `PENDING_MAX` | guard requests awaiting a report, an answer, or the caller draining their answers |
| `PARAMS_MAX` | consensus parameters read |
| `STATE_BYTES_MAX` | bytes of a state file |
| `TIME_HISTORY_LEN` | circuit times kept |

## Where this client differs from Arti

It refuses inputs Arti accepts:

- A directory with duplicate RSA or Ed25519 identities, or a port policy whose
  ranges are unsorted or overlap.
- More weight pairs, parameters or family IDs than the bounds allow.
- A guard sample, primary list, vanguard pool or pending-request list past its
  bound.
- State text that is not canonical, a confirmed guard missing from the sample,
  a confirmed guard listed twice, or overlapping guard identities.

It answers differently by design:

- Timeouts are whole milliseconds from fixed-point arithmetic. They equal
  the timeouts of Arti, except where its `f64` result sits within float noise
  of a millisecond boundary.
- Where Arti panics on a timeout too large for a `Duration`, this client
  saturates.
- `xm` is computed exactly where Arti's `u32` product can wrap.
- Wall time is whole seconds.
- Rejection-sampling loops stop after `REJECTIONS_MAX` (64) draws and fail
  with the `Internal` kind; the bias this allows has negligible probability.

It leaves out these parts of Arti:

- Bridges, pluggable transports, guard filters and the restricted sample.
- Fallback directories: `select_guard` returns `NeedFallback` instead.
- Clock-skew tracking and full vanguards.
- Persisting the vanguards-lite pool, and the JSON state migration.

## Checks

- `fuzz/fuzz_targets/path_select.rs`: weights, single picks, exit and
  onion-service paths, retry delays, randomized times and vanguard lifetimes,
  byte for byte against Arti, plus properties of many-relay picks.
- `fuzz/tests/real_consensus.rs`, `enough_paths_agree_with_arti`: the
  usable-path verdict against Arti's `PartialNetDir::have_enough_paths` on
  real consensuses with exits and other relays kept at separate rates.
- `fuzz/fuzz_targets/path_guard.rs`: guard picks, usability answers and the
  confirmed order against Arti's `GuardMgr` on a mock runtime.
- `fuzz/fuzz_targets/path_cbt.rs`: timeouts and learning state against
  `path_cbt_oracle.rs`, a copy of Arti's `timeouts/pareto.rs` logic. That
  module is private to `tor-circmgr`, so the target carries the copy.
- `fuzz/fuzz_targets/path_state.rs`: neither decoder panics, and each
  re-encodes what it accepts to the same bytes.
- `tests/path_kat.rs`: timeouts for fixed histories, computed independently in
  decimal arithmetic, and the state formats with their refusals.
- `fuzz/bench/path_bench.rs`: time, allocations and peak heap against Arti on
  a consensus and its microdescriptors, and the distribution comparison. The
  `enough_paths` case times the usable-path check against Arti's
  `PartialNetDir::have_enough_paths`.
