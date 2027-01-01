# anon-rpc-nox-sim

A seeded model of the Nox demo network for the first-party client: members,
the seed API and two registry providers that can lie, entries with reply
stores and long-poll claims, mixes, `tunnel_v1` exits and an upstream server.
Every packet is a real Sphinx packet that each modeled node peels with its own
key, so the model checks the client's bytes, not a mock of them.

`run::run(seed)` draws a directory case and a traffic scenario from the seed
and judges the result. Directory cases: honest, dishonest seed, providers
that disagree, one provider down with the snapshot unchanged or changed, both
down, a stale seed, a seed from the future, a wrong count, and a seed that asks
for more proof of work than `DIFFICULTY_MAX`. Scenarios:
clean, lossy (drops, duplicates and reordering), a dead entry, a dead mix, an
exit that dies midway, refused opens, time in the background, two isolation
keys, a starving exit, and every entry down. Bytes must arrive exactly; two
keys must never share a route, reply block or tunnel.

## Checks

| Check | Command |
| --- | --- |
| Every seed passes and replays | `cargo test -p anon-rpc-nox-sim --release --test seeds` |
| One canary | `SIM_CANARY=<name> cargo test -p anon-rpc-nox-sim --release --test seeds -- every_canary` |

`every_canary_fails_a_seed` arms each canary in `anon_rpc_nox::sim::CANARIES`
and requires a seed that fails. The canaries in
`anon_rpc_nox::sim::DRIVER_CANARIES` need the native driver's timeline, so the
`anon-rpc-nox-native` simulation catches them.

The model also lets a test change the network while it runs:
`World::replace` swaps a member, `members::rekey` gives one a new key, and
`directory::fetch_at` builds the directory for a given time.
