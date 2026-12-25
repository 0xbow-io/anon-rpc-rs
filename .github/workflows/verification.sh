#!/usr/bin/env bash
# The commands of verification.yml, one entry at a time, from the repository root, so that a run
# on a laptop and a run on a runner do the same thing:
#
#   verification.sh replay <fuzz workspace>   the committed corpus and the seeded replays
#   verification.sh loom <workspace>          a loom model check, its formatting and its lints
#   verification.sh miri <entry>              a crate's tests under Miri
#   verification.sh kani <entry>              one crate's Kani harnesses
#   verification.sh lean <group>              every lean/check.sh under a directory
#   verification.sh fuzz <fuzz workspace> <seconds>
#                                             libFuzzer on each target for that long, from its corpus
#   verification.sh timing <example>          a dudect timing program
#   verification.sh listing <library>         the branches and selects in a library's release code
#
# An unknown entry exits with 2.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"

readonly MIRI_TOOLCHAIN=${MIRI_TOOLCHAIN:-nightly-2026-09-17}

unknown() {
  echo "verification.sh: no $1 entry '$2'" >&2
  exit 2
}

run() {
  echo "+ $*"
  "$@"
}

example() {
  local workspace=$1 name=$2
  shift 2
  run cargo run --release --locked --manifest-path "$workspace/Cargo.toml" --example "$name" "$@"
}

fuzz_targets() {
  awk '/^\[\[bin\]\]/ { if (n != "") print n, p; b = 1; n = ""; p = ""; next }
    /^\[/ { if (b && n != "") print n, p; b = 0; n = ""; p = "" }
    b && /^name *=/ { gsub(/"/, "", $3); n = $3 }
    b && /^path *=/ { gsub(/"/, "", $3); p = $3 }
    END { if (b && n != "") print n, p }' "$1/Cargo.toml"
}

# Runs every target of a cargo-fuzz workspace that has a fuzz_target! for `-max_total_time` seconds,
# or over its committed corpus once when the time is 0. A crash leaves its input in
# target/fuzz-artifacts/<workspace>/<target>/ and fails the entry.
libfuzzer() {
  local workspace=$1 seconds=$2 target source corpus artifacts
  local -a seeds limit
  while read -r target source; do
    [[ -n "$target" ]] || continue
    if ! grep -q 'fuzz_target!' "$workspace/${source:-fuzz_targets/$target.rs}"; then
      echo "skipped $target: no fuzz_target!"
      continue
    fi
    seeds=()
    [[ -d "$workspace/corpus/$target" ]] && seeds=("$workspace/corpus/$target")
    if [[ "$seconds" == 0 ]]; then
      [[ ${#seeds[@]} -gt 0 ]] || { echo "skipped $target: no committed corpus"; continue; }
      limit=(-runs=0)
    else
      limit=(-max_total_time="$seconds")
    fi
    corpus=$(mktemp -d)
    artifacts="target/fuzz-artifacts/$workspace/$target"
    mkdir -p "$artifacts"
    RUSTC_BOOTSTRAP=1 run cargo fuzz run --fuzz-dir "$workspace" "$target" "$corpus" ${seeds[@]+"${seeds[@]}"} -- \
      "${limit[@]}" -rss_limit_mb=4096 -print_final_stats=1 -artifact_prefix="$artifacts/" < /dev/null
    rm -rf "$corpus"
  done < <(fuzz_targets "$workspace")
}

replay() {
  local w=$1
  case $w in
    crates/anon-rpc-specifier/fuzz | crates/anon-rpc-wire/fuzz | libs/http-url/fuzz | libs/http1/fuzz)
      example "$w" replay ;;
    crates/anon-rpc-tor/fuzz | crates/anon-rpc-tor-wasm/fuzz | libs/sha1/fuzz)
      libfuzzer "$w" 0 ;;
    libs/aead/fuzz)
      for features in "" --no-default-features; do
        example "$w" replay $features -- --seed 1 --digest e7df716d2a96ba61
        example "$w" replay $features -- --seed 2 --digest e28d4648493625ca
      done ;;
    libs/ct/fuzz)
      for features in "" --no-default-features; do
        example "$w" replay $features -- --seed 1 --digest 76cb0ca2a44f501d
        example "$w" replay $features -- --seed 2 --digest 2a2e3a47d9b8ef28
      done ;;
    libs/ecc/fuzz)
      example "$w" replay -- --seed 1 --inputs 2000 --digest 03a21531bcd48007
      example "$w" curves -- --curve p256 --seed 1 --inputs 2000 --digest f766bc694927da3c
      example "$w" faults --features sim ;;
    libs/host-glue/fuzz)
      example "$w" replay -- --seed 1 --digest 3f1fa02c1cce5b3e
      example "$w" replay -- --seed 2 --digest 0ce0a296d46ce0ad ;;
    libs/http2/fuzz)
      example "$w" replay
      example "$w" replay -- 2 100000 ;;
    libs/inflate/fuzz)
      example "$w" replay -- --seed 1 --inputs 1000000
      example "$w" checksums -- --seed 1 --inputs 100000 ;;
    libs/json/fuzz)
      example "$w" replay -- --seed 1 --digest cf77fa20b51a6995
      example "$w" replay -- --seed 2 --digest f23fcb92ccf431fc ;;
    libs/keccak/fuzz)
      example "$w" replay -- --seed 1
      example "$w" replay -- --seed 2 ;;
    libs/ml-dsa/fuzz)
      for features in "" --no-default-features; do
        example "$w" replay $features -- --seed 1 --digest b6b1a54b2a2c8df2
        example "$w" replay $features -- --seed 2 --digest e5273c5b5e8b7806
      done ;;
    libs/os-entropy/fuzz)
      example "$w" replay -- --seed 1 --digest a4e5518d69032f24
      example "$w" replay -- --seed 2 --digest db3fbe6f66a90dc8 ;;
    libs/rsa/fuzz)
      for features in "" --no-default-features; do
        example "$w" replay $features -- --seed 1 --digest 77535481658f0c93
        example "$w" replay $features -- --seed 2 --digest 8cd14dde6794f250
      done ;;
    libs/sha2/fuzz)
      for features in "" --no-default-features; do
        example "$w" replay $features -- --seed 1 --digest e5dd1a49cb037939
        example "$w" replay $features -- --seed 2 --digest eff2650da09054d9
      done ;;
    libs/tls/fuzz)
      example "$w" replay -- --seed 1 --digest 191dd6cda551b392
      example "$w" replay -- --seed 2 --digest 8171fdec8d427036
      (cd "$w" && run cargo run --release --locked --example replay_link12)
      (cd "$w" && run cargo run --release --locked --example replay_link12 -- --target web) ;;
    libs/x509/fuzz)
      example "$w" replay -- --seed 1 --inputs 2000 --digest 28e4c2529d2230b9
      example "$w" replay -- --seed 2 --inputs 2000 --digest 9401d6a2a2215551 ;;
    libs/xwing-mlkem/fuzz)
      example "$w" replay -- --seed 1 --digest a109267b33ac70b7
      example "$w" replay --no-default-features -- --seed 1 --digest a109267b33ac70b7 ;;
    libs/zstd-decoder/fuzz)
      example "$w" replay -- --seed 1 --inputs 20000 --digest 3fc56021ca854510
      example "$w" replay -- --seed 2 --inputs 20000 --digest a0b9528a50916731 ;;
    *) unknown replay "$w" ;;
  esac
}

loom() {
  local w=$1 scope
  case $w in
    libs/channel/loom | libs/poll-loop/loom) scope=(--lib) ;;
    crates/anon-rpc-wire/loom) scope=() ;;
    *) unknown loom "$w" ;;
  esac
  run cargo fmt --manifest-path "$w/Cargo.toml" --check
  run cargo clippy --manifest-path "$w/Cargo.toml" --all-targets --locked -- -D warnings
  (cd "$w" && RUSTFLAGS="--cfg loom" run cargo test --release --locked ${scope[@]+"${scope[@]}"})
}

miri() {
  case $1 in
    channel) run cargo "+$MIRI_TOOLCHAIN" miri test -p channel ;;
    inflate-decoder) run cargo "+$MIRI_TOOLCHAIN" miri test -p inflate-decoder ;;
    inflate-decoder-portable)
      RUSTFLAGS="--cfg inflate_portable" run cargo "+$MIRI_TOOLCHAIN" miri test -p inflate-decoder ;;
    *) unknown miri "$1" ;;
  esac
}

kani() {
  local scratch
  case $1 in
    rsa-bench-meter-alone)
      scratch=$(mktemp -d)
      cp -R libs/rsa/crates/rsa-bench-meter "$scratch/rsameter"
      printf '\n[workspace]\n' >> "$scratch/rsameter/Cargo.toml"
      (cd "$scratch/rsameter" && run cargo kani) ;;
    provisional-aes-gcm | ct-choice | ct-wipe | provisional-chacha20-poly1305 | sha2-hmac | ct-hex | \
      ecc-field | provisional-json | keccak-kmac | inflate-decoder | sha1-digest | zstd-decoder | \
      channel | poll-loop | provisional-os-entropy | http1 | anon-rpc-c-abi | provisional-node-api | \
      provisional-wasm-abi)
      run cargo kani -p "$1" ;;
    aead-bench) run cargo kani --manifest-path libs/aead/bench/Cargo.toml -p "$1" ;;
    ct-bench) run cargo kani --manifest-path libs/ct/bench/Cargo.toml -p "$1" ;;
    ecc-bench) run cargo kani --manifest-path libs/ecc/bench/Cargo.toml -p "$1" ;;
    host-glue-bench) run cargo kani --manifest-path libs/host-glue/bench/Cargo.toml -p "$1" ;;
    host-glue-fuzz) run cargo kani --manifest-path libs/host-glue/fuzz/Cargo.toml -p "$1" ;;
    inflate-decoder-bench) run cargo kani --manifest-path libs/inflate/bench/Cargo.toml -p "$1" ;;
    keccak-kmac-compare) run cargo kani --manifest-path libs/keccak/compare/Cargo.toml -p "$1" ;;
    keccak-kmac-bench)
      run cargo kani --manifest-path libs/keccak/crates/keccak-kmac-bench/Cargo.toml -p "$1" ;;
    ml-dsa-verify-bench) run cargo kani --manifest-path libs/ml-dsa/bench/Cargo.toml -p "$1" ;;
    rsa-bench-meter) run cargo kani --manifest-path libs/rsa/bench/Cargo.toml -p "$1" ;;
    sha2-hmac-bench)
      run cargo kani --manifest-path libs/sha2/crates/sha2-hmac-bench/Cargo.toml -p "$1" ;;
    tls-client-bench) run cargo kani --manifest-path libs/tls/bench/Cargo.toml -p "$1" ;;
    tls-client-fuzz) run cargo kani --manifest-path libs/tls/fuzz/Cargo.toml -p "$1" ;;
    x509-verify-bench) run cargo kani --manifest-path libs/x509/bench/Cargo.toml -p "$1" ;;
    zstd-decoder-bench) run cargo kani --manifest-path libs/zstd-decoder/bench/Cargo.toml -p "$1" ;;
    anon-rpc-tor-bench) run cargo kani --manifest-path crates/anon-rpc-tor/bench/Cargo.toml -p "$1" ;;
    anon-rpc-tor-sim-bench)
      run cargo kani --manifest-path crates/anon-rpc-tor-sim/bench/Cargo.toml -p "$1" ;;
    tls-stream-bench) run cargo kani --manifest-path libs/tls-stream/bench/Cargo.toml -p "$1" ;;
    anon-rpc-tor-fuzz-path-bench)
      run cargo kani --manifest-path crates/anon-rpc-tor/fuzz/Cargo.toml -p anon-rpc-tor-fuzz \
        --bin path_bench ;;
    *) unknown kani "$1" ;;
  esac
}

lean() {
  local group=$1 check found=0
  [[ "$group" == lean || "$group" == crates/* || "$group" == libs/* ]] || unknown lean "$group"
  while read -r check; do
    found=1
    run bash "$check"
  done < <(git ls-files "$group/*check.sh" | grep -E '(^|/)lean/' | sort)
  [[ $found == 1 ]] || unknown lean "$group"
}

timing() {
  case $1 in
    tor_dudect) run cargo run --release --locked -p anon-rpc-tor --example "$1" ;;
    sha2_hmac_dudect) run cargo run --release --locked -p sha2-hmac --example "$1" ;;
    hkdf_dudect) run cargo run --release --locked -p provisional-hkdf --example "$1" ;;
    keccak_kmac_dudect) run cargo run --release --locked -p keccak-kmac --example "$1" ;;
    aead_ciphers_dudect) run cargo run --release --locked -p aead-ciphers --example "$1" ;;
    mlkem_dudect) run cargo run --release --locked -p provisional-ml-kem --example "$1" ;;
    ct_hex_dudect) run cargo run --release --locked -p ct-hex --example "$1" ;;
    ct_choice_dudect) run cargo run --release --locked -p ct-choice --example "$1" ;;
    ecc_p384_dudect) run cargo run --release --locked -p ecc-p384 --example "$1" ;;
    ecc_k256_dudect) run cargo run --release --locked -p ecc-k256 --example "$1" ;;
    ecc_25519_dudect) run cargo run --release --locked -p ecc-25519 --example "$1" ;;
    ecc_p256_dudect) run cargo run --release --locked -p ecc-p256 --example "$1" ;;
    *) unknown timing "$1" ;;
  esac
}

listing() {
  case $1 in
    aead | ct | ecc | keccak | sha2) (cd "libs/$1" && run sh scripts/ct_asm.sh) ;;
    xwing-mlkem) (cd libs/xwing-mlkem && run sh scripts/mlkem_ct_asm.sh) ;;
    *) unknown listing "$1" ;;
  esac
}

[[ $# -ge 2 ]] || { sed -n '2,15p' "$0" >&2; exit 2; }
case $1 in
  replay) replay "$2" ;;
  loom) loom "$2" ;;
  miri) miri "$2" ;;
  kani) kani "$2" ;;
  lean) lean "$2" ;;
  fuzz) libfuzzer "$2" "${3:?seconds}" ;;
  timing) timing "$2" ;;
  listing) listing "$2" ;;
  *) unknown suite "$1" ;;
esac
