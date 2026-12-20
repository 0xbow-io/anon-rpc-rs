#!/bin/bash
# usage: sweep.sh OUT BENCH_DIR BIN "CRATES" "ARGS" [REPS] [LEVELS]
#
# Builds the bench workspace at BENCH_DIR with the root release profile and
# the named CRATES at each of LEVELS (default "z s 2 3"), then runs bin BIN
# with ARGS under /usr/bin/time -l, REPS times per level. Results go to
# OUT/<BIN>.txt and binaries to OUT/bin.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
out=$1; dir=$2; bin=$3; crates=$4; args=$5; reps=${6:-3}; levels=${7:-"z s 2 3"}
mkdir -p "$out/bin"
results=$out/$bin.txt
: > "$results"
base=()
while IFS= read -r flag; do base+=(--config "$flag"); done < <(python3 "$here/shipped_profile.py")
for level in $levels; do
  case $level in z|s) value="\"$level\"" ;; *) value=$level ;; esac
  flags=("${base[@]}")
  for crate in $crates; do flags+=(--config "profile.release.package.$crate.opt-level=$value"); done
  (cd "$dir" && cargo build --release --locked "${flags[@]}" > "$out/build-$bin-$level.log" 2>&1)
  mkdir -p "$out/bin/$bin-$level"
  cp "$dir/target/release/$bin" "$out/bin/$bin-$level/$bin"
  for sibling in "$dir"/target/release/*; do
    [ -f "$sibling" ] && [ -x "$sibling" ] && cp "$sibling" "$out/bin/$bin-$level/" 2>/dev/null || true
  done
  symbols=$(for crate in $crates; do printf '%s ' "${crate//-/_}"; done)
  # shellcheck disable=SC2086
  python3 "$here/crate_sizes.py" "$out/bin/$bin-$level/$bin" $symbols | sed "s/^/size $level /" >> "$results"
  for rep in $(seq "$reps"); do
    echo "run $level $rep load $(sysctl -n vm.loadavg)" >> "$results"
    # shellcheck disable=SC2086
    (cd "$dir" && /usr/bin/time -l "$out/bin/$bin-$level/$bin" $args) >> "$results" 2>&1
  done
done
