#!/bin/sh
# Lists, per target, the conditional branches and selects that release codegen
# emits for every public operation of ct-choice, every constant-time
# operation of ct-hex and every operation of ct-base64, and the stores that
# ct-wipe's wipes keep where nothing reads the memory after them.
#
# Usage: scripts/ct_asm.sh [--wipes] [target...]; by default every target below.
# `--wipes` reads only ct-wipe's probes and fails when a wipe lost its stores.
#
# Every operation of both crates is `#[inline]`, so the libraries emit no code
# of their own. Each crate's `<crate>_asm_probes` example holds one non-inlined
# function per operation, named `probe_*`, and the script reads those.
#
# For ct-choice, each conditional branch is classified by its target:
# backward (an earlier label, a loop's back edge) or forward. On WebAssembly,
# whose branches are structured, a `br_if` to an enclosing `loop` is backward
# and one to a `block`, or an `if`, is forward. Every probe must show no
# forward branch but an assertion's panic edge (`from_bit`, `from_mask`) and
# the length test of a slice comparison, whose lengths are public.
#
# LLVM merges functions whose code is identical, so a probe can compile to
# another's code and leave no symbol of its own: the unsigned comparisons
# share the signed ones', for one. The script lists each probe it can't find
# after the others; its code is one of the listed functions.
#
# ct-hex's constant-time loops are too long for LLVM to inline into every
# caller, so the script also reads the crate's own functions whose names start
# with `ct_`. Their forward branches are the loops' length tests and the
# panics of their assertions and slice bounds, all on public lengths; their
# selects pick the encoder's case. Neither depends on a digit or a byte.
#
# ct-base64's encode and decode are not inlined into every caller either, so
# the script also reads the crate's own functions, and `encode_whole` and
# `decode_whole`, which are never inlined, from the library's own assembly.
# Their forward branches are length tests, the padding tests of a padded
# decode, the final validity test of a decode, and panics on public lengths;
# none depends on a symbol's value before the decode has finished with every
# symbol.
#
# For ct-wipe, each probe prints its store instructions and its calls to
# `memset` or `bzero`. `probe_control_X` does the work of `probe_wipe_X` with
# no clearing store left, so a wipe that lost its own compiles to the
# control's code. The script fails when a wipe has neither more stores nor more
# calls than its control, or when either has no function.
#
# The branches and selects have no verdict here: the reader judges them.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
wipes_only=
if [ "${1:-}" = --wipes ]; then
  wipes_only=1
  shift
fi
root=$(cd "$here/../../.." && pwd)
out="$root/target/ct-ct-asm"

# Prints each probe of an assembly file with its branch and select counts.
choice_scan='  function flush() {
    if (fn != "") {
      name = fn; sub(/17h[0-9a-f]+E:?$/, "", name); sub(/:$/, "", name)
      if (name ~ /probe_/) sub(/^.*probe_/, "probe_", name)
      else sub(/^.*[0-9]/, "", name)
      printf "%s: %s: %d backward, %d forward, %d select%s\n", t, name, back, fwd, sels, lines
    }
    fn = ""; lines = ""; back = 0; fwd = 0; sels = 0; depth = 0; delete seen; delete nest
  }
  /^[_$.A-Za-z0-9]+:$/ && !/^(L|\.L|\$)/ {
    flush()
    if ($0 ~ fns) fn = $0
    next
  }
  fn == "" { next }
  /^[.$A-Za-z0-9_]+:/ { label = $0; sub(/:.*/, "", label); seen[label] = 1; next }
  /^[[:space:]]+(loop|block)([[:space:]]|$)/ { nest[++depth] = $1; next }
  /^[[:space:]]+if([[:space:]]|$)/ { nest[++depth] = "if"; fwd++; lines = lines "\n    forward: " $0; next }
  /^[[:space:]]+end_(loop|block|if)([[:space:]]|$)/ { depth--; next }
  /^[[:space:]]+(br_if|br_table)([[:space:]]|$)/ {
    if ($1 == "br_if" && nest[depth - $2] == "loop") back++
    else { fwd++; lines = lines "\n    forward: " $0 }
    next
  }
  $0 ~ branch {
    target_label = $NF
    if (target_label in seen) back++
    else { fwd++; lines = lines "\n    forward: " $0 }
    next
  }
  $0 ~ sel { sels++ }
  /\.cfi_endproc|end_function|\.fnend/ { flush() }
  END { flush() }
'

# Prints each probe named in an example's source that has no function in its assembly.
merged() {
  for probe in $(grep -o 'probe_[a-z0-9_]*[a-z0-9]' "$1" | sort -u); do
    grep -q "[0-9_]${probe}:\$" "$2" || echo "$3: $probe: merged with one of the functions above"
  done
}

# Prints each probe of an assembly file with its stores and its calls to memset or bzero, and fails
# unless every wipe has more of one or the other than its control.
wipe_scan='  function flush() {
    if (fn != "") {
      name = fn; sub(/^.*probe_/, "probe_", name); sub(/17h[0-9a-f]+E:?$/, "", name); sub(/:$/, "", name)
      printf "%s: %s: %d stores, %d memset%s\n", t, name, stores, fills, lines
      kept[name] = stores; filled[name] = fills
    }
    fn = ""; lines = ""; stores = 0; fills = 0
  }
  /^[_$.A-Za-z0-9]+:$/ && !/^(L|\.L|\$)/ {
    flush()
    if ($0 ~ /probe_/) fn = $0
    next
  }
  fn == "" { next }
  $0 ~ store { stores++; next }
  /memset|memclr|bzero|memory\.fill/ && !/^[[:space:]]*[.#\/]/ { fills++; lines = lines "\n    fill: " $0; next }
  /\.cfi_endproc|end_function|\.fnend/ { flush() }
  END {
    flush()
    count = split(wipes, names, " ")
    for (i = 1; i <= count; i++) {
      wipe = "probe_wipe_" names[i]; control = "probe_control_" names[i]
      if (!(wipe in kept) || !(control in kept)) {
        printf "%s: FAIL: %s or %s has no function\n", t, wipe, control; failed = 1
      } else if (kept[wipe] <= kept[control] && filled[wipe] <= filled[control]) {
        printf "%s: FAIL: %s keeps no store of its wipe\n", t, wipe; failed = 1
      }
    }
    if (count == 0) { printf "%s: FAIL: no wipe probe\n", t; failed = 1 }
    exit failed
  }
'

# Builds a crate's probes for a target and prints the path of their assembly.
probes() {
  crate=$1
  target=$2
  dir="$out/$target"
  example=$(echo "$crate" | tr - _)_asm_probes
  # Only the example's assembly is wanted, and cargo links it as well: `true` stands in for a
  # linker, which a cross target may lack.
  # The release profile strips debug information after linking, which has no output to strip.
  (cd "$root" && CARGO_TARGET_DIR="$dir" CARGO_PROFILE_RELEASE_STRIP=none cargo rustc -q --release --locked \
    -p "$crate" --example "$example" --target "$target" -- --emit asm -C codegen-units=1 \
    -C linker=true >/dev/null)
  ls -t "$dir/$target/release/examples/$example"-*.s | head -1
}

# Builds a crate's library for a target and prints the path of its assembly.
library() {
  crate=$1
  target=$2
  dir="$out/$target"
  (cd "$root" && CARGO_TARGET_DIR="$dir" CARGO_PROFILE_RELEASE_STRIP=none cargo rustc -q --release --locked \
    -p "$crate" --lib --target "$target" -- --emit asm -C codegen-units=1 >/dev/null)
  ls -t "$dir/$target/release/deps/"$(echo "$crate" | tr - _)-*.s | head -1
}

check() {
  target=$1
  branch=$2
  select=$3
  store=$4
  if [ -z "$wipes_only" ]; then review; fi
  asm=$(probes ct-wipe "$target")
  wipes=$(grep -o '^fn probe_wipe_[a-z_]*' "$here/../crates/wipe/examples/ct_wipe_asm_probes.rs" |
    sed 's/^fn probe_wipe_//' | tr '\n' ' ')
  awk -v store="$store" -v t="$target" -v wipes="$wipes" "$wipe_scan" "$asm"
}

# Lists the branches and selects of ct-choice, ct-hex and ct-base64 for the target `check` set.
review() {
  asm=$(probes ct-choice "$target")
  awk -v branch="$branch" -v sel="$select" -v t="$target" -v fns='probe_' "$choice_scan" "$asm"
  merged "$here/../crates/choice/examples/ct_choice_asm_probes.rs" "$asm" "$target"
  asm=$(probes ct-hex "$target")
  awk -v branch="$branch" -v sel="$select" -v t="$target" \
    -v fns='probe_ct_|ct_hex[0-9A-Za-z_]*[0-9]ct_[a-z_]+(17h[0-9a-f]+E)?:$' "$choice_scan" "$asm"
  merged "$here/../crates/hex/examples/ct_hex_asm_probes.rs" "$asm" "$target"
  asm=$(probes ct-base64 "$target")
  awk -v branch="$branch" -v sel="$select" -v t="$target" \
    -v fns='probe_|ct_base64[0-9A-Za-z_]*[0-9](encode|decode|encode_to_slice|unpadded|encode_chunk|encode_whole|encode_last|decode_chunk|decode_whole|decode_last)(17h[0-9a-f]+E)?:$' \
    "$choice_scan" "$asm"
  merged "$here/../crates/base64/examples/ct_base64_asm_probes.rs" "$asm" "$target"
  asm=$(library ct-base64 "$target")
  awk -v branch="$branch" -v sel="$select" -v t="$target" \
    -v fns='ct_base64[0-9A-Za-z_]*[0-9](encode|decode)_whole(17h[0-9a-f]+E)?:$' "$choice_scan" "$asm"
}

targets=${*:-"aarch64-apple-darwin aarch64-linux-android x86_64-apple-darwin armv7-linux-androideabi wasm32-unknown-unknown"}
for target in $targets; do
  case $target in
  aarch64-*)
    check "$target" '^[[:space:]]+(b[.][a-z]+|cbn?z|tbn?z)[[:space:]]' \
      '^[[:space:]]+(csel|csinc|csinv|csneg|cset|csetm|cneg|cinc|cinv)[[:space:]]' \
      '^[[:space:]]+st[a-z0-9.]*[[:space:]]' ;;
  x86_64-*)
    check "$target" '^[[:space:]]+j[abceglnopsz][a-z]*[[:space:]]' \
      '^[[:space:]]+(cmov[a-z]+|set[a-z]+)[[:space:]]' \
      '^[[:space:]]+v?mov[a-z]*[[:space:]][^,]*,[^,(]*[(]' ;;
  armv7-*)
    check "$target" '^[[:space:]]+(b(eq|ne|cs|cc|hs|lo|mi|pl|vs|vc|hi|ls|ge|lt|gt|le)(\.w)?|cbn?z)[[:space:]]' \
      '^[[:space:]]+(it[te]*|mov(eq|ne|hi|lo|ge|lt))[[:space:]]' \
      '^[[:space:]]+(str|stm|vst)[a-z0-9.]*[[:space:]]' ;;
  wasm32-*)
    check "$target" '^#none$' \
      '^[[:space:]]+([if](32|64)[.])?select([[:space:]]|$)' \
      '^[[:space:]]+(i32|i64|f32|f64|v128)[.]store[0-9_a-z]*([[:space:]]|$)' ;;
  *)
    echo "ct_asm: no branch pattern for $target" >&2
    exit 1 ;;
  esac
done
