#!/bin/sh
# Lists the conditional branches and selects that release codegen emits in
# every function of aes-gcm, chacha20-poly1305 and their core aead-ciphers,
# per target, so a compiler change that turns a masked selection into a
# branch is visible.
#
# Usage: scripts/ct_asm.sh [target...]; by default every target below.
#
# Every function of the crates handles a key, a keystream, a hash state or a
# message, so the script lists them all but error formatting. A function the
# compiler inlines into another is listed as part of it.
#
# On the native targets each conditional branch is classified by its target
# label: backward (an earlier label, a loop's back edge) or forward. A
# forward branch is acceptable only on a public value: a length, a loop's
# exit test, the backend chosen at run time, the verdict of a tag
# comparison the caller receives, or an assertion's panic edge. The script
# prints each forward branch with its label so it can be matched to one of
# those, and exits 0 either way: the verdict is the reader's. WebAssembly's
# branches are structured, so there it prints the counts only.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
out="$root/target/aead-ct-asm"
paths='aead_ciphers|aes_gcm|chacha20_poly1305'
# Each package and its library's name.
packages='aead-ciphers:aead_ciphers provisional-aes-gcm:aes_gcm provisional-chacha20-poly1305:chacha20_poly1305'

check() {
  for package in $packages; do
    check_package "${package%%:*}" "${package#*:}" "$@"
  done
}

check_package() {
  package=$1
  lib=$2
  target=$3
  branch=$4
  select=$5
  dir="$out/$target"
  (cd "$root" && CARGO_TARGET_DIR="$dir" cargo rustc -q --release --locked \
    -p "$package" --lib --target "$target" -- --emit asm -C codegen-units=1 >/dev/null)
  asm=$(ls -t "$dir/$target/release/deps/$lib"-*.s | head -1)
  awk -v paths="$paths" -v branch="$branch" -v sel="$select" -v t="$target" '
    function flush() {
      if (fn != "") {
        printf "%s: %s: %d backward, %d forward, %d select%s\n", t, substr(fn, 1, 90), back, fwd, sels, lines
      }
      fn = ""; lines = ""; back = 0; fwd = 0; sels = 0; delete seen
    }
    /^[_$.A-Za-z0-9]+:$/ && !/^(L|\.L|\$)/ {
      flush()
      if ($0 ~ paths && $0 !~ /(fmt|Debug|Display|description)/) fn = $0
      next
    }
    fn == "" { next }
    /^[.$A-Za-z0-9_]+:/ { label = $0; sub(/:.*/, "", label); seen[label] = 1; next }
    $0 ~ branch {
      target_label = $NF
      if (target_label in seen) back++
      else { fwd++; lines = lines "\n    forward: " $0 }
      next
    }
    $0 ~ sel { sels++ }
    /\.cfi_endproc|end_function|\.fnend/ { flush() }
    END { flush() }
  ' "$asm"
}

targets=${*:-"aarch64-apple-darwin aarch64-linux-android x86_64-apple-darwin armv7-linux-androideabi wasm32-unknown-unknown"}
for target in $targets; do
  case $target in
  aarch64-*)
    check "$target" '^[[:space:]]+(b[.][a-z]+|cbn?z|tbn?z)[[:space:]]' \
      '^[[:space:]]+(csel|csinc|csinv|csneg|cset|csetm|cneg|cinc|cinv)[[:space:]]' ;;
  x86_64-*)
    check "$target" '^[[:space:]]+j[abceglnopsz][a-z]*[[:space:]]' \
      '^[[:space:]]+(cmov[a-z]+|set[a-z]+)[[:space:]]' ;;
  armv7-*)
    check "$target" '^[[:space:]]+(b(eq|ne|cs|cc|hs|lo|mi|pl|vs|vc|hi|ls|ge|lt|gt|le)(\.w)?|cbn?z)[[:space:]]' \
      '^[[:space:]]+(it[te]*|mov(eq|ne|hi|lo|ge|lt))[[:space:]]' ;;
  wasm32-*)
    check "$target" '^[[:space:]]+(br_if|if|br_table)([[:space:]]|$)' \
      '^[[:space:]]+([if](32|64)[.])?select([[:space:]]|$)' ;;
  *)
    echo "ct_asm: no branch pattern for $target" >&2
    exit 1 ;;
  esac
done
