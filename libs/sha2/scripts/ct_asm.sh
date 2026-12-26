#!/bin/sh
# Lists the conditional branches and select instructions that release codegen emits in the
# dudect examples' probes (sha2-hmac's and the HKDF crate's) and in the library functions they
# call, per target, so a compiler change that puts a branch or a select on secret data is visible.
#
# Expected (docs/src/pages/libraries/sha2/constant-time-review.md): in every compression
# (portable SHA-256 and SHA-512, FEAT_SHA256, FEAT_SHA512, SHA-NI and wasm32 simd128) only
# backward branches on the round and block counters, and forward branches of the assertions to
# their panics; no select anywhere. HMAC, HKDF and MGF1 branch on lengths, counters and the
# public verdict of a tag comparison only; their counts are listed so a change shows.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
repo=$(cd "$root/../.." && pwd)
out="$repo/target/sha2-ct-asm"
scan() {
  awk -v pat="$1" -v only="$2" -v t="$3" '
    /^_[_$.A-Za-z0-9]*:$/ && $0 ~ only { fn = $0; n = 0; back = 0; sel = 0; split("", seen); lines = ""; next }
    fn != "" && /^[_$.A-Za-z0-9]+:/ { label = $0; sub(/:.*/, "", label); seen[label] = 1 }
    fn != "" && $0 ~ pat {
      n++
      dest = $NF
      if (dest in seen) back++
      if ($0 ~ /(csel|csinc|csinv|csneg|cset|csetm|cneg|cinc|cinv|cmov|set[a-z]+|select|bitselect)/) sel++
      lines = lines "\n    " $0
    }
    fn != "" && (/\.cfi_endproc/ || /end_function/) {
      sub(/:$/, "", fn)
      printf "%s: %s: %d conditional (%d backward), %d select%s\n", t, fn, n, back, sel, lines
      fn = ""
    }
  ' "$4"
}
check() {
  target=$1
  flags=$2
  pattern=$3
  dir="$out/$target$(printf '%s' "$flags" | tr -c 'A-Za-z0-9' '_')"
  # `--emit asm` for every crate built; `-C linker=true` because cargo still links the example,
  # and no target here needs a working linker for its assembly.
  sep=$(printf '\037')
  rustflags="--emit=asm${sep}-Ccodegen-units=1${sep}-Clinker=true${flags:+$sep$flags}"
  (cd "$root" && CARGO_ENCODED_RUSTFLAGS="$rustflags" cargo build -q --release --locked \
    -p sha2-hmac --example sha2_hmac_dudect --target "$target" --target-dir "$dir" >/dev/null)
  deps="$dir/$target/release"
  name="$target${flags:+ $flags}"
  scan "$pattern" '' "$name" "$(ls -t "$deps/deps/"sha2_hmac-*.s | head -1)"
  scan "$pattern" 'probe_|sha2_hmac' "$name" "$(ls -t "$deps/examples/"dudect-*.s | head -1)"
  # HKDF is generic over the hash, so its code is the HKDF example's own. The second build
  # leaves the first example's assembly in place, so the newest dudect file is the HKDF one.
  (cd "$root" && CARGO_ENCODED_RUSTFLAGS="$rustflags" cargo build -q --release --locked \
    -p provisional-hkdf --example hkdf_dudect --target "$target" --target-dir "$dir" >/dev/null)
  scan "$pattern" 'probe_|hkdf|sha2_hmac' "$name" "$(ls -t "$deps/examples/"dudect-*.s | head -1)"
}
aarch64='^[[:space:]]+(b[.][a-z]+|cbn?z|tbn?z|csel|csinc|csinv|csneg|cset|csetm|cneg|cinc|cinv)[[:space:]]'
x86='^[[:space:]]+(j[abceglnopsz][a-z]*|cmov[a-z]+|set[a-z]+)[[:space:]]'
wasm='^[[:space:]]+(br_if|if|select|br_table|v128\.bitselect)([[:space:]]|$)'
check aarch64-apple-darwin "" "$aarch64"
check aarch64-linux-android "" "$aarch64"
check x86_64-apple-darwin "" "$x86"
check wasm32-wasip1 "" "$wasm"
check wasm32-wasip1 "-Ctarget-feature=+simd128" "$wasm"
