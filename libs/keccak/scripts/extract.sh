#!/usr/bin/env bash
# Extracts keccak-kmac's portable core to Lean with Charon and Aeneas, with the versions
# u256num's check pins, and fails on any warning or error from either tool. Writes the
# extraction to <out> (default: target/keccak-extraction under the repository root). Proofs build
# on it later (floor plan section 8, step 5); this check keeps the code in a form they can take.
#
# The start set is the portable core: the permutation, the sponge's absorb, pad, squeeze and
# byte moves, and SP 800-185's encodings, with the SIMD backends opaque. `lean/kmac/check.sh`
# extracts the whole crate, the aarch64 backends included, for the proofs.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
crate=$here/../crates/keccak-kmac
repo=$(git -C "$here" rev-parse --show-toplevel)
out=${1:-$repo/target/keccak-extraction}

AENEAS_DIR=${AENEAS_DIR:-$HOME/.local/share/aeneas}
export PATH="$AENEAS_DIR:$PATH"

readonly AENEAS_VERSION='aeneas nightly-2026.11.22-2e3d448'
readonly CHARON_VERSION='0.1.322 (9e193f0317dacc822cc864c1798b117c70dcf7df)'
readonly START_FROM=(
  crate::permutation::keccak_p1600
  crate::permutation::keccak_f1600_portable
  crate::sponge::SpongeCore::absorb
  crate::sponge::SpongeCore::pad
  crate::sponge::SpongeCore::zero_pad_block
  crate::sponge::SpongeCore::squeeze
  crate::sponge::SpongeCore::squeeze_block
  crate::sp800_185::left_encode
  crate::sp800_185::right_encode
  crate::sp800_185::bit_len
)
readonly AENEAS_ARGS=(-backend lean -split-files -all-computable -no-progress-bar)
# Charon's cargo lints the monorepo's manifests, not this crate (as u256num's check.sh notes).
readonly MANIFEST_LINTS='^warning: unused field `publish` in `workspace\.package`\|^warning: `package\.homepage` is redundant with `package\.documentation`\|^warning: `[a-z0-9-]*` (manifest) generated 1 warning\|^warning: workspace (manifest) generated 1 warning'

fail() {
  echo "extract: FAIL: $*" >&2
  exit 1
}

[[ "$(aeneas -version)" == "$AENEAS_VERSION" ]] || fail "aeneas is '$(aeneas -version)', want '$AENEAS_VERSION'"
[[ "$(charon version)" == "$CHARON_VERSION" ]] || fail "charon is '$(charon version)', want '$CHARON_VERSION'"

rm -rf "$out"
mkdir -p "$out"
# The default sysroot, as lean/harness/check.sh explains.
charon_args=(cargo --preset aeneas --sysroot default --opaque crate::simd)
for item in "${START_FROM[@]}"; do
  charon_args+=(--start-from "$item")
done
(cd "$crate" && charon "${charon_args[@]}" --dest-file "$out/KeccakKmac.llbc") \
  >"$out/charon.log" 2>&1 || { cat "$out/charon.log" >&2; fail "charon"; }
if grep -v 'cargo miri\|^help: run' "$out/charon.log" | grep -v "$MANIFEST_LINTS" | grep -qi 'warning\|error'; then
  cat "$out/charon.log" >&2
  fail "charon reported a warning"
fi
aeneas "${AENEAS_ARGS[@]}" -dest "$out" "$out/KeccakKmac.llbc" >"$out/aeneas.log" 2>&1 \
  || { cat "$out/aeneas.log" >&2; fail "aeneas"; }
if grep -qi 'warning\|error' "$out/aeneas.log"; then
  cat "$out/aeneas.log" >&2
  fail "aeneas reported a warning"
fi
# Aeneas puts a long name on the line after `axiom`.
externals=$(awk 'named && NF { print $1; named = 0 } $1 == "axiom" { if (NF > 1) print $2; else named = 1 }' \
  "$out"/FunsExternal_Template.lean 2>/dev/null | sort | paste -sd' ' -)
echo "extract: ok: $(ls "$out"/*.lean | wc -l | tr -d ' ') Lean files in $out; external functions: ${externals:-none}"
