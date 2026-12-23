#!/usr/bin/env bash
# Extracts the portable core of ecc-field, ecc-ecdsa, ecc-p384, ecc-k256, ecc-p256 or ecc-25519 to Lean with Charon and Aeneas, with
# the versions u256num's check pins, and fails on any warning or error from either tool. Proofs
# build on the extraction later (floor plan section 8, step 5); this check keeps the code in a
# form they can take.
#
# Usage: extract.sh <ecc-field|ecc-ecdsa|ecc-p384|ecc-k256|ecc-p256|ecc-25519> [<out>]   (default out: target/ecc-extraction/<crate>)
#
# Two shapes Aeneas refuses, found while choosing the field's design (bench notes, step 1):
# - a loop that rewrites a local array after a value was read out of it before the loop and is
#   still live, which the textbook CIOS multiply does twice: each loop sits in its own helper
#   that reads from its input array and writes a copy;
# - `for` over a range, whose iterator model lacks `Step::forward_overflowing`: the extracted
#   core uses `while` loops.
# And one the Lean output refuses: a local variable named like a module of the crate (`limbs`,
# `choice`, `element`, `modulus`, `mont`, `der`) shadows the module's namespace in the generated
# `limbs.add` calls, so the code gives its locals other names.
# Other shapes the code avoids for the same reason, each found in a crate's extraction:
# - iterator adaptors (`chunks`, `zip`, `as_chunks`, `as_rchunks`, `map`, `rev`): the code indexes
#   by hand;
# - closures and function pointers: a trait stands in;
# - floating point: `ecc-bn254`'s plan cost is an integer type of its own;
# - a nested borrow such as a slice of slices: `ecc-ecdsa`'s MACs take their parts as arguments;
# - a generic constant whose body ends in a struct literal, and the field's generic `ZERO` or `ONE`
#   in some bodies: the code builds the constant through a `const fn`, or copies it as a crate's
#   own constant;
# - an associated type, or a bound on a trait's type parameter: `ecc-bn254`'s `NormOf<N>` takes
#   `N` as an unbounded parameter, and code that the proofs reach bounds on `KernelField` alone;
# - a promoted constant, such as one that borrowing `Fq::ZERO` in place makes: a local copy;
# - a trait instance that contains itself, which Lean refuses: `NormField::Norm` is bounded by
#   `KernelField`, not by `NormField`.
# A const-generic limb count extracts: `[u64; N]` becomes `Array Std.U64 N`.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
repo=$(git -C "$here" rev-parse --show-toplevel)
crate_name=${1:?usage: extract.sh <ecc-field|ecc-ecdsa|ecc-p384|ecc-k256|ecc-p256|ecc-25519> [<out>]}
# The crate directory is the package name without "ecc-" (ecc-25519 is curve25519).
crate_dir=${crate_name#ecc-}
[[ $crate_dir == 25519 ]] && crate_dir=curve25519
out=${2:-$repo/target/ecc-extraction/$crate_name}

AENEAS_DIR=${AENEAS_DIR:-$HOME/.local/share/aeneas}
export PATH="$AENEAS_DIR:$PATH"

readonly AENEAS_VERSION='aeneas nightly-2026.11.22-2e3d448'
readonly CHARON_VERSION='0.1.322 (9e193f0317dacc822cc864c1798b117c70dcf7df)'
readonly AENEAS_ARGS=(-backend lean -split-files -all-computable -no-progress-bar)
# Charon's cargo lints the monorepo's manifests, not this crate (as u256num's check.sh notes).
readonly MANIFEST_LINTS='^warning: unused field `publish` in `workspace\.package`\|^warning: `package\.homepage` is redundant with `package\.documentation`\|^warning: `[a-z0-9-]*` (manifest) generated 1 warning\|^warning: workspace (manifest) generated [0-9]* warnings\{0,1\}\|^warning: unused workspace dependency `[a-z0-9-]*`'

case "$crate_name" in
  ecc-field)
    module=EccField
    start_from=(crate::element crate::limbs crate::modulus crate::mont crate::public crate::wide)
    # `Choice` and its barrier are ct-choice's, which its own library extracts.
    opaque=(--opaque ct_choice)
    ;;
  ecc-p384)
    module=EccP384
    start_from=(
      crate::point crate::mul crate::sec1 crate::ecdh crate::ecdsa crate::hybrid crate::field
      crate::vartime
    )
    # The table's entries are data, checked on the curve by the compiler and against the
    # windowed multiplication by the vectors; a proof takes the table as given. `dit` sets a CPU
    # timing mode with inline assembly, which has no value to prove. Of ecc-ecdsa, only the DER
    # decoder that `Signature::from_der` calls is extracted, so the proofs see its code.
    opaque=(
      --opaque crate::base_table::data --opaque ecc_ecdsa --include ecc_ecdsa::der
      --opaque ecc_field::dit
    )
    ;;
  ecc-ecdsa)
    module=EccEcdsa
    # HMAC-SHA-256 comes from sha2-hmac, which its own library extracts; here it is an
    # external function.
    start_from=(crate::rfc6979 crate::der)
    opaque=(--opaque sha2_hmac)
    ;;
  ecc-k256)
    module=EccK256
    start_from=(
      crate::point crate::mul crate::sec1 crate::keys crate::ecdsa crate::field
    )
    # As for ecc-p384, and the nonce generator is ecc-ecdsa's, extracted there.
    opaque=(--opaque crate::base_table::data --opaque ecc_ecdsa --opaque ecc_field::dit)
    ;;
  ecc-p256)
    module=EccP256
    start_from=(
      crate::point crate::mul crate::sec1 crate::keys crate::ecdsa crate::hybrid crate::field
      crate::vartime
    )
    # As for ecc-k256.
    opaque=(--opaque crate::base_table::data --opaque ecc_ecdsa --opaque ecc_field::dit)
    ;;
  ecc-25519)
    module=Ecc25519
    start_from=(
      crate::field crate::scalar crate::edwards crate::wipe
    )
    # The fixed-base tables are data, which crates/curve25519/lean/Ecc25519/BaseTable.lean states.
    # X25519 and Ed25519 are the x25519 and ed25519 crates, whose lean/check.sh extracts them.
    opaque=(--opaque crate::base_table::data --opaque ecc_field::dit)
    ;;
  *) echo "extract: unknown crate $crate_name" >&2; exit 2 ;;
esac

fail() {
  echo "extract: FAIL: $*" >&2
  exit 1
}

[[ "$(aeneas -version)" == "$AENEAS_VERSION" ]] || fail "aeneas is '$(aeneas -version)', want '$AENEAS_VERSION'"
[[ "$(charon version)" == "$CHARON_VERSION" ]] || fail "charon is '$(charon version)', want '$CHARON_VERSION'"

rm -rf "$out"
mkdir -p "$out"
charon_args=(cargo --preset aeneas ${opaque[@]+"${opaque[@]}"})
for item in "${start_from[@]}"; do
  charon_args+=(--start-from "$item")
done
(cd "$here/../crates/$crate_dir" && charon "${charon_args[@]}" --dest-file "$out/$module.llbc") \
  >"$out/charon.log" 2>&1 || { cat "$out/charon.log" >&2; fail "charon"; }
if grep -v 'cargo miri\|^help: run' "$out/charon.log" | grep -v "$MANIFEST_LINTS" | grep -qi 'warning\|error'; then
  cat "$out/charon.log" >&2
  fail "charon reported a warning"
fi
aeneas "${AENEAS_ARGS[@]}" -dest "$out" "$out/$module.llbc" >"$out/aeneas.log" 2>&1 \
  || { cat "$out/aeneas.log" >&2; fail "aeneas"; }
if grep -qi 'warning\|error' "$out/aeneas.log"; then
  cat "$out/aeneas.log" >&2
  fail "aeneas reported a warning"
fi
# Aeneas puts a long name on the line after `axiom`.
externals=$(awk 'named && NF { print $1; named = 0 } $1 == "axiom" { if (NF > 1) print $2; else named = 1 }' \
  "$out"/FunsExternal_Template.lean 2>/dev/null | sort | paste -sd' ' -)
echo "extract: ok: $(ls "$out"/*.lean | wc -l | tr -d ' ') Lean files in $out; external functions: ${externals:-none}"
