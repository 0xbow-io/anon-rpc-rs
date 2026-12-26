#!/bin/sh
# Lists the conditional branches and selects that release codegen emits in
# a curve crate's secret-scalar paths, per target, so a compiler change that
# turns a masked selection into a branch is visible.
#
# Usage: [ECC_CT_CRATE=<crate>] scripts/ct_asm.sh [target...]; by default
# ecc-p384 and every target below. ecc-k256 adds RFC 6979 signing
# (`sign_with`, `sign_prehash`, the nonce loop and the low-s
# normalization) and the check before release (`check`,
# `verifies_with_recovery`) and recovery from a secret signature
# (`recover_prehash_secret`, `recovery_terms`), and ecc-ecdsa holds the nonce
# derivation (`Nonces`). ecc-p256 adds the same signing paths as ecc-k256.
# ecc-25519 adds the Edwards group law and multiplication, the scalar
# reduction and the radix-2^51 field, provisional-x25519 the X25519 ladder and
# batch, and provisional-ed25519 Ed25519 key generation, signing and its check
# (`verifies`) and verification of a secret signature
# (`verify_strict_secret`). ecc-bn254 reads its constant-time
# operations, inversion, the field product and the conversion to affine
# coordinates, from its dudect example, as its fields are generic.
#
# The paths are scalar multiplication (`mul_variable`, `mul_base` and their
# lookups and digit recoding), the group law, the field arithmetic, the
# conversion to affine coordinates, ECDH, key generation and the hybrid
# group's `random_scalar` and `exp_batch`. A function the compiler inlines into
# another is listed as part of it. On aarch64 a listed function that sets
# PSTATE.DIT (`dit::Guard`) inline says so: key generation, ECDH, `exp`,
# `exp_batch` and `random_scalar` must, where the target has the `dit` feature.
# On a target with the `dit` feature the script exits 1 unless each entry
# point of the crate that reads a secret sets it, and sets it before any load
# other than from the stack: a guard that starts after the first read of the
# secret is listed as "sets DIT after a load". The hybrid group's `exp` decodes
# its public element first, so it must only set DIT. On aarch64-apple-ios the
# guard asks the CPU at run time and calls `dit_state::set_dit` and `clear_dit`
# instead. `exp_batch` and the batch conversion to
# affine coordinates are generic over the batch size, so the library emits no
# code for them; they are read from the dudect example's `exp_batch_of_four`.
#
# On the native targets each conditional branch is classified by its target
# label: backward (an earlier label, a loop's back edge) or forward. A
# forward branch on a secret path is acceptable only on a public value: a
# loop's exit test, the identity check of a result the caller returns as an
# error, or an assertion's panic edge. The script prints each forward branch
# with its label so it can be matched to one of those, and the verdict is the
# reader's. WebAssembly's branches are structured,
# so there it prints the counts only.
#
# On the native targets it also counts each empty inline-assembly block within
# three instructions of a store, as "barrier through memory": that is
# `core::hint::black_box`, which takes its argument's address, so a mask through
# it is stored and reloaded. On Apple's M-series cores with DIT clear, that store
# and reload made Curve25519's fixed-base multiplication take longer or shorter
# by the mask (the ecc constant-time review has the measurements).
# `ct-choice`'s barrier keeps a mask in a register, and its block names the
# register, so it isn't counted. The one barrier expected is at the store of the
# X25519 ladder's swap array, which holds no mask: one per native target.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
out="$root/target/ecc-ct-asm"
crate=${ECC_CT_CRATE:-ecc-p384}
paths='x25519|ladder|FieldElement|EdwardsPoint|from_seed|with_public|SecretKey10from_bytes|SecretKey11from_scalar|SigningKey4sign|SigningKey15sign_unhardened|SigningKey14sign_unchecked|SigningKey8verifies|20verify_strict_secret|13ct_difference|ecdsa5check|14sign_unchecked|22verifies_with_recovery|recover_prehash_secret|recovery_terms|recovered_key|ecdsa6nonces|ecdsa9candidate|ecdsa5low_s|hash_to_scalar|from_wide_bytes|from_bytes_reduced|reduce_512|reduce_259|reduce_wide_bytes|montgomery_form|sign_with|sign_prehash|normalize_s|differs|reduce_scalar|scalar_reduced|reduce_once|Nonces|rfc6979|mul_variable|mul_base|5field3mul|5field6square|double_window|multiples|lookup|signed_digits|stored_digits|offset_scalar|add_rows|add_row_entry|hybrid3exp|ProjectivePoint|to_affine|batch_z|batch_affine|diffie_hellman|public_key|random_scalar|window_scalar|9ecc_field'

# Prints each listed function of an assembly file with its branch and select counts.
scan='  function flush() {
    if (fn != "") {
      printf "%s: %s: %d backward, %d forward, %d select%s%s%s%s\n", t, substr(fn, 1, 90), back, fwd, sels, (dit ? ", sets DIT" : ""), (dit && early ? " after a load" : ""), (mem ? ", " mem " barrier through memory" : ""), lines
    }
    fn = ""; lines = ""; back = 0; fwd = 0; sels = 0; dit = 0; early = 0; mem = 0; since = 99; delete seen
  }
  /^[_$.A-Za-z0-9]+:$/ && !/^(L|\.L|\$)/ {
    flush()
    if ($0 ~ paths && $0 !~ /(fmt|Debug|Display|drop_in_place|from_sec1|decompress|from_coordinates|is_generator)/) fn = $0
    next
  }
  fn == "" { next }
  { since++ }
  store != "" && $0 ~ store { since = 0 }
  pending && /InlineAsm End|^[[:space:]]*[@#]NO_APP$/ { mem++ }
  { pending = 0 }
  /InlineAsm Start|^[[:space:]]*[@#]APP$/ { pending = since <= 3 }
  /^[.$A-Za-z0-9_]+:/ { label = $0; sub(/:.*/, "", label); seen[label] = 1; next }
  $0 ~ branch {
    target_label = $NF
    if (target_label in seen) back++
    else { fwd++; lines = lines "\n    forward: " $0 }
    next
  }
  $0 ~ sel { sels++ }
  !dit && /^[[:space:]]+ld[a-z0-9]*[[:space:]]/ && !/\[sp[],]/ { early = 1 }
  /^[[:space:]]+msr[[:space:]]+DIT, #1/ { dit = 1 }
  /\.cfi_endproc|end_function|\.fnend/ { flush() }
  END { flush() }
'

# The entry points that read a secret, as their symbols end: the first list sets DIT before any
# load other than from the stack, the second anywhere.
case $crate in
ecc-k256)
  first='9SecretKey10from_bytes 9SecretKey11from_scalar 5ecdsa12sign_prehash
    5ecdsa23sign_prehash_unhardened 5ecdsa25sign_prehash_unnormalized
    5ecdsa22recover_prehash_secret 15ProjectivePoint3mul 15ProjectivePoint8mul_base'
  anywhere='' ;;
ecc-p256)
  first='9SecretKey10from_bytes 9SecretKey11from_scalar 9SecretKey14diffie_hellman
    5ecdsa12sign_prehash 5ecdsa23sign_prehash_unhardened 6hybrid13random_scalar
    15ProjectivePoint3mul 15ProjectivePoint8mul_base'
  anywhere='6hybrid3exp' ;;
ecc-p384)
  first='9SecretKey10from_bytes 9SecretKey10public_key 9SecretKey14diffie_hellman
    6hybrid13random_scalar'
  anywhere='6hybrid3exp' ;;
provisional-x25519)
  first='6x2551911x25519_base 6x255196x25519 5batch21x25519_batch_in_place'
  anywhere='' ;;
*)
  first=''
  anywhere='' ;;
esac
failed=0

# Fails the run if an entry point of the listing lacks the DIT guard or starts it after a load.
guarded() {
  target=$1
  listing=$2
  rustc --print cfg --target "$target" | grep -q 'target_feature="dit"' || return 0
  for name in $first $anywhere; do
    line=$(printf '%s\n' "$listing" | grep -F "$name:" || true)
    case $line in
    *", sets DIT after a load"*)
      case " $anywhere " in
      *" $name "*) ;;
      *) echo "ct_asm: $target: $name sets DIT after a load" >&2; failed=1 ;;
      esac ;;
    *", sets DIT"*) ;;
    *) echo "ct_asm: $target: $name does not set DIT" >&2; failed=1 ;;
    esac
  done
}

check() {
  target=$1
  branch=$2
  select=$3
  store=${4:-}
  dir="$out/$target"
  (cd "$root" && CARGO_TARGET_DIR="$dir" cargo rustc -q --release --locked \
    -p "$crate" --lib --target "$target" -- --emit asm -C codegen-units=1 >/dev/null)
  # The provisional packages' libraries drop the prefix.
  asm=$(ls -t "$dir/$target/release/deps/$(echo "${crate#provisional-}" | tr - _)"-*.s | head -1)
  listing=$(awk -v paths="$paths" -v branch="$branch" -v sel="$select" -v store="$store" \
    -v t="$target" "$scan" "$asm")
  printf '%s\n' "$listing"
  guarded "$target" "$listing"
  if [ "$crate" = ecc-bn254 ]; then
    # The field types are generic, so the library emits no code for them: the dudect example
    # keeps each operation it times out of line under a `ct_` name.
    (cd "$root" && CARGO_TARGET_DIR="$dir" cargo rustc -q --release --locked \
      -p ecc-bn254 --example ecc_bn254_dudect --target "$target" -- --emit asm -C codegen-units=1 \
      -C linker=true >/dev/null)
    example=$(ls -t "$dir/$target/release/examples/"ecc_bn254_dudect-*.s | head -1)
    awk -v paths='ct_(fq|fr|fq2|g1)_' -v branch="$branch" -v sel="$select" -v store="$store" \
      -v t="$target" \
      "$scan" "$example"
  fi
  if [ "$crate" = ecc-p384 ]; then
    # Only the example's assembly is wanted, and cargo links it as well: `true` stands in for a
    # linker, which a cross target may lack.
    (cd "$root" && CARGO_TARGET_DIR="$dir" cargo rustc -q --release --locked \
      -p ecc-p384 --example ecc_p384_dudect --target "$target" -- --emit asm -C codegen-units=1 \
      -C linker=true >/dev/null)
    example=$(ls -t "$dir/$target/release/examples/"ecc_p384_dudect-*.s | head -1)
    awk -v paths='exp_batch_of_four' -v branch="$branch" -v sel="$select" -v store="$store" \
      -v t="$target" \
      "$scan" "$example"
  fi
}

targets=${*:-"aarch64-apple-darwin aarch64-apple-ios x86_64-apple-darwin armv7-linux-androideabi wasm32-unknown-unknown"}
for target in $targets; do
  case $target in
  aarch64-*)
    check "$target" '^[[:space:]]+(b[.][a-z]+|cbn?z|tbn?z)[[:space:]]' \
      '^[[:space:]]+(csel|csinc|csinv|csneg|cset|csetm|cneg|cinc|cinv)[[:space:]]' \
      '^[[:space:]]+(str|stp|stur)[a-z]*[[:space:]]' ;;
  x86_64-*)
    check "$target" '^[[:space:]]+j[abceglnopsz][a-z]*[[:space:]]' \
      '^[[:space:]]+(cmov[a-z]+|set[a-z]+)[[:space:]]' \
      '^[[:space:]]+mov[a-z]*[[:space:]]+%[a-z0-9]+, -?[0-9]*[(]%r[sb]p[)]' ;;
  armv7-*)
    check "$target" '^[[:space:]]+(b(eq|ne|cs|cc|hs|lo|mi|pl|vs|vc|hi|ls|ge|lt|gt|le)(\.w)?|cbn?z)[[:space:]]' \
      '^[[:space:]]+(it[te]*|mov(eq|ne|hi|lo|ge|lt))[[:space:]]' \
      '^[[:space:]]+(str|strd|stm|vst)[a-z0-9.]*[[:space:]]' ;;
  wasm32-*)
    check "$target" '^[[:space:]]+(br_if|if|br_table)([[:space:]]|$)' \
      '^[[:space:]]+([if](32|64)[.])?select([[:space:]]|$)' ;;
  *)
    echo "ct_asm: no branch pattern for $target" >&2
    exit 1 ;;
  esac
done
exit $failed
