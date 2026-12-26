#!/usr/bin/env bash
# Runs every intrinsic that the x86_64 code of aes-gcm and sha2-hmac calls, RUNS times each
# (default 100,000) over the examples' fixed operand streams, into lean/.lake/x86-64-kat/, then
# checks the instruction models against all of it with `check.sh --full`. On an Apple silicon Mac
# the x86_64 build runs under Rosetta 2, so the answers are Rosetta's translation of each
# instruction; on an x86_64 host they are the CPU's. `kat.sh --sample` rewrites the committed
# sample under vectors/ (128 runs each) instead.
#
# Rosetta 2 has no SHA extensions. On a Mac their answers are QEMU's: the example runs as the only
# process of an x86_64 Linux that QEMU emulates, which needs X86_KAT_KERNEL, an x86_64 Linux
# bzImage with a serial console (Alpine's netboot `vmlinuz-virt`, for one), and ANDROID_NDK_HOME,
# whose clang links the static binary.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
repo=$(git -C "$here" rev-parse --show-toplevel)
if [[ "${1:-}" == --sample ]]; then
  out=$here/vectors
  runs=128
else
  out=$repo/lean/.lake/x86-64-kat
  runs=${1:-100000}
fi
mkdir -p "$out"
cd "$repo"
cpu=$(sysctl -n machdep.cpu.brand_string 2>/dev/null || uname -m)
mac=false
target=()
if [[ "$(uname -sm)" == 'Darwin arm64' ]]; then
  mac=true
  target=(--target x86_64-apple-darwin)
  cpu="Rosetta 2 on $cpu"
  [[ -f "${X86_KAT_KERNEL:-}" ]] || {
    echo "kat: on a Mac, set X86_KAT_KERNEL to an x86_64 Linux bzImage with a serial console, such as Alpine's netboot vmlinuz-virt (CONTRIBUTING.md); it is ${X86_KAT_KERNEL:-unset}" >&2
    exit 1
  }
  [[ -d "${ANDROID_NDK_HOME:-}" ]] || {
    echo "kat: on a Mac, set ANDROID_NDK_HOME to the Android NDK, whose clang links the binary QEMU runs; it is ${ANDROID_NDK_HOME:-unset}" >&2
    exit 1
  }
fi

# kat PACKAGE FILE ARGS...: one example's lines from this machine.
kat() {
  local package=$1 file=$2 example
  example=$(echo "${package#provisional-}" | tr - _)_x86_kat
  shift 2
  {
    echo "# $cpu: cargo run -p $package --example $example -- $*"
    cargo run --locked --release -q -p "$package" ${target[@]+"${target[@]}"} \
      --example "$example" -- "$@"
  } >"$out/$file"
  echo "kat: $(wc -l <"$out/$file" | tr -d ' ') lines from $cpu in $out/$file"
}

# kat_qemu FILE ARGS...: sha2-hmac's lines from QEMU's emulation of a CPU with every extension.
kat_qemu() {
  local file=$1
  shift
  local llvm=$ANDROID_NDK_HOME/toolchains/llvm/prebuilt/darwin-x86_64 work
  local builtins
  builtins=$(find "$llvm/lib/clang" -name 'libclang_rt.builtins-x86_64-android.a' | head -1)
  work=$(mktemp -d)
  CARGO_TARGET_X86_64_LINUX_ANDROID_LINKER=$llvm/bin/x86_64-linux-android21-clang \
    CARGO_TARGET_X86_64_LINUX_ANDROID_RUSTFLAGS="-C target-feature=+crt-static -C link-arg=$builtins" \
    cargo build --locked --release -q -p sha2-hmac --target x86_64-linux-android \
    --example sha2_hmac_x86_kat --target-dir "$work/target"
  mkdir "$work/root"
  cp "$work/target/x86_64-linux-android/release/examples/sha2_hmac_x86_kat" "$work/root/init"
  (cd "$work/root" && echo init | cpio -o -H newc --quiet >"$work/initramfs")
  # The example is init, so the kernel panics when it exits, and `panic=-1` with `-no-reboot` ends
  # QEMU there.
  qemu-system-x86_64 -cpu max -m 1024 -display none -monitor none -serial "file:$work/serial" \
    -no-reboot -kernel "$X86_KAT_KERNEL" -initrd "$work/initramfs" \
    -append "console=ttyS0 quiet loglevel=0 panic=-1 -- $*"
  {
    echo "# $(qemu-system-x86_64 --version | head -1), -cpu max: sha2_hmac_x86_kat $*"
    tr -d '\r' <"$work/serial" | grep '^_mm_'
  } >"$out/$file"
  # A crash in the emulated machine ends QEMU the same way, with lines missing.
  [[ $(grep -c '^_mm_' "$out/$file") == $((3 * $1)) ]] || {
    echo "kat: the emulated run printed too few lines" >&2
    exit 1
  }
  rm -rf "$work"
  echo "kat: $(wc -l <"$out/$file" | tr -d ' ') lines from QEMU in $out/$file"
}

kat provisional-aes-gcm aes-gcm.txt "$runs"
kat sha2-hmac sha2-hmac-sse.txt "$runs" sse
if [[ $mac == true ]]; then
  kat_qemu sha2-hmac-sha.txt "$runs" sha
else
  kat sha2-hmac sha2-hmac-sha.txt "$runs" sha
fi
[[ "${1:-}" == --sample ]] || exec "$here/check.sh" --full
