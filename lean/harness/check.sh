# The check every Lean package in the workspace (../lakefile.lean) runs. A package's check.sh sets
# its configuration, sources this file and calls `lean_check "$@"`:
#
#   LIB              the package's library, the directory of its modules (required)
#   CRATE            the Rust crate Charon and Aeneas extract into $LIB/Types.lean and
#                    $LIB/Funs.lean; unset for a package with nothing extracted
#   START_FROM       the extraction roots, passed to Charon as --start-from
#   CHARON_ARGS      further Charon arguments (--include, --exclude)
#   CARGO_ARGS       the arguments Charon passes to `cargo build`, such as --lib for a crate whose
#                    binaries would otherwise overwrite the library's extraction
#   AENEAS_ARGS      Aeneas's arguments (default: -backend lean -split-files -all-computable
#                    -no-progress-bar)
#   EXTERNAL_TYPES   the types the extraction may leave external, defined by hand in
#   EXTERNAL_FUNS    $LIB/TypesExternal.lean and the functions, in $LIB/FunsExternal.lean
#   RELATIVE_SOURCES true to cite source lines relative to the crate, not the repository
#   PARITY_TEST      the cargo test arguments of the Rust side of Parity.lean's vectors
#   AXIOM_AUDIT      false for a package with no $LIB/Audit.lean: a specification that states no
#                    theorem yet, whose escape-hatch scan and vector runs are its check
#   VECTORS          the root module of the package's vector runner, linked into a native
#                    executable whose exit status is the verdict
#   VECTOR_RUNS      the runner's argument lists, one string per run, each run from the package
#                    directory (default: one run with no arguments)
#   VECTOR_RUNS_FULL the argument lists `check.sh --full` runs instead, for a package whose
#                    complete vector run is too long for every `cargo xtask test`
#   OFFICIAL         the generator of the package's official sets, from the package directory
#                    (vectors-official/official.py). `check.sh --full` first runs it with --full
#                    on the download directory LEAN_CHECK_OFFICIAL_SOURCES names, which writes the
#                    full sets git ignores, for a VECTOR_RUNS_FULL run to read. The generator
#                    checks every source against its pinned SHA-256, and the check fails if it
#                    rewrites a committed sample differently. It runs under
#                    LEAN_CHECK_OFFICIAL_PYTHON (default python3), because the generators check
#                    each case against hashlib's OpenSSL algorithms, and macOS's system Python,
#                    built on LibreSSL, lacks some of them, such as SHA-512/224.
#   extraction_extra a function the package may define: it runs after every extraction with the
#                    work directory, where a further extraction N is in N/extract, and appends
#                    "<committed path>:<file in extract/>" to GENERATED for each further file it
#                    writes there
#   EXTRACTIONS      further extractions of CRATE, each for its own target, one name per
#                    extraction (such as Wasm32 or X86_64); unset for the host extraction alone
#
# The settings above describe the host extraction, which Charon compiles for the host. Code under
# a `#[cfg]` that the host doesn't meet, such as a WebAssembly or x86_64 backend, needs a further
# extraction. Each name N in EXTRACTIONS reads these settings:
#
#   N_TARGET         the target triple Charon compiles for (required), passed to cargo as
#                    --target. Charon's toolchain (`charon toolchain-path`) needs its rust-std:
#                    `rustup target add <triple> --toolchain <that nightly>`
#   N_RUSTC_ARGS     rustc flags that set the cfgs, one per element, such as
#                    -Ctarget-feature=+simd128; each goes to Charon as --rustc-arg
#   N_BUILD_STD      the standard library crates cargo builds from the toolchain's rust-src for
#                    a target whose rust-std the toolchain lacks, such as core,alloc for
#                    armv7-linux-androideabi: passed as -Zbuild-std, with cargo offline, so the
#                    toolchain needs no further component and nothing is downloaded
#   N_START_FROM, N_CHARON_ARGS, N_EXTERNAL_TYPES, N_EXTERNAL_FUNS
#                    as above, for this extraction
#   N_NAMESPACE      the Lean namespace of its definitions (default: the crate's, a dot and N in
#                    lower case, such as ecc_bn254.wasm32)
#   N_HOST_TYPES     types both extractions declare, dropped from N's Types.lean so that N uses the
#                    host's declaration, which its names resolve to. Each must be declared the same
#                    in both and name no type of N that isn't listed too. An enum needs it: Aeneas
#                    names its `Discriminant` instance without the namespace, so two declarations
#                    of one enum clash. A trait needs it when the host's FunsExternal.lean defines
#                    functions over its instances.
#
# The extraction writes $LIB/N/Types.lean and $LIB/N/Funs.lean, the modules $LIB.N.Types and
# $LIB.N.Funs, which --regen rewrites and the check compares like the host's. Its hand-written
# externals go in $LIB/N/TypesExternal.lean and $LIB/N/FunsExternal.lean. Inside N_NAMESPACE, a
# name the extraction leaves external resolves to the host extraction's definition of the same
# name. So with `--opaque crate::limbs::radix29` in N_CHARON_ARGS and a FunsExternal.lean that
# imports $LIB.Funs, N's code calls the host's proved functions. Do that only for a module with no
# `#[cfg]` of its own, whose code is the same on both targets. For example, ecc-bn254's check.sh
# extracts `Fq2::mul_lazy`, which only WebAssembly without wide arithmetic compiles:
#
#   readonly EXTRACTIONS=(Wasm32)
#   readonly Wasm32_TARGET=wasm32-unknown-unknown
#   readonly Wasm32_START_FROM=(crate::fq2::_::mul_lazy)
#   readonly Wasm32_CHARON_ARGS=(--opaque crate::limbs::radix29 --opaque ecc_field)
#
# Every .lean file of the package but its lakefile is a module, outside a nested package's
# directory, and the check compiles each one, with every workspace module they import, under
# -M LEAN_MEMORY_MB, compares the axioms $LIB/Audit prints with axioms.expected, and runs the
# vector runner. `check.sh --regen` rewrites the generated files and axioms.expected;
# `check.sh --profile` compiles every module afresh under Lean's profiler and lists the slowest
# declarations; `check.sh --full` runs VECTOR_RUNS_FULL.
#
# The escape-hatch scan rejects every `axiom` declaration, with one exception: a package directory
# may hold an `axioms.allowed` file whose lines `<module> <name>` (comments start with `#`) each
# let the line `axiom <name> : ...` of that one module pass. The file cites where each statement
# comes from; the package's Audit.lean must still list the name, and axioms.expected shows every
# theorem that rests on it. The allowance travels with the declaring package, so a package that
# imports the module compiles it, but its own audit still rejects any declaration that uses it.

# Lake runs git in its package directories, including the shared Aeneas packages. An inherited
# GIT_DIR (from `git rebase -x`, a hook or a script) points those calls at this repository's
# shared config and object store, where Lake has rewritten remote.origin and fetched mathlib's
# tags into it. Sourcing this file clears git's repository variables before anything runs Lake.
unset GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE GIT_COMMON_DIR GIT_PREFIX GIT_OBJECT_DIRECTORY \
  GIT_ALTERNATE_OBJECT_DIRECTORIES

readonly LEAN_VERSION_PREFIX='Lean (version 4.36.0, '
readonly LEAN_COMMIT='commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)'
readonly LAKE_VERSION='Lake version 5.0.0-src+611c117 (Lean version 4.36.0)'
readonly AENEAS_VERSION='aeneas nightly-2026.11.22-2e3d448'
readonly CHARON_VERSION='0.1.322 (9e193f0317dacc822cc864c1798b117c70dcf7df)'
readonly LEAN_TOOLCHAIN='leanprover/lean4:v4.36.0'
readonly LEAN_MEMORY_MB=16384
# A module starts only while the free memory, as `memory_pressure` reports it, stays above this
# share once MODULE_MEMORY_MB is set aside for it: below 20% this machine's memory guard
# (MEMGUARD_FREE_MIN) starts killing builds.
readonly MEMORY_FREE_FLOOR_PERCENT=${MEMGUARD_FREE_MIN:-20}
# The memory a module is expected to need. The heaviest module measured peaks at 1.1 GB (u256num's,
# on 2026-12-08); 4 GB leaves room for proofs that grow, and -M LEAN_MEMORY_MB still stops a
# runaway one.
readonly MODULE_MEMORY_MB=4096
# Past a 1-minute load of twice the cores, the modules allowed at once shrink in proportion, so a
# check backs off an overloaded machine instead of adding to the queue.
readonly LOAD_BACKOFF_PERCENT=200
# Two checks share the workspace's manifest; `lake env` takes seconds, so a wait of ten minutes
# means the other check is stuck.
readonly WORKSPACE_LOCK_WAIT_SECONDS=600
# Profiled commands under this many milliseconds are left out of the profile.
readonly PROFILE_THRESHOLD_MS=${LEAN_CHECK_PROFILE_MS:-100}
readonly PROFILE_TOP=25
# The Charon and Aeneas arguments of a check that names none.
readonly DEFAULT_AENEAS_ARGS=(-backend lean -split-files -all-computable -no-progress-bar)
# Charon's nightly cargo lints the monorepo's manifests, not the crate: it flags
# `workspace.package.publish` as unused (the root Cargo.toml keeps it for the package-contents
# lint) and a `package.homepage` equal to `package.documentation` (two library manifests set
# both). Each lint ends with a "(manifest) generated 1 warning" summary.
readonly MANIFEST_LINTS='^warning: unused field `publish` in `workspace\.package`\|^warning: `package\.homepage` is redundant with `package\.documentation`\|^warning: `[a-z0-9-]*` (manifest) generated 1 warning\|^warning: workspace (manifest) generated 1 warning'
# Wide arithmetic is an unstable WebAssembly target feature, which rustc names in one warning, with
# a note on its future, for the crate an extraction compiles with it (N_RUSTC_ARGS). Any further
# warning has its own line and changes the count.
readonly UNSTABLE_FEATURE='^warning: unstable feature specified for `-Ctarget-feature`: `wide-arithmetic`\|^  = note: this was previously accepted by the compiler but is being phased out; it will become a hard error in a future release!\|^warning: `[a-z0-9-]*` (lib) generated 1 warning'
# `admit` after a `.` or a `:` is part of a name, such as a Rust method's, and never the tactic.
readonly ESCAPE_HATCHES='\bsorry\b|(^|[^.:])\badmit\b|sorryAx|^\s*((private|protected|noncomputable|unsafe|partial)\s+)*axiom\b|native_decide|bv_decide|decide\s*\+native|ofReduceBool|\bimplemented_by\b|@\[extern|\bunsafe\b|debug\.skipKernelTC'

LEAN_PACKAGE=$(cd "$(dirname "${BASH_SOURCE[1]}")" && pwd)
LEAN_HARNESS=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
LEAN_WORKSPACE=$(dirname "$LEAN_HARNESS")
REPO=$(dirname "$LEAN_WORKSPACE")

AENEAS_DIR=${AENEAS_DIR:-$HOME/.local/share/aeneas}
export PATH="$AENEAS_DIR:$PATH"
if [[ -d /opt/homebrew/opt/coreutils/libexec/gnubin ]]; then
  export PATH="/opt/homebrew/opt/coreutils/libexec/gnubin:$PATH"
fi

fail() {
  echo "check: FAIL: $*" >&2
  exit 1
}

# Each step line carries the seconds since the check started, so the gate log shows where the
# time goes outside the compile.
STEP=0
step() {
  STEP=$(( STEP + 1 ))
  echo "check: $STEP/$STEPS $* (at $SECONDS s)"
}

# The heavy gate weight reserves 3/8 of the machine's gate slots (Weight::slots in
# xtask/gate/src/gate/table.rs), and each lean process may use all of them because Lean's task
# pool idles the threads a module's proofs can't use.
CORES=$(sysctl -n hw.ncpu 2>/dev/null || nproc)
readonly LEAN_THREADS=${LEAN_CHECK_THREADS:-$(( (CORES * 3 + 7) / 8 ))}
# A module needs a core of the gate's share, so no more modules than that run at once.
readonly LEAN_JOBS_MAX=${LEAN_CHECK_JOBS:-$LEAN_THREADS}

memory_total_mb() {
  local bytes
  if bytes=$(sysctl -n hw.memsize 2>/dev/null); then
    echo $(( bytes / 1048576 ))
  else
    awk '/^MemTotal:/ { print int($2 / 1024) }' /proc/meminfo
  fi
}

memory_free_percent() {
  if command -v memory_pressure >/dev/null; then
    memory_pressure | awk -F': ' '/free percentage/ { gsub("%", "", $2); print $2 + 0 }'
  else
    awk '/^MemTotal:/ { t = $2 } /^MemAvailable:/ { a = $2 } END { print int(a * 100 / t) }' /proc/meminfo
  fi
}

# The 1-minute load average, in hundredths.
load_hundredths() {
  { sysctl -n vm.loadavg 2>/dev/null || cat /proc/loadavg; } | tr -d '{}' | awk '{ print int($1 * 100) }'
}

# lean_slots <running> prints how many modules may run at once now: the gate's core share, less
# what free memory above the floor can't hold at MODULE_MEMORY_MB each, scaled down on a loaded
# machine. One module always may.
lean_slots() {
  local running=$1 slots=$LEAN_JOBS_MAX free spare by_memory load
  free=$(memory_free_percent)
  if [[ "$free" =~ ^[0-9]+$ ]]; then
    spare=$(( MEMORY_TOTAL_MB * (free - MEMORY_FREE_FLOOR_PERCENT) / 100 ))
    (( spare > 0 )) || spare=0
    by_memory=$(( running + spare / MODULE_MEMORY_MB ))
    (( by_memory >= slots )) || slots=$by_memory
  fi
  load=$(load_hundredths)
  if [[ "$load" =~ ^[0-9]+$ ]] && (( load > CORES * LOAD_BACKOFF_PERCENT )); then
    slots=$(( slots * CORES * LOAD_BACKOFF_PERCENT / load ))
  fi
  (( slots >= 1 )) || slots=1
  echo "$slots"
}

# workspace_lean_path prints the workspace's LEAN_PATH, regenerating lake-manifest.json when the
# workspace's lakefile has changed. The manifest only records the path packages and the
# dependencies the Aeneas install pins, so regenerating it fetches nothing.
workspace_lean_path() {
  local lock="$LEAN_WORKSPACE/.lake/env.lock" waited=0 owner digest status=0 path
  mkdir -p "$LEAN_WORKSPACE/.lake"
  until mkdir "$lock" 2>/dev/null; do
    owner=$(cat "$lock/pid" 2>/dev/null || true)
    if [[ -n "$owner" ]] && ! kill -0 "$owner" 2>/dev/null; then
      rm -rf "$lock"
      continue
    fi
    (( waited < WORKSPACE_LOCK_WAIT_SECONDS )) \
      || fail "waited $waited s for check $owner to resolve the workspace; remove $lock if it is gone"
    sleep 1
    waited=$(( waited + 1 ))
  done
  echo "$$" >"$lock/pid"
  digest=$(shasum -a 256 <"$LEAN_WORKSPACE/lakefile.lean" | cut -c1-64)
  if [[ "$(cat "$LEAN_WORKSPACE/.lake/manifest.digest" 2>/dev/null)" != "$digest" ]]; then
    rm -f "$LEAN_WORKSPACE/lake-manifest.json"
  fi
  path=$(cd "$LEAN_WORKSPACE" && lake env printenv LEAN_PATH 2>"$work/lake.log") || status=$?
  if (( status == 0 )); then
    echo "$digest" >"$LEAN_WORKSPACE/.lake/manifest.digest"
  fi
  rm -rf "$lock"
  (( status == 0 )) || { cat "$work/lake.log" >&2; fail "lake could not resolve the workspace"; }
  tail -1 <<<"$path"
}

check_pins() {
  local lean_version
  step "version pins"
  lean_version=$(lean --version)
  [[ "$lean_version" == "$LEAN_VERSION_PREFIX"*"$LEAN_COMMIT" ]] || fail "lean is '$lean_version'"
  [[ "$(lake --version)" == "$LAKE_VERSION" ]] || fail "lake is '$(lake --version)', want '$LAKE_VERSION'"
  [[ "$(cat "$LEAN_WORKSPACE/lean-toolchain")" == "$LEAN_TOOLCHAIN" ]] || fail "lean/lean-toolchain is not $LEAN_TOOLCHAIN"
  [[ "$(cat lean-toolchain)" == "$LEAN_TOOLCHAIN" ]] || fail "lean-toolchain is not $LEAN_TOOLCHAIN"
  if [[ -n "${CRATE:-}" ]]; then
    [[ "$(aeneas -version)" == "$AENEAS_VERSION" ]] || fail "aeneas is '$(aeneas -version)', want '$AENEAS_VERSION'"
    [[ "$(charon version)" == "$CHARON_VERSION" ]] || fail "charon is '$(charon version)', want '$CHARON_VERSION'"
  fi
}

# externals_of <extraction dir> <TypesExternal|FunsExternal> prints the items the extraction in
# <extraction dir> left external there. Aeneas puts a long name on the line after `axiom`.
externals_of() {
  [[ ! -f "$1/extract/$2_Template.lean" ]] \
    || awk 'named && NF { print $1; named = 0 } $1 == "axiom" { if (NF > 1) print $2; else named = 1 }' \
      "$1/extract/$2_Template.lean" | LC_ALL=C sort | paste -sd' ' -
}

# extraction_setting <extraction> <setting> sets the array `setting` to the extraction's value of
# the setting: <setting> itself for the host extraction (an empty name), <extraction>_<setting>
# for one of EXTRACTIONS. Bash 3.2, which macOS ships, has no namerefs, hence the eval; the name
# comes from check.sh and is checked against EXTRACTION_NAME first.
extraction_setting() {
  local var=${1:+$1_}$2
  eval "setting=(\${$var[@]+\"\${$var[@]}\"})"
}

# The name of one of EXTRACTIONS: a Lean module name component, which also prefixes its settings.
readonly EXTRACTION_NAME='^[A-Z][A-Za-z0-9]*$'

# type_block <Types.lean> <type> prints the declaration of one type of an extraction, with its
# doc comment: the lines from the comment to the next one or to the end of the namespace.
type_block() {
  awk -v type="$2" '
    function flush() { if (found) printf "%s", block; block = ""; found = 0 }
    /^\/-- / { flush() }
    /^(end|namespace) / { flush(); next }
    { block = block $0 "\n" }
    $1 ~ /^(inductive|structure|def|abbrev|class)$/ && $2 == type { found = 1 }
    END { flush() }' "$1"
}

# share_host_types <extraction> <dir> drops the types in N_HOST_TYPES from <dir>/extract/Types.lean,
# which the host extraction declares the same, and fails when one differs or names a type of the
# extraction that isn't shared.
share_host_types() {
  local name=$1 file=$2/extract/Types.lean host=$work/extract/Types.lean type other block hostblock shared
  extraction_setting "$name" HOST_TYPES
  shared=" ${setting[*]-} "
  for type in ${setting[@]+"${setting[@]}"}; do
    block=$(type_block "$file" "$type")
    hostblock=$(type_block "$host" "$type")
    [[ -n "$hostblock" ]] || fail "${name}_HOST_TYPES lists $type, which the host extraction doesn't declare"
    [[ "$block" == "$hostblock" ]] || fail "${name}_HOST_TYPES lists $type, which the two extractions declare differently"
    for other in $(sed -nE 's/^(inductive|structure|def|abbrev|class) ([^ ]+).*/\2/p' "$file"); do
      [[ "$shared" == *" $other "* ]] && continue
      # grep reads the whole block (no -q), so printf never fails with SIGPIPE under pipefail.
      if printf '%s' "$block" | grep -wF -- "$other" >/dev/null; then
        fail "${name}_HOST_TYPES lists $type, whose declaration names $other, which isn't shared"
      fi
    done
  done
  for type in ${setting[@]+"${setting[@]}"}; do
    awk -v type="$type" '
      function flush() { if (!found) printf "%s", block; block = ""; found = 0 }
      /^\/-- / { flush() }
      /^(end|namespace) / { flush(); print; next }
      { block = block $0 "\n" }
      $1 ~ /^(inductive|structure|def|abbrev|class)$/ && $2 == type { found = 1 }
      END { flush() }' "$file" >"$file.shared"
    mv "$file.shared" "$file"
  done
}

# extract <extraction> runs Charon and Aeneas for the host extraction (an empty name) into $work,
# or for one of EXTRACTIONS into $work/<extraction>, checks their logs and the items left
# external, and appends the generated files to GENERATED and the committed Types.lean and Funs.lean
# to EXTRACTED.
extract() {
  # The default sysroot: where Miri is installed on Charon's toolchain, Charon otherwise builds one
  # with the standard library's MIR, and then finds none of the dependencies cargo compiled.
  local name=$1 dir=$work charon_args=(cargo --preset aeneas --sysroot default) cargo_args=(${CARGO_ARGS[@]+-- "${CARGO_ARGS[@]}"}) aeneas_args=("${AENEAS_ARGS[@]}")
  local setting item key prefix file module=$LIB target offline=()
  if [[ -n "$name" ]]; then
    [[ "$name" =~ $EXTRACTION_NAME ]] || fail "EXTRACTIONS lists '$name', want a name such as Wasm32"
    dir=$work/$name
    module=$LIB/$name
    extraction_setting "$name" TARGET
    target=${setting[*]-}
    [[ -n "$target" ]] || fail "check.sh sets no ${name}_TARGET"
    cargo_args=(-- --target "$target" ${CARGO_ARGS[@]+"${CARGO_ARGS[@]}"})
    extraction_setting "$name" RUSTC_ARGS
    for item in ${setting[@]+"${setting[@]}"}; do
      charon_args+=("--rustc-arg=$item")
    done
    extraction_setting "$name" BUILD_STD
    item=${setting[*]-}
    if [[ -n "$item" ]]; then
      cargo_args+=("-Zbuild-std=$item")
      offline=(env CARGO_NET_OFFLINE=true)
    fi
    extraction_setting "$name" NAMESPACE
    item=${setting[*]-}
    if [[ -z "$item" ]]; then
      item=$(sed -n 's/^name *= *"\(.*\)"/\1/p' "$CRATE/Cargo.toml" | head -1 | tr - _).$(echo "$name" | tr '[:upper:]' '[:lower:]')
    fi
    aeneas_args+=(-namespace "$item" -subdir "$module")
    echo "  $name: $target, namespace $item"
  fi
  extraction_setting "$name" START_FROM
  for item in ${setting[@]+"${setting[@]}"}; do
    charon_args+=(--start-from "$item")
  done
  extraction_setting "$name" CHARON_ARGS
  charon_args+=(${setting[@]+"${setting[@]}"})
  key=$(extraction_key "$REPO" "$CRATE" "$LIB" "${charon_args[@]}" ${cargo_args[@]+"${cargo_args[@]}"} "${aeneas_args[@]}")
  if extraction_restore "$key" "$dir"; then
    echo "  from the cache"
  else
    mkdir -p "$dir/extract"
    (cd "$CRATE" && ${offline[@]+"${offline[@]}"} charon "${charon_args[@]}" --dest-file "$dir/extract/$LIB.llbc" ${cargo_args[@]+"${cargo_args[@]}"}) \
      >"$dir/charon.log" 2>&1 || { cat "$dir/charon.log" >&2; fail "charon${name:+ ($name)}"; }
    aeneas "${aeneas_args[@]}" -dest "$dir/extract" "$dir/extract/$LIB.llbc" \
      >"$dir/aeneas.log" 2>&1 || { cat "$dir/aeneas.log" >&2; fail "aeneas${name:+ ($name)}"; }
    # Aeneas writes a subdirectory's files under -subdir; the cache holds one flat directory.
    if [[ -n "$name" ]]; then
      for file in "$dir/extract/$module"/*.lean; do
        mv "$file" "$dir/extract/"
      done
      rm -rf "$dir/extract/${LIB%%/*}"
    fi
    extraction_store "$key" "$dir"
  fi
  # The last grep reads all its input (no -q): under pipefail, an early exit would fail the
  # upstream greps with SIGPIPE and make a match read as no match.
  if grep -v "$MANIFEST_LINTS" "$dir/charon.log" | grep -v "$UNSTABLE_FEATURE" | grep -i 'warning\|error' >/dev/null; then
    cat "$dir/charon.log" >&2
    fail "charon reported a warning${name:+ ($name)}"
  fi
  if grep -qi 'warning\|error' "$dir/aeneas.log"; then
    cat "$dir/aeneas.log" >&2
    fail "aeneas reported a warning${name:+ ($name)}"
  fi
  extraction_setting "$name" EXTERNAL_TYPES
  item=$(externals_of "$dir" TypesExternal)
  [[ "$item" == "${setting[*]-}" ]] \
    || fail "the extraction's external types${name:+ ($name)} are '$item', want '${setting[*]-}'"
  extraction_setting "$name" EXTERNAL_FUNS
  item=$(externals_of "$dir" FunsExternal)
  [[ "$item" == "${setting[*]-}" ]] \
    || fail "the extraction's external functions${name:+ ($name)} are '$item', want '${setting[*]-}'"
  for item in TypesExternal FunsExternal; do
    if [[ -z "$(externals_of "$dir" "$item")" ]] && compgen -G "$dir/extract/$item*.lean" >/dev/null; then
      fail "the extraction${name:+ ($name)} has opaque items in $item.lean"
    fi
  done
  if [[ "${RELATIVE_SOURCES:-false}" == true ]]; then
    prefix=$(git -C "$CRATE" rev-parse --show-prefix)
    for file in Types Funs; do
      sed "s|Source: '$prefix|Source: '|" "$dir/extract/$file.lean" >"$dir/extract/$file.lean.rel"
      mv "$dir/extract/$file.lean.rel" "$dir/extract/$file.lean"
    done
  fi
  [[ -z "$name" ]] || share_host_types "$name" "$dir"
  # A further extraction's files sit beside $work/extract, where GENERATED's paths start.
  GENERATED+=("$module/Types.lean:${name:+../$name/extract/}Types.lean"
    "$module/Funs.lean:${name:+../$name/extract/}Funs.lean")
  EXTRACTED+=("$module/Types.lean" "$module/Funs.lean")
}

check_extraction() {
  local entry committed name
  step "extracting $(realpath --relative-to="$REPO" "$CRATE" 2>/dev/null || echo "$CRATE") with Charon and Aeneas"
  source "$LEAN_HARNESS/extraction-cache.sh"
  extraction_cache_init "$LEAN_WORKSPACE/.lake/extractions"
  GENERATED=()
  EXTRACTED=()
  extract ''
  for name in ${EXTRACTIONS[@]+"${EXTRACTIONS[@]}"}; do
    extract "$name"
  done
  if declare -F extraction_extra >/dev/null; then
    extraction_extra "$work"
  fi

  step "comparing the extraction with the committed files"
  for entry in "${GENERATED[@]}"; do
    committed=${entry%%:*}
    name=${entry#*:}
    if $regen; then
      mkdir -p "$(dirname "$committed")"
      cp "$work/extract/$name" "$committed"
    elif ! diff -u "$committed" "$work/extract/$name"; then
      fail "$committed differs from a fresh extraction; run ./check.sh --regen and repair the proofs without weakening any theorem"
    fi
  done

  step "rejecting opaque and axiomatized items in the extraction"
  if grep -nE '^\s*(axiom|opaque)\b' "${EXTRACTED[@]}"; then
    fail "the extraction declares an opaque or axiomatized item"
  fi
  # The pinned Aeneas library puts the slice that `get_mut(k..)` gives back in front of the old
  # suffix, in place of behind the first `k` elements. Its `get_mut(k..end)` is right.
  for name in "${EXTRACTED[@]}"; do
    if tr -s '[:space:]' ' ' <"$name" \
      | grep 'Slice\.get_mut (core\.slice\.index\.SliceIndexRangeFromUsizeSlice' >/dev/null; then
      fail "$name calls get_mut(k..), which Aeneas models wrongly; write get_mut(k..end) in the Rust"
    fi
  done
}

# The module graph. Node i is module node_modules[i] (a path such as U256num/Proofs/Div) in package
# directory node_dirs[i]; node_index_<name> maps a module back to its node.
node_dirs=()
node_modules=()
node_imports=()
node_states=()
node_pids=()
node_keys=()
WORKSPACE_PACKAGES=()

node_var() {
  local name=${1//\//__}
  echo "node_index_${name//./_}"
}

node_of() {
  local var
  var=$(node_var "$1")
  echo "${!var:-}"
}

imports_of() {
  sed -nE 's/^(public[[:space:]]+)?(meta[[:space:]]+)?import[[:space:]]+(all[[:space:]]+)?([[:alnum:]_.]+).*/\4/p' "$1" \
    | tr . / | paste -sd' ' -
}

# add_node <package dir> <module> adds the module and, through their imports, every workspace
# module it needs. An import no workspace package provides comes prebuilt with Aeneas or Lean.
add_node() {
  local dir=$1 module=$2 import package found index
  [[ -z "$(node_of "$module")" ]] || return 0
  index=${#node_modules[@]}
  printf -v "$(node_var "$module")" '%s' "$index"
  node_dirs+=("$dir")
  node_modules+=("$module")
  node_imports+=("$(imports_of "$dir/$module.lean")")
  node_states+=(pending)
  node_pids+=(-)
  node_keys+=(-)
  for import in ${node_imports[$index]}; do
    found=
    for package in "$dir" ${WORKSPACE_PACKAGES[@]+"${WORKSPACE_PACKAGES[@]}"}; do
      if [[ -f "$package/$import.lean" ]]; then
        found=$package
        break
      fi
    done
    [[ -z "$found" ]] || add_node "$found" "$import"
  done
}

# The order ready modules start in: the longest chain of importers first, each module weighted
# by its last compile time, or by its length before it has one.
schedule_order() {
  local index import weight
  for index in "${!node_modules[@]}"; do
    weight=$(cat "$DURATIONS/${node_modules[$index]//\//.}" 2>/dev/null \
      || echo $(( $(wc -l <"${node_dirs[$index]}/${node_modules[$index]}.lean") / 100 + 1 )))
    printf '%s %s' "$index" "$weight"
    for import in ${node_imports[$index]}; do
      printf ' %s' "$(node_of "$import")"
    done
    printf '\n'
  done | awk '{ weight[$1] = $2; for (i = 3; i <= NF; i++) if ($i != "") importer[$i] = importer[$i] " " $1; n = NR }
    END {
      for (round = 0; round <= n; round++) {
        changed = 0
        for (v = 0; v < n; v++) {
          best = 0; split(importer[v], up, " ")
          for (u in up) if (chain[up[u]] > best) best = chain[up[u]]
          if (chain[v] != weight[v] + best) { chain[v] = weight[v] + best; changed = 1 }
        }
        if (!changed) break
      }
      for (v = 0; v < n; v++) print chain[v], v
    }' | sort -k1,1nr -k2,2n | cut -d' ' -f2
}

log_of() {
  echo "$work/$(echo "$1" | tr / _).log"
}

compile() {
  local began=$SECONDS
  mkdir -p "$lib/$(dirname "$2")"
  module_build "$1" "$2" "$3" "$lib" "$(log_of "$2")" || return
  timing "$2" "$began"
  if [[ "$MODULE_CACHED" == false ]] && ! $profile; then
    echo "$(( SECONDS - began ))" >"$DURATIONS/${2//\//.}"
  fi
}

# Each module's wall and CPU seconds go on its progress line, so the gate log shows where the
# check's time goes. `times` reports the calling subshell's waited-for children: the one lean.
timing() {
  times >"$(log_of "$1").time"
  echo "$(( SECONDS - $2 )) $MODULE_CACHED" >>"$(log_of "$1").time"
}

took() {
  awk 'NR == 2 { for (i = 1; i <= 2; i++) { split($i, t, /[ms]/); cpu += t[1] * 60 + t[2] } }
    NR == 3 { wall = $1; cached = $2 == "true" }
    END { if (cached) printf "%d s, from the cache", wall; else printf "%d s, %d s CPU", wall, cpu + 0.5 }' \
    "$(log_of "$1").time"
}

ready() {
  local import index
  for import in ${node_imports[$1]}; do
    index=$(node_of "$import")
    [[ -z "$index" || "${node_states[$index]}" == compiled ]] || return 1
  done
}

# key_of <index> prints the module's cache key, from the keys of the workspace modules it imports.
key_of() {
  local import index keys=()
  for import in ${node_imports[$1]}; do
    index=$(node_of "$import")
    [[ -z "$index" ]] || keys+=("${node_keys[$index]}")
  done
  module_key "${node_dirs[$1]}" "${node_modules[$1]}" ${keys[@]+"${keys[@]}"}
}

compile_all() {
  local index module running=0 remaining=${#node_modules[@]} order slots
  order=$(schedule_order)
  mkfifo "$work/compiled"
  exec 3<>"$work/compiled"
  while (( remaining > 0 )); do
    slots=$(lean_slots "$running")
    for index in $order; do
      (( running < slots )) || break
      if [[ "${node_states[$index]}" == pending ]] && ready "$index"; then
        node_states[index]=running
        node_keys[index]=$(key_of "$index")
        running=$(( running + 1 ))
        {
          status=0
          compile "${node_dirs[$index]}" "${node_modules[$index]}" "${node_keys[$index]}" || status=$?
          echo "$index" >&3
          exit "$status"
        } &
        node_pids[index]=$!
      fi
    done
    (( running > 0 )) || fail "the imports of the modules left to compile form a cycle"
    read -r -u 3 index
    running=$(( running - 1 ))
    remaining=$(( remaining - 1 ))
    module=${node_modules[$index]}
    if ! wait "${node_pids[$index]}"; then
      cat "$(log_of "$module")" >&2
      fail "$module.lean does not compile"
    fi
    if grep -nE '(^|: )(error|warning: declaration uses .sorry.)' "$(log_of "$module")"; then
      fail "$module.lean reported an error or a sorry"
    fi
    echo "  $module $(took "$module")$( (( running > 0 )) && echo ", $running running")"
    node_states[index]=compiled
  done
  exec 3>&-
}

# profile_report writes each declaration's profiled seconds, elaborating its proof and checking it
# in the kernel, with its module, slowest first, to the package's profile file, keeps each
# module's trace beside it, and prints the slowest. Proofs elaborate on Lean's task pool
# (Elab.async), as in the gate, so a declaration's seconds include waiting for a thread.
profile_report() {
  local dir="$LEAN_WORKSPACE/.lake/profiles" out index
  out="$dir/$LIB.tsv"
  rm -rf "${dir:?}/$LIB"
  mkdir -p "$dir/$LIB"
  for index in "${!node_modules[@]}"; do
    cp "$(log_of "${node_modules[$index]}")" "$dir/$LIB/$(echo "${node_modules[$index]}" | tr / .).log"
    awk -v module="${node_modules[$index]}" '
      function seconds(field) { return substr(field, 2, length(field) - 2) + 0 }
      /^\[Elab\.async\] \[[0-9.]+\] .* elaborating proof of / { elab[$NF] += seconds($2); seen[$NF] = 1 }
      /^ *\[Kernel\] \[[0-9.]+\] .* typechecking declarations \[/ {
        name = $0; sub(/.*typechecking declarations \[/, "", name); sub(/[],].*/, "", name)
        sub(/^ */, ""); kernel[name] += seconds($2); seen[name] = 1
      }
      END { for (name in seen) printf "%.3f\t%.3f\t%.3f\t%s\t%s\n", elab[name] + kernel[name], elab[name], kernel[name], module, name }' \
      "$(log_of "${node_modules[$index]}")"
  done | sort -t$'\t' -k1,1nr >"$out"
  echo "  the slowest of $(wc -l <"$out" | tr -d ' ') declarations over $PROFILE_THRESHOLD_MS ms, as total = proof + kernel seconds ($out):"
  head -"$PROFILE_TOP" "$out" | awk -F'\t' '{ printf "  %7.2f = %6.2f + %6.2f  %s  %s\n", $1, $2, $3, $4, $5 }'
}


# The escape-hatch hits ("<file>:<line>:<text>") less each `axiom <name> : ...` line that its
# package's axioms.allowed names for that module; a malformed allowance line fails the check.
drop_allowed_axioms() {
  local hits=$1 dir module name extra
  for dir in $(printf '%s\n' "${node_dirs[@]}" | LC_ALL=C sort -u); do
    [[ -f "$dir/axioms.allowed" ]] || continue
    while read -r module name extra; do
      [[ -z "$module" || "$module" == \#* ]] && continue
      [[ -n "$name" && -z "$extra" && -f "$dir/$module.lean" ]] \
        || fail "$dir/axioms.allowed: expected '<module> <axiom name>' of an existing module, got '$module $name $extra'"
      hits=$(awk -v prefix="$dir/$module.lean:" -v decl="axiom $name : " '
        index($0, prefix) == 1 {
          rest = substr($0, length(prefix) + 1)
          sub(/^[0-9]+:/, "", rest)
          if (index(rest, decl) == 1) next
        }
        { print }' <<<"$hits")
    done <"$dir/axioms.allowed"
  done
  printf '%s' "$hits"
}
lean_check() {
  local module sources deps entry
  cd "$LEAN_PACKAGE"
  local started
  started=$(date +%s)
  [[ -n "${LIB:-}" ]] || fail "check.sh sets no LIB"
  [[ "$LEAN_THREADS" =~ ^[1-9][0-9]*$ ]] || fail "LEAN_CHECK_THREADS is '$LEAN_THREADS', want a positive integer"
  [[ "$LEAN_JOBS_MAX" =~ ^[1-9][0-9]*$ ]] || fail "LEAN_CHECK_JOBS is '$LEAN_JOBS_MAX', want a positive integer"
  [[ "$PROFILE_THRESHOLD_MS" =~ ^[0-9]+$ ]] || fail "LEAN_CHECK_PROFILE_MS is '$PROFILE_THRESHOLD_MS', want a whole number"
  [[ -n "${AENEAS_ARGS+set}" ]] || AENEAS_ARGS=("${DEFAULT_AENEAS_ARGS[@]}")
  regen=false
  profile=false
  full=false
  case "${1:-}" in
    '') ;;
    --regen) regen=true ;;
    --profile) profile=true ;;
    --full) full=true ;;
    *) fail "unknown argument: $1" ;;
  esac
  [[ "${AXIOM_AUDIT:-true}" =~ ^(true|false)$ ]] || fail "AXIOM_AUDIT is '$AXIOM_AUDIT', want true or false"
  [[ -n "${VECTORS:-}" || -z "${VECTOR_RUNS[*]-}" ]] || fail "check.sh sets VECTOR_RUNS but no VECTORS"
  vector_runs=('')
  [[ -z "${VECTOR_RUNS+set}" ]] || vector_runs=("${VECTOR_RUNS[@]}")
  official=false
  if $full; then
    [[ -n "${VECTOR_RUNS_FULL+set}" ]] || fail "check.sh sets no VECTOR_RUNS_FULL for --full"
    vector_runs=("${VECTOR_RUNS_FULL[@]}")
    if [[ -n "${OFFICIAL:-}" ]]; then
      official=true
      [[ -d "${LEAN_CHECK_OFFICIAL_SOURCES:-}" ]] \
        || fail "--full needs LEAN_CHECK_OFFICIAL_SOURCES set to the directory of the downloads $OFFICIAL lists and pins by SHA-256 (CONTRIBUTING.md); it is ${LEAN_CHECK_OFFICIAL_SOURCES:-unset}"
      "${LEAN_CHECK_OFFICIAL_PYTHON:-python3}" -I -c "import hashlib; hashlib.new('sha512_224')" 2>/dev/null \
        || fail "--full needs LEAN_CHECK_OFFICIAL_PYTHON set to a Python built on OpenSSL, such as Homebrew's /opt/homebrew/bin/python3: ${LEAN_CHECK_OFFICIAL_PYTHON:-python3} lacks SHA-512/224"
    fi
  fi
  STEPS=$(( 4 + $( [[ -n "${CRATE:-}" ]] && echo 3 || echo 0 ) + $( [[ "${AXIOM_AUDIT:-true}" == true ]] && echo 1 || echo 0 ) \
    + $( [[ -f Parity.lean ]] && echo 1 || echo 0 ) + $( [[ -n "${VECTORS:-}" ]] && echo 1 || echo 0 ) \
    + $( $official && echo 1 || echo 0 ) ))
  MEMORY_TOTAL_MB=$(memory_total_mb)

  mkdir -p "$LEAN_WORKSPACE/.lake"
  work=$(mktemp -d "$LEAN_WORKSPACE/.lake/check.XXXXXX")
  trap 'jobs -p | xargs -r kill 2>/dev/null; rm -rf "$work"' EXIT

  check_pins
  [[ -z "${CRATE:-}" ]] || check_extraction

  step "resolving the workspace"
  deps=()
  for entry in $(workspace_lean_path | tr ':' ' '); do
    case $entry in
      "$REPO"/*/.lake/build/lib/lean) WORKSPACE_PACKAGES+=("${entry%/.lake/build/lib/lean}") ;;
      "$REPO"/*) ;;
      *) deps+=("$entry") ;;
    esac
  done
  (( ${#deps[@]} > 0 )) || fail "lake could not resolve LEAN_PATH"
  # grep reads all of printf's output (no -q), so printf never fails with SIGPIPE under pipefail.
  printf '%s\n' ${WORKSPACE_PACKAGES[@]+"${WORKSPACE_PACKAGES[@]}"} | grep -xF "$LEAN_PACKAGE" >/dev/null \
    || fail "$(realpath --relative-to="$REPO" "$LEAN_PACKAGE") is not in the workspace; add its require line to lean/lakefile.lean"
  # A directory with its own lakefile is another package, such as ecc's curves-vectors, with its
  # own check.
  local nested
  nested=$(find . -name .lake -prune -o -name lakefile.lean ! -path ./lakefile.lean -print | sed 's|^\./||; s|lakefile\.lean$||' | paste -sd' ' -)
  for module in $(find . -name .lake -prune -o -name '*.lean' ! -name lakefile.lean -print | sed 's|^\./||; s|\.lean$||' \
      | awk -v nested="$nested" 'BEGIN { n = split(nested, dirs, " ") }
        { for (i = 1; i <= n; i++) if (dirs[i] != "" && index($0, dirs[i]) == 1) next; print }' | LC_ALL=C sort); do
    add_node "$LEAN_PACKAGE" "$module"
  done
  if [[ "${AXIOM_AUDIT:-true}" == true ]]; then
    [[ -n "$(node_of "$LIB/Audit")" ]] || fail "$LIB/Audit.lean is missing"
  fi
  [[ -z "${VECTORS:-}" || -n "$(node_of "${VECTORS//.//}")" ]] || fail "the vector runner ${VECTORS:-} has no module"
  echo "  ${#node_modules[@]} modules from $(printf '%s\n' "${node_dirs[@]}" | sort -u | wc -l | tr -d ' ') packages"

  step "rejecting sorry, admit, axioms and unchecked tactics"
  sources=$( { echo ./lakefile.lean; for module in "${!node_modules[@]}"; do echo "${node_dirs[$module]}/${node_modules[$module]}.lean"; done; } )
  local hatches
  hatches=$(grep -nE "$ESCAPE_HATCHES" $sources || true)
  hatches=$(drop_allowed_axioms "$hatches")
  if [[ -n "$hatches" ]]; then
    printf '%s\n' "$hatches"
    fail "a source contains an escape hatch"
  fi

  local deps_path
  deps_path=$(IFS=:; echo "${deps[*]}")
  lib="$work/lib"
  export LEAN_PATH="$lib:$deps_path"
  DURATIONS="$LEAN_WORKSPACE/.lake/durations"
  mkdir -p "$DURATIONS"
  source "$LEAN_HARNESS/module-cache.sh"
  module_cache_init "$LEAN_WORKSPACE/.lake/modules" "$deps_path"
  if $profile; then
    MODULE_CACHE_BYPASS=true
    LEAN_EXTRA_ARGS=(-Dtrace.profiler=true "-Dtrace.profiler.threshold=$PROFILE_THRESHOLD_MS")
  fi
  step "compiling ${#node_modules[@]} modules with lean -M $LEAN_MEMORY_MB, at most $LEAN_JOBS_MAX at once as memory and load allow, $LEAN_THREADS threads each$($profile && echo ", profiled")"
  compile_all
  if $profile; then
    profile_report
  fi

  if [[ "${AXIOM_AUDIT:-true}" == true ]]; then
    step "axiom audit"
    grep -E "^'|^axiom-audit:" "$(log_of "$LIB/Audit")" | sed 's/[[:space:]]*$//' >"$work/axioms.actual"
    cat "$work/axioms.actual"
    if $regen; then
      cp "$work/axioms.actual" axioms.expected
    fi
    diff -u axioms.expected "$work/axioms.actual" || fail "the headline theorems' axioms differ from axioms.expected"
  fi

  if [[ -f Parity.lean ]]; then
    step "parity: the Lean model and the Rust crate on parity/vectors.txt"
    [[ -n "${PARITY_TEST[*]-}" ]] || fail "check.sh sets no PARITY_TEST for Parity.lean"
    source "$LEAN_HARNESS/native-exe.sh"
    native_exe Parity "$lib" "$work/native" "$LEAN_WORKSPACE/.lake/native" "${node_keys[$(node_of Parity)]}"
    parity_run "$work/native" parity/vectors.txt >"$work/parity.out"
    cmp "$work/parity.out" parity/expected.txt || fail "the Lean model differs from parity/expected.txt"
    (cd "$REPO" && cargo test --locked --release "${PARITY_TEST[@]}") >"$work/cargo.log" 2>&1 \
      || { cat "$work/cargo.log" >&2; fail "the Rust crate differs from parity/expected.txt"; }
    echo "  $(wc -l <parity/vectors.txt | tr -d ' ') vectors agree"
  fi

  if $official; then
    step "official sets: $OFFICIAL --full from $LEAN_CHECK_OFFICIAL_SOURCES"
    "${LEAN_CHECK_OFFICIAL_PYTHON:-python3}" -I "$OFFICIAL" "$LEAN_CHECK_OFFICIAL_SOURCES" --full 2>&1 \
      | sed 's/^/    /' \
      || fail "$OFFICIAL could not write the full sets"
    git diff --quiet -- "$(dirname "$OFFICIAL")" \
      || fail "$OFFICIAL wrote a sample that differs from the committed one: git diff -- $(dirname "$OFFICIAL")"
  fi

  if [[ -n "${VECTORS:-}" ]]; then
    step "vectors: ${#vector_runs[@]} run(s) of $VECTORS"
    source "$LEAN_HARNESS/native-exe.sh"
    native_exe "$VECTORS" "$lib" "$work/native" "$LEAN_WORKSPACE/.lake/native" "${node_keys[$(node_of "${VECTORS//.//}")]}"
    local run began
    for run in "${vector_runs[@]}"; do
      began=$SECONDS
      echo "  $VECTORS ${run:-(no arguments)}:"
      # Word splitting is the point: each run is an argument list. The runner's lines go to the
      # log as they come, so a gate log shows each suite's verdict.
      # shellcheck disable=SC2086
      "$work/native/$VECTORS" $run 2>&1 | sed 's/^/    /' \
        || fail "$VECTORS ${run:-(no arguments)} failed"
      echo "  passed in $(( SECONDS - began )) s"
    done
  fi

  echo "check: OK in $(( $(date +%s) - started )) s"
}
