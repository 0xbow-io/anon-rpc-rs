# Sourced by check.sh for a package with a Parity.lean or a vector runner, once the compile step
# has written each module's .olean and C file to the lib directory and set LEAN_PATH. `lean --run`
# interprets a module, so the check links the root module and every module it imports into a
# native executable instead, as `lake build` would for a `lean_exe`. Lake can't build it here: it
# would write the dependencies' objects into the shared, read-only Aeneas install.

# The dependencies' C files come prebuilt with the install, so their objects are kept between runs
# in the cache directory, keyed by each C file's digest, the flags and the toolchain commit. They
# compile at -O0 because the executables run little of their code beyond the initializers.
readonly PARITY_DEPENDENCY_CFLAGS=-O0
readonly PARITY_PROJECT_CFLAGS=-O3

# native_exe <root module> <lib> <work dir> <object cache dir> <root's module key> builds
# <work dir>/<root module>, whose `main` is the root module's.
native_exe() {
  local root=$1 lib=$2 out=$3 cache=$4 key=$5 links toolchain module path entry source flags digest object
  local objects=()
  cache="$cache/$(lean --version | sed -n 's/.*commit \([0-9a-f]\{12\}\).*/\1/p')"
  [[ "$cache" != "$4/" ]] || fail "could not read the Lean commit"
  mkdir -p "$out" "$cache/links"
  # The root's module key fixes its import closure and every C file in it, so the object list a
  # build with the same key wrote is reused while its objects are all still cached.
  links="$cache/links/$key"
  if [[ -f "$links" ]]; then
    while read -r object; do
      [[ -f "$object" ]] || { objects=(); break; }
      objects+=("$object")
    done <"$links"
  fi
  if (( ${#objects[@]} == 0 )); then
    native_objects "$root" "$lib" "$out" "$cache"
    while read -r object; do
      objects+=("$object")
    done <"$out/objects.txt"
    cp "$out/objects.txt" "$links.$$" && mv -f "$links.$$" "$links"
  fi
  leanc -o "$out/$root" "${objects[@]}" >"$out/link.log" 2>&1 || { cat "$out/link.log" >&2; fail "leanc could not link $root"; }
}

# native_objects <root module> <lib> <work dir> <object cache dir> writes <work dir>/objects.txt,
# the objects of the root and every module it imports, compiling the ones the cache lacks.
native_objects() {
  local root=$1 lib=$2 out=$3 cache=$4 toolchain module path entry source flags digest

  # The environment's module list is the transitive import closure: every module whose
  # initializer the executable calls. `import Lean` gives the probe `CoreM` when the root imports
  # only the core library; Lean's own modules link from the toolchain's static libraries.
  printf '%s\n' 'import Lean' "import $root" 'open Lean in' '#eval show CoreM Unit from do' \
    '  for module in (← getEnv).header.moduleNames do IO.println module' >"$out/Closure.lean"
  lean "$out/Closure.lean" >"$out/modules.txt" 2>&1 && grep -qx "$root" "$out/modules.txt" \
    || { cat "$out/modules.txt" >&2; fail "could not list the modules $root imports"; }

  toolchain="$(lean --print-prefix)/lib/lean"
  while read -r module; do
    path=${module//.//}
    source=
    for entry in ${LEAN_PATH//:/ }; do
      [[ -f "$entry/$path.olean" ]] || continue
      if [[ "$entry" == "$toolchain" ]]; then
        # Init, Std, Lean and Lake are in the static libraries leanc links.
        source=-
      elif [[ "$entry" == "$lib" ]]; then
        source="$PARITY_PROJECT_CFLAGS $lib/$path.c"
      else
        source="$PARITY_DEPENDENCY_CFLAGS ${entry%/lib/lean}/ir/$path.c"
      fi
      break
    done
    [[ -n "$source" ]] || fail "no .olean for $module on LEAN_PATH"
    [[ "$source" == - ]] && continue
    [[ -f "${source#* }" ]] || fail "no C file for $module at ${source#* }"
    echo "$source"
  done <"$out/modules.txt" >"$out/sources.txt"

  cut -d' ' -f2- "$out/sources.txt" | xargs shasum -a 256 | cut -d' ' -f1 >"$out/digests.txt"
  [[ $(wc -l <"$out/digests.txt") -eq $(wc -l <"$out/sources.txt") ]] || fail "could not digest the C files"
  # One awk pass, not a shell loop: a read and a file test per line take half a minute for about
  # 1,800 modules under gate load. awk's getline fails on a file it can't open.
  paste -d' ' "$out/digests.txt" "$out/sources.txt" | awk -v cache="$cache" -v objects="$out/objects.txt" \
    -v missing="$out/missing.txt" '{ object = cache "/" $1 $2 ".o"; print object > objects
      if ((getline unused < object) < 0) print object, $2, $3 > missing; else close(object) }'
  touch "$out/missing.txt"
  # Each object is written under a temporary name and renamed, so a concurrent or interrupted run
  # never links a partial one.
  xargs -r -P "$LEAN_THREADS" -n 3 sh -c 'leanc -c "$1" -o "$0.$$" "$2" && mv "$0.$$" "$0"' \
    <"$out/missing.txt" >"$out/leanc.log" 2>&1 || { cat "$out/leanc.log" >&2; fail "leanc could not compile a C file"; }
}

# parity_run <work dir> <vectors> runs <work dir>/Parity on LEAN_THREADS interleaved shards of the
# vectors, the gate's thread share, and prints the results in the vectors' order. Interleaving
# spreads the slow operations, which the vectors file groups at its end.
parity_run() {
  local out=$1 vectors=$2 shard pids=() results=()
  awk -v shards="$LEAN_THREADS" -v prefix="$out/vectors." '{ print > (prefix ((NR - 1) % shards)) }' "$vectors"
  for (( shard = 0; shard < LEAN_THREADS; shard++ )); do
    [[ -f "$out/vectors.$shard" ]] || break
    "$out/Parity" "$out/vectors.$shard" >"$out/results.$shard" 2>"$out/errors.$shard" &
    pids+=("$!")
    results+=("$out/results.$shard")
  done
  for shard in "${!pids[@]}"; do
    wait "${pids[$shard]}" || { cat "$out/errors.$shard" >&2; fail "the parity executable failed"; }
  done
  awk -v shards="${#results[@]}" 'FNR == 1 { file++ } { line[file, FNR] = $0; lines[file] = FNR }
    END { for (row = 1; row <= lines[1]; row++) for (file = 1; file <= shards; file++) if (row <= lines[file]) print line[file, row] }' \
    "${results[@]}"
}
