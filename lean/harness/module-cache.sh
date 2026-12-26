# Sourced by check.sh. Every package's check keeps each compiled module in one cache under the
# workspace's .lake, so a module any check has compiled from the same inputs is reused, not
# compiled again: the amounts check reuses u256num's. When two checks need a module at once, the
# second waits for the first's compile.
#
# A module's key digests the toolchain and dependency pins, its source and the keys of the
# workspace modules it imports, so an edit to a module or to anything it imports, directly or
# not, gives it a new key and a stale build is never reused.

# The slowest module took about 6 minutes under the heaviest gate load seen, so a wait of an hour
# means the other check is stuck, not slow.
readonly MODULE_CACHE_WAIT_SECONDS=3600
readonly MODULE_CACHE_POLL_SECONDS=5
# An entry no check has used for this many days is deleted; each edit to an early module adds
# about 100 MB.
readonly MODULE_CACHE_KEEP_DAYS=7

# module_cache_init <cache dir> <dependency LEAN_PATH> sets the cache and the key of the pinned stack.
module_cache_init() {
  MODULE_CACHE_DIR=$1
  mkdir -p "$MODULE_CACHE_DIR"
  find "$MODULE_CACHE_DIR" -mindepth 1 -maxdepth 1 -mtime +"$MODULE_CACHE_KEEP_DAYS" -exec rm -rf {} + 2>/dev/null || true
  MODULE_CACHE_STACK=$({
    echo 'module-cache 2'
    lean --version
    aeneas -version
    echo "$2"
    grep '"rev"' "$LEAN_WORKSPACE/lake-manifest.json"
    echo "lean -M $LEAN_MEMORY_MB -o -i -c"
  } | shasum -a 256 | cut -c1-64)
  [[ ${#MODULE_CACHE_STACK} -eq 64 ]] || fail "could not digest the Lean stack"
}

# module_key <dir> <module> <import key>... prints the module's key.
module_key() {
  local dir=$1 module=$2
  shift 2
  { echo "$MODULE_CACHE_STACK"; echo "$module"; shasum -a 256 <"$dir/$module.lean"; printf '%s\n' "$@"; } \
    | shasum -a 256 | cut -c1-64
}

# module_build <dir> <module> <key> <lib> <log> puts the files lean writes for the module (the .olean
# and, for a `module` file, its .olean.server and .olean.private, the .ilean, the C file and the IR)
# in <lib> and lean's output in <log>, from the cache or by compiling it. It sets MODULE_CACHED.
# With MODULE_CACHE_BYPASS=true it compiles with LEAN_EXTRA_ARGS and neither reads nor fills the
# cache, as a profiled check does.
module_build() {
  local dir=$1 module=$2 key=$3 lib=$4 log=$5 entry lock owner waited=0 status=0 file ext
  if [[ "${MODULE_CACHE_BYPASS:-false}" == true ]]; then
    MODULE_CACHED=false
    module_compile "$dir" "$module" "$lib" "$log"
    return
  fi
  entry="$MODULE_CACHE_DIR/$key"
  lock="$entry.lock"
  MODULE_CACHED=false
  until [[ -f "$entry/ok" ]]; do
    if mkdir "$lock" 2>/dev/null; then
      # The check's own pid: its jobs end with it, and a lock whose check has died is taken over.
      echo "$$" >"$lock/pid"
      if [[ ! -f "$entry/ok" ]]; then
        module_compile "$dir" "$module" "$lib" "$log" || status=$?
        (( status != 0 )) || module_store "$entry" "$lib/$module" "$log"
        rm -rf "$lock"
        return "$status"
      fi
      rm -rf "$lock"
      break
    fi
    owner=$(cat "$lock/pid" 2>/dev/null || true)
    if [[ -n "$owner" ]] && ! kill -0 "$owner" 2>/dev/null; then
      rm -rf "$lock"
      continue
    fi
    if (( waited >= MODULE_CACHE_WAIT_SECONDS )); then
      echo "waited $waited s for check $owner to compile $module; remove $lock if it is gone" >"$log"
      return 1
    fi
    sleep "$MODULE_CACHE_POLL_SECONDS"
    waited=$(( waited + MODULE_CACHE_POLL_SECONDS ))
  done
  for file in "$entry"/files/*; do
    ext=${file##*/}
    ln -f "$file" "$lib/$module.$ext" 2>/dev/null || cp "$file" "$lib/$module.$ext"
  done
  cp "$entry/log" "$log"
  touch "$entry"
  MODULE_CACHED=true
}

module_compile() {
  local dir=$1 module=$2 lib=$3 log=$4
  (cd "$dir" && lean -M "$LEAN_MEMORY_MB" -j "$LEAN_THREADS" ${LEAN_EXTRA_ARGS[@]+"${LEAN_EXTRA_ARGS[@]}"} \
    -o "$lib/$module.olean" -i "$lib/$module.ilean" -c "$lib/$module.c" "$module.lean") >"$log" 2>&1
}

# Each file is written under a temporary name and renamed, and `ok` last, so a concurrent or
# interrupted check never reads a partial entry.
module_store() {
  local entry=$1 base=$2 log=$3 file ext
  mkdir -p "$entry/files"
  for file in "$base".*; do
    ext=${file#"$base".}
    { ln -f "$file" "$entry/files/.$ext.$$" 2>/dev/null || cp "$file" "$entry/files/.$ext.$$"; } \
      && mv -f "$entry/files/.$ext.$$" "$entry/files/$ext"
  done
  cp "$log" "$entry/log.$$" && mv -f "$entry/log.$$" "$entry/log"
  touch "$entry/ok.$$" && mv -f "$entry/ok.$$" "$entry/ok"
}
