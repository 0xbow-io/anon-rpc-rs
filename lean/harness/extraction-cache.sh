# Sourced by check.sh for every package that extracts Rust. Aeneas takes minutes on u256num, and a
# check after an edit to the proofs alone extracts the same Rust again, so each extraction is kept
# in a cache under the workspace's .lake and reused when nothing that determines it has changed.
#
# The key digests everything the extraction reads: the Charon and Aeneas versions, Charon's rustc
# toolchain, both tools' arguments, every Cargo and Rust variable in the environment, the
# workspace's Cargo files, and every file outside the lean/ and target/ directories of the
# extracted crate and of each workspace crate its build depends on. Charon compiles them all and
# follows the extracted functions into them: chain's encoders call the json crate, and tree's
# padding returns core's errors. An edit to any of them, a comment included, gives a new key and a
# fresh extraction, so the check still compares the Rust as it is with the committed Lean files.

# An entry no check has used for this many days is deleted; an entry is a few hundred KB.
readonly EXTRACTION_CACHE_KEEP_DAYS=7

# extraction_cache_init <cache dir> sets the cache.
extraction_cache_init() {
  EXTRACTION_CACHE_DIR=$1
  mkdir -p "$EXTRACTION_CACHE_DIR"
  find "$EXTRACTION_CACHE_DIR" -mindepth 1 -maxdepth 1 -mtime +"$EXTRACTION_CACHE_KEEP_DAYS" -exec rm -rf {} + 2>/dev/null || true
}

# extraction_key <repo root> <crate dir> <argument>... prints the key of extracting the crate with
# the given Charon and Aeneas arguments.
extraction_key() {
  local repo=$1 crate=$2 listed crates dir toolchain
  shift 2
  listed=$(cd "$crate" && cargo tree -q -e normal,build --prefix none -f '{p}') \
    || fail "cargo tree could not list the crates that $crate builds"
  # A workspace crate's line ends in its directory: `json v0.0.0 (/repo/crates/json)`.
  crates=$(sed -n 's|.* (\(/[^)]*\)).*$|\1|p' <<<"$listed" | LC_ALL=C sort -u)
  grep -qxF "$(cd "$crate" && pwd -P)" <<<"$crates" || fail "cargo tree does not list $crate"
  toolchain=$(charon toolchain-path) || fail "charon has no toolchain"
  {
    echo 'extraction-cache 1'
    charon version
    aeneas -version
    "$toolchain/bin/rustc" -vV
    printf '%s\n' "$@"
    # Only how and where cargo builds, not what the build means, is left out.
    env | LC_ALL=C sort | grep -E '^(RUST|CARGO)' \
      | grep -vE '^(CARGO_TARGET_DIR|CARGO_INCREMENTAL|CARGO_BUILD_JOBS|CARGO_TERM_[A-Z_]*)=' || true
    cd "$repo"
    for file in Cargo.toml Cargo.lock rust-toolchain.toml rust-toolchain .cargo/config.toml .cargo/config; do
      [[ ! -f "$file" ]] || shasum -a 256 "$file"
    done
    while IFS= read -r dir; do
      dir=${dir#"$repo"/}
      find "$dir" \( -path "$dir/lean" -o -type d -name target \) -prune -o -type f -print0 \
        | LC_ALL=C sort -z | xargs -0 shasum -a 256
    done <<<"$crates"
  } | shasum -a 256 | cut -c1-64
}

# extraction_restore <key> <work> copies a cached extraction into <work>/extract and Charon's and
# Aeneas's logs into <work>/charon.log and <work>/aeneas.log, and fails if there is none.
extraction_restore() {
  local entry="$EXTRACTION_CACHE_DIR/$1" work=$2
  [[ -f "$entry/ok" ]] || return 1
  mkdir -p "$work/extract"
  cp "$entry"/extract/* "$work/extract/"
  cp "$entry/charon.log" "$entry/aeneas.log" "$work/"
  touch "$entry"
}

# extraction_store <key> <work> caches the extraction in <work>, all but Charon's LLBC file, which
# only Aeneas reads. Each file is written under a temporary name and renamed, and `ok` last, so a
# concurrent or interrupted check never reads a partial entry.
extraction_store() {
  local entry="$EXTRACTION_CACHE_DIR/$1" work=$2 file name
  mkdir -p "$entry/extract"
  for file in "$work"/extract/*; do
    name=${file##*/}
    [[ "$name" != *.llbc ]] || continue
    cp "$file" "$entry/extract/.$name.$$" && mv -f "$entry/extract/.$name.$$" "$entry/extract/$name"
  done
  for name in charon.log aeneas.log; do
    cp "$work/$name" "$entry/.$name.$$" && mv -f "$entry/.$name.$$" "$entry/$name"
  done
  touch "$entry/ok.$$" && mv -f "$entry/ok.$$" "$entry/ok"
}
