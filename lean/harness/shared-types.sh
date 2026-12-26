# One declaration for each type that several extractions use. A crate's extraction declares its own
# copy of every type it takes from another crate, under that crate's name. A package that requires
# the other crate's package drops those copies: inside the extraction's namespace, each name then
# resolves to the other extraction's declaration, so that crate's functions and theorems apply to
# the values. A package's check.sh sources this file after check.sh and calls `share_types` from
# its `extraction_extra`.

# declaration <Types.lean> <type> <prefix> prints a type's declaration without its comment, its
# rust attributes, its line breaks and <prefix>.
declaration() {
  type_block "$1" "$2" | awk '/^\/-- / { comment = 1 } !comment { print } /-\/$/ { comment = 0 }' \
    | tr -s '[:space:]' ' ' \
    | sed -E 's/@\[rust_(type|trait) "[^"]*"( \((parentClauses|consts) := \[[^]]*\]\))*\] //
              s/, rust_(type|trait) "[^"]*"//; s/'"$3"'\.//g'
}

# share_types <work directory> <crate> <its Types.lean> [<method>...] drops the types of <crate> from
# the work directory's Types.lean. Fails when the two extractions declare a type differently. Charon
# leaves a trait's provided methods out of another crate's extraction unless that crate calls them,
# so the caller names each <method> that only <crate>'s extraction declares.
share_types() {
  local file=$1/extract/Types.lean crate=$2 theirs=$3 type own method
  shift 3
  for type in $(sed -nE "s/^(inductive|structure|def) ($crate\.[^ ]+).*/\2/p" "$file"); do
    own=$(declaration "$theirs" "${type#"$crate".}" "$crate")
    for method in "$@"; do
      own=$(perl -pe "s/ $method : .*?(?= \\w+ : |\$)//" <<<"$own")
    done
    [[ -n "$own" && "$(declaration "$file" "$type" "$crate")" == "$own" ]] \
      || fail "$type is not declared as $crate's own extraction declares it"
  done
  awk -v crate="$crate." '
    function flush() { if (!found) printf "%s", block; block = ""; found = 0 }
    /^\/-- / { flush() }
    /^(end|namespace) / { flush(); print; next }
    { block = block $0 "\n" }
    $1 ~ /^(inductive|structure|def)$/ && index($2, crate) == 1 { found = 1 }
    END { flush() }' "$file" >"$file.shared"
  mv "$file.shared" "$file"
}

# share_instances <work directory> <crate> <its Funs.lean> drops each trait implementation of
# <crate> from the work directory's Funs.lean, so its name resolves to <crate>'s extraction, as
# share_types does for types. Another crate's extraction can't declare one whose trait has provided
# methods: Charon leaves those out there. Fails on an implementation <crate>'s extraction lacks.
share_instances() {
  local file=$1/extract/Funs.lean crate=$2 theirs=$3 dropped=$1/extract/instances name
  awk -v crate="$crate." -v dropped="$dropped" '
    function flush() { if (!found) printf "%s", block; block = ""; found = 0 }
    /^\/-- / { flush(); implementation = /^\/-- Trait implementation: / }
    /^(end|namespace|mutual) / { flush(); print; next }
    { block = block $0 "\n" }
    implementation && $1 ~ /^(impl_)?def$/ && index($2, crate) == 1 { found = 1; print $2 >dropped }
    END { flush() }' "$file" >"$file.shared"
  while read -r name; do
    grep -qE "^(impl_)?def ${name#"$crate".}( |$)" "$theirs" \
      || fail "$crate's own extraction has no trait implementation $name"
  done <"$dropped"
  mv "$file.shared" "$file"
  rm "$dropped"
}

# drop_discriminant <work directory> <type>... drops the `discriminant` attribute of enums whose
# discriminant no extracted function reads. The attribute adds an instance to the root namespace,
# named after the enum's last component, so a package can't import two extractions that each
# declare an enum of the same name (two crates' `Error`).
drop_discriminant() {
  local file=$1/extract/Types.lean type
  shift
  for type in "$@"; do
    awk -v type="$type" '
      held { if ($1 == "inductive" && $2 == type) found = 1; else print held; held = "" }
      $0 == "@[discriminant isize]" { held = $0; next }
      { print }
      END { exit !found }' "$file" >"$file.plain" \
      || fail "Types.lean has no enum $type with a discriminant attribute"
    mv "$file.plain" "$file"
  done
}
