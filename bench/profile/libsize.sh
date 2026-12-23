#!/bin/bash
# usage: libsize.sh LIB...
#
# Prints each library's linked bytes, its bytes after stripping local symbols
# (strip -x for Mach-O, a Node add-on included, llvm-strip --strip-unneeded
# for ELF), and the gzip -9 bytes of the stripped file. Stripped copies go
# to a temporary directory.
set -eu
host=$(rustc --print host-tuple)
llvm_strip=$(rustc --print sysroot)/lib/rustlib/$host/bin/llvm-strip
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for lib in "$@"; do
  stripped=$work/$(basename "$lib")
  case $(file -b "$lib") in
    Mach-O*) strip -x -o "$stripped" "$lib" ;;
    *) "$llvm_strip" --strip-unneeded -o "$stripped" "$lib" ;;
  esac
  printf '%s\tlinked=%s\tstripped=%s\tgzip=%s\n' "$(basename "$lib")" \
    "$(wc -c < "$lib" | tr -d ' ')" "$(wc -c < "$stripped" | tr -d ' ')" "$(gzip -9 -c "$stripped" | wc -c | tr -d ' ')"
done
