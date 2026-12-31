"""Prints the root Cargo.toml's [profile.release] as cargo --config values, one per line.

A bench workspace has its own profile; passing these values builds it the
way the shipped libraries build. Reads the two tables the root manifest
uses: `[profile.release]` with `key = value` lines and
`[profile.release.package]` with `crate = { key = value, ... }` lines.
"""
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parents[2] / "Cargo.toml"

table = None
for raw in ROOT.read_text().splitlines():
    line = raw.split("#", 1)[0].strip()
    if line.startswith("["):
        table = line
        continue
    if table == "[profile.release]":
        m = re.match(r"([\w-]+)\s*=\s*(.+)$", line)
        if m:
            print(f"profile.release.{m.group(1)}={m.group(2)}")
    elif table == "[profile.release.package]":
        m = re.match(r"([\w-]+)\s*=\s*\{(.+)\}$", line)
        if m:
            for key, value in re.findall(r"([\w-]+)\s*=\s*([^,\s]+)", m.group(2)):
                print(f"profile.release.package.{m.group(1)}.{key}={value}")
