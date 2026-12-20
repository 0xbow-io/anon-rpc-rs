// The gateway's bootstrap archive built from the directory documents fetched
// on 2026-12-19 (crates/anon-rpc-tor/fixtures/dir-2026-12-19): a stored zip of
// the three files tor-js-gateway serves, compressed with zstd.

import { readFileSync } from "node:fs";
import { zstdCompressSync, zstdDecompressSync, crc32 } from "node:zlib";

const FIXTURES = new URL("../../../crates/anon-rpc-tor/fixtures/dir-2026-12-19/", import.meta.url);
export const VALID_AFTER_S = 1_797_710_400;
export const RELAYS = 9_970;

const MEMBERS = [
  ["bootstrap/consensus-microdesc.txt", "consensus-microdesc.zst"],
  ["bootstrap/authority-certs.txt", "authority-certs.zst"],
  ["bootstrap/microdescs.txt", "microdescs.zst"],
];

function u16(value) {
  const bytes = new Uint8Array(2);
  new DataView(bytes.buffer).setUint16(0, value, true);
  return bytes;
}

function u32(value) {
  const bytes = new Uint8Array(4);
  new DataView(bytes.buffer).setUint32(0, value, true);
  return bytes;
}

function concat(parts) {
  const out = new Uint8Array(parts.reduce((sum, part) => sum + part.length, 0));
  let at = 0;
  for (const part of parts) {
    out.set(part, at);
    at += part.length;
  }
  return out;
}

export function storedZip(files) {
  const locals = [];
  const centrals = [];
  let offset = 0;
  for (const [name, data] of files) {
    const nameBytes = new TextEncoder().encode(name);
    const crc = crc32(data);
    const common = [u16(0), u16(0), u16(0), u16(0x5421), u32(crc), u32(data.length), u32(data.length), u16(nameBytes.length), u16(0)];
    const local = concat([u32(0x04034b50), u16(20), ...common, nameBytes, data]);
    centrals.push(concat([u32(0x02014b50), u16(20), u16(20), ...common, u16(0), u16(0), u16(0), u32(0), u32(offset), nameBytes]));
    locals.push(local);
    offset += local.length;
  }
  const central = concat(centrals);
  const end = concat([u32(0x06054b50), u16(0), u16(0), u16(files.length), u16(files.length), u32(central.length), u32(offset), u16(0)]);
  return concat([...locals, central, end]);
}

export function documents() {
  return MEMBERS.map(([name, file]) => [name, new Uint8Array(zstdDecompressSync(readFileSync(new URL(file, FIXTURES))))]);
}

export function bootstrapArchive() {
  const zip = storedZip(documents());
  return { zip, packed: new Uint8Array(zstdCompressSync(zip)) };
}
