// Prints keccak256 of a file and its length: the §4 workerHash of a bundle.

import { readFileSync } from "node:fs";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { bytesToHex } from "@noble/hashes/utils.js";

const bytes = readFileSync(process.argv[2]);
console.log(`0x${bytesToHex(keccak_256(bytes))} ${bytes.length} ${process.argv[2]}`);
