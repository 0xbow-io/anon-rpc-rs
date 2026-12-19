import { createInterface } from 'node:readline';
import { ml_kem768 } from '@noble/post-quantum/ml-kem.js';
import { ml_kem768_x25519 } from '@noble/post-quantum/hybrid.js';

const hex = (s) => Uint8Array.from(Buffer.from(s, 'hex'));
const toHex = (b) => Buffer.from(b).toString('hex');
let cases = 0;
const fail = (what) => {
  console.error(`mismatch in ${what} at case ${cases}`);
  process.exit(1);
};

for await (const line of createInterface({ input: process.stdin })) {
  if (!line.trim()) continue;
  const c = JSON.parse(line);
  const keys = ml_kem768.keygen(hex(c.seed));
  if (toHex(keys.publicKey) !== c.ek) fail('ML-KEM ek');
  if (toHex(keys.secretKey) !== c.dk) fail('ML-KEM dk');
  const enc = ml_kem768.encapsulate(keys.publicKey, hex(c.m));
  if (toHex(enc.cipherText) !== c.ct) fail('ML-KEM ct');
  if (toHex(enc.sharedSecret) !== c.ss) fail('ML-KEM ss');
  if (toHex(ml_kem768.decapsulate(hex(c.bad_ct), keys.secretKey)) !== c.bad_ss) fail('ML-KEM rejection');

  const xw = ml_kem768_x25519.keygen(hex(c.xw_seed));
  if (toHex(xw.publicKey) !== c.xw_pk) fail('X-Wing pk');
  const xenc = ml_kem768_x25519.encapsulate(xw.publicKey, hex(c.xw_eseed));
  if (toHex(xenc.cipherText) !== c.xw_ct) fail('X-Wing ct');
  if (toHex(xenc.sharedSecret) !== c.xw_ss) fail('X-Wing ss');
  if (toHex(ml_kem768_x25519.decapsulate(hex(c.xw_bad_ct), xw.secretKey)) !== c.xw_bad_ss) fail('X-Wing rejection');
  cases += 1;
}
if (cases === 0) {
  console.error('no cases on stdin');
  process.exit(1);
}
console.log(`noble differential: ${cases} cases match`);
