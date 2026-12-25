module
public import ArmA64.Intrinsics

/-!
# The AES decryption instructions and the lane operations of the POLYVAL kernel

In the conventions of `ArmA64.Crypto`, from Arm's A64 ISA XML release 2026-09:

- `aesd_advsimd.xml` and `aesimc_advsimd.xml` (`FEAT_AES`), with `AESInvSubBytes`,
  `AESInvShiftRows` and `AESInvMixColumns` (`shared/functions/crypto`).
- `add_advsimd.xml` at `size = '00'` (`ADD Vd.16B`) and `ins_advsimd_elt.xml` at
  `imm5 = 'x1000'` (`INS Vd.D[i], Vn.D[j]`).

`AESInvSubBytes` reads `GF2_inv_sbox`, whose 256 octets are FIPS 197's Table 6;
`AESInvMixColumns` multiplies by `{0e}`, `{0b}`, `{0d}` and `{09}` through Arm's tables of those
products, computed here from `FFmul02` as sums of `XTIMES` powers. The hardware known answers
(`ArmA64Kat`, `vectors/aes-gcm.txt`) check each intrinsic on the CPU.
-/

@[expose] public section

namespace ArmA64

/-- `GF2_inv_sbox`, FIPS 197 Table 6, indexed by the octet's value. -/
def invSbox : List (BitVec 8) := [
  0x52, 0x09, 0x6a, 0xd5, 0x30, 0x36, 0xa5, 0x38, 0xbf, 0x40, 0xa3, 0x9e, 0x81, 0xf3, 0xd7, 0xfb,
  0x7c, 0xe3, 0x39, 0x82, 0x9b, 0x2f, 0xff, 0x87, 0x34, 0x8e, 0x43, 0x44, 0xc4, 0xde, 0xe9, 0xcb,
  0x54, 0x7b, 0x94, 0x32, 0xa6, 0xc2, 0x23, 0x3d, 0xee, 0x4c, 0x95, 0x0b, 0x42, 0xfa, 0xc3, 0x4e,
  0x08, 0x2e, 0xa1, 0x66, 0x28, 0xd9, 0x24, 0xb2, 0x76, 0x5b, 0xa2, 0x49, 0x6d, 0x8b, 0xd1, 0x25,
  0x72, 0xf8, 0xf6, 0x64, 0x86, 0x68, 0x98, 0x16, 0xd4, 0xa4, 0x5c, 0xcc, 0x5d, 0x65, 0xb6, 0x92,
  0x6c, 0x70, 0x48, 0x50, 0xfd, 0xed, 0xb9, 0xda, 0x5e, 0x15, 0x46, 0x57, 0xa7, 0x8d, 0x9d, 0x84,
  0x90, 0xd8, 0xab, 0x00, 0x8c, 0xbc, 0xd3, 0x0a, 0xf7, 0xe4, 0x58, 0x05, 0xb8, 0xb3, 0x45, 0x06,
  0xd0, 0x2c, 0x1e, 0x8f, 0xca, 0x3f, 0x0f, 0x02, 0xc1, 0xaf, 0xbd, 0x03, 0x01, 0x13, 0x8a, 0x6b,
  0x3a, 0x91, 0x11, 0x41, 0x4f, 0x67, 0xdc, 0xea, 0x97, 0xf2, 0xcf, 0xce, 0xf0, 0xb4, 0xe6, 0x73,
  0x96, 0xac, 0x74, 0x22, 0xe7, 0xad, 0x35, 0x85, 0xe2, 0xf9, 0x37, 0xe8, 0x1c, 0x75, 0xdf, 0x6e,
  0x47, 0xf1, 0x1a, 0x71, 0x1d, 0x29, 0xc5, 0x89, 0x6f, 0xb7, 0x62, 0x0e, 0xaa, 0x18, 0xbe, 0x1b,
  0xfc, 0x56, 0x3e, 0x4b, 0xc6, 0xd2, 0x79, 0x20, 0x9a, 0xdb, 0xc0, 0xfe, 0x78, 0xcd, 0x5a, 0xf4,
  0x1f, 0xdd, 0xa8, 0x33, 0x88, 0x07, 0xc7, 0x31, 0xb1, 0x12, 0x10, 0x59, 0x27, 0x80, 0xec, 0x5f,
  0x60, 0x51, 0x7f, 0xa9, 0x19, 0xb5, 0x4a, 0x0d, 0x2d, 0xe5, 0x7a, 0x9f, 0x93, 0xc9, 0x9c, 0xef,
  0xa0, 0xe0, 0x3b, 0x4d, 0xae, 0x2a, 0xf5, 0xb0, 0xc8, 0xeb, 0xbb, 0x3c, 0x83, 0x53, 0x99, 0x61,
  0x17, 0x2b, 0x04, 0x7e, 0xba, 0x77, 0xd6, 0x26, 0xe1, 0x69, 0x14, 0x63, 0x55, 0x21, 0x0c, 0x7d]

/-- `AESInvSubBytes(op)`: `out[i*:8] = GF2_inv_sbox[UInt(op[i*:8])*:8]` for `i = 0` to `15`. -/
def AESInvSubBytes (op : BitVec 128) : BitVec 128 :=
  forLoop 16 (fun i out => setElem out i 8 (invSbox.getD (elem op i 8).toNat 0)) (Zeros 128)

/-- `AESInvShiftRows(op)`, as the concatenation the pseudocode returns, from its top octet down:
`op[24+:8] : op[48+:8] : op[72+:8] : op[96+:8] : op[120+:8] : op[16+:8] : op[40+:8] :
op[64+:8] : op[88+:8] : op[112+:8] : op[8+:8] : op[32+:8] : op[56+:8] : op[80+:8] :
op[104+:8] : op[0+:8]`. -/
def AESInvShiftRows (op : BitVec 128) : BitVec 128 :=
  elem op 3 8 ++ elem op 6 8 ++ elem op 9 8 ++ elem op 12 8 ++
  elem op 15 8 ++ elem op 2 8 ++ elem op 5 8 ++ elem op 8 8 ++
  elem op 11 8 ++ elem op 14 8 ++ elem op 1 8 ++ elem op 4 8 ++
  elem op 7 8 ++ elem op 10 8 ++ elem op 13 8 ++ elem op 0 8

/-- `FFmul09(b)`, `{09} • b = {08} • b ⊕ b`. -/
def FFmul09 (b : BitVec 8) : BitVec 8 := FFmul02 (FFmul02 (FFmul02 b)) ^^^ b

/-- `FFmul0B(b)`, `{0b} • b = {08} • b ⊕ {02} • b ⊕ b`. -/
def FFmul0B (b : BitVec 8) : BitVec 8 := FFmul02 (FFmul02 (FFmul02 b)) ^^^ FFmul02 b ^^^ b

/-- `FFmul0D(b)`, `{0d} • b = {08} • b ⊕ {04} • b ⊕ b`. -/
def FFmul0D (b : BitVec 8) : BitVec 8 :=
  FFmul02 (FFmul02 (FFmul02 b)) ^^^ FFmul02 (FFmul02 b) ^^^ b

/-- `FFmul0E(b)`, `{0e} • b = {08} • b ⊕ {04} • b ⊕ {02} • b`. -/
def FFmul0E (b : BitVec 8) : BitVec 8 :=
  FFmul02 (FFmul02 (FFmul02 b)) ^^^ FFmul02 (FFmul02 b) ^^^ FFmul02 b

/-- `AESInvMixColumns(op)`: with `in_r[c*:8] = op[(4c + r)*:8]`, row `r` of column `c` becomes
`FFmul0E(in_r) ⊕ FFmul0B(in_{r+1}) ⊕ FFmul0D(in_{r+2}) ⊕ FFmul09(in_{r+3})`, rows mod 4, and the
result's octet `4c + r` is `out_r[c*:8]`. -/
def AESInvMixColumns (op : BitVec 128) : BitVec 128 :=
  forLoop 16 (fun i out =>
    let c := i / 4
    let r := i % 4
    let a (k : Nat) := elem op (4 * c + (r + k) % 4) 8
    setElem out i 8 (FFmul0E (a 0) ^^^ FFmul0B (a 1) ^^^ FFmul0D (a 2) ^^^ FFmul09 (a 3)))
    (Zeros 128)

/-- `AESD Vd.16B, Vn.16B`: `result = AESInvSubBytes(AESInvShiftRows(V[d] EOR V[n]))`. -/
def AESD (d n : BitVec 128) : BitVec 128 := AESInvSubBytes (AESInvShiftRows (d ^^^ n))

/-- `AESIMC Vd.16B, Vn.16B`: `result = AESInvMixColumns(V[n])`. -/
def AESIMC (n : BitVec 128) : BitVec 128 := AESInvMixColumns n

/-- `INS Vd.D[dst], Vn.D[src]`: `result = V[d]` with element `dst` of 64 bits replaced by element
`src` of `V[n]`. -/
def INS64 (dst src : Nat) (d n : BitVec 128) : BitVec 128 := setElem d dst 64 (elem n src 64)

/-- `vaesdq_u8(data, key)`: `AESD Vd.16B, Vn.16B` with `Vd = data` before and `Vn = key`. -/
def vaesdq_u8 (data key : BitVec 128) : BitVec 128 := AESD data key

/-- `vaesimcq_u8(data)`: `AESIMC Vd.16B, Vn.16B` with `Vn = data`. -/
def vaesimcq_u8 (data : BitVec 128) : BitVec 128 := AESIMC data

/-- `vaddq_u8(a, b)`: `ADD Vd.16B, Vn.16B, Vm.16B` with `Vn = a`, `Vm = b`. -/
def vaddq_u8 (a b : BitVec 128) : BitVec 128 := ADD 8 a b

/-- `vcopyq_laneq_u64::<LANE1, LANE2>(a, b)`: `INS Vd.D[LANE1], Vn.D[LANE2]` with `Vd = a` before
and `Vn = b`. -/
def vcopyq_laneq_u64 (lane1 lane2 : Nat) (a b : BitVec 128) : BitVec 128 := INS64 lane1 lane2 a b

end ArmA64
