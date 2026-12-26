import MlDsa.Spec.Internal

/-!
# The external functions

FIPS 204 §5: ML-DSA.KeyGen, ML-DSA.Sign and ML-DSA.Verify (Algorithms 1 to 3), and
HashML-DSA.Sign and HashML-DSA.Verify (Algorithms 4 and 5). The randomized algorithms draw `ξ`
and `rnd` from an approved RBG; this specification takes those bytes as input, so Algorithm 1's
and Algorithm 2's RBG-failure branches have no counterpart. `none` is FIPS 204's `⊥`, or one of
the internal functions' `none`s. `VerifyWith` and `HashVerifyWith` take Appendix C's limits on
the sampling loops, as `Verify_internalWith` does.
-/

namespace MlDsa.Spec

/-- FIPS 204 Algorithm 1 ML-DSA.KeyGen(): the key pair from the 32-byte seed `ξ` that line 1
draws from an RBG. -/
def KeyGen (P : ParamSet) (ξ : Bytes) : Option (Bytes × Bytes) := KeyGen_internal P ξ

/-- FIPS 204 Algorithm 2, line 10, and Algorithm 3, line 5: the formatted message
`M' = IntegerToBytes(0, 1)‖IntegerToBytes(|ctx|, 1)‖ctx‖M` of pure ML-DSA. -/
def formatPure (M ctx : Bytes) : Bytes :=
  IntegerToBytes 0 1 ++ IntegerToBytes ctx.length 1 ++ ctx ++ M

/-- FIPS 204 Algorithm 2 ML-DSA.Sign(sk, M, ctx): the signature of `M` with the context string
`ctx`, `⊥` (`none`) if `ctx` is longer than 255 bytes. `rnd` is line 5's 32 random bytes in the
default hedged variant; `SignDeterministic` substitutes `{0}³²`. -/
def Sign (P : ParamSet) (sk M ctx rnd : Bytes) : Option Bytes :=
  if ctx.length > 255 then none
  else Sign_internal P sk (formatPure M ctx) rnd

/-- FIPS 204 Algorithm 2 ML-DSA.Sign(sk, M, ctx), the optional deterministic variant of line 5:
`rnd = {0}³²`. -/
def SignDeterministic (P : ParamSet) (sk M ctx : Bytes) : Option Bytes :=
  Sign P sk M ctx (List.replicate 32 0)

/-- FIPS 204 Algorithm 3 ML-DSA.Verify(pk, M, σ, ctx) under `b`: whether `σ` is a valid signature
of `M` with the context string `ctx`; `⊥` (`none`) if `ctx` is longer than 255 bytes. -/
def VerifyWith (b : Bounds) (P : ParamSet) (pk M σ ctx : Bytes) : Sampled Bool :=
  if ctx.length > 255 then ExceptT.mk none
  else Verify_internalWith b P pk (formatPure M ctx) σ

/-- FIPS 204 Algorithm 3 ML-DSA.Verify(pk, M, σ, ctx), unbounded. -/
def Verify (P : ParamSet) (pk M σ ctx : Bytes) : Option Bool :=
  (VerifyWith Bounds.fips204 P pk M σ ctx).unbounded

/-- FIPS 204 §5.4.1: a pre-hash function PH for HashML-DSA, the DER encoding of its OID (tag and
length included) and the digest it computes, as a byte string. -/
structure PreHash where
  /-- The function's name, for reports. -/
  name : String
  /-- The DER encoding of the function's OID. -/
  oid : Bytes
  /-- `PH(M)`. -/
  digest : Bytes → Bytes

/-- FIPS 204 Algorithm 4 line 12: the DER encoding of SHA-256's OID 2.16.840.1.101.3.4.2.1. -/
def oidSHA256 : Bytes := [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01]

/-- FIPS 204 Algorithm 4 line 15: the DER encoding of SHA-512's OID 2.16.840.1.101.3.4.2.3. -/
def oidSHA512 : Bytes := [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x03]

/-- FIPS 204 Algorithm 4 line 18: the DER encoding of SHAKE128's OID 2.16.840.1.101.3.4.2.11. -/
def oidSHAKE128 : Bytes := [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x0B]

/-- FIPS 204 Algorithm 4 lines 11 to 13: PH = SHA-256. -/
def PreHash.SHA256 : PreHash :=
  { name := "SHA-256", oid := oidSHA256, digest := MlDsa.Spec.SHA256 }

/-- FIPS 204 Algorithm 4 lines 14 to 16: PH = SHA-512. -/
def PreHash.SHA512 : PreHash :=
  { name := "SHA-512", oid := oidSHA512, digest := MlDsa.Spec.SHA512 }

/-- FIPS 204 Algorithm 4 lines 17 to 19: PH = SHAKE128 with a 256-bit output. -/
def PreHash.SHAKE128 : PreHash :=
  { name := "SHAKE128", oid := oidSHAKE128, digest := fun M => MlDsa.Spec.SHAKE128 M 32 }

/-- The DER encoding of NIST's hash algorithm OID 2.16.840.1.101.3.4.2.`n`, tag and length
included, as FIPS 204 Algorithm 4 lines 12, 15 and 18 write it for `n` = 1, 3 and 11. -/
def nistHashOid (n : UInt8) : Bytes := [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, n]

/-! FIPS 204 §5.4.1 allows any approved hash function or XOF as PH, beyond Algorithm 4's three.
The definitions below are the other nine that NIST's ACVP server tests, each with the OID NIST
registers for it. SHAKE256's output is 512 bits, as ACVP's ML-DSA specification fixes it. -/

/-- PH = SHA-224, 2.16.840.1.101.3.4.2.4. -/
def PreHash.SHA224 : PreHash :=
  { name := "SHA-224", oid := nistHashOid 0x04, digest := MlDsa.Spec.SHA224 }

/-- PH = SHA-384, 2.16.840.1.101.3.4.2.2. -/
def PreHash.SHA384 : PreHash :=
  { name := "SHA-384", oid := nistHashOid 0x02, digest := MlDsa.Spec.SHA384 }

/-- PH = SHA-512/224, 2.16.840.1.101.3.4.2.5. -/
def PreHash.SHA512_224 : PreHash :=
  { name := "SHA-512/224", oid := nistHashOid 0x05, digest := MlDsa.Spec.SHA512_224 }

/-- PH = SHA-512/256, 2.16.840.1.101.3.4.2.6. -/
def PreHash.SHA512_256 : PreHash :=
  { name := "SHA-512/256", oid := nistHashOid 0x06, digest := MlDsa.Spec.SHA512_256 }

/-- PH = SHA3-224, 2.16.840.1.101.3.4.2.7. -/
def PreHash.SHA3_224 : PreHash :=
  { name := "SHA3-224", oid := nistHashOid 0x07, digest := MlDsa.Spec.SHA3_224 }

/-- PH = SHA3-256, 2.16.840.1.101.3.4.2.8. -/
def PreHash.SHA3_256 : PreHash :=
  { name := "SHA3-256", oid := nistHashOid 0x08, digest := MlDsa.Spec.SHA3_256 }

/-- PH = SHA3-384, 2.16.840.1.101.3.4.2.9. -/
def PreHash.SHA3_384 : PreHash :=
  { name := "SHA3-384", oid := nistHashOid 0x09, digest := MlDsa.Spec.SHA3_384 }

/-- PH = SHA3-512, 2.16.840.1.101.3.4.2.10. -/
def PreHash.SHA3_512 : PreHash :=
  { name := "SHA3-512", oid := nistHashOid 0x0A, digest := MlDsa.Spec.SHA3_512 }

/-- PH = SHAKE256 with a 512-bit output, 2.16.840.1.101.3.4.2.12. -/
def PreHash.SHAKE256 : PreHash :=
  { name := "SHAKE256", oid := nistHashOid 0x0C, digest := fun M => MlDsa.Spec.SHAKE256 M 64 }

/-- FIPS 204 Algorithm 4, line 23, and Algorithm 5, line 18: the formatted message
`M' = IntegerToBytes(1, 1)‖IntegerToBytes(|ctx|, 1)‖ctx‖OID‖PH_M` of HashML-DSA. -/
def formatPreHash (PH : PreHash) (M ctx : Bytes) : Bytes :=
  IntegerToBytes 1 1 ++ IntegerToBytes ctx.length 1 ++ ctx ++ PH.oid ++ PH.digest M

/-- FIPS 204 Algorithm 4 HashML-DSA.Sign(sk, M, ctx, PH): the pre-hash signature of `M`, `⊥`
(`none`) if `ctx` is longer than 255 bytes. `rnd` is line 5's randomness, as in `Sign`. -/
def HashSign (P : ParamSet) (sk M ctx : Bytes) (PH : PreHash) (rnd : Bytes) : Option Bytes :=
  if ctx.length > 255 then none
  else Sign_internal P sk (formatPreHash PH M ctx) rnd

/-- FIPS 204 Algorithm 4 HashML-DSA.Sign(sk, M, ctx, PH), deterministic variant. -/
def HashSignDeterministic (P : ParamSet) (sk M ctx : Bytes) (PH : PreHash) : Option Bytes :=
  HashSign P sk M ctx PH (List.replicate 32 0)

/-- FIPS 204 Algorithm 5 HashML-DSA.Verify(pk, M, σ, ctx, PH) under `b`. Unlike Algorithm 3, a
context longer than 255 bytes gives `false` (lines 1 and 2), not `⊥`. -/
def HashVerifyWith (b : Bounds) (P : ParamSet) (pk M σ ctx : Bytes) (PH : PreHash) :
    Sampled Bool :=
  if ctx.length > 255 then pure false
  else Verify_internalWith b P pk (formatPreHash PH M ctx) σ

/-- FIPS 204 Algorithm 5 HashML-DSA.Verify(pk, M, σ, ctx, PH), unbounded. -/
def HashVerify (P : ParamSet) (pk M σ ctx : Bytes) (PH : PreHash) : Option Bool :=
  (HashVerifyWith Bounds.fips204 P pk M σ ctx PH).unbounded

end MlDsa.Spec
