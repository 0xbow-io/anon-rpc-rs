import Ecc.Spec.Edwards
import Ecc.Spec.Bytes

/-!
# Ed25519

RFC 8032 §5.1, which FIPS 186-5 §7 adopts for EdDSA on Edwards25519 (§7.2 encoding, §7.3
decoding, Appendix A.2.3 key generation, §7.6 signing, §7.7 verification), with SHA-512 a
parameter `hash` (64 octets). Edwards25519's domain parameters are SP 800-186 §3.2.3.1's.

`verifyStellar` is the verification rule the Stellar network applies, which differs from
RFC 8032 §5.1.7 on several edge cases; its docstring gives the rule and its sources.
-/

namespace Ecc.Spec.Ed25519

/-- SP 800-186 §3.2.3.1: `p = 2^255 − 19`. -/
def p : Nat := 2 ^ 255 - 19

/-- SP 800-186 §3.2.3.1: the order `n` of `G` (RFC 8032's `L`), `2^252 + 0x14def9dea2f79cd65812631a5cf5d3ed`. -/
def L : Nat := 2 ^ 252 + 0x14def9dea2f79cd65812631a5cf5d3ed

/-- SP 800-186 §3.2.3.1: `d = −121665/121666`. -/
def d : Nat := 0x52036cee2b6ffe738cc740797779e89800700a4d4141d8ab75eb4dca135978a3

/-- SP 800-186 §3.2.3.1: `G_x`. -/
def gx : Nat := 0x216936d3cd6e53fec0a4e231fdd6dc5c692cc7609525a7b2c9562d608f25d51a

/-- SP 800-186 §3.2.3.1: `G_y = 4/5`. -/
def gy : Nat := 0x6666666666666666666666666666666666666666666666666666666666666658

/-- Edwards25519: `a = −1`, `d`, `G`, `n = L`, `h = 8` (SP 800-186 §3.2.3.1; RFC 8032 §5.1's
`c = 3`). -/
def curve : EdwardsCurve where
  p := p
  a := p - 1
  d := d
  gx := gx
  gy := gy
  n := L
  h := 8
  p_mod_eight := by decide

instance : NeZero p := ⟨by decide⟩

/-- The base field `F_p`. -/
abbrev F := Ecc.Spec.Fp p

/-- A point of Edwards25519. -/
abbrev Point := EdwardsPoint curve.F

/-- The octet length of encodings and halves of signatures: `b / 8 = 32` (RFC 8032 §5.1). -/
def octets : Nat := 32

/-- RFC 8032 §5.1.2's little-endian decoding of an octet string to an integer. -/
def leInteger (b : Bytes) : Nat := b.foldr (fun x acc => x.toNat + 256 * acc) 0

/-- The integer `x` as `len` little-endian octets. -/
def leOctets (x len : Nat) : Bytes := (List.range len).map fun i => UInt8.ofNat (x / 256 ^ i % 256)

/-- RFC 8032 §5.1.2 (FIPS 186-5 §7.2) point encoding: `y` as 32 little-endian octets, with the
least significant bit of `x` copied into the most significant bit of the final octet. -/
def encodePoint (P : Point) : Bytes :=
  leOctets (P.y.val + 2 ^ 255 * (P.x.val % 2)) octets

/-- RFC 8032 §5.1.3 step 2 (FIPS 186-5 §7.3 step 2b, `p ≡ 5 mod 8`): with `u = y² − 1` and
`v = d y² − a = d y² + 1`, the candidate root `w = u v³ (u v⁷)^((p−5)/8)`; `w` if `v w² = u`,
`w · 2^((p−1)/4)` if `v w² = −u`, otherwise no square root of `u/v`. -/
def recoverX (y : F) : Option F :=
  let u := y * y - 1
  let v := Fp.ofNat curve.d * y * y + 1
  let w := u * v * v * v * Fp.pow (u * v * v * v * v * v * v * v) ((p - 5) / 8)
  if v * w * w = u then some w
  else if v * w * w = -u then some (w * Fp.pow 2 ((p - 1) / 4))
  else none

/-- RFC 8032 §5.1.3 (FIPS 186-5 §7.3) point decoding of 32 octets:
1. the little-endian integer's top bit is `x_0` and the rest is `y`; decoding fails if
   `y ≥ p`;
2. `x` from `recoverX`, failing when there is no root;
3. decoding fails if `x = 0` and `x_0 = 1`; if `x mod 2 ≠ x_0`, `x = p − x`. -/
def decodePoint? (b : Bytes) : Option Point :=
  if b.length ≠ octets then none
  else
    let n := leInteger b
    let x₀ := n / 2 ^ 255
    let yInt := n % 2 ^ 255
    if h : yInt < p then
      let y : F := ⟨yInt, h⟩
      match recoverX y with
      | none => none
      | some x =>
        if x.val = 0 ∧ x₀ = 1 then none
        else some ⟨if x.val % 2 = x₀ then x else -x, y⟩
    else none

/-- RFC 8032 §5.1.5 steps 1–3 (FIPS 186-5 Appendix A.2.3): the secret scalar `s` from the first
half of `H(d)`, with bits 0–2 cleared, bit 255 cleared and bit 254 set ("pruning"), read
little-endian. -/
def secretScalar (h : Bytes) : Nat :=
  leInteger (h.take octets) % 2 ^ 254 / 8 * 8 + 2 ^ 254

/-- RFC 8032 §5.1.5 key generation from the 32-octet private key `sk`: `h = SHA-512(sk)`,
`s = secretScalar h`, and the public key is the encoding of `[s]B`. -/
def publicKey (hash : Bytes → Bytes) (sk : Bytes) : Bytes :=
  encodePoint (curve.smul (secretScalar (hash sk)) curve.g)

/-- RFC 8032 §5.1.6 (FIPS 186-5 §7.6) signing message `M` with private key `sk`:
1. `h = SHA-512(sk)`; `s` from its first half, `prefix` its second half;
2. `r = SHA-512(prefix ∥ M)` as a little-endian integer;
3. `R = [r]B`;
4. `k = SHA-512(R ∥ A ∥ M)` as a little-endian integer, `A` the public key's encoding;
5. `S = (r + k s) mod L`;
6. the signature `R ∥ S`, `S` as 32 little-endian octets. -/
def sign (hash : Bytes → Bytes) (sk M : Bytes) : Bytes :=
  let h := hash sk
  let s := secretScalar h
  let A := encodePoint (curve.smul s curve.g)
  let r := leInteger (hash (h.drop octets ++ M))
  let R := encodePoint (curve.smul (r % L) curve.g)
  let k := leInteger (hash (R ++ A ++ M))
  R ++ leOctets ((r + k * s) % L) octets

/-- RFC 8032 §5.1.7 (FIPS 186-5 §7.7) verification of the 64-octet signature `sig` on `M` under
the 32-octet public key `pk`:
1. `R` and `A'` decode by §5.1.3 and `S` is the little-endian integer of the second half; reject
   if a decoding fails or `S ∉ [0, L)`;
2. `k = SHA-512(R ∥ A ∥ M)` as a little-endian integer, over the octets as received;
3. accept exactly when `[8][S]B = [8]R + [8][k]A'`, the cofactored equation as both texts write
   it (they allow the cofactorless one too, which accepts fewer signatures). -/
def verify (hash : Bytes → Bytes) (pk M sig : Bytes) : Bool :=
  if sig.length ≠ 2 * octets then false
  else
    let Rb := sig.take octets
    let S := leInteger (sig.drop octets)
    match decodePoint? Rb, decodePoint? pk with
    | some R, some A =>
      if S ≥ L then false
      else
        let k := leInteger (hash (Rb ++ pk ++ M))
        let C := curve
        C.smul 8 (C.smul S C.g) == C.smul 8 (C.add R (C.smul k A))
    | _, _ => false

/-! ## Stellar's verification rule -/

/-- Point decoding as `curve25519-dalek` 4.1 and 5.1 `CompressedEdwardsY::decompress` performs
it, which is what Stellar's verifier uses: RFC 8032 §5.1.3 without its two encoding checks. The
y-coordinate is the 255-bit integer reduced modulo `p`, so the 19 values `y ∈ [p, 2^255)` decode
as `y − p`; `recoverX` as in §5.1.3; then `x` takes the parity `x₀`, so `x = 0` with `x₀ = 1`
decodes to `x = 0`. -/
def decodePointLenient? (b : Bytes) : Option Point :=
  if b.length ≠ octets then none
  else
    let n := leInteger b
    let x₀ := n / 2 ^ 255
    let y : F := Fp.ofNat (n % 2 ^ 255)
    match recoverX y with
    | none => none
    | some x => some ⟨if x.val % 2 = x₀ then x else -x, y⟩

/-- Ed25519 verification as the Stellar network applies it, to transaction signatures in
stellar-core (`PubKeyUtils::verifySig` in `src/crypto/SecretKey.cpp` calls
`verify_ed25519_signature_dalek` in `src/rust/src/ed25519_verify.rs`) and to `ed25519_verify` in
Soroban contracts (`soroban-env-host` 25.2.2 `src/crypto/mod.rs`, `verify_sig_ed25519_internal`).
Both parse the key with `ed25519_dalek::VerifyingKey::from_bytes` and call `verify_strict`
(`ed25519-dalek` 2.2.0 `src/verifying.rs`):
1. the key decodes by `decodePointLenient?`, or the key is rejected;
2. `S`, the second half of the signature, is canonical: `S < L` (`check_scalar`,
   `Scalar::from_canonical_bytes`);
3. `R`, the first half, decodes by `decodePointLenient?`;
4. neither `R` nor `A` has small order (`[8]P` the identity);
5. `k = SHA-512(R ∥ A ∥ M) mod L` over the octets as received;
6. accept exactly when the encoding of `[S]B − [k]A` equals `R`'s octets: the cofactorless
   equation, compared as encodings, so a non-canonical `R` never verifies.
Against RFC 8032 §5.1.7 this rejects small-order `R` and `A` and signatures that satisfy only the
cofactored equation (a mixed-order `A` or `R`), and accepts a large-order `A` whose encoding is
non-canonical (`y ≥ p`). -/
def verifyStellar (hash : Bytes → Bytes) (pk M sig : Bytes) : Bool :=
  if sig.length ≠ 2 * octets then false
  else
    let Rb := sig.take octets
    let S := leInteger (sig.drop octets)
    match decodePointLenient? pk with
    | none => false
    | some A =>
      if S ≥ L then false
      else
        match decodePointLenient? Rb with
        | none => false
        | some R =>
          let C := curve
          if C.isSmallOrder R ∨ C.isSmallOrder A then false
          else
            let k := leInteger (hash (Rb ++ pk ++ M)) % L
            encodePoint (C.add (C.smul S C.g) (C.neg (C.smul k A))) == Rb

end Ecc.Spec.Ed25519
