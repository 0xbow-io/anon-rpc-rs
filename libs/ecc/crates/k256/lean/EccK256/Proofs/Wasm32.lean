/-
The crate's theorems for the WebAssembly build, written out. wasm32 compiles `base_field::wide` from
products of 32-bit halves, which `Wasm32Words.lean` proves. ecc-field's functions underneath are its
WebAssembly ones. `Wasm32Carried.lean` carries each proof over, and the statements below are read
and checked as any other: every code name in them is `ecc_k256.wasm32`'s, the extraction for
`wasm32-unknown-unknown`, and every specification is the one the host's theorems use.
-/
import EccK256.Proofs.Wasm32Carried

open Aeneas Aeneas.Std Result WP Ecc.Spec EccK256.Curve Arith EccK256.Group
open ecc_ecdsa.Rfc (hmacSha256 oct)

namespace ecc_k256.wasm32.CarryOver

/-- `P_MODULUS` is a valid modulus of value `p`. -/
theorem base_modulus : ∃ m, field.P_MODULUS = ok m ∧ _root_.ecc_field.Valid m ∧
    _root_.ecc_field.val m.p = Secp256k1.p :=
  ecc_k256.wasm32.base_modulus

/-- `ScalarField::MODULUS` is a valid modulus of value `n`. -/
theorem scalar_modulus : ∃ m, field.ScalarField.Insts.Ecc_fieldElementFieldParams4.MODULUS = ok m ∧
    _root_.ecc_field.Valid m ∧ _root_.ecc_field.val m.p = Secp256k1.n :=
  ecc_k256.wasm32.scalar_modulus

theorem mul_spec (x y : FeB) (a b : Secp256k1.Fp) (hx : ReprB x a) (hy : ReprB y b) :
    base_field.FieldElement.mul x y ⦃ z => ReprB z (a * b) ⦄ :=
  ecc_k256.wasm32.mul_spec x y a b hx hy

theorem square_spec (x : FeB) (a : Secp256k1.Fp) (hx : ReprB x a) :
    base_field.FieldElement.square x ⦃ z => ReprB z (a * a) ⦄ :=
  ecc_k256.wasm32.square_spec x a hx

theorem addB (x y : FeB) (a b : Secp256k1.Fp) (hx : ReprB x a) (hy : ReprB y b) :
    base_field.FieldElement.add x y ⦃ z => ReprB z (a + b) ⦄ :=
  ecc_k256.wasm32.addB x y a b hx hy

theorem subB (x y : FeB) (a b : Secp256k1.Fp) (hx : ReprB x a) (hy : ReprB y b) :
    base_field.FieldElement.sub x y ⦃ z => ReprB z (a - b) ⦄ :=
  ecc_k256.wasm32.subB x y a b hx hy

theorem negB (x : FeB) (a : Secp256k1.Fp) (hx : ReprB x a) :
    base_field.FieldElement.neg x ⦃ z => ReprB z (-a) ⦄ :=
  ecc_k256.wasm32.negB x a hx

/-- **`invert` is the specification's inverse**, and zero for zero. -/
theorem invert_spec (x : FeB) (a : Secp256k1.Fp) (hx : ReprB x a) :
    base_field.FieldElement.invert x ⦃ z => ReprB z (Fp.inv a) ⦄ :=
  ecc_k256.wasm32.invert_spec x a hx

/-- `sqrt a` is `a^((p + 1)/4)` and whether its square is `a`: the specification's candidate
root and its check (`Fp.sqrt?`). -/
theorem sqrt_spec (x : FeB) (a : Secp256k1.Fp) (hx : ReprB x a) :
    field.sqrt x ⦃ r => ReprB r.1 (Fp.pow a ((Secp256k1.p + 1) / 4)) ∧ _root_.ecc_field.IsMask r.2 ∧
      (r.2.val ≠ 0 ↔ Fp.pow a ((Secp256k1.p + 1) / 4) * Fp.pow a ((Secp256k1.p + 1) / 4) = a) ⦄ :=
  ecc_k256.wasm32.sqrt_spec x a hx

/-- **`from_be_bytes` is the specification's octets-to-field-element conversion** (SEC 1
v2.0 §2.3.6): it accepts exactly the 32-octet strings whose integer is below `p`. -/
theorem from_be_bytesB (bytes : Slice Std.U8) (hlen : bytes.val.length = 32) :
    base_field.FieldElement.from_be_bytes bytes ⦃ r => _root_.ecc_field.IsMask r.2 ∧
      match Fp.ofOctets? (p := Secp256k1.p) (_root_.ecc_field.toBytes bytes) with
      | some e => r.2.val ≠ 0 ∧ ReprB r.1 e
      | none => r.2.val = 0 ⦄ :=
  ecc_k256.wasm32.from_be_bytesB bytes hlen

/-- **`write_be_bytes` writes the 32 octets of the canonical value** (SEC 1 v2.0 §2.3.5). -/
theorem write_be_bytesB (x : FeB) (a : Secp256k1.Fp) (hx : ReprB x a) (out : Slice Std.U8)
    (hlen : out.val.length = 32) :
    base_field.FieldElement.write_be_bytes x out
      ⦃ s => _root_.ecc_field.toBytes s = integerToOctets a.val 32 ⦄ :=
  ecc_k256.wasm32.write_be_bytesB x a hx out hlen

/-- **`ProjectivePoint::add` is the specification's addition** of points on the curve. -/
theorem add_spec {p q : point.ProjectivePoint} {P Q : Point Secp256k1.curve.F}
    (hp : PointRepr p P) (hq : PointRepr q Q) (hP : Secp256k1.curve.onCurve P = true)
    (hQ : Secp256k1.curve.onCurve Q = true) :
    point.ProjectivePoint.add p q ⦃ r => PointRepr r (Secp256k1.curve.add P Q) ⦄ :=
  ecc_k256.wasm32.add_spec hp hq hP hQ

/-- **`ProjectivePoint::add_affine` is the specification's addition** with an affine point. -/
theorem add_affine_spec {p : point.ProjectivePoint} {x2 y2 : FeB} {P : Point Secp256k1.curve.F}
    {a b : Secp256k1.curve.F} (hp : PointRepr p P) (hx2 : ReprB x2 a) (hy2 : ReprB y2 b)
    (hP : Secp256k1.curve.onCurve P = true) (hQ : Secp256k1.curve.onCurve (.affine a b) = true) :
    point.ProjectivePoint.add_affine p x2 y2
      ⦃ r => PointRepr r (Secp256k1.curve.add P (.affine a b)) ⦄ :=
  ecc_k256.wasm32.add_affine_spec hp hx2 hy2 hP hQ

/-- **`ProjectivePoint::double` is the specification's doubling.** -/
theorem double_spec {p : point.ProjectivePoint} {P : Point Secp256k1.curve.F} (hp : PointRepr p P)
    (hP : Secp256k1.curve.onCurve P = true) :
    point.ProjectivePoint.double p ⦃ r => PointRepr r (Secp256k1.curve.add P P) ⦄ :=
  ecc_k256.wasm32.double_spec hp hP

/-- `to_affine_coordinates` gives `P`'s coordinates and a clear mask for an affine `P`, and a set
mask for `O`. -/
theorem to_affine_spec {p : point.ProjectivePoint} {P : Point Secp256k1.curve.F}
    (hp : PointRepr p P) :
    point.ProjectivePoint.to_affine_coordinates p ⦃ r => _root_.ecc_field.IsMask r.2.2 ∧
      match P with
      | .infinity => r.2.2.val ≠ 0
      | .affine x y => r.2.2.val = 0 ∧ ReprB r.1 x ∧ ReprB r.2.1 y ⦄ :=
  ecc_k256.wasm32.to_affine_spec hp

/-- **`ProjectivePoint::GENERATOR` is the base point `G`.** -/
theorem generator_spec : point.ProjectivePoint.GENERATOR ⦃ r => PointRepr r Secp256k1.curve.g ⦄ :=
  ecc_k256.wasm32.generator_spec

/-- **`BASE_TABLE`**: every entry's check passes, and entry `j` of row `i` holds the coordinates
of `(j + 1) 256^i G`. -/
theorem base_table_spec : base_table.BASE_TABLE ⦃ t => TableRepr t 33 ⦄ :=
  ecc_k256.wasm32.base_table_spec

/-- **`mul_base` is the specification's `k G`.** -/
theorem mul_base_spec (k : _root_.ecc_field.element.Fe field.ScalarField 4#usize) (a : Secp256k1.Fn)
    (hk : ReprS k a) :
    mul.mul_base k ⦃ r => PointRepr r (Secp256k1.curve.smul a.val Secp256k1.curve.g) ⦄ :=
  ecc_k256.wasm32.mul_base_spec k a hk

/-- **`split` writes the scalar as `r₁ + r₂ λ` with both halves below `2^128` in magnitude.** -/
theorem split_spec (k : FeS) (d : Secp256k1.Fn) (hk : ReprS k d) :
    mul.split k ⦃ r => ∃ z1 z2 : Int, SplitOf d.val z1 z2 ∧ ReprZ r.1 z1 ∧ ReprZ r.2 z2 ⦄ :=
  ecc_k256.wasm32.split_spec k d hk

/-- **`magnitude` recovers a short integer's absolute value and sign from its residue.** -/
theorem magnitude_spec (r : FeS) (z : Int) (hr : ReprZ r z) (hz : z.natAbs < 2^128) :
    mul.magnitude r ⦃ m => _root_.ecc_field.val m.1 = z.natAbs ∧ _root_.ecc_field.IsMask m.2 ∧
      (m.2.val ≠ 0 ↔ z < 0) ⦄ :=
  ecc_k256.wasm32.magnitude_spec r z hr hz

/-- **`mul_variable` is the specification's `k P`** for every point `P` of the curve. -/
theorem mul_variable_spec {base : point.ProjectivePoint} {P : Point Secp256k1.curve.F}
    (hb : PointRepr base P) (hP : OnC P)
    (k : _root_.ecc_field.element.Fe field.ScalarField 4#usize) (a : Secp256k1.Fn) (hk : ReprS k a) :
    mul.mul_variable base k ⦃ r => PointRepr r (Secp256k1.curve.smul a.val P) ⦄ :=
  ecc_k256.wasm32.mul_variable_spec hb hP k a hk

/-- **`double_mul_vartime` is the specification's `u₁ G + u₂ Q`** for every point `Q` of the
curve. -/
theorem double_mul_vartime_spec (u1 u2 : FeS) (a b : Secp256k1.Fn) (h1 : ReprS u1 a)
    (h2 : ReprS u2 b) {q : point.ProjectivePoint} {Q : Point Secp256k1.curve.F}
    (hq : PointRepr q Q) (hQ : OnC Q) :
    mul.double_mul_vartime u1 u2 q ⦃ r => PointRepr r (Secp256k1.curve.add
      (Secp256k1.curve.smul a.val Secp256k1.curve.g) (Secp256k1.curve.smul b.val Q)) ⦄ :=
  ecc_k256.wasm32.double_mul_vartime_spec u1 u2 a b h1 h2 hq hQ

/-- SEC 1 v2.0 §2.3.4 action 2.4.1 on the 32 octets of `X`. -/
theorem decompress_spec (x : Array Std.U8 32#usize) (odd : Bool) (t : Nat)
    (ht : t = if odd then 1 else 0) :
    sec1.decompress x odd ⦃ r =>
      AffRes r (match (Fp.ofOctets? (x.val.map fun b => UInt8.ofNat b.val) : Option Secp256k1.curve.F)
        with
        | none => none
        | some xe => Secp256k1.curve.decompress? xe t) ⦄ :=
  ecc_k256.wasm32.decompress_spec x odd t ht

/-- SP 800-56A Rev. 3 §5.6.2.3.4 steps 2 and 3 on big-endian coordinates: an error exactly
where partial validation fails, and otherwise the validated point. -/
theorem from_coordinates_spec (x y : Array Std.U8 32#usize) :
    sec1.AffinePoint.from_coordinates x y ⦃ r =>
      AffRes r (Secp256k1.curve.partialPublicKeyValidation
        (.affine (octetsToInteger (x.val.map fun b => UInt8.ofNat b.val))
          (octetsToInteger (y.val.map fun b => UInt8.ofNat b.val)))) ⦄ :=
  ecc_k256.wasm32.from_coordinates_spec x y

/-- **`Point::from_sec1` is SEC 1 v2.0 §2.3.4**: an error exactly where `decodePoint?` says
"invalid", and otherwise the point it decodes. -/
theorem from_sec1_spec (bytes : Slice Std.U8) :
    sec1.Point.from_sec1 bytes ⦃ r =>
      PtRes r (Secp256k1.curve.decodePoint? (_root_.ecc_field.toBytes bytes)) ⦄ :=
  ecc_k256.wasm32.from_sec1_spec bytes

/-- **`AffinePoint::to_uncompressed` is SEC 1 v2.0 §2.3.3 with point compression off**:
`04 ∥ X ∥ Y`. -/
theorem to_uncompressed_spec (ap : sec1.AffinePoint) (x y : Secp256k1.curve.F) (hx : ReprB ap.x x)
    (hy : ReprB ap.y y) :
    sec1.AffinePoint.to_uncompressed ap ⦃ out =>
      out.val.map (fun b => UInt8.ofNat b.val) = Secp256k1.curve.encodePoint false (.affine x y) ⦄ :=
  ecc_k256.wasm32.to_uncompressed_spec ap x y hx hy

/-- **`AffinePoint::to_compressed` is SEC 1 v2.0 §2.3.3 with point compression on**:
`02 ∥ X` for an even `y` and `03 ∥ X` for an odd one. -/
theorem to_compressed_spec (ap : sec1.AffinePoint) (x y : Secp256k1.curve.F) (hx : ReprB ap.x x)
    (hy : ReprB ap.y y) :
    sec1.AffinePoint.to_compressed ap ⦃ out =>
      out.val.map (fun b => UInt8.ofNat b.val) = Secp256k1.curve.encodePoint true (.affine x y) ⦄ :=
  ecc_k256.wasm32.to_compressed_spec ap x y hx hy

/-- **`PublicKey::from_sec1` is SEC 1 v2.0 §2.3.4 decoding followed by SP 800-56A Rev. 3
§5.6.2.3.4 partial validation**: an error exactly where either fails, and otherwise the key for
the validated point. `full_eq_partial` makes it §5.6.2.3.3's full validation too. -/
theorem public_key_from_sec1_spec (bytes : Slice Std.U8) :
    keys.PublicKey.from_sec1 bytes ⦃ r =>
      PkRes r ((Secp256k1.curve.decodePoint? (_root_.ecc_field.toBytes bytes)).bind fun P =>
        Secp256k1.curve.partialPublicKeyValidation P.toCandidate) ⦄ :=
  ecc_k256.wasm32.public_key_from_sec1_spec bytes

/-- **`reduce_once` reduces every value below `2 q`.** -/
theorem reduce_once_spec (value modulus : Array Std.U64 4#usize)
    (h2 : _root_.ecc_field.val value < 2 * _root_.ecc_field.val modulus) :
    field.reduce_once value modulus ⦃ r => _root_.ecc_field.val r =
      _root_.ecc_field.val value % _root_.ecc_field.val modulus ⦄ :=
  ecc_k256.wasm32.reduce_once_spec value modulus h2

/-- **`scalar_reduced` is the integer of 32 octets modulo `n`.** -/
theorem scalar_reduced_spec (bytes : Array Std.U8 32#usize) :
    field.scalar_reduced bytes ⦃ r => ReprS r (Fp.ofNat (octetsToInteger (octs bytes))) ⦄ :=
  ecc_k256.wasm32.scalar_reduced_spec bytes

/-- **`reduce_scalar` is the integer of 32 octets modulo `n`.** -/
theorem reduce_scalar_spec (bytes : Array Std.U8 32#usize) :
    keys.reduce_scalar bytes ⦃ r => ReprS r (Fp.ofNat (octetsToInteger (octs bytes))) ⦄ :=
  ecc_k256.wasm32.reduce_scalar_spec bytes

/-- **`with_public` pairs a nonzero scalar with `d G`**, and its fault checks reject nothing. -/
theorem with_public_spec (scalar : FeS) (d : Secp256k1.Fn) (hk : ReprS scalar d) (hd0 : d ≠ 0) :
    keys.SecretKey.with_public scalar ⦃ r => ∃ key, r = .Ok key ∧ KeyOf key d ⦄ :=
  ecc_k256.wasm32.with_public_spec scalar d hk hd0

/-- **`SecretKey::from_bytes` accepts exactly the integers in `[1, n − 1]`.** -/
theorem secret_key_from_bytes_spec (bytes : Array Std.U8 32#usize) :
    keys.SecretKey.from_bytes bytes ⦃ r => SkRes r (octetsToInteger (octs bytes)) ⦄ :=
  ecc_k256.wasm32.secret_key_from_bytes_spec bytes

/-- **`SecretKey::from_scalar` accepts exactly the nonzero scalars.** -/
theorem from_scalar_spec (scalar : FeS) (d : Secp256k1.Fn) (hk : ReprS scalar d) :
    keys.SecretKey.from_scalar scalar ⦃ r => SkRes r d.val ⦄ :=
  ecc_k256.wasm32.from_scalar_spec scalar d hk

/-- **`SecretKey::to_bytes` is the private key as 32 octets.** -/
theorem secret_key_to_bytes_spec (key : keys.SecretKey) (d : Secp256k1.Fn) (hkey : KeyOf key d) :
    keys.SecretKey.to_bytes key ⦃ out => octs out = integerToOctets d.val 32 ⦄ :=
  ecc_k256.wasm32.secret_key_to_bytes_spec key d hkey

/-- `Signature::from_scalars` refuses a zero `r` or `s`. -/
theorem from_scalars_spec (r s : FeS) (a b : Secp256k1.Fn) (hr : ReprS r a) (hs : ReprS s b) :
    ecdsa.Signature.from_scalars r s ⦃ res => SigRes res ⟨a.val, b.val⟩ ⦄ :=
  ecc_k256.wasm32.from_scalars_spec r s a b hr hs

/-- `Signature::from_be_bytes` reads two 32-octet integers and refuses any out of range. -/
theorem from_be_bytes_spec (r s : Array Std.U8 32#usize) :
    ecdsa.Signature.from_be_bytes r s ⦃ res =>
      SigRes res ⟨octetsToInteger (octs r), octetsToInteger (octs s)⟩ ⦄ :=
  ecc_k256.wasm32.from_be_bytes_spec r s

/-- **`Signature::from_bytes` is the fixed-length form `r ∥ s`** with the range check. -/
theorem from_bytes_spec (bytes : Array Std.U8 64#usize) :
    ecdsa.Signature.from_bytes bytes ⦃ res => ∃ σ,
      Ecdsa.decodeFixed? Secp256k1.curve (octs bytes) = some σ ∧ SigRes res σ ⦄ :=
  ecc_k256.wasm32.from_bytes_spec bytes

/-- **`Signature::to_bytes` is the fixed-length form `r ∥ s`** (SEC 1 v2.0 §4.1.3 step 7). -/
theorem signature_to_bytes_spec (sig : ecdsa.Signature) (σ : Ecdsa.Signature) (h : SigOf sig σ) :
    ecdsa.Signature.to_bytes sig ⦃ out => octs out = Ecdsa.encodeFixed Secp256k1.curve σ ⦄ :=
  ecc_k256.wasm32.signature_to_bytes_spec sig σ h

/-- **`digest_scalar` is FIPS 186-5 §6.4.1 step 2's `e` modulo `n`** for a 32-octet digest. -/
theorem digest_scalar_spec (digest : Array Std.U8 32#usize) :
    ecdsa.digest_scalar digest ⦃ e => ReprS e
      (Fp.ofNat (Ecdsa.bitsToInt Secp256k1.curve.n (octs digest))) ⦄ :=
  ecc_k256.wasm32.digest_scalar_spec digest

/-- **`verify_prehash` returns the specification's verdict** (FIPS 186-5 §6.4.2) for every key on
the curve, every digest and every signature. -/
theorem verify_prehash_spec (key : keys.PublicKey) (digest : Array Std.U8 32#usize)
    (sig : ecdsa.Signature) (Q : Point Secp256k1.curve.F) (σ : Ecdsa.Signature)
    (hkey : AffRepr key.point Q) (hQ : OnC Q) (hsig : SigOf sig σ) :
    ecdsa.verify_prehash key digest sig ⦃ r => r =
      if Ecdsa.verifyDigest Secp256k1.curve Q (octs digest) σ
        then .Ok () else .Err Error.VerificationFailed ⦄ :=
  ecc_k256.wasm32.verify_prehash_spec key digest sig Q σ hkey hQ hsig

/-- **ECDSA verification on secp256k1 returns the specification's verdict for all public key
octets, every digest and every 64-octet signature `r ∥ s`.** -/
theorem verify_fixed_spec (key : Slice Std.U8) (digest : Array Std.U8 32#usize) (sig : Array Std.U8 64#usize) :
    verdict key digest (ecdsa.Signature.from_bytes sig) ⦃ b => b =
      specVerdict (_root_.ecc_field.toBytes key) (octs digest)
        (Ecdsa.decodeFixed? Secp256k1.curve (octs sig)) ⦄ :=
  ecc_k256.wasm32.verify_fixed_spec key digest sig

theorem is_low_s_eq (sig : ecdsa.Signature) (σ : Ecdsa.Signature) (h : SigOf sig σ) :
    ecdsa.Signature.is_low_s sig ⦃ b => b = Evm.isLowS σ ⦄ :=
  ecc_k256.wasm32.is_low_s_eq sig σ h

/-- **`normalize_s` is the low-`s` form**: `(r, n − s)` for `s > n/2`, else the signature. -/
theorem normalize_s_spec (sig : ecdsa.Signature) (σ : Ecdsa.Signature) (v : Nat)
    (h : SigOf sig σ) :
    ecdsa.Signature.normalize_s sig ⦃ r => SigOf r (Evm.normalizeS σ v).1 ∧
      Evm.isLowS (Evm.normalizeS σ v).1 = true ⦄ :=
  ecc_k256.wasm32.normalize_s_spec sig σ v h

/-- **`verify_prehash_low_s` refuses a high `s` and otherwise returns `verify_prehash`'s
verdict**, for every key on the curve, digest and signature. -/
theorem verify_prehash_low_s_spec (key : keys.PublicKey) (digest : Array Std.U8 32#usize)
    (sig : ecdsa.Signature) (Q : Point Secp256k1.curve.F) (σ : Ecdsa.Signature)
    (hkey : AffRepr key.point Q) (hQ : OnC Q) (hsig : SigOf sig σ) :
    ecdsa.verify_prehash_low_s key digest sig ⦃ r => r =
      if Evm.isLowS σ = false then .Err Error.InvalidSignature
      else if Ecdsa.verifyDigest Secp256k1.curve Q (octs digest) σ
        then .Ok () else .Err Error.VerificationFailed ⦄ :=
  ecc_k256.wasm32.verify_prehash_low_s_spec key digest sig Q σ hkey hQ hsig

/-- **`nonces` is RFC 6979 §3.2 steps b to g** for the private key and the hash. -/
theorem nonces_spec (key : keys.SecretKey) (d : Secp256k1.Fn) (e : FeS) (H : Bytes)
    (hk : ReprS key.scalar d)
    (he : ReprS e (Fp.ofNat (Ecdsa.bitsToInt Secp256k1.curve.n H))) :
    ecdsa.nonces key e ⦃ ns =>
      State (ecc_ecdsa.Rfc.start Secp256k1.n d.val H).1 (ecc_ecdsa.Rfc.start Secp256k1.n d.val H).2 ns 0 ⦄ :=
  ecc_k256.wasm32.nonces_spec key d e H hk he

/-- **`sign_unchecked` is the signature under RFC 6979's nonce**, with the candidate it came
from. -/
theorem sign_unchecked_spec (key : keys.SecretKey) (d : Secp256k1.Fn) (digest : Array Std.U8 32#usize)
    (hk : ReprS key.scalar d) (hd0 : d ≠ 0) :
    ecdsa.sign_unchecked key digest ⦃ r =>
      Unchecked (startK d digest) (startV d digest) r
        (specSign d.val (octs digest)) ⦄ :=
  ecc_k256.wasm32.sign_unchecked_spec key d digest hk hd0

/-- **`verifies_with_recovery` accepts exactly a signature that verifies with the recovery
identifier of the point `R` verification computes.** -/
theorem verifies_with_recovery_spec (key : keys.PublicKey) (digest : Array Std.U8 32#usize)
    (sig : ecdsa.Signature) (v : ecdsa.RecoveryId) (Q : Point Secp256k1.curve.F)
    (σ : Ecdsa.Signature) (hkey : AffRepr key.point Q) (hQ : OnC Q) (hsig : SigOf sig σ) :
    ecdsa.verifies_with_recovery key digest sig v ⦃ b => b = true ↔ ∃ x y,
      rPoint Q (octs digest) σ = .affine x y ∧ σ.r = x.val % Secp256k1.n ∧
        v.y_odd = decide (y.val % 2 = 1) ∧ v.x_reduced = decide (x.val ≥ Secp256k1.n) ⦄ :=
  ecc_k256.wasm32.verifies_with_recovery_spec key digest sig v Q σ hkey hQ hsig

/-- **The check before release accepts every signature that verification confirms.** -/
theorem check_spec (key : keys.SecretKey) (d : Secp256k1.Fn) (digest : Array Std.U8 32#usize)
    (hkey : KeyOf key d) (sig : ecdsa.Signature) (v : ecdsa.RecoveryId)
    (q : Ecdsa.Signature × Nat) (hsig : SigIdOf (sig, v) q)
    (index : Std.Usize) (hindex : index.val < 64) (k : FeS)
    (hk : ReprS k (drawScalar (startK d digest) (startV d digest) index.val))
    (hver : Confirmed (Secp256k1.curve.smul d.val Secp256k1.curve.g) (octs digest) q) :
    ecdsa.check key digest sig v index k ⦃ r => r.1 = .Ok () ∧ r.2.1 = sig ⦄ :=
  ecc_k256.wasm32.check_spec key d digest hkey sig v q hsig index hindex k hk hver

/-- **`low_s` is EIP-2's low-`s` form with the identifier of its `R`.** -/
theorem low_s_spec (sig : ecdsa.Signature) (v : ecdsa.RecoveryId) (q : Ecdsa.Signature × Nat)
    (h : SigIdOf (sig, v) q) :
    ecdsa.low_s sig v ⦃ r => SigIdOf r (Evm.normalizeS q.1 q.2) ⦄ :=
  ecc_k256.wasm32.low_s_spec sig v q h

/-- **`sign_prehash` is Ethereum's recoverable signing** (FIPS 186-5 §6.4.1 under RFC 6979's
nonce, EIP-2's low-`s` form and its recovery identifier) for every key and every digest. Its only
error is `NonceExhausted`, where the specification's generation passes its candidate bound; the
check before release rejects nothing. -/
theorem sign_prehash_spec (key : keys.SecretKey) (d : Secp256k1.Fn)
    (digest : Array Std.U8 32#usize) (hkey : KeyOf key d) :
    ecdsa.sign_prehash key digest ⦃ r =>
      match Evm.signRecoverable hmacSha256 32 d.val (octs digest) with
      | some q => ∃ p, r = .Ok p ∧ SigIdOf p q
      | none => r = .Err Error.NonceExhausted ⦄ :=
  ecc_k256.wasm32.sign_prehash_spec key d digest hkey

/-- **`sign_prehash_unhardened` returns the same signature** without the check. -/
theorem sign_prehash_unhardened_spec (key : keys.SecretKey) (d : Secp256k1.Fn)
    (digest : Array Std.U8 32#usize) (hk : ReprS key.scalar d) (hd0 : d ≠ 0) :
    ecdsa.sign_prehash_unhardened key digest ⦃ r =>
      match Evm.signRecoverable hmacSha256 32 d.val (octs digest) with
      | some q => ∃ p, r = .Ok p ∧ SigIdOf p q
      | none => r = .Err Error.NonceExhausted ⦄ :=
  ecc_k256.wasm32.sign_prehash_unhardened_spec key d digest hk hd0

/-- **`sign_prehash_unnormalized` returns the signature of FIPS 186-5 §6.4.1 under RFC 6979's
nonce**, with the recovery identifier of its `R`, whichever half `s` is in. -/
theorem sign_prehash_unnormalized_spec (key : keys.SecretKey) (d : Secp256k1.Fn)
    (digest : Array Std.U8 32#usize) (hkey : KeyOf key d) :
    ecdsa.sign_prehash_unnormalized key digest ⦃ r =>
      match specSign d.val (octs digest) with
      | some q => ∃ p, r = .Ok p ∧ SigIdOf p q
      | none => r = .Err Error.NonceExhausted ⦄ :=
  ecc_k256.wasm32.sign_prehash_unnormalized_spec key d digest hkey

/-- **`recover_prehash` is SEC 1 v2.0 §4.1.6** for every digest, signature and recovery
identifier: it returns the key of `recoverAt`, and `RecoveryFailed` exactly where there is none. -/
theorem recover_prehash_spec (digest : Array Std.U8 32#usize) (sig : ecdsa.Signature)
    (v : ecdsa.RecoveryId) (σ : Ecdsa.Signature) (hsig : SigOf sig σ) :
    ecdsa.recover_prehash digest sig v ⦃ r =>
      RecRes r (recoverAt (octs digest) σ v.y_odd.toNat v.x_reduced.toNat) ⦄ :=
  ecc_k256.wasm32.recover_prehash_spec digest sig v σ hsig

/-- **`recover_prehash_secret` is SEC 1 v2.0 §4.1.6**, as `recover_prehash` is. -/
theorem recover_prehash_secret_spec (digest : Array Std.U8 32#usize) (sig : ecdsa.Signature)
    (v : ecdsa.RecoveryId) (σ : Ecdsa.Signature) (hsig : SigOf sig σ) :
    ecdsa.recover_prehash_secret digest sig v ⦃ r =>
      RecRes r (recoverAt (octs digest) σ v.y_odd.toNat v.x_reduced.toNat) ⦄ :=
  ecc_k256.wasm32.recover_prehash_secret_spec digest sig v σ hsig

/-- **The key recovered from a released signature is the signer's**: `recover_prehash` on what
`sign_prehash` returns gives the key standing for `d G`. -/
theorem recover_signed (key : keys.SecretKey) (d : Secp256k1.Fn)
    (digest : Array Std.U8 32#usize) (hkey : KeyOf key d) :
    (do
      let r ← ecdsa.sign_prehash key digest
      match r with
      | .Ok (sig, v) => do
        let pk ← ecdsa.recover_prehash digest sig v
        ok (some pk)
      | .Err _ => ok none) ⦃ o => ∀ r, o = some r → ∃ pk, r = .Ok pk ∧
        AffRepr pk.point (Secp256k1.curve.smul d.val Secp256k1.curve.g) ⦄ :=
  ecc_k256.wasm32.recover_signed key d digest hkey

/-- `to_byte` is the identifier's number. -/
theorem to_byte_spec (v : ecdsa.RecoveryId) :
    ecdsa.RecoveryId.to_byte v ⦃ b => b.val = recNat v ⦄ :=
  ecc_k256.wasm32.to_byte_spec v

/-- **`from_byte` accepts exactly the bytes 0 to 3**, and gives the identifier of that number. -/
theorem from_byte_spec (b : Std.U8) :
    ecdsa.RecoveryId.from_byte b ⦃ o => match o with
      | some v => b.val ≤ 3 ∧ recNat v = b.val
      | none => b.val > 3 ⦄ :=
  ecc_k256.wasm32.from_byte_spec b

/-- **`ProjectivePoint::mul` is `k P`** for every scalar and every point of the curve. -/
theorem point_mul_spec {p : point.ProjectivePoint} {P : Point Secp256k1.curve.F} (hp : PointRepr p P)
    (hP : OnC P) (k : FeS) (a : Secp256k1.Fn) (hk : ReprS k a) :
    keys.ProjectivePoint.mul p k ⦃ r => PointRepr r (Secp256k1.curve.smul a.val P) ⦄ :=
  ecc_k256.wasm32.point_mul_spec hp hP k a hk

/-- **`ProjectivePoint::mul_base` is `k G`** for every scalar. -/
theorem point_mul_base_spec (k : FeS) (a : Secp256k1.Fn) (hk : ReprS k a) :
    keys.ProjectivePoint.mul_base k ⦃ r => PointRepr r (Secp256k1.curve.smul a.val Secp256k1.curve.g) ⦄ :=
  ecc_k256.wasm32.point_mul_base_spec k a hk

/-- **`ProjectivePoint::to_point` is the same point**, with `O` as `Identity`. -/
theorem to_point_spec {p : point.ProjectivePoint} {P : Point Secp256k1.curve.F} (hp : PointRepr p P) :
    sec1.ProjectivePoint.to_point p ⦃ r => PointOf r P ⦄ :=
  ecc_k256.wasm32.to_point_spec hp

/-- **`Point::projective` is the same point.** -/
theorem point_projective_spec {q : sec1.Point} {P : Point Secp256k1.curve.F} (hq : PointOf q P) :
    sec1.Point.projective q ⦃ r => PointRepr r P ⦄ :=
  ecc_k256.wasm32.point_projective_spec hq

/-- **`AffinePoint::x_bytes` is the `x` coordinate as 32 octets** (SEC 1 v2.0 §2.3.5). -/
theorem x_bytes_spec (ap : sec1.AffinePoint) (x : Secp256k1.curve.F) (hx : ReprB ap.x x) :
    sec1.AffinePoint.x_bytes ap ⦃ o => octs o = Fp.toOctets x ⦄ :=
  ecc_k256.wasm32.x_bytes_spec ap x hx

/-- `AffinePoint::y_bytes` is the `y` coordinate as 32 octets. -/
theorem y_bytes_spec (ap : sec1.AffinePoint) (y : Secp256k1.curve.F) (hy : ReprB ap.y y) :
    sec1.AffinePoint.y_bytes ap ⦃ o => octs o = Fp.toOctets y ⦄ :=
  ecc_k256.wasm32.y_bytes_spec ap y hy

/-- **`AffinePoint::GENERATOR` is the base point `G`.** -/
theorem affine_generator_spec :
    sec1.AffinePoint.GENERATOR ⦃ r => AffRepr r Secp256k1.curve.g ⦄ :=
  ecc_k256.wasm32.affine_generator_spec

end ecc_k256.wasm32.CarryOver
