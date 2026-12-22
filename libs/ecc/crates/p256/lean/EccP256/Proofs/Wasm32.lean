/-
The crate's theorems for the WebAssembly build, written out. ecc-field's functions underneath are
its WebAssembly ones. `Wasm32Carried.lean` carries each proof over, and the statements below are
read and checked as any other: every code name in them is `ecc_p256.wasm32`'s, the extraction for
`wasm32-unknown-unknown`, and every specification is the one the host's theorems use.
-/
import EccP256.Proofs.Wasm32Carried

open Aeneas Aeneas.Std Result WP Ecc.Spec EccP384.Group EccP256.Curve
open ecc_ecdsa.Rfc (hmacSha256 oct)

namespace ecc_p256.wasm32.CarryOver

/-- `BaseField::MODULUS` is a valid modulus of value `p`. -/
theorem base_modulus : ∃ m, field.BaseField.Insts.Ecc_fieldElementFieldParams4.MODULUS = ok m ∧
    _root_.ecc_field.Valid m ∧ _root_.ecc_field.val m.p = P256.p :=
  ecc_p256.wasm32.base_modulus

/-- `ScalarField::MODULUS` is a valid modulus of value `n`. -/
theorem scalar_modulus : ∃ m, field.ScalarField.Insts.Ecc_fieldElementFieldParams4.MODULUS = ok m ∧
    _root_.ecc_field.Valid m ∧ _root_.ecc_field.val m.p = P256.n :=
  ecc_p256.wasm32.scalar_modulus

/-- `invert` on the base field is the specification's inverse, and zero for zero. -/
theorem invert_spec (x : _root_.ecc_field.element.Fe field.BaseField 4#usize) (a : P256.Fp)
    (hx : ReprB x a) :
    ecc_field.element.Fe.invert field.BaseField.Insts.Ecc_fieldElementFieldParams4 x
      ⦃ z => ReprB z (Fp.inv a) ⦄ :=
  ecc_p256.wasm32.invert_spec x a hx

/-- `sqrt a` is `a^((p + 1)/4)` and whether its square is `a`: the specification's candidate
root and its check (`Fp.sqrt?`). -/
theorem sqrt_spec (x : _root_.ecc_field.element.Fe field.BaseField 4#usize) (a : P256.Fp)
    (hx : ReprB x a) :
    field.sqrt x ⦃ r => ReprB r.1 (Fp.pow a ((P256.p + 1) / 4)) ∧ _root_.ecc_field.IsMask r.2 ∧
      (r.2.val ≠ 0 ↔ Fp.pow a ((P256.p + 1) / 4) * Fp.pow a ((P256.p + 1) / 4) = a) ⦄ :=
  ecc_p256.wasm32.sqrt_spec x a hx

/-- **`ProjectivePoint::add` is the specification's addition** of points on the curve. -/
theorem add_spec {p q : point.ProjectivePoint} {P Q : Point P256.curve.F}
    (hp : PointRepr p P) (hq : PointRepr q Q) (hP : P256.curve.onCurve P = true)
    (hQ : P256.curve.onCurve Q = true) :
    point.ProjectivePoint.add p q ⦃ r => PointRepr r (P256.curve.add P Q) ⦄ :=
  ecc_p256.wasm32.add_spec hp hq hP hQ

/-- **`ProjectivePoint::add_affine` is the specification's addition** with an affine point. -/
theorem add_affine_spec {p : point.ProjectivePoint} {x2 y2 : FeB} {P : Point P256.curve.F}
    {a b : P256.curve.F} (hp : PointRepr p P) (hx2 : ReprB x2 a) (hy2 : ReprB y2 b)
    (hP : P256.curve.onCurve P = true) (hQ : P256.curve.onCurve (.affine a b) = true) :
    point.ProjectivePoint.add_affine p x2 y2
      ⦃ r => PointRepr r (P256.curve.add P (.affine a b)) ⦄ :=
  ecc_p256.wasm32.add_affine_spec hp hx2 hy2 hP hQ

/-- **`ProjectivePoint::double` is the specification's doubling.** -/
theorem double_spec {p : point.ProjectivePoint} {P : Point P256.curve.F} (hp : PointRepr p P)
    (hP : P256.curve.onCurve P = true) :
    point.ProjectivePoint.double p ⦃ r => PointRepr r (P256.curve.add P P) ⦄ :=
  ecc_p256.wasm32.double_spec hp hP

/-- `to_affine_coordinates` gives `P`'s coordinates and a clear mask for an affine `P`, and a set mask for
`O`. -/
theorem to_affine_spec {p : point.ProjectivePoint} {P : Point P256.curve.F}
    (hp : PointRepr p P) :
    point.ProjectivePoint.to_affine_coordinates p ⦃ r => _root_.ecc_field.IsMask r.2.2 ∧
      match P with
      | .infinity => r.2.2.val ≠ 0
      | .affine x y => r.2.2.val = 0 ∧ ReprB r.1 x ∧ ReprB r.2.1 y ⦄ :=
  ecc_p256.wasm32.to_affine_spec hp

/-- **`BASE_TABLE`**: every entry's check passes, and entry `j` of row `i` holds the coordinates
of `(j + 1) 256^i G`. -/
theorem base_table_spec : base_table.BASE_TABLE ⦃ t => TableRepr t 33 ⦄ :=
  ecc_p256.wasm32.base_table_spec

/-- **`mul_base` is the specification's `k G`.** -/
theorem mul_base_spec (k : _root_.ecc_field.element.Fe field.ScalarField 4#usize) (a : P256.Fn)
    (hk : ReprS k a) :
    mul.mul_base k ⦃ r => PointRepr r (P256.curve.smul a.val P256.curve.g) ⦄ :=
  ecc_p256.wasm32.mul_base_spec k a hk

/-- **`mul_variable` is the specification's `k P`** for every point `P` of the curve. -/
theorem mul_variable_spec {base : point.ProjectivePoint} {P : Point P256.curve.F}
    (hb : PointRepr base P) (hP : OnC P)
    (k : _root_.ecc_field.element.Fe field.ScalarField 4#usize) (a : P256.Fn) (hk : ReprS k a) :
    mul.mul_variable base k ⦃ r => PointRepr r (P256.curve.smul a.val P) ⦄ :=
  ecc_p256.wasm32.mul_variable_spec hb hP k a hk

/-- SEC 1 v2.0 §2.3.4 action 2.4.1 on the 32 octets of `X`. -/
theorem decompress_spec (x : Array Std.U8 32#usize) (odd : Bool) (t : Nat)
    (ht : t = if odd then 1 else 0) :
    sec1.decompress x odd ⦃ r =>
      AffRes r (match (Fp.ofOctets? (x.val.map fun b => UInt8.ofNat b.val) : Option P256.curve.F)
        with
        | none => none
        | some xe => P256.curve.decompress? xe t) ⦄ :=
  ecc_p256.wasm32.decompress_spec x odd t ht

/-- SP 800-56A Rev. 3 §5.6.2.3.4 steps 2 and 3 on big-endian coordinates: an error exactly
where partial validation fails, and otherwise the validated point. -/
theorem from_coordinates_spec (x y : Array Std.U8 32#usize) :
    sec1.AffinePoint.from_coordinates x y ⦃ r =>
      AffRes r (P256.curve.partialPublicKeyValidation
        (.affine (octetsToInteger (x.val.map fun b => UInt8.ofNat b.val))
          (octetsToInteger (y.val.map fun b => UInt8.ofNat b.val)))) ⦄ :=
  ecc_p256.wasm32.from_coordinates_spec x y

/-- **`Point::from_sec1` is SEC 1 v2.0 §2.3.4**: an error exactly where `decodePoint?` says
"invalid", and otherwise the point it decodes. -/
theorem from_sec1_spec (bytes : Slice Std.U8) :
    sec1.Point.from_sec1 bytes ⦃ r =>
      PtRes r (P256.curve.decodePoint? (_root_.ecc_field.toBytes bytes)) ⦄ :=
  ecc_p256.wasm32.from_sec1_spec bytes

/-- **`AffinePoint::to_uncompressed` is SEC 1 v2.0 §2.3.3 with point compression off**:
`04 ∥ X ∥ Y`. -/
theorem to_uncompressed_spec (ap : sec1.AffinePoint) (x y : P256.curve.F) (hx : ReprB ap.x x)
    (hy : ReprB ap.y y) :
    sec1.AffinePoint.to_uncompressed ap ⦃ out =>
      out.val.map (fun b => UInt8.ofNat b.val) = P256.curve.encodePoint false (.affine x y) ⦄ :=
  ecc_p256.wasm32.to_uncompressed_spec ap x y hx hy

/-- **`AffinePoint::to_compressed` is SEC 1 v2.0 §2.3.3 with point compression on**:
`02 ∥ X` for an even `y` and `03 ∥ X` for an odd one. -/
theorem to_compressed_spec (ap : sec1.AffinePoint) (x y : P256.curve.F) (hx : ReprB ap.x x)
    (hy : ReprB ap.y y) :
    sec1.AffinePoint.to_compressed ap ⦃ out =>
      out.val.map (fun b => UInt8.ofNat b.val) = P256.curve.encodePoint true (.affine x y) ⦄ :=
  ecc_p256.wasm32.to_compressed_spec ap x y hx hy

/-- **`PublicKey::from_sec1` is SEC 1 v2.0 §2.3.4 decoding followed by SP 800-56A Rev. 3
§5.6.2.3.4 partial validation**: an error exactly where either fails, and otherwise the key for
the validated point. `full_eq_partial` makes it §5.6.2.3.3's full validation too. -/
theorem public_key_from_sec1_spec (bytes : Slice Std.U8) :
    keys.PublicKey.from_sec1 bytes ⦃ r =>
      PkRes r ((P256.curve.decodePoint? (_root_.ecc_field.toBytes bytes)).bind fun P =>
        P256.curve.partialPublicKeyValidation P.toCandidate) ⦄ :=
  ecc_p256.wasm32.public_key_from_sec1_spec bytes

/-- **`reduce_once` reduces every value below `2 q`.** -/
theorem reduce_once_spec (value modulus : Array Std.U64 4#usize)
    (h2 : _root_.ecc_field.val value < 2 * _root_.ecc_field.val modulus) :
    field.reduce_once value modulus ⦃ r => _root_.ecc_field.val r =
      _root_.ecc_field.val value % _root_.ecc_field.val modulus ⦄ :=
  ecc_p256.wasm32.reduce_once_spec value modulus h2

/-- **`scalar_reduced` is the integer of 32 octets modulo `n`.** -/
theorem scalar_reduced_spec (bytes : Array Std.U8 32#usize) :
    field.scalar_reduced bytes ⦃ r => ReprS r (Fp.ofNat (octetsToInteger (octs bytes))) ⦄ :=
  ecc_p256.wasm32.scalar_reduced_spec bytes

/-- **`Signature::from_bytes` is the fixed-length form `r ∥ s`** with the range check. -/
theorem from_bytes_spec (bytes : Array Std.U8 64#usize) :
    ecdsa.Signature.from_bytes bytes ⦃ res => ∃ σ,
      Ecdsa.decodeFixed? P256.curve (octs bytes) = some σ ∧ SigRes res σ ⦄ :=
  ecc_p256.wasm32.from_bytes_spec bytes

/-- **`Signature::from_der` is the DER form** with the range check: an error exactly where the
octets aren't the DER encoding of two integers in `[1, n − 1]`. -/
theorem from_der_spec (input : Slice Std.U8) :
    ecdsa.Signature.from_der input ⦃ res =>
      match res with
      | .Ok sig => ∃ σ, Der.decodeSignature? (_root_.ecc_field.toBytes input) = some σ ∧
          SigOf sig σ
      | .Err e => e = Error.InvalidSignature ∧
          ∀ σ, Der.decodeSignature? (_root_.ecc_field.toBytes input) = some σ → ¬ InRange σ ⦄ :=
  ecc_p256.wasm32.from_der_spec input

/-- **`digest_scalar` is FIPS 186-5 §6.4.1 step 2's `e` modulo `n`**, for a digest of any
length. -/
theorem digest_scalar_spec (digest : Slice Std.U8) :
    ecdsa.digest_scalar digest ⦃ e => ReprS e
      (Fp.ofNat (Ecdsa.bitsToInt P256.curve.n (_root_.ecc_field.toBytes digest))) ⦄ :=
  ecc_p256.wasm32.digest_scalar_spec digest

/-- **`verify_prehash` returns the specification's verdict** (FIPS 186-5 §6.4.2) for every key on
the curve, every digest and every signature. -/
theorem verify_prehash_spec (key : keys.PublicKey) (digest : Slice Std.U8)
    (sig : ecdsa.Signature) (Q : Point P256.curve.F) (σ : Ecdsa.Signature)
    (hkey : AffRepr key.point Q) (hQ : OnC Q) (hsig : SigOf sig σ) :
    ecdsa.verify_prehash key digest sig ⦃ r => r =
      if Ecdsa.verifyDigest P256.curve Q (_root_.ecc_field.toBytes digest) σ
        then .Ok () else .Err Error.VerificationFailed ⦄ :=
  ecc_p256.wasm32.verify_prehash_spec key digest sig Q σ hkey hQ hsig

/-- **The variable-time `verify_prehash` returns the specification's verdict**, the same theorem
as the constant-time verifier's. -/
theorem vartime.verify_prehash_spec (key : keys.PublicKey) (digest : Slice Std.U8)
    (sig : ecdsa.Signature) (Q : Point P256.curve.F) (σ : Ecdsa.Signature)
    (hkey : AffRepr key.point Q) (hQ : OnC Q) (hsig : SigOf sig σ) :
    vartime.verify_prehash key digest sig ⦃ r => r =
      if Ecdsa.verifyDigest P256.curve Q (_root_.ecc_field.toBytes digest) σ
        then .Ok () else .Err Error.VerificationFailed ⦄ :=
  ecc_p256.wasm32.vartime.verify_prehash_spec key digest sig Q σ hkey hQ hsig

/-- **ECDSA verification on P-256 returns the specification's verdict for all public key
octets, every digest and every 64-octet signature `r ∥ s`.** -/
theorem verify_fixed_spec (key digest : Slice Std.U8) (sig : Array Std.U8 64#usize) :
    verdict key digest (ecdsa.Signature.from_bytes sig) ⦃ b => b =
      specVerdict (_root_.ecc_field.toBytes key) (_root_.ecc_field.toBytes digest)
        (Ecdsa.decodeFixed? P256.curve (octs sig)) ⦄ :=
  ecc_p256.wasm32.verify_fixed_spec key digest sig

/-- **ECDSA verification on P-256 returns the specification's verdict for all public key
octets, every digest and every signature octets read as DER.** -/
theorem verify_der_spec (key digest sig : Slice Std.U8) :
    verdict key digest (ecdsa.Signature.from_der sig) ⦃ b => b =
      specVerdict (_root_.ecc_field.toBytes key) (_root_.ecc_field.toBytes digest)
        (Der.decodeSignature? (_root_.ecc_field.toBytes sig)) ⦄ :=
  ecc_p256.wasm32.verify_der_spec key digest sig

/-- **The variable-time and constant-time verifiers return the same result** for every key on the
curve, every digest and every signature in range. -/
theorem vartime.verify_prehash_eq (key : keys.PublicKey) (digest : Slice Std.U8)
    (sig : ecdsa.Signature) (Q : Point P256.curve.F) (σ : Ecdsa.Signature)
    (hkey : AffRepr key.point Q) (hQ : OnC Q) (hsig : SigOf sig σ) :
    vartime.verify_prehash key digest sig = ecdsa.verify_prehash key digest sig :=
  ecc_p256.wasm32.vartime.verify_prehash_eq key digest sig Q σ hkey hQ hsig

/-- **The verdict through the variable-time verifier is the constant-time verdict** for every
public key octets and digest, and every decoder that returns only signatures in range. -/
theorem vartime.verdict_eq (key digest : Slice Std.U8)
    (decode : Result (core.result.Result ecdsa.Signature Error))
    (hdecode : decode ⦃ r => ∀ sig, r = .Ok sig → ∃ σ, SigOf sig σ ⦄) :
    vartime.verdict key digest decode = verdict key digest decode :=
  ecc_p256.wasm32.vartime.verdict_eq key digest decode hdecode

/-- **ECDSA verification on P-256 through the variable-time verifier returns the specification's
verdict for all public key octets, every digest and every signature octets read as DER.** -/
theorem vartime.verify_der_spec (key digest sig : Slice Std.U8) :
    vartime.verdict key digest (ecdsa.Signature.from_der sig) ⦃ b => b =
      specVerdict (_root_.ecc_field.toBytes key) (_root_.ecc_field.toBytes digest)
        (Der.decodeSignature? (_root_.ecc_field.toBytes sig)) ⦄ :=
  ecc_p256.wasm32.vartime.verify_der_spec key digest sig

/-- **`with_public` pairs a nonzero scalar with `d G`**, and its fault checks reject nothing. -/
theorem with_public_spec (scalar : FeS) (d : P256.Fn) (hk : ReprS scalar d) (hd0 : d ≠ 0) :
    keys.SecretKey.with_public scalar ⦃ r => ∃ key, r = .Ok key ∧ KeyOf key d ⦄ :=
  ecc_p256.wasm32.with_public_spec scalar d hk hd0

/-- **`SecretKey::from_bytes` accepts exactly the integers in `[1, n − 1]`.** -/
theorem secret_key_from_bytes_spec (bytes : Array Std.U8 32#usize) :
    keys.SecretKey.from_bytes bytes ⦃ r => SkRes r (octetsToInteger (octs bytes)) ⦄ :=
  ecc_p256.wasm32.secret_key_from_bytes_spec bytes

/-- **`SecretKey::from_scalar` accepts exactly the nonzero scalars.** -/
theorem from_scalar_spec (scalar : FeS) (d : P256.Fn) (hk : ReprS scalar d) :
    keys.SecretKey.from_scalar scalar ⦃ r => SkRes r d.val ⦄ :=
  ecc_p256.wasm32.from_scalar_spec scalar d hk

/-- **`reduce_scalar` is the integer of 32 octets modulo `n`.** -/
theorem reduce_scalar_spec (bytes : Array Std.U8 32#usize) :
    keys.reduce_scalar bytes ⦃ r => ReprS r (Fp.ofNat (octetsToInteger (octs bytes))) ⦄ :=
  ecc_p256.wasm32.reduce_scalar_spec bytes

/-- **`SecretKey::diffie_hellman` is the ECC CDH primitive** with the private key `d` and a peer
key standing for a point `Q` of the curve: the shared secret is `x(d Q)` as 32 octets, and
`Error::Identity` never occurs. -/
theorem diffie_hellman_spec (key : keys.SecretKey) (d : P256.Fn) (hkey : KeyOf key d)
    (peer : keys.PublicKey) (Q : Point P256.curve.F) (hpeer : AffRepr peer.point Q)
    (hQ : OnC Q) :
    keys.SecretKey.diffie_hellman key peer ⦃ r => ∃ ss, r = .Ok ss ∧
      P256.curve.cdh? d.val Q = some (octs ss.bytes) ⦄ :=
  ecc_p256.wasm32.diffie_hellman_spec key d hkey peer Q hpeer hQ

/-- **`nonces` is RFC 6979 §3.2 steps b to g** for the private key and the hash. -/
theorem nonces_spec (key : keys.SecretKey) (d : P256.Fn) (e : FeS) (H : Bytes)
    (hk : ReprS key.scalar d)
    (he : ReprS e (Fp.ofNat (Ecdsa.bitsToInt P256.curve.n H))) :
    ecdsa.nonces key e ⦃ ns =>
      State (ecc_ecdsa.Rfc.start P256.n d.val H).1 (ecc_ecdsa.Rfc.start P256.n d.val H).2 ns 0 ⦄ :=
  ecc_p256.wasm32.nonces_spec key d e H hk he

/-- **`sign_unchecked` is the signature under RFC 6979's nonce**, with the candidate it came
from. -/
theorem sign_unchecked_spec (key : keys.SecretKey) (d : P256.Fn) (digest : Slice Std.U8)
    (hk : ReprS key.scalar d) (hd0 : d ≠ 0) :
    ecdsa.sign_unchecked key digest ⦃ r =>
      Unchecked (startK d digest) (startV d digest) r
        (specSign d.val (_root_.ecc_field.toBytes digest)) ⦄ :=
  ecc_p256.wasm32.sign_unchecked_spec key d digest hk hd0

/-- **The check before release accepts every signature `sign_unchecked` gives.** -/
theorem check_spec (key : keys.SecretKey) (d : P256.Fn) (digest : Slice Std.U8)
    (hkey : KeyOf key d) (sig : ecdsa.Signature) (σ : Ecdsa.Signature) (hsig : SigOf sig σ)
    (index : Std.Usize) (hindex : index.val < 64) (k : FeS)
    (hk : ReprS k (drawScalar (startK d digest) (startV d digest) index.val))
    (hver : Ecdsa.verifyDigest P256.curve (P256.curve.smul d.val P256.curve.g)
      (_root_.ecc_field.toBytes digest) σ = true) :
    ecdsa.check key digest sig index k ⦃ r => r.1 = .Ok () ∧ r.2.1 = sig ⦄ :=
  ecc_p256.wasm32.check_spec key d digest hkey sig σ hsig index hindex k hk hver

/-- **`sign_prehash` returns the signature of FIPS 186-5 §6.4.1 under RFC 6979's nonce**, for
every key and every digest. Its only error is `NonceExhausted`, where the specification's
generation passes its candidate bound; the check before release rejects nothing. -/
theorem sign_prehash_spec (key : keys.SecretKey) (d : P256.Fn) (digest : Slice Std.U8)
    (hkey : KeyOf key d) :
    ecdsa.sign_prehash key digest ⦃ r =>
      match specSign d.val (_root_.ecc_field.toBytes digest) with
      | some σ => ∃ sig, r = .Ok sig ∧ SigOf sig σ
      | none => r = .Err Error.NonceExhausted ⦄ :=
  ecc_p256.wasm32.sign_prehash_spec key d digest hkey

/-- **`sign_prehash_unhardened` returns the same signature** without the check. -/
theorem sign_prehash_unhardened_spec (key : keys.SecretKey) (d : P256.Fn) (digest : Slice Std.U8)
    (hk : ReprS key.scalar d) (hd0 : d ≠ 0) :
    ecdsa.sign_prehash_unhardened key digest ⦃ r =>
      match specSign d.val (_root_.ecc_field.toBytes digest) with
      | some σ => ∃ sig, r = .Ok sig ∧ SigOf sig σ
      | none => r = .Err Error.NonceExhausted ⦄ :=
  ecc_p256.wasm32.sign_prehash_unhardened_spec key d digest hk hd0

/-- **`Signature::to_bytes` is the fixed-length form `r ∥ s`** (SEC 1 v2.0 §4.1.3 step 7). -/
theorem signature_to_bytes_spec (sig : ecdsa.Signature) (σ : Ecdsa.Signature) (h : SigOf sig σ) :
    ecdsa.Signature.to_bytes sig ⦃ out => octs out = Ecdsa.encodeFixed P256.curve σ ⦄ :=
  ecc_p256.wasm32.signature_to_bytes_spec sig σ h

/-- **`SecretKey::to_bytes` is the private key as 32 octets.** -/
theorem secret_key_to_bytes_spec (key : keys.SecretKey) (d : P256.Fn) (hkey : KeyOf key d) :
    keys.SecretKey.to_bytes key ⦃ out => octs out = integerToOctets d.val 32 ⦄ :=
  ecc_p256.wasm32.secret_key_to_bytes_spec key d hkey

/-- **`ProjectivePoint::mul` is `k P`** for every scalar and every point of the curve. -/
theorem point_mul_spec {p : point.ProjectivePoint} {P : Point P256.curve.F} (hp : PointRepr p P)
    (hP : OnC P) (k : FeS) (a : P256.Fn) (hk : ReprS k a) :
    keys.ProjectivePoint.mul p k ⦃ r => PointRepr r (P256.curve.smul a.val P) ⦄ :=
  ecc_p256.wasm32.point_mul_spec hp hP k a hk

/-- **`ProjectivePoint::mul_base` is `k G`** for every scalar. -/
theorem point_mul_base_spec (k : FeS) (a : P256.Fn) (hk : ReprS k a) :
    keys.ProjectivePoint.mul_base k ⦃ r => PointRepr r (P256.curve.smul a.val P256.curve.g) ⦄ :=
  ecc_p256.wasm32.point_mul_base_spec k a hk

/-- **`ProjectivePoint::to_point` is the same point**, with `O` as `Identity`. -/
theorem to_point_spec {p : point.ProjectivePoint} {P : Point P256.curve.F} (hp : PointRepr p P) :
    sec1.ProjectivePoint.to_point p ⦃ r => PointOf r P ⦄ :=
  ecc_p256.wasm32.to_point_spec hp

/-- **`Point::projective` is the same point.** -/
theorem point_projective_spec {q : sec1.Point} {P : Point P256.curve.F} (hq : PointOf q P) :
    sec1.Point.projective q ⦃ r => PointRepr r P ⦄ :=
  ecc_p256.wasm32.point_projective_spec hq

/-- **`random_scalar` is the draft's `RandomScalar`**: the scalar of the first window in
`[1, n − 1]`, or `RejectionSamplingFailed` where the draft raises its exception. -/
theorem random_scalar_spec (seed : Slice Std.U8) (hlen : seed.length + 32 ≤ Usize.max) :
    hybrid.random_scalar seed ⦃ r =>
      match P256.nominalGroup.randomScalar (_root_.ecc_field.toBytes seed) with
      | none => r = .Err .RejectionSamplingFailed
      | some k => ∃ s e, r = .Ok s ∧ ReprS s e ∧ e.val = k ⦄ :=
  ecc_p256.wasm32.random_scalar_spec seed hlen

/-- **`exp` is the nominal group's `Exp`**: for a scalar standing for `a`, the octets of `a P` for
the element's point `P`, and an error exactly where the group has one. -/
theorem exp_spec (element : Slice Std.U8)
    (k : _root_.ecc_field.element.Fe field.ScalarField 4#usize) (a : P256.Fn) (hk : ReprS k a) :
    hybrid.exp element k ⦃ r =>
      match P256.nominalGroup.exp (_root_.ecc_field.toBytes element) a.val with
      | none => ∃ e, r = .Err e
      | some q => ∃ o, r = .Ok o ∧ octs o = q ⦄ :=
  ecc_p256.wasm32.exp_spec element k a hk

/-- **`element_to_shared_secret` is the group's `ElementToSharedSecret`**: the x-coordinate's 32
octets, and an error exactly where the element is invalid. -/
theorem element_to_shared_secret_spec (element : Slice Std.U8) :
    hybrid.element_to_shared_secret element ⦃ r =>
      match P256.nominalGroup.elementToSharedSecret (_root_.ecc_field.toBytes element) with
      | none => ∃ e, r = .Err e
      | some z => ∃ o, r = .Ok o ∧ octs o = z ⦄ :=
  ecc_p256.wasm32.element_to_shared_secret_spec element

/-- **`AffinePoint::GENERATOR` is the base point `G`.** -/
theorem affine_generator_spec :
    sec1.AffinePoint.GENERATOR ⦃ r => AffRepr r P256.curve.g ⦄ :=
  ecc_p256.wasm32.affine_generator_spec

end ecc_p256.wasm32.CarryOver
