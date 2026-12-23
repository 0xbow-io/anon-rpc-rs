/-
The crate's theorems for the WebAssembly build, written out. ecc-field's functions underneath are
its WebAssembly ones. `Wasm32Carried.lean` carries each proof over, and the statements below are
read and checked as any other: every code name in them is `ecc_p384.wasm32`'s, the extraction for
`wasm32-unknown-unknown`, and every specification is the one the host's theorems use.
-/
import EccP384.Proofs.Wasm32Carried

open Aeneas Aeneas.Std Result WP Ecc.Spec EccP384.Group EccP384.Curve

namespace ecc_p384.wasm32.CarryOver

/-- `BaseField::MODULUS` is a valid modulus of value `p`. -/
theorem base_modulus : ∃ m, field.BaseField.Insts.Ecc_fieldElementFieldParams6.MODULUS = ok m ∧
    _root_.ecc_field.Valid m ∧ _root_.ecc_field.val m.p = P384.p :=
  ecc_p384.wasm32.base_modulus

/-- `ScalarField::MODULUS` is a valid modulus of value `n`. -/
theorem scalar_modulus : ∃ m, field.ScalarField.Insts.Ecc_fieldElementFieldParams6.MODULUS = ok m ∧
    _root_.ecc_field.Valid m ∧ _root_.ecc_field.val m.p = P384.n :=
  ecc_p384.wasm32.scalar_modulus

/-- `invert a` is the specification's inverse `a^-1`, and zero for zero. -/
theorem invert_spec (x : _root_.ecc_field.element.Fe field.BaseField 6#usize) (a : P384.Fp)
    (hx : ReprB x a) : field.invert x ⦃ z => ReprB z (Fp.inv a) ⦄ :=
  ecc_p384.wasm32.invert_spec x a hx

/-- `sqrt a` is `a^((p + 1)/4)` and whether its square is `a`: the specification's candidate
root and its check (`Fp.sqrt?`). -/
theorem sqrt_spec (x : _root_.ecc_field.element.Fe field.BaseField 6#usize) (a : P384.Fp)
    (hx : ReprB x a) :
    field.sqrt x ⦃ r => ReprB r.1 (Fp.pow a ((P384.p + 1) / 4)) ∧ _root_.ecc_field.IsMask r.2 ∧
      (r.2.val ≠ 0 ↔ Fp.pow a ((P384.p + 1) / 4) * Fp.pow a ((P384.p + 1) / 4) = a) ⦄ :=
  ecc_p384.wasm32.sqrt_spec x a hx

/-- **`ProjectivePoint::add` is the specification's addition** of points on the curve. -/
theorem add_spec {p q : point.ProjectivePoint} {P Q : Point P384.curve.F}
    (hp : PointRepr p P) (hq : PointRepr q Q) (hP : P384.curve.onCurve P = true)
    (hQ : P384.curve.onCurve Q = true) :
    point.ProjectivePoint.add p q ⦃ r => PointRepr r (P384.curve.add P Q) ⦄ :=
  ecc_p384.wasm32.add_spec hp hq hP hQ

/-- **`ProjectivePoint::add_affine` is the specification's addition** with an affine point. -/
theorem add_affine_spec {p : point.ProjectivePoint} {x2 y2 : FeB} {P : Point P384.curve.F}
    {a b : P384.curve.F} (hp : PointRepr p P) (hx2 : ReprB x2 a) (hy2 : ReprB y2 b)
    (hP : P384.curve.onCurve P = true) (hQ : P384.curve.onCurve (.affine a b) = true) :
    point.ProjectivePoint.add_affine p x2 y2
      ⦃ r => PointRepr r (P384.curve.add P (.affine a b)) ⦄ :=
  ecc_p384.wasm32.add_affine_spec hp hx2 hy2 hP hQ

/-- **`ProjectivePoint::double` is the specification's doubling.** -/
theorem double_spec {p : point.ProjectivePoint} {P : Point P384.curve.F} (hp : PointRepr p P)
    (hP : P384.curve.onCurve P = true) :
    point.ProjectivePoint.double p ⦃ r => PointRepr r (P384.curve.add P P) ⦄ :=
  ecc_p384.wasm32.double_spec hp hP

/-- `to_affine` gives `P`'s coordinates and a clear mask for an affine `P`, and a set mask for
`O`. -/
theorem to_affine_spec {p : point.ProjectivePoint} {P : Point P384.curve.F}
    (hp : PointRepr p P) :
    point.ProjectivePoint.to_affine p ⦃ r => _root_.ecc_field.IsMask r.2.2 ∧
      match P with
      | .infinity => r.2.2.val ≠ 0
      | .affine x y => r.2.2.val = 0 ∧ ReprB r.1 x ∧ ReprB r.2.1 y ⦄ :=
  ecc_p384.wasm32.to_affine_spec hp

/-- **`BASE_TABLE`**: every entry's check passes, and entry `j` of row `i` holds the coordinates
of `(j + 1) 2^(56 i) G`. -/
theorem base_table_spec : base_table.BASE_TABLE ⦃ t => TableRepr t 7 ⦄ :=
  ecc_p384.wasm32.base_table_spec

/-- **`mul_base` is the specification's `k G`.** -/
theorem mul_base_spec (k : _root_.ecc_field.element.Fe field.ScalarField 6#usize) (a : P384.Fn)
    (hk : ReprS k a) :
    mul.mul_base k ⦃ r => PointRepr r (P384.curve.smul a.val P384.curve.g) ⦄ :=
  ecc_p384.wasm32.mul_base_spec k a hk

/-- **`mul_variable` is the specification's `k P`** for any point `P` on the curve. -/
theorem mul_variable_spec (base : point.ProjectivePoint) (P : Point P384.curve.F)
    (hb : PointRepr base P) (hP : OnC P)
    (k : _root_.ecc_field.element.Fe field.ScalarField 6#usize) (a : P384.Fn) (hk : ReprS k a) :
    mul.mul_variable base k ⦃ r => PointRepr r (P384.curve.smul a.val P) ⦄ :=
  ecc_p384.wasm32.mul_variable_spec base P hb hP k a hk

/-- **`SecretKey::diffie_hellman` is the ECC CDH primitive** with the secret scalar `d` and a peer
key standing for a point `Q` on the curve: the error where `d Q = O`, and otherwise the shared
secret's octets are `Fp.toOctets (x(d Q))`. -/
theorem diffie_hellman_spec (sk : ecdh.SecretKey) (pk : ecdh.PublicKey) (d : P384.Fn)
    (hk : ReprS sk.scalar d) (x y : P384.curve.F) (hx : ReprB pk.point.x x)
    (hy : ReprB pk.point.y y) (hQ : OnC (.affine x y)) :
    ecdh.SecretKey.diffie_hellman sk pk ⦃ r =>
      match P384.curve.cdh? d.val (.affine x y) with
      | none => r = .Err ecc_p384.Error.Identity
      | some z => ∃ ss, r = .Ok ss ∧ ss.bytes.val.map (fun b => UInt8.ofNat b.val) = z ⦄ :=
  ecc_p384.wasm32.diffie_hellman_spec sk pk d hk x y hx hy hQ

/-- SEC 1 v2.0 §2.3.4 action 2.4.1 on the 48 octets of `X`. -/
theorem decompress_spec (x : Slice Std.U8) (hlen : x.val.length = 48) (odd : Bool) (t : Nat)
    (ht : t = if odd then 1 else 0) :
    sec1.decompress x odd ⦃ r =>
      AffRes r (match (Fp.ofOctets? (_root_.ecc_field.toBytes x) : Option P384.curve.F) with
        | none => none
        | some xe => P384.curve.decompress? xe t) ⦄ :=
  ecc_p384.wasm32.decompress_spec x hlen odd t ht

/-- SP 800-56A Rev. 3 §5.6.2.3.4 steps 2 and 3 on big-endian coordinates: an error exactly
where partial validation fails, and otherwise the validated point. -/
theorem from_coordinates_spec (x y : Array Std.U8 48#usize) :
    sec1.AffinePoint.from_coordinates x y ⦃ r =>
      AffRes r (P384.curve.partialPublicKeyValidation
        (.affine (octetsToInteger (x.val.map fun b => UInt8.ofNat b.val))
          (octetsToInteger (y.val.map fun b => UInt8.ofNat b.val)))) ⦄ :=
  ecc_p384.wasm32.from_coordinates_spec x y

/-- **`Point::from_sec1` is SEC 1 v2.0 §2.3.4**: an error exactly where `decodePoint?` says
"invalid", and otherwise the point it decodes. -/
theorem from_sec1_spec (bytes : Slice Std.U8) :
    sec1.Point.from_sec1 bytes ⦃ r =>
      PtRes r (P384.curve.decodePoint? (_root_.ecc_field.toBytes bytes)) ⦄ :=
  ecc_p384.wasm32.from_sec1_spec bytes

/-- **`PublicKey::from_sec1` is SEC 1 v2.0 §2.3.4 decoding followed by SP 800-56A Rev. 3
§5.6.2.3.4 partial validation**: an error exactly where either fails, and otherwise the key for
the validated point. -/
theorem public_key_from_sec1_spec (bytes : Slice Std.U8) :
    ecdh.PublicKey.from_sec1 bytes ⦃ r =>
      PkRes r ((P384.curve.decodePoint? (_root_.ecc_field.toBytes bytes)).bind fun P =>
        P384.curve.partialPublicKeyValidation P.toCandidate) ⦄ :=
  ecc_p384.wasm32.public_key_from_sec1_spec bytes

/-- **`PublicKey::from_coordinates` is SP 800-56A Rev. 3 §5.6.2.3.4 partial validation** of the
big-endian integer coordinates. -/
theorem public_key_from_coordinates_spec (x y : Array Std.U8 48#usize) :
    ecdh.PublicKey.from_coordinates x y ⦃ r =>
      PkRes r (P384.curve.partialPublicKeyValidation
        (.affine (octetsToInteger (x.val.map fun b => UInt8.ofNat b.val))
          (octetsToInteger (y.val.map fun b => UInt8.ofNat b.val)))) ⦄ :=
  ecc_p384.wasm32.public_key_from_coordinates_spec x y

/-- **`AffinePoint::to_uncompressed` is SEC 1 v2.0 §2.3.3 with point compression off**:
`04 ∥ X ∥ Y`. -/
theorem to_uncompressed_spec (ap : sec1.AffinePoint) (x y : P384.curve.F) (hx : ReprB ap.x x)
    (hy : ReprB ap.y y) :
    sec1.AffinePoint.to_uncompressed ap ⦃ out =>
      out.val.map (fun b => UInt8.ofNat b.val) = P384.curve.encodePoint false (.affine x y) ⦄ :=
  ecc_p384.wasm32.to_uncompressed_spec ap x y hx hy

/-- **`AffinePoint::to_compressed` is SEC 1 v2.0 §2.3.3 with point compression on**:
`02 ∥ X` for an even `y` and `03 ∥ X` for an odd one. -/
theorem to_compressed_spec (ap : sec1.AffinePoint) (x y : P384.curve.F) (hx : ReprB ap.x x)
    (hy : ReprB ap.y y) :
    sec1.AffinePoint.to_compressed ap ⦃ out =>
      out.val.map (fun b => UInt8.ofNat b.val) = P384.curve.encodePoint true (.affine x y) ⦄ :=
  ecc_p384.wasm32.to_compressed_spec ap x y hx hy

/-- **`random_scalar` is the draft's `RandomScalar`**: the scalar of the first window in
`[1, n − 1]`, or `RejectionSamplingFailed` where the draft raises its exception. -/
theorem random_scalar_spec (seed : Slice Std.U8) (hlen : seed.length + 48 ≤ Usize.max) :
    hybrid.random_scalar seed ⦃ r =>
      match P384.nominalGroup.randomScalar (_root_.ecc_field.toBytes seed) with
      | none => r = .Err .RejectionSamplingFailed
      | some k => ∃ s e, r = .Ok s ∧ ReprS s e ∧ e.val = k ⦄ :=
  ecc_p384.wasm32.random_scalar_spec seed hlen

/-- **`GENERATOR` is the group's basis element `g`**, the uncompressed encoding of SP 800-186
§3.2.1's base point. -/
theorem generator_spec : hybrid.GENERATOR ⦃ g => octs g = P384.nominalGroup.g ⦄ :=
  ecc_p384.wasm32.generator_spec

/-- **`exp` is the nominal group's `Exp`**: for a scalar standing for `a`, the octets of `a P` for
the element's point `P`, and an error exactly where the group has one. -/
theorem exp_spec (element : Slice Std.U8)
    (k : _root_.ecc_field.element.Fe field.ScalarField 6#usize) (a : P384.Fn) (hk : ReprS k a) :
    hybrid.exp element k ⦃ r =>
      match P384.nominalGroup.exp (_root_.ecc_field.toBytes element) a.val with
      | none => ∃ e, r = .Err e
      | some q => ∃ o, r = .Ok o ∧ octs o = q ⦄ :=
  ecc_p384.wasm32.exp_spec element k a hk

/-- **`exp` succeeds** on a valid element with a scalar in `[1, n − 1]`, so an `expect` on its
result can't fire. -/
theorem exp_ok (element : Slice Std.U8) (P : Point P384.curve.F)
    (hP : elementPoint (_root_.ecc_field.toBytes element) = some P)
    (k : _root_.ecc_field.element.Fe field.ScalarField 6#usize) (a : P384.Fn) (hk : ReprS k a)
    (h0 : 0 < a.val) :
    hybrid.exp element k ⦃ r =>
      ∃ o, r = .Ok o ∧ P384.nominalGroup.exp (_root_.ecc_field.toBytes element) a.val =
        some (octs o) ⦄ :=
  ecc_p384.wasm32.exp_ok element P hP k a hk h0

/-- **`element_to_shared_secret` is the group's `ElementToSharedSecret`**: the x-coordinate's 48
octets, and an error exactly where the element is invalid. -/
theorem element_to_shared_secret_spec (element : Slice Std.U8) :
    hybrid.element_to_shared_secret element ⦃ r =>
      match P384.nominalGroup.elementToSharedSecret (_root_.ecc_field.toBytes element) with
      | none => ∃ e, r = .Err e
      | some z => ∃ o, r = .Ok o ∧ octs o = z ⦄ :=
  ecc_p384.wasm32.element_to_shared_secret_spec element

/-- **`batch_to_affine` converts every point**, as `to_affine` does one: the mask is set exactly
at the identity, and otherwise the coordinates are the point's. -/
theorem batch_to_affine_spec {M : Std.Usize} (points : Array point.ProjectivePoint M)
    (P : Nat → Point P384.curve.F) (hP : ∀ j < M.val, At points j (PointRepr · (P j))) :
    point.batch_to_affine points ⦃ out => ∀ j < M.val, At out j (AffOut · (P j)) ⦄ :=
  ecc_p384.wasm32.batch_to_affine_spec points P hP

/-- **`exp_batch` returns, for each element, what `exp` returns for it**, for up to `MAX_BATCH`
elements and a scalar below `n`. -/
theorem exp_batch_spec {B : Std.Usize} (elements : Array (Array Std.U8 97#usize) B)
    (k : _root_.ecc_field.element.Fe field.ScalarField 6#usize) (a : P384.Fn) (hk : ReprS k a)
    (hB : B.val ≤ 256) :
    hybrid.exp_batch elements k ⦃ out =>
      ∀ i < B.val, ∀ e r, elements.val[i]? = some e → out.val[i]? = some r →
        hybrid.exp e.to_slice k = ok r ⦄ :=
  ecc_p384.wasm32.exp_batch_spec elements k a hk hB

/-- **`reduced` is a 384-bit value modulo `n`.** -/
theorem reduced_spec (value : Array Std.U64 6#usize) :
    ecdsa.reduced value ⦃ r => ReprS r (Fp.ofNat (_root_.ecc_field.val value)) ⦄ :=
  ecc_p384.wasm32.reduced_spec value

/-- **`digest_scalar` is FIPS 186-5 §6.4.2 step 3's `e` modulo `n`**, for a digest of any
length. -/
theorem digest_scalar_spec (digest : Slice Std.U8) :
    ecdsa.digest_scalar digest ⦃ e => ReprS e
      (Fp.ofNat (Ecdsa.bitsToInt P384.curve.n (_root_.ecc_field.toBytes digest))) ⦄ :=
  ecc_p384.wasm32.digest_scalar_spec digest

/-- **`Signature::from_bytes` is the fixed-length form `r ∥ s`** with the range check. -/
theorem from_bytes_spec (bytes : Array Std.U8 96#usize) :
    ecdsa.Signature.from_bytes bytes ⦃ res => ∃ σ,
      Ecdsa.decodeFixed? P384.curve (octs bytes) = some σ ∧ SigRes res σ ⦄ :=
  ecc_p384.wasm32.from_bytes_spec bytes

/-- **`Signature::from_der` is the DER form** with the range check: an error exactly where the
octets aren't the DER encoding of two integers in `[1, n − 1]`. -/
theorem from_der_spec (input : Slice Std.U8) :
    ecdsa.Signature.from_der input ⦃ res =>
      match res with
      | .Ok sig => ∃ σ, Der.decodeSignature? (_root_.ecc_field.toBytes input) = some σ ∧
          SigOf sig σ
      | .Err e => e = Error.InvalidSignature ∧
          ∀ σ, Der.decodeSignature? (_root_.ecc_field.toBytes input) = some σ → ¬ InRange σ ⦄ :=
  ecc_p384.wasm32.from_der_spec input

/-- **`verify_prehash` returns the specification's verdict** (FIPS 186-5 §6.4.2) for every key on
the curve, every digest and every signature. -/
theorem verify_prehash_spec (key : ecdh.PublicKey) (digest : Slice Std.U8)
    (sig : ecdsa.Signature) (Q : Point P384.curve.F) (σ : Ecdsa.Signature)
    (hkey : AffRepr key.point Q) (hQ : OnC Q) (hsig : SigOf sig σ) :
    ecdsa.verify_prehash key digest sig ⦃ r => r =
      if Ecdsa.verifyDigest P384.curve Q (_root_.ecc_field.toBytes digest) σ
        then .Ok () else .Err Error.VerificationFailed ⦄ :=
  ecc_p384.wasm32.verify_prehash_spec key digest sig Q σ hkey hQ hsig

/-- **ECDSA verification on P-384 returns the specification's verdict for all public key
octets, every digest and every 96-octet signature `r ∥ s`.** -/
theorem verify_fixed_spec (key digest : Slice Std.U8) (sig : Array Std.U8 96#usize) :
    verdict key digest (ecdsa.Signature.from_bytes sig) ⦃ b => b =
      specVerdict (_root_.ecc_field.toBytes key) (_root_.ecc_field.toBytes digest)
        (Ecdsa.decodeFixed? P384.curve (octs sig)) ⦄ :=
  ecc_p384.wasm32.verify_fixed_spec key digest sig

/-- **ECDSA verification on P-384 returns the specification's verdict for all public key
octets, every digest and every signature octets read as DER.** -/
theorem verify_der_spec (key digest sig : Slice Std.U8) :
    verdict key digest (ecdsa.Signature.from_der sig) ⦃ b => b =
      specVerdict (_root_.ecc_field.toBytes key) (_root_.ecc_field.toBytes digest)
        (Der.decodeSignature? (_root_.ecc_field.toBytes sig)) ⦄ :=
  ecc_p384.wasm32.verify_der_spec key digest sig

/-- **The variable-time `verify_prehash` returns the specification's verdict**, the same theorem
as the constant-time verifier's. -/
theorem vartime.verify_prehash_spec (key : ecdh.PublicKey) (digest : Slice Std.U8)
    (sig : ecdsa.Signature) (Q : Point P384.curve.F) (σ : Ecdsa.Signature)
    (hkey : AffRepr key.point Q) (hQ : OnC Q) (hsig : SigOf sig σ) :
    vartime.verify_prehash key digest sig ⦃ r => r =
      if Ecdsa.verifyDigest P384.curve Q (_root_.ecc_field.toBytes digest) σ
        then .Ok () else .Err Error.VerificationFailed ⦄ :=
  ecc_p384.wasm32.vartime.verify_prehash_spec key digest sig Q σ hkey hQ hsig

/-- **The variable-time and constant-time verifiers return the same result** for every key on the
curve, every digest and every signature in range. -/
theorem vartime.verify_prehash_eq (key : ecdh.PublicKey) (digest : Slice Std.U8)
    (sig : ecdsa.Signature) (Q : Point P384.curve.F) (σ : Ecdsa.Signature)
    (hkey : AffRepr key.point Q) (hQ : OnC Q) (hsig : SigOf sig σ) :
    vartime.verify_prehash key digest sig = ecdsa.verify_prehash key digest sig :=
  ecc_p384.wasm32.vartime.verify_prehash_eq key digest sig Q σ hkey hQ hsig

/-- **The verdict through the variable-time verifier is the constant-time verdict** for every
public key octets and digest, and every decoder that returns only signatures in range. -/
theorem vartime.verdict_eq (key digest : Slice Std.U8)
    (decode : Result (core.result.Result ecdsa.Signature Error))
    (hdecode : decode ⦃ r => ∀ sig, r = .Ok sig → ∃ σ, SigOf sig σ ⦄) :
    vartime.verdict key digest decode = verdict key digest decode :=
  ecc_p384.wasm32.vartime.verdict_eq key digest decode hdecode

/-- **ECDSA verification on P-384 through the variable-time verifier returns the specification's
verdict for all public key octets, every digest and every signature octets read as DER.** -/
theorem vartime.verify_der_spec (key digest sig : Slice Std.U8) :
    vartime.verdict key digest (ecdsa.Signature.from_der sig) ⦃ b => b =
      specVerdict (_root_.ecc_field.toBytes key) (_root_.ecc_field.toBytes digest)
        (Der.decodeSignature? (_root_.ecc_field.toBytes sig)) ⦄ :=
  ecc_p384.wasm32.vartime.verify_der_spec key digest sig

/-- **`SecretKey::from_bytes` accepts exactly the integers in `[1, n − 1]`.** -/
theorem secret_key_from_bytes_spec (bytes : Array Std.U8 48#usize) :
    ecdh.SecretKey.from_bytes bytes ⦃ r => SkRes r (octetsToInteger (octs bytes)) ⦄ :=
  ecc_p384.wasm32.secret_key_from_bytes_spec bytes

/-- **`SecretKey::to_bytes` is the private key as 48 octets.** -/
theorem secret_key_to_bytes_spec (key : ecdh.SecretKey) (d : P384.Fn) (hk : ReprS key.scalar d) :
    ecdh.SecretKey.to_bytes key ⦃ out => octs out = integerToOctets d.val 48 ⦄ :=
  ecc_p384.wasm32.secret_key_to_bytes_spec key d hk

/-- **`SecretKey::public_key` is `d G`** for every private key `d`, and its assertion that `d G` is
not the identity holds. -/
theorem public_key_spec (key : ecdh.SecretKey) (d : P384.Fn) (hk : ReprS key.scalar d)
    (hd0 : d ≠ 0) :
    ecdh.SecretKey.public_key key ⦃ pk => ∃ x y,
      P384.curve.smul d.val P384.curve.g = .affine x y ∧
        ReprB pk.point.x x ∧ ReprB pk.point.y y ⦄ :=
  ecc_p384.wasm32.public_key_spec key d hk hd0

/-- **`PublicKey::check_order` accepts every point of the curve**, because the curve has prime
order `n`: `(n − 1) Q + Q` is the identity. -/
theorem check_order_spec (pk : ecdh.PublicKey) (x y : P384.curve.F) (hx : ReprB pk.point.x x)
    (hy : ReprB pk.point.y y) (hQ : OnC (.affine x y)) :
    ecdh.PublicKey.check_order pk ⦃ r => r = .Ok () ⦄ :=
  ecc_p384.wasm32.check_order_spec pk x y hx hy hQ

/-- **`Signature::to_bytes` is the fixed-length form `r ∥ s`** (SEC 1 v2.0 §4.1.3 step 7). -/
theorem signature_to_bytes_spec (sig : ecdsa.Signature) (σ : Ecdsa.Signature) (h : SigOf sig σ) :
    ecdsa.Signature.to_bytes sig ⦃ out => octs out = Ecdsa.encodeFixed P384.curve σ ⦄ :=
  ecc_p384.wasm32.signature_to_bytes_spec sig σ h

/-- **`AffinePoint::y_bytes` is the `y` coordinate as 48 octets** (SEC 1 v2.0 §2.3.5). -/
theorem y_bytes_spec (ap : sec1.AffinePoint) (y : P384.curve.F) (hy : ReprB ap.y y) :
    sec1.AffinePoint.y_bytes ap ⦃ o => octs o = Fp.toOctets y ⦄ :=
  ecc_p384.wasm32.y_bytes_spec ap y hy

end ecc_p384.wasm32.CarryOver
