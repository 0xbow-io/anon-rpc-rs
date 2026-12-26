/-
The theorems of the 64-bit proofs for the wasm32 build, written out. `Carried.lean` carries each
proof over, and this file states what it proved, so the statements below are read and checked as
any other: every code name in them is `ecc_25519.wasm32`'s, the extraction for
`wasm32-unknown-unknown`, and every specification name is the one the 64-bit theorems use.

`Elem` and `scalar.SRepr` say which field element or residue modulo `L` the code's value stands
for. `point_repr` spells out what the compound relation `PtRepr` says on wasm32.
-/
import Ecc25519.Wasm32.Proofs.Carried

open Aeneas Aeneas.Std Result

namespace ecc_25519.wasm32.CarryOver

open Ecc25519 Ecc25519.Edwards Ecc.Spec
open _root_.ecc_field (val)

theorem point_repr (q : edwards.EdwardsPoint) (P : Pt) :
    PtRepr q P ↔ OnE dE P ∧ ∃ Z : F, Z ≠ 0 ∧ Elem q.x (P.x * Z) ∧ Elem q.y (P.y * Z) ∧
      Elem q.z Z ∧ Elem q.t (P.x * P.y * Z) :=
  Iff.rfl

/-! ## Scalars modulo `L` -/

/-- `reduce_512`: the 64 little-endian octets' value modulo `L`, canonical. -/
theorem scalar.reduce_512_spec (bytes : Array Std.U8 64#usize) :
    scalar.reduce_512 bytes ⦃ r => val r = Ecc25519.leNat bytes % Ecc.Spec.Ed25519.L ⦄ :=
  ecc_25519.wasm32.scalar.reduce_512_spec bytes

/-- `from_wide_bytes`: RFC 8032's reduction of 64 octets modulo `L`. -/
theorem scalar.from_wide_bytes_spec (bytes : Array Std.U8 64#usize) :
    scalar.from_wide_bytes bytes ⦃ s => scalar.SRepr s (Ecc25519.leNat bytes % Ecc.Spec.Ed25519.L) ⦄ :=
  ecc_25519.wasm32.scalar.from_wide_bytes_spec bytes

/-- `reduce_wide_bytes`: the encoding of 64 octets reduced modulo `L`. -/
theorem scalar.reduce_wide_bytes_spec (bytes : Array Std.U8 64#usize) :
    scalar.reduce_wide_bytes bytes ⦃ out =>
      Ecc25519.leNat out = Ecc25519.leNat bytes % Ecc.Spec.Ed25519.L ⦄ :=
  ecc_25519.wasm32.scalar.reduce_wide_bytes_spec bytes

/-- `from_bytes_reduced`: 32 octets reduced modulo `L`. -/
theorem scalar.from_bytes_reduced_spec (bytes : Array Std.U8 32#usize) :
    scalar.from_bytes_reduced bytes ⦃ s =>
      scalar.SRepr s (Ecc25519.leNat bytes % Ecc.Spec.Ed25519.L) ⦄ :=
  ecc_25519.wasm32.scalar.from_bytes_reduced_spec bytes

/-- `from_canonical_bytes`: the scalar of 32 octets and whether their value is below `L`, the
check RFC 8032 §5.1.7 makes of `S`. -/
theorem scalar.from_canonical_bytes_spec (bytes : Array Std.U8 32#usize) :
    scalar.from_canonical_bytes bytes ⦃ r => Ch r.2 (Ecc25519.leNat bytes < Ecc.Spec.Ed25519.L) ∧
      (Ecc25519.leNat bytes < Ecc.Spec.Ed25519.L → scalar.SRepr r.1 (Ecc25519.leNat bytes)) ⦄ :=
  ecc_25519.wasm32.scalar.from_canonical_bytes_spec bytes

/-- `to_bytes`: the residue in `[0, L)` as 32 little-endian octets. -/
theorem scalar.to_bytes_spec (s : _root_.ecc_field.element.Fe scalar.Order 4#usize) (k : Nat)
    (hs : scalar.SRepr s k) :
    scalar.to_bytes s ⦃ out => Ecc25519.leNat out = k % Ecc.Spec.Ed25519.L ⦄ :=
  ecc_25519.wasm32.scalar.to_bytes_spec s k hs

/-! ## The field above its backend -/

/-- `add`: the sum, carried. -/
theorem fe_add {a b : field.FieldElement} {x y : F} (ha : Elem a x) (hb : Elem b y) :
    field.radix25.FieldElement.add a b ⦃ c => Elem c (x + y) ⦄ :=
  ecc_25519.wasm32.fe_add ha hb

/-- `sub`: the difference, carried. -/
theorem fe_sub {a b : field.FieldElement} {x y : F} (ha : Elem a x) (hb : Elem b y) :
    field.radix25.FieldElement.sub a b ⦃ c => Elem c (x - y) ⦄ :=
  ecc_25519.wasm32.fe_sub ha hb

/-- `mul`: the product. -/
theorem fe_mul {a b : field.FieldElement} {x y : F} (ha : Elem a x) (hb : Elem b y) :
    field.radix25.FieldElement.mul a b ⦃ c => Elem c (x * y) ⦄ :=
  ecc_25519.wasm32.fe_mul ha hb

/-- `square`: the square. -/
theorem fe_square {a : field.FieldElement} {x : F} (ha : Elem a x) :
    field.radix25.FieldElement.square a ⦃ c => Elem c (x * x) ⦄ :=
  ecc_25519.wasm32.fe_square ha

/-- `neg`: the negation. -/
theorem fe_neg {a : field.FieldElement} {x : F} (ha : Elem a x) :
    field.FieldElement.neg a ⦃ c => Elem c (-x) ⦄ :=
  ecc_25519.wasm32.fe_neg ha

/-- `ct_eq`: set exactly when the two elements are equal. -/
theorem fe_ct_eq {a b : field.FieldElement} {x y : F} (ha : Elem a x) (hb : Elem b y) :
    field.FieldElement.ct_eq a b ⦃ c => Ch c (x = y) ⦄ :=
  ecc_25519.wasm32.fe_ct_eq ha hb

/-- `is_zero`: set exactly when the element is zero. -/
theorem fe_is_zero {a : field.FieldElement} {x : F} (ha : Elem a x) :
    field.FieldElement.is_zero a ⦃ c => Ch c (x = 0) ⦄ :=
  ecc_25519.wasm32.fe_is_zero ha

/-- `is_negative`: set exactly when the canonical value is odd, RFC 8032's sign of `x`. -/
theorem fe_is_negative {a : field.FieldElement} {x : F} (ha : Elem a x) :
    field.FieldElement.is_negative a ⦃ c => Ch c (x.val % 2 = 1) ⦄ :=
  ecc_25519.wasm32.fe_is_negative ha

/-- `invert`: `1/x`, and 0 for 0, through ecc-field's safegcd. -/
theorem fe_invert {a : field.FieldElement} {x : F} (ha : Elem a x) :
    field.FieldElement.invert a ⦃ c => Elem c x⁻¹ ⦄ :=
  ecc_25519.wasm32.fe_invert ha

/-- `sqrt_ratio`: a square root of `x/y` from RFC 8032 §5.1.3's candidate, and whether `x/y` has one
up to sign. -/
theorem sqrt_ratio_spec (a b : field.FieldElement) {x y : F} (ha : Elem a x) (hb : Elem b y) :
    field.FieldElement.sqrt_ratio a b ⦃ r =>
      Elem r.1 (if y * cand x y ^ 2 = -x then cand x y * (sqrtM1 : F) else cand x y) ∧
      Ch r.2 (y * cand x y ^ 2 = x ∨ y * cand x y ^ 2 = -x) ⦄ :=
  ecc_25519.wasm32.sqrt_ratio_spec a b ha hb

/-! ## Points -/

/-- `add`: the affine law of the twisted Edwards curve. -/
theorem add_spec {a b : edwards.EdwardsPoint} {P Q : Pt} (ha : PtRepr a P) (hb : PtRepr b Q) :
    edwards.EdwardsPoint.add a b ⦃ r => PtRepr r (addE dE P Q) ⦄ :=
  ecc_25519.wasm32.add_spec ha hb

/-- `double`: the same law, for `P + P`. -/
theorem double_spec {a : edwards.EdwardsPoint} {P : Pt} (ha : ProjRepr a P) :
    edwards.EdwardsPoint.double a ⦃ r => PtRepr r (addE dE P P) ⦄ :=
  ecc_25519.wasm32.double_spec ha

/-- `neg`: the negated point. -/
theorem neg_spec {a : edwards.EdwardsPoint} {P : Pt} (ha : PtRepr a P) :
    edwards.EdwardsPoint.neg a ⦃ r => PtRepr r (negE P) ⦄ :=
  ecc_25519.wasm32.neg_spec ha

/-- `sub` computes the specification's `P + (−Q)`. -/
theorem sub_curve_spec {a b : edwards.EdwardsPoint} {P Q : Ed25519.Point} (ha : PtRepr a (toPt P))
    (hb : PtRepr b (toPt Q)) :
    edwards.EdwardsPoint.sub a b ⦃ r =>
      PtRepr r (toPt (Ed25519.curve.add P (Ed25519.curve.neg Q))) ⦄ :=
  ecc_25519.wasm32.sub_curve_spec ha hb

/-- `mul_by_cofactor`: three doublings, `[8]P`. -/
theorem mul_by_cofactor_spec {a : edwards.EdwardsPoint} {P : Pt} (ha : PtRepr a P) :
    edwards.EdwardsPoint.mul_by_cofactor a ⦃ r => PtRepr r (smulE 8 P) ⦄ :=
  ecc_25519.wasm32.mul_by_cofactor_spec ha

/-- `ct_eq`: set exactly when the two projective points are the same affine point. -/
theorem pt_ct_eq_spec {a b : edwards.EdwardsPoint} {P Q : Pt} (ha : ProjRepr a P)
    (hb : ProjRepr b Q) : edwards.EdwardsPoint.ct_eq a b ⦃ c => Ch c (P = Q) ⦄ :=
  ecc_25519.wasm32.pt_ct_eq_spec ha hb

/-- `is_identity`: set exactly when the point is `(0, 1)`. -/
theorem is_identity_spec {a : edwards.EdwardsPoint} {P : Pt} (ha : ProjRepr a P) :
    edwards.EdwardsPoint.is_identity a ⦃ c => Ch c (P = O) ⦄ :=
  ecc_25519.wasm32.is_identity_spec ha

/-- `is_small_order` decides the specification's `isSmallOrder`. -/
theorem is_small_order_curve_spec {a : edwards.EdwardsPoint} {Q : Ed25519.Point}
    (ha : PtRepr a (toPt Q)) :
    edwards.EdwardsPoint.is_small_order a ⦃ c => Ch c (Ed25519.curve.isSmallOrder Q = true) ⦄ :=
  ecc_25519.wasm32.is_small_order_curve_spec ha

/-- `compress` is RFC 8032 §5.1.2's encoding. -/
theorem compress_encode {a : edwards.EdwardsPoint} {Q : Ed25519.Point} (ha : ProjRepr a (toPt Q)) :
    edwards.EdwardsPoint.compress a ⦃ out => octets out = Ed25519.encodePoint Q ⦄ :=
  ecc_25519.wasm32.compress_encode ha

/-- `decompress` with `strict` set is RFC 8032 §5.1.3's decoding (FIPS 186-5 §7.3): it refuses
exactly the octets `decodePoint?` refuses and otherwise returns the decoded point. -/
theorem decompress_strict_spec (bytes : Array Std.U8 32#usize) :
    edwards.EdwardsPoint.decompress bytes true ⦃ o =>
      (Ed25519.decodePoint? (octets bytes) = none → o = none) ∧
      ∀ Q, Ed25519.decodePoint? (octets bytes) = some Q →
        ∃ q, o = some q ∧ PtRepr q (toPt Q) ⦄ :=
  ecc_25519.wasm32.decompress_strict_spec bytes

/-- `decompress` without `strict` is the decoding Stellar's verifier applies
(`decodePointLenient?`): `y` reduced modulo `p`, and `x = 0` with sign bit 1 accepted as `x = 0`. -/
theorem decompress_lenient_spec (bytes : Array Std.U8 32#usize) :
    edwards.EdwardsPoint.decompress bytes false ⦃ o =>
      (Ed25519.decodePointLenient? (octets bytes) = none → o = none) ∧
      ∀ Q, Ed25519.decodePointLenient? (octets bytes) = some Q →
        ∃ q, o = some q ∧ PtRepr q (toPt Q) ⦄ :=
  ecc_25519.wasm32.decompress_lenient_spec bytes

/-- `to_montgomery`: the u-coordinate of the point on Curve25519. -/
theorem to_montgomery_spec {a : edwards.EdwardsPoint} {P : Pt} (ha : ProjRepr a P) :
    edwards.EdwardsPoint.to_montgomery a ⦃ out => leNat out = (montU P).val ⦄ :=
  ecc_25519.wasm32.to_montgomery_spec ha

/-- `mul` computes the specification's `[k]Q`. -/
theorem mul_curve_spec {a : edwards.EdwardsPoint} {Q : Ed25519.Point} (ha : PtRepr a (toPt Q))
    (k : Array Std.U8 32#usize) :
    edwards.EdwardsPoint.mul a k ⦃ r => PtRepr r (toPt (Ed25519.curve.smul (leNat k) Q)) ⦄ :=
  ecc_25519.wasm32.mul_curve_spec ha k

/-- `mul_base` is the specification's `[k]G`, with the scalar's 256 bits taken as they are. -/
theorem mul_base_spec (k : Array Std.U8 32#usize) :
    edwards.EdwardsPoint.mul_base k ⦃ r =>
      PtRepr r (toPt (Ed25519.curve.smul (leNat k) Ed25519.curve.g)) ⦄ :=
  ecc_25519.wasm32.mul_base_spec k

/-- `mul_base_double_vartime` is the specification's `[a]Q + [b]G`, for scalars below `2^255`. -/
theorem mul_base_double_vartime_spec (a b : Array Std.U8 32#usize) (ha : leNat a < 2 ^ 255)
    (hb : leNat b < 2 ^ 255) {point : edwards.EdwardsPoint} {Q : Ed25519.Point}
    (hp : PtRepr point (toPt Q)) :
    edwards.EdwardsPoint.mul_base_double_vartime a point b ⦃ r =>
      PtRepr r (toPt (Ed25519.curve.add (Ed25519.curve.smul (leNat a) Q)
        (Ed25519.curve.smul (leNat b) Ed25519.curve.g))) ⦄ :=
  ecc_25519.wasm32.mul_base_double_vartime_spec a b ha hb hp

end ecc_25519.wasm32.CarryOver
