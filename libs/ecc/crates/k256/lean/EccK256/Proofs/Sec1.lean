/-
`src/sec1.rs` against the specification's SEC 1 v2.0 §2.3.4 decoding (`Curve.decodePoint?`) and
§2.3.3 encoding (`Curve.encodePoint`). `Point::from_sec1` returns an error exactly where
`decodePoint?` says "invalid", and otherwise the point it decodes, which is on the curve
(`decodePoint_onCurve`). `AffinePoint::from_coordinates` does the same for SP 800-56A Rev. 3
§5.6.2.3.4 partial validation of integer coordinates (`Curve.partialPublicKeyValidation`).
`to_uncompressed` and `to_compressed` encode with point compression off and on.
-/
import EccK256.Proofs.Scalar
import EccK256.Proofs.Smul
import EccK256.Proofs.Point

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccK256.Group EccK256.Curve

namespace ecc_k256

theorem to_bool_spec' (c : _root_.ct_choice.choice.Choice) :
    _root_.ct_choice.choice.Choice.to_bool c ⦃ b => b = decide (c.val ≠ 0) ⦄ := by
  rw [_root_.ecc_field.choice_to_bool_eq, WP.spec_ok]

theorem byteLen_p : Fp.byteLen Secp256k1.curve.p = 32 := by decide +kernel

/-- An affine point of the code standing for a point of the specification other than `O`. -/
def AffRepr (ap : sec1.AffinePoint) : Point Secp256k1.curve.F → Prop
  | .infinity => False
  | .affine x y => ReprB ap.x x ∧ ReprB ap.y y

/-- A decoded point of the code standing for a point of the specification. -/
def PointOf : sec1.Point → Point Secp256k1.curve.F → Prop
  | .Identity, P => P = .infinity
  | .Affine ap, P => AffRepr ap P

/-- The code's result for an optional point of the specification: an error exactly where the
specification has none. -/
def AffRes (r : core.result.Result sec1.AffinePoint Error) : Option (Point Secp256k1.curve.F) → Prop
  | none => ∃ e, r = .Err e
  | some P => ∃ ap, r = .Ok ap ∧ AffRepr ap P

/-- `AffRes` for a decoded point. -/
def PtRes (r : core.result.Result sec1.Point Error) : Option (Point Secp256k1.curve.F) → Prop
  | none => ∃ e, r = .Err e
  | some P => ∃ q, r = .Ok q ∧ PointOf q P

/-- `Result::map(Point::Affine)`. -/
def toPoint : core.result.Result sec1.AffinePoint Error → core.result.Result sec1.Point Error
  | .Ok ap => .Ok (.Affine ap)
  | .Err e => .Err e

theorem map_affine (r : core.result.Result sec1.AffinePoint Error) :
    core.result.Result.map P.Insts.CoreOpsFunctionFnOnceTupleAffinePointPoint r
        sec1.Point.Affine.constructor = ok (toPoint r) := by
  cases r <;> simp [core.result.Result.map,
    P.Insts.CoreOpsFunctionFnOnceTupleAffinePointPoint.call_once, sec1.Point.Affine.constructor,
    toPoint]

theorem ptRes_of_affRes {r : core.result.Result sec1.AffinePoint Error}
    {o : Option (Point Secp256k1.curve.F)} (h : AffRes r o) :
    PtRes (toPoint r) o := by
  cases o with
  | none => obtain ⟨e, rfl⟩ := h; exact ⟨e, rfl⟩
  | some P => obtain ⟨ap, rfl, hap⟩ := h; exact ⟨_, rfl, hap⟩

/-! ## The base field's square root and the curve's equation -/

theorem from_be_bytesC (bytes : Slice Std.U8) (hlen : bytes.val.length = 32) :
    base_field.FieldElement.from_be_bytes bytes ⦃ r => _root_.ecc_field.IsMask r.2 ∧
      match (Fp.ofOctets? (_root_.ecc_field.toBytes bytes) : Option Secp256k1.curve.F) with
      | some e => r.2.val ≠ 0 ∧ ReprB r.1 e
      | none => r.2.val = 0 ⦄ := from_be_bytesB bytes hlen

/-- `sqrt a` is `a^((p + 1)/4)` and whether its square is `a`: the specification's candidate
root and its check (`Fp.sqrt?`). -/
theorem sqrt_spec (x : FeB) (a : Secp256k1.Fp) (hx : ReprB x a) :
    field.sqrt x ⦃ r => ReprB r.1 (Fp.pow a ((Secp256k1.p + 1) / 4)) ∧ _root_.ecc_field.IsMask r.2 ∧
      (r.2.val ≠ 0 ↔ Fp.pow a ((Secp256k1.p + 1) / 4) * Fp.pow a ((Secp256k1.p + 1) / 4) = a) ⦄ := by
  unfold field.sqrt
  step with sqrt_candidate_spec x a hx as ⟨root, hroot⟩
  step with square_spec root _ hroot as ⟨sq, hsq⟩
  step with ct_eqB sq x _ a hsq hx as ⟨c, hc, hceq⟩
  exact ⟨hroot, hc, hceq⟩

/-- `equation_right` in the specification's form, with `a = 0`. -/
theorem equation_right_a (x : FeB) (a : Secp256k1.curve.F) (hx : ReprB x a) :
    point.equation_right x
      ⦃ z => ReprB z (a * a * a + Secp256k1.curve.aF * a + Secp256k1.curve.bF) ⦄ := by
  apply spec_mono (equation_right_spec x a hx)
  intro z hz
  have : a * a * a + Secp256k1.curve.aF * a + Secp256k1.curve.bF = a * a * a + Secp256k1.curve.bF := by
    apply toZ_injective
    erw [toZ_add, toZ_add, toZ_add, toZ_mul Secp256k1.curve.aF a]
    rw [show EccK256.Curve.toZ Secp256k1.curve.aF = 0 from toZ_zero, zero_mul, add_zero]
  rw [this]; exact hz

/-- `satisfies_equation` is a mask, set exactly for a point of the curve. -/
theorem satisfies_equation_spec {x y : FeB} {a b : Secp256k1.curve.F} (hx : ReprB x a)
    (hy : ReprB y b) :
    point.satisfies_equation x y ⦃ c => _root_.ecc_field.IsMask c ∧
      (c.val ≠ 0 ↔ Secp256k1.curve.onCurve (.affine a b) = true) ⦄ := by
  unfold point.satisfies_equation
  step with square_spec _ _ hy as ⟨f, hf⟩
  step with equation_right_a _ _ hx as ⟨r, hr⟩
  apply spec_mono (ct_eqB _ _ _ _ hf hr)
  rintro c ⟨hc, hiff⟩
  refine ⟨hc, hiff.trans ?_⟩
  simp only [Curve.onCurve, Curve.satisfiesEquation, decide_eq_true_eq]
  exact Iff.rfl

/-! ## The specification's decoding, case by case -/

theorem fieldLen_eq : Secp256k1.curve.fieldLen = 32 := byteLen_p

theorem sqrt_eq (a : Secp256k1.curve.F) :
    (Fp.sqrt? a : Option Secp256k1.curve.F) =
      if Fp.pow a ((Secp256k1.p + 1) / 4) * Fp.pow a ((Secp256k1.p + 1) / 4) = a
      then some (Fp.pow a ((Secp256k1.p + 1) / 4)) else none := rfl

theorem decode_nil : Secp256k1.curve.decodePoint? [] = none := by
  simp [Curve.decodePoint?, fieldLen_eq]

theorem decode_one (y : UInt8) :
    Secp256k1.curve.decodePoint? [y] = if y = 0 then some .infinity else none := by
  by_cases h : y = 0 <;> simp [Curve.decodePoint?, fieldLen_eq, h]

theorem decode_compressed (Y : UInt8) (X : Bytes) (h : X.length = 32) :
    Secp256k1.curve.decodePoint? (Y :: X) =
      match (Fp.ofOctets? X : Option Secp256k1.curve.F) with
      | none => none
      | some x =>
        if Y = 0x02 then Secp256k1.curve.decompress? x 0
        else if Y = 0x03 then Secp256k1.curve.decompress? x 1
        else none := by
  have hX : X ≠ [] := by intro h'; simp [h'] at h
  simp [Curve.decodePoint?, fieldLen_eq, h, hX]
  cases (Fp.ofOctets? X : Option Secp256k1.curve.F) <;> rfl

theorem decode_uncompressed (W : UInt8) (XY : Bytes) (h : XY.length = 64) :
    Secp256k1.curve.decodePoint? (W :: XY) =
      if W ≠ 0x04 then none
      else Secp256k1.curve.partialPublicKeyValidation
        (.affine (octetsToInteger (XY.take 32)) (octetsToInteger (XY.drop 32))) := by
  have hne : XY ≠ [] := by intro h'; simp [h'] at h
  by_cases hW : W = 0x04
  · subst hW
    unfold Curve.partialPublicKeyValidation
    by_cases ha : octetsToInteger (XY.take 32) < Secp256k1.curve.p <;>
      by_cases hb : octetsToInteger (XY.drop 32) < Secp256k1.curve.p <;>
      simp [Curve.decodePoint?, fieldLen_eq, h, hne, Fp.ofOctets?, ha, hb]
  · simp [Curve.decodePoint?, fieldLen_eq, h, hne, hW]

theorem decode_other (M : Bytes) (h1 : M.length ≠ 1) (h33 : M.length ≠ 33)
    (h65 : M.length ≠ 65) : Secp256k1.curve.decodePoint? M = none := by
  have : M ≠ [0x00] := fun h => h1 (by rw [h]; rfl)
  simp [Curve.decodePoint?, fieldLen_eq, this, h33, h65]

theorem fp_neg_mul_neg {p : Nat} [NeZero p] (b : Fp p) : (-b) * (-b) = b * b := by
  apply _root_.ecc_field.fp_ext
  rw [_root_.ecc_field.fp_mul_val, _root_.ecc_field.fp_mul_val, _root_.ecc_field.fp_neg_val]
  have hb := b.isLt
  apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
  push_cast [ZMod.natCast_mod, Nat.cast_sub hb.le, ZMod.natCast_self]
  ring

/-- Action 2.4.1 returns a point of the curve, for any curve: `(±β)² = α`. -/
theorem decompress_onCurve_gen (C : Curve) {x : C.F} {t : Nat} {P : Point C.F}
    (h : C.decompress? x t = some P) : C.onCurve P = true := by
  unfold Curve.decompress? at h
  cases hs : Fp.sqrt? (x * x * x + C.aF * x + C.bF) with
  | none => rw [hs] at h; cases h
  | some β =>
    rw [hs] at h
    cases h
    unfold Fp.sqrt? at hs
    dsimp only at hs
    split_ifs at hs with hβ
    cases hs
    show C.satisfiesEquation _ _ = true
    unfold Curve.satisfiesEquation
    rw [decide_eq_true_eq]
    split_ifs
    · exact hβ
    · rw [fp_neg_mul_neg]; exact hβ

/-- Action 2.4.1 with the square root left folded: unfolding it at a concrete curve would expand
`Fp.pow` with a concrete exponent. -/
theorem decompress_eq_gen (C : Curve) (x : C.F) (t : Nat) :
    C.decompress? x t = (Fp.sqrt? (x * x * x + C.aF * x + C.bF)).map
      (fun β => .affine x (if β.val % 2 = t then β else -β)) := by
  unfold Curve.decompress?
  cases Fp.sqrt? (x * x * x + C.aF * x + C.bF) <;> rfl

theorem decompress_onCurve {x : Secp256k1.curve.F} {t : Nat} {P : Point Secp256k1.curve.F}
    (h : Secp256k1.curve.decompress? x t = some P) : OnC P :=
  decompress_onCurve_gen Secp256k1.curve h

/-- Every point that decoding returns lies on the curve. -/
theorem decodePoint_onCurve {M : Bytes} {P : Point Secp256k1.curve.F}
    (h : Secp256k1.curve.decodePoint? M = some P) : OnC P := by
  rcases M with _ | ⟨Y, X⟩
  · rw [decode_nil] at h; cases h
  · by_cases h1 : X.length = 0
    · rw [List.eq_nil_of_length_eq_zero h1, decode_one] at h
      split_ifs at h
      cases h; rfl
    · by_cases h33 : X.length = 32
      · rw [decode_compressed _ _ h33] at h
        split at h
        · cases h
        · split_ifs at h
          · exact decompress_onCurve h
          · exact decompress_onCurve h
      · by_cases h65 : X.length = 64
        · rw [decode_uncompressed _ _ h65] at h
          split_ifs at h
          unfold Curve.partialPublicKeyValidation at h
          dsimp only at h
          split_ifs at h with ha hb hs
          cases h; exact hs
        · rw [decode_other _ (by simp only [List.length_cons]; omega)
            (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)] at h
          cases h

/-! ## The code -/

theorem ofNat_u8 (t : Std.U8) (k : Nat) (hk : k < 256) :
    (UInt8.ofNat t.val = UInt8.ofNat k) ↔ t.val = k := by
  have ht : t.val < 256 := by scalar_tac
  constructor
  · intro h
    have := congrArg UInt8.toNat h
    simp only [UInt8.toNat_ofNat'] at this
    omega
  · intro h; rw [h]

theorem u8_eq_of_ofNat (t k : Std.U8) (h : UInt8.ofNat t.val = UInt8.ofNat k.val) : t = k :=
  UScalar.eq_of_val_eq ((ofNat_u8 t k.val (by scalar_tac)).mp h)

/-- SEC 1 v2.0 §2.3.4 action 2.4.1 on the 32 octets of `X`. -/
theorem decompress_spec (x : Array Std.U8 32#usize) (odd : Bool) (t : Nat)
    (ht : t = if odd then 1 else 0) :
    sec1.decompress x odd ⦃ r =>
      AffRes r (match (Fp.ofOctets? (x.val.map fun b => UInt8.ofNat b.val) : Option Secp256k1.curve.F)
        with
        | none => none
        | some xe => Secp256k1.curve.decompress? xe t) ⦄ := by
  subst ht
  unfold sec1.decompress
  simp only [lift, bind_ok]
  have htb : _root_.ecc_field.toBytes (Array.to_slice x) = x.val.map fun b => UInt8.ofNat b.val :=
    by simp [_root_.ecc_field.toBytes, Array.to_slice]
  rw [← htb]
  step with from_be_bytesC (Array.to_slice x) (by simp [Array.to_slice]) as ⟨x1, below, hmask, hx⟩
  step with to_bool_spec' below as ⟨b, hb⟩
  cases hX : (Fp.ofOctets? (_root_.ecc_field.toBytes (Array.to_slice x)) : Option Secp256k1.curve.F) with
  | none =>
    rw [hX] at hx
    rw [ite_eq_right (by rw [hb, decide_eq_true_eq]; exact fun h => h hx), WP.spec_ok]
    exact ⟨_, rfl⟩
  | some xe =>
    rw [hX] at hx
    obtain ⟨hb0, hx1⟩ := hx
    rw [ite_eq_left (by rw [hb, decide_eq_true_eq]; exact hb0)]
    dsimp only
    rw [decompress_eq_gen, sqrt_eq]
    step with equation_right_a _ _ hx1 as ⟨f, hf⟩
    generalize xe * xe * xe + Secp256k1.curve.aF * xe + Secp256k1.curve.bF = α at hf ⊢
    step with sqrt_spec f _ hf as ⟨beta, sq, hbeta, hsqm, hsq⟩
    generalize hβ : (Fp.pow α ((Secp256k1.p + 1) / 4) : Secp256k1.curve.F) = β
    replace hbeta : ReprB beta β := by rw [← hβ]; exact hbeta
    replace hsq : sq.val ≠ 0 ↔ β * β = α := by rw [← hβ]; exact hsq
    clear hβ
    step with to_bool_spec' sq as ⟨b1, hb1⟩
    by_cases hs : β * β = α
    · rw [ite_eq_left hs, Option.map_some, ite_eq_left (by rw [hb1, decide_eq_true_eq]; exact hsq.mpr hs)]
      step with is_oddB beta _ hbeta as ⟨c, hcm, hc⟩
      unfold _root_.ct_choice.choice.Choice.mask
      simp only [bind_ok]
      set m1 := c &&& 1#u64 with hm1
      set ob := core.convert.num.FromU64Bool.from odd with hob
      step with _root_.ecc_field.choice_from_eq_spec m1 ob as ⟨same, hsm, hsame⟩
      step with negB beta _ hbeta as ⟨nb, hnb⟩
      step with selectB nb beta _ _ hnb hbeta same hsm as ⟨y, hy⟩
      refine ⟨_, rfl, hx1, ?_⟩
      have hc1 : m1.val = β.val % 2 := by
        rw [hm1, UScalar.val_and, show (1#u64).val = 1 from rfl, Nat.and_one_is_mod]
        rcases _root_.ecc_field.mask_cases hcm with h | h <;> rw [h] at hc ⊢ <;> simp_all <;> omega
      have hob' : ob.val = if odd then 1 else 0 := by
        rw [hob]; cases odd <;> rfl
      have key : same.val ≠ 0 ↔ β.val % 2 = if odd then 1 else 0 := by
        rw [hsame, ← hc1, ← hob']
        exact ⟨fun h => congrArg (·.val) h, fun h => UScalar.eq_of_val_eq h⟩
      by_cases hk : β.val % 2 = if odd then 1 else 0
      · rw [if_pos hk]
        have h0 : ¬ (same.val = 0) := key.mpr hk
        simp only [h0, ↓reduceIte] at hy
        exact hy
      · rw [if_neg hk]
        have h0 : same.val = 0 := by by_contra h; exact hk (key.mp h)
        simp only [h0, ↓reduceIte] at hy
        exact hy
    · rw [ite_eq_right hs, Option.map_none, ite_eq_right (by rw [hb1, decide_eq_true_eq]; exact fun h => hs (hsq.mp h)),
        WP.spec_ok]
      exact ⟨_, rfl⟩

/-- SP 800-56A Rev. 3 §5.6.2.3.4 steps 2 and 3 on big-endian coordinates: an error exactly
where partial validation fails, and otherwise the validated point. -/
theorem from_coordinates_spec (x y : Array Std.U8 32#usize) :
    sec1.AffinePoint.from_coordinates x y ⦃ r =>
      AffRes r (Secp256k1.curve.partialPublicKeyValidation
        (.affine (octetsToInteger (x.val.map fun b => UInt8.ofNat b.val))
          (octetsToInteger (y.val.map fun b => UInt8.ofNat b.val)))) ⦄ := by
  unfold sec1.AffinePoint.from_coordinates
  simp only [lift, bind_ok]
  have hxl : (Array.to_slice x).val.length = 32 := by simp [Array.to_slice]
  have hyl : (Array.to_slice y).val.length = 32 := by simp [Array.to_slice]
  step with from_be_bytesC _ hxl as ⟨x1, xb, hxm, hx⟩
  step with from_be_bytesC _ hyl as ⟨y1, yb, hym, hy⟩
  step with _root_.ecc_field.choice_and_spec xb yb hxm hym as ⟨c, hcm, hc⟩
  step with to_bool_spec' c as ⟨b, hb⟩
  have htx : _root_.ecc_field.toBytes (Array.to_slice x) = x.val.map fun b => UInt8.ofNat b.val := by
    simp [_root_.ecc_field.toBytes, Array.to_slice]
  have hty : _root_.ecc_field.toBytes (Array.to_slice y) = y.val.map fun b => UInt8.ofNat b.val := by
    simp [_root_.ecc_field.toBytes, Array.to_slice]
  rw [htx] at hx
  rw [hty] at hy
  unfold Curve.partialPublicKeyValidation
  dsimp only
  simp only [Fp.ofOctets?] at hx hy
  by_cases hX : octetsToInteger (x.val.map fun b => UInt8.ofNat b.val) < Secp256k1.curve.p
  · by_cases hY : octetsToInteger (y.val.map fun b => UInt8.ofNat b.val) < Secp256k1.curve.p
    · rw [dite_eq_left hX] at hx ⊢
      rw [dite_eq_left hY] at hy ⊢
      rw [ite_eq_left (by simp [hb, hc, hx.1, hy.1])]
      step with satisfies_equation_spec hx.2 hy.2 as ⟨c1, hc1m, hc1⟩
      step with to_bool_spec' c1 as ⟨b1, hb1⟩
      by_cases hE : Secp256k1.curve.satisfiesEquation ⟨_, hX⟩ ⟨_, hY⟩ = true
      · rw [ite_eq_left (by rw [hb1, decide_eq_true_eq]; exact hc1.mpr hE), ite_eq_left hE, WP.spec_ok]
        exact ⟨_, rfl, hx.2, hy.2⟩
      · rw [ite_eq_right (by rw [hb1, decide_eq_true_eq]; exact fun h => hE (hc1.mp h)), ite_eq_right hE, WP.spec_ok]
        exact ⟨_, rfl⟩
    · rw [dite_eq_right hY] at hy
      rw [dite_eq_left hX, dite_eq_right hY, ite_eq_right (by simp [hb, hc, hy]), WP.spec_ok]
      exact ⟨_, rfl⟩
  · rw [dite_eq_right hX] at hx
    rw [dite_eq_right hX, ite_eq_right (by simp [hb, hc, hx]), WP.spec_ok]
    exact ⟨_, rfl⟩

/-- **`Point::from_sec1` is SEC 1 v2.0 §2.3.4**: an error exactly where `decodePoint?` says
"invalid", and otherwise the point it decodes. -/
theorem from_sec1_spec (bytes : Slice Std.U8) :
    sec1.Point.from_sec1 bytes ⦃ r =>
      PtRes r (Secp256k1.curve.decodePoint? (_root_.ecc_field.toBytes bytes)) ⦄ := by
  unfold sec1.Point.from_sec1
  step as ⟨e, he⟩
  cases hbv : bytes.val with
  | nil =>
    rw [ite_eq_left (by simp [he, Slice.length, hbv]), WP.spec_ok]
    have : _root_.ecc_field.toBytes bytes = [] := by simp [_root_.ecc_field.toBytes, hbv]
    rw [this, decode_nil]
    exact ⟨_, rfl⟩
  | cons t rest =>
    rw [ite_eq_right (by simp [he, Slice.length, hbv])]
    have hM : _root_.ecc_field.toBytes bytes =
        UInt8.ofNat t.val :: rest.map (fun b => UInt8.ofNat b.val) := by
      simp [_root_.ecc_field.toBytes, hbv]
    have hlen : (Slice.len bytes).val = rest.length + 1 := by simp [Slice.len_val, Slice.length, hbv]
    step as ⟨tag, htag⟩
    have ht : tag = t := by rw [htag]; simp [hbv]
    subst ht
    rw [hM]
    split
    · rename_i h1
      have hr : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hr
      rw [List.map_nil, decode_one]
      split
      · rw [WP.spec_ok, ite_eq_left (by decide)]
        exact ⟨_, rfl, rfl⟩
      · rename_i h0
        rw [WP.spec_ok, ite_eq_right]
        · exact ⟨_, rfl⟩
        · intro h
          exact h0 (u8_eq_of_ofNat tag 0#u8 h)
    · rename_i h33
      have hrl : (rest.map fun b => UInt8.ofNat b.val).length = 32 := by simp; omega
      rw [decode_compressed _ _ hrl]
      have hs : ∀ s : Slice Std.U8, s.val = bytes.val.drop 1 →
          s.val.length = 32 ∧ _root_.ecc_field.toBytes s = rest.map fun b => UInt8.ofNat b.val := by
        intro s hs
        refine ⟨by rw [hs, hbv]; simp; omega, by simp [_root_.ecc_field.toBytes, hs, hbv]⟩
      split
      · step as ⟨s, hs1, hs2⟩
        obtain ⟨hsl, hsb⟩ := hs s hs1
        have hsl' : Slice.len s = 32#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact hsl)
        simp only [core.array.TryFromSharedArraySlice.try_from, hsl', ↓reduceDIte,
          core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        apply spec_bind (decompress_spec _ _ 0 (by unfold sec1.TAG_ODD; decide))
        intro r hr
        rw [map_affine, WP.spec_ok]
        rw [Array.from_val, show s.val.map (fun b => UInt8.ofNat b.val) = _ from hsb] at hr
        cases hX : (Fp.ofOctets? (rest.map fun b => UInt8.ofNat b.val) : Option Secp256k1.curve.F) with
        | none => rw [hX] at hr; exact ptRes_of_affRes hr
        | some xe =>
          rw [hX] at hr
          dsimp only
          rw [ite_eq_left (by decide)]
          exact ptRes_of_affRes hr
      · step as ⟨s, hs1, hs2⟩
        obtain ⟨hsl, hsb⟩ := hs s hs1
        have hsl' : Slice.len s = 32#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact hsl)
        simp only [core.array.TryFromSharedArraySlice.try_from, hsl', ↓reduceDIte,
          core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        apply spec_bind (decompress_spec _ _ 1 (by unfold sec1.TAG_ODD; decide))
        intro r hr
        rw [map_affine, WP.spec_ok]
        rw [Array.from_val, show s.val.map (fun b => UInt8.ofNat b.val) = _ from hsb] at hr
        cases hX : (Fp.ofOctets? (rest.map fun b => UInt8.ofNat b.val) : Option Secp256k1.curve.F) with
        | none => rw [hX] at hr; exact ptRes_of_affRes hr
        | some xe =>
          rw [hX] at hr
          dsimp only
          rw [ite_eq_right (by decide), ite_eq_left (by decide)]
          exact ptRes_of_affRes hr
      · rename_i h2 h3
        rw [WP.spec_ok]
        have hn2 : UInt8.ofNat tag.val ≠ 0x02 := fun h => h2 (u8_eq_of_ofNat tag 2#u8 h)
        have hn3 : UInt8.ofNat tag.val ≠ 0x03 := fun h => h3 (u8_eq_of_ofNat tag 3#u8 h)
        cases (Fp.ofOctets? (rest.map fun b => UInt8.ofNat b.val) : Option Secp256k1.curve.F) with
        | none => exact ⟨_, rfl⟩
        | some xe => dsimp only; rw [ite_eq_right hn2, ite_eq_right hn3]; exact ⟨_, rfl⟩
    · rename_i h65
      have hrl : (rest.map fun b => UInt8.ofNat b.val).length = 64 := by simp; omega
      rw [decode_uncompressed _ _ hrl]
      split
      · rw [ite_eq_right (by decide)]
        step as ⟨s, hs1, hs2⟩
        have hsl : s.length = 64 := by rw [hs2, Slice.length, hbv]; simp; omega
        have hFB : field.FIELD_BYTES = 32#usize := by unfold field.FIELD_BYTES; rfl
        step with core.slice.Slice.split_at.spec s field.FIELD_BYTES
          (by rw [hFB, hsl]; decide) as ⟨xs, ys, hxl, hyl, hxv, hyv⟩
        rw [hFB] at hxl hyl hxv hyv
        have hxl' : Slice.len xs = 32#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact hxl)
        have hyl' : Slice.len ys = 32#usize := by
          apply UScalar.eq_of_val_eq; rw [Slice.len_val, hyl, hsl]; rfl
        simp only [core.array.TryFromSharedArraySlice.try_from, hxl', hyl', eq_self_iff_true,
          ↓reduceDIte, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
          bind_ok]
        apply spec_bind (from_coordinates_spec _ _)
        intro r hr
        rw [map_affine, WP.spec_ok]
        rw [Array.from_val, Array.from_val, hxv, hyv, hs1, hbv, List.drop_one, List.tail_cons,
          List.map_take, List.map_drop] at hr
        have h32 : ((32#usize : Std.Usize).val) = 32 := rfl
        rw [h32] at hr
        exact ptRes_of_affRes hr
      · rename_i h4
        rw [WP.spec_ok, ite_eq_left]
        · exact ⟨_, rfl⟩
        · intro h
          exact h4 (u8_eq_of_ofNat tag 4#u8 (by simpa using h))
    · rename_i n h1 h33 h65
      have h1' : (Slice.len bytes).val ≠ 1 := by assumption
      have h33' : (Slice.len bytes).val ≠ 33 := by assumption
      have h65' : (Slice.len bytes).val ≠ 65 := by assumption
      rw [WP.spec_ok, decode_other _ (by simp only [List.length_cons, List.length_map]; omega)
        (by simp only [List.length_cons, List.length_map]; omega)
        (by simp only [List.length_cons, List.length_map]; omega)]
      exact ⟨_, rfl⟩


/-! ## Encoding -/

theorem to_canonicalB (x : FeB) (a : Secp256k1.Fp) (hx : ReprB x a) :
    base_field.FieldElement.to_canonical x ⦃ v => _root_.ecc_field.val v = a.val ⦄ := by
  apply spec_mono (to_canonical_spec x hx.1)
  intro v hv
  rw [hv, hx.mod_eq]

theorem toOctets_eq (a : Secp256k1.curve.F) : Fp.toOctets a = integerToOctets a.val 32 := by
  rw [Fp.toOctets, byteLen_p]

theorem toBytes_length {s : Slice Std.U8} {v : Nat}
    (h : _root_.ecc_field.toBytes s = integerToOctets v 32) : s.length = 32 := by
  have := congrArg List.length h
  simpa [_root_.ecc_field.toBytes, integerToOctets, Slice.length] using this

/-- **`AffinePoint::to_uncompressed` is SEC 1 v2.0 §2.3.3 with point compression off**:
`04 ∥ X ∥ Y`. -/
theorem to_uncompressed_spec (ap : sec1.AffinePoint) (x y : Secp256k1.curve.F) (hx : ReprB ap.x x)
    (hy : ReprB ap.y y) :
    sec1.AffinePoint.to_uncompressed ap ⦃ out =>
      out.val.map (fun b => UInt8.ofNat b.val) = Secp256k1.curve.encodePoint false (.affine x y) ⦄ := by
  unfold sec1.AffinePoint.to_uncompressed
  have hFB : field.FIELD_BYTES = 32#usize := by unfold field.FIELD_BYTES; rfl
  step as ⟨out1, hout1⟩
  step as ⟨s, back, hs, hback⟩
  rw [hFB]
  step as ⟨i, hi⟩
  have hsl : s.length = 65 := by simp [Slice.length, hs, hout1]
  step with core.slice.Slice.split_at_mut.spec s i (by rw [hsl]; scalar_tac)
    as ⟨xs, ys, bk, h1, h2, h3, h4, h5⟩
  step with core.slice.Slice.split_at_mut.spec xs 1#usize (by rw [h1, hi]; scalar_tac)
    as ⟨t1, t2, bk1, g1, g2, g3, g4, g5⟩
  step with write_be_bytesB ap.x x hx t2
    (by have := g2; rw [h1, hi] at this; simp only [Slice.length] at this; omega) as ⟨s3, hs3⟩
  step with write_be_bytesB ap.y y hy ys
    (by have := h2; rw [hsl, hi] at this; simp only [Slice.length] at this; omega) as ⟨y1, hy1⟩
  have hl3 := toBytes_length hs3
  have hly := toBytes_length hy1
  obtain ⟨e1, l1⟩ := g5 t1 s3 g1 (by rw [hl3, h1, hi])
  obtain ⟨e2, l2⟩ := h5 (bk1 (t1, s3)) y1 (by rw [l1, h1]) (by rw [hly, hsl, hi])
  rw [hback, Array.from_slice_val _ _ (by rw [← Slice.length, l2, hsl]; rfl), e2, e1]
  have hst1 : t1.val = [sec1.TAG_UNCOMPRESSED] := by
    rw [g3, h3, hs, hout1]
    simp [hi, Array.set, Array.repeat, List.replicate]
  simp only [List.map_append, hst1, List.map_cons, List.map_nil]
  have e3 : s3.val.map (fun b => UInt8.ofNat b.val) = integerToOctets x.val 32 := hs3
  have e4 : y1.val.map (fun b => UInt8.ofNat b.val) = integerToOctets y.val 32 := hy1
  rw [e3, e4, Curve.encodePoint]
  simp only [Bool.false_eq_true, ite_false, toOctets_eq]
  unfold sec1.TAG_UNCOMPRESSED
  rfl

/-- **`AffinePoint::to_compressed` is SEC 1 v2.0 §2.3.3 with point compression on**:
`02 ∥ X` for an even `y` and `03 ∥ X` for an odd one. -/
theorem to_compressed_spec (ap : sec1.AffinePoint) (x y : Secp256k1.curve.F) (hx : ReprB ap.x x)
    (hy : ReprB ap.y y) :
    sec1.AffinePoint.to_compressed ap ⦃ out =>
      out.val.map (fun b => UInt8.ofNat b.val) = Secp256k1.curve.encodePoint true (.affine x y) ⦄ := by
  unfold sec1.AffinePoint.to_compressed
  step with to_canonicalB ap.y y hy as ⟨v, hv⟩
  step as ⟨l, hl⟩
  step as ⟨l1, hl1⟩
  step as ⟨bs, hbs⟩
  step as ⟨o, ho⟩
  step as ⟨tag, htag⟩
  have hl1v : l1.val = y.val % 2 := by
    have hlv : l.val = _root_.ecc_field.val v % 2^64 := by
      rw [hl, _root_.ecc_field.getElem_eq_getD]
      have := (_root_.ecc_field.limbSum_limb v.val 0 4 (by norm_num)).symm
      simpa [_root_.ecc_field.val] using this
    rw [hl1, UScalar.val_and, show (1#u64).val = 2^1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      hlv, hv, Nat.mod_mod_of_dvd _ (by norm_num)]
  have htg' : tag = if y.val % 2 = 0 then 2#u8 else 3#u8 := by
    have hov : ∀ w : Std.U64, l1 = w → o = (w.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8))[0]! := by
      rintro w rfl
      rw [ho, ← hbs]
      simp
    apply UScalar.eq_of_val_eq
    rw [htag]
    unfold sec1.TAG_EVEN
    rcases Nat.mod_two_eq_zero_or_one y.val with h | h
    · rw [ite_eq_left h, hov 0#u64 (UScalar.eq_of_val_eq (by rw [hl1v, h]; rfl))]; decide +kernel
    · rw [ite_eq_right (by omega), hov 1#u64 (UScalar.eq_of_val_eq (by rw [hl1v, h]; rfl))]; decide +kernel
  subst htg'
  generalize htg : (if y.val % 2 = 0 then 2#u8 else 3#u8) = tg
  step with Array.update_spec (Array.repeat 33#usize 0#u8) 0#usize tg (by simp) as ⟨out1, hout1⟩
  have hle : ((1#usize : Std.Usize) : Nat) ≤ (Array.to_slice out1).length := by
    simp [Array.to_slice, Slice.length]
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    Slice.index_mut_SliceIndexRangeFromUsizeSliceInst,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut, hle, ↓reduceIte, bind_tc_ok,
    bind_ok]
  step with write_be_bytesB ap.x x hx (Slice.drop (Array.to_slice out1) 1#usize)
    (by simp [Array.to_slice, Slice.drop]) as ⟨s1, hs1⟩
  have hl1 : s1.val.length = 32 := by simpa [Slice.length] using toBytes_length hs1
  have e3 : s1.val.map (fun b => UInt8.ofNat b.val) = integerToOctets x.val 32 := hs1
  have hv : (Array.to_slice out1).val.setSlice! (1#usize : Std.Usize).val s1.val = tg :: s1.val := by
    simp [Array.to_slice, hout1, List.setSlice!, Array.repeat, hl1]
  have hfin : ∀ (S : Slice Std.U8), S.val = tg :: s1.val →
      (out1.from_slice S).val.map (fun b => UInt8.ofNat b.val) =
        Secp256k1.curve.encodePoint true (.affine x y) := by
    intro S hS
    rw [Array.from_slice_val _ _ (by rw [hS]; simp [hl1]), hS, List.map_cons, e3,
      Curve.encodePoint, ite_eq_left rfl, toOctets_eq, ← htg]
    split_ifs <;> rfl
  exact hfin _ (by rw [Slice.from_val]; exact hv)

end ecc_k256
