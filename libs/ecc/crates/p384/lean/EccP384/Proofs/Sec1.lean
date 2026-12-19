/-
`src/sec1.rs` and the public-key constructors of `src/ecdh.rs` against the specification's
SEC 1 v2.0 §2.3.4 decoding (`Curve.decodePoint?`) and SP 800-56A Rev. 3 §5.6.2.3.4 partial
public-key validation (`Curve.partialPublicKeyValidation`). `Point::from_sec1` returns an error
exactly where `decodePoint?` says "invalid", and otherwise the point it decodes.
`AffinePoint::from_coordinates` does the same for partial validation of integer coordinates.
`PublicKey::from_sec1` is decoding followed by partial validation. Every key either accepts
stands for a point of the curve (`pkRes_onCurve`), so `diffie_hellman_spec` applies to it.
`AffinePoint::to_uncompressed` and `to_compressed` are SEC 1 v2.0 §2.3.3 encoding
(`Curve.encodePoint`) with point compression off and on.
-/
import EccP384.Proofs.Ecdh

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccP384.Group EccP384.Curve

namespace ecc_p384

/-- An affine point of the code standing for a point of the specification other than `O`. -/
def AffRepr (ap : sec1.AffinePoint) : Point P384.curve.F → Prop
  | .infinity => False
  | .affine x y => ReprB ap.x x ∧ ReprB ap.y y

/-- A decoded point of the code standing for a point of the specification. -/
def PointOf : sec1.Point → Point P384.curve.F → Prop
  | .Identity, P => P = .infinity
  | .Affine ap, P => AffRepr ap P

/-- The code's result for an optional point of the specification: an error exactly where the
specification has none. -/
def AffRes (r : core.result.Result sec1.AffinePoint Error) : Option (Point P384.curve.F) → Prop
  | none => ∃ e, r = .Err e
  | some P => ∃ ap, r = .Ok ap ∧ AffRepr ap P

/-- `AffRes` for a decoded point. -/
def PtRes (r : core.result.Result sec1.Point Error) : Option (Point P384.curve.F) → Prop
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
    {o : Option (Point P384.curve.F)} (h : AffRes r o) :
    PtRes (toPoint r) o := by
  cases o with
  | none => obtain ⟨e, rfl⟩ := h; exact ⟨e, rfl⟩
  | some P => obtain ⟨ap, rfl, hap⟩ := h; exact ⟨_, rfl, hap⟩

/-! ## The base field's byte and parity operations, with the modulus fixed -/

theorem from_be_bytesB (bytes : Slice Std.U8) (hlen : bytes.val.length = 48) :
    ecc_field.element.Fe.from_be_bytes field.BaseField.Insts.Ecc_fieldElementFieldParams6 bytes
      ⦃ r => _root_.ecc_field.IsMask r.2 ∧
        match (Fp.ofOctets? (_root_.ecc_field.toBytes bytes) : Option P384.curve.F) with
        | some e => r.2.val ≠ 0 ∧ ReprB r.1 e
        | none => r.2.val = 0 ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := base_modulus
  apply spec_mono (from_be_bytes_q _ m hm hv hp bytes hlen)
  intro r hr
  have e : (Fp.ofOctets? (_root_.ecc_field.toBytes bytes) : Option P384.curve.F) =
      Fp.ofOctets? (p := P384.p) (_root_.ecc_field.toBytes bytes) := rfl
  rw [e]
  cases h : Fp.ofOctets? (p := P384.p) (_root_.ecc_field.toBytes bytes) <;> rw [h] at hr <;>
    exact hr

theorem is_oddB (x : FeB) (a : P384.Fp) (hx : ReprB x a) :
    ecc_field.element.Fe.is_odd field.BaseField.Insts.Ecc_fieldElementFieldParams6 x
      ⦃ c => _root_.ecc_field.IsMask c ∧ (c.val ≠ 0 ↔ a.val % 2 = 1) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := base_modulus
  exact is_odd_q _ m hm hv hp x a hx

theorem choice_and_spec (a b : _root_.ct_choice.choice.Choice) (ha : _root_.ecc_field.IsMask a)
    (hb : _root_.ecc_field.IsMask b) :
    _root_.ct_choice.choice.Choice.and a b
      ⦃ c => c.val ≠ 0 ↔ a.val ≠ 0 ∧ b.val ≠ 0 ⦄ := by
  unfold _root_.ct_choice.choice.Choice.and
  simp only [lift, bind_ok, WP.spec_ok]
  have h := _root_.ecc_field.and_mask a b ha
  rcases hb with hb | hb
  · split at h <;> simp_all
  · split at h <;> simp_all

/-! ## The specification's decoding, case by case -/

theorem fieldLen_eq : P384.curve.fieldLen = 48 := byteLen_p

theorem sqrt_eq (a : P384.curve.F) :
    (Fp.sqrt? a : Option P384.curve.F) =
      if Fp.pow a ((P384.p + 1) / 4) * Fp.pow a ((P384.p + 1) / 4) = a
      then some (Fp.pow a ((P384.p + 1) / 4)) else none := rfl

theorem decode_nil : P384.curve.decodePoint? [] = none := by
  simp [Curve.decodePoint?, fieldLen_eq]

theorem decode_one (y : UInt8) :
    P384.curve.decodePoint? [y] = if y = 0 then some .infinity else none := by
  by_cases h : y = 0 <;> simp [Curve.decodePoint?, fieldLen_eq, h]

theorem decode_compressed (Y : UInt8) (X : Bytes) (h : X.length = 48) :
    P384.curve.decodePoint? (Y :: X) =
      match (Fp.ofOctets? X : Option P384.curve.F) with
      | none => none
      | some x =>
        if Y = 0x02 then P384.curve.decompress? x 0
        else if Y = 0x03 then P384.curve.decompress? x 1
        else none := by
  have hX : X ≠ [] := by intro h'; simp [h'] at h
  simp [Curve.decodePoint?, fieldLen_eq, h, hX]
  cases (Fp.ofOctets? X : Option P384.curve.F) <;> rfl

theorem decode_uncompressed (W : UInt8) (XY : Bytes) (h : XY.length = 96) :
    P384.curve.decodePoint? (W :: XY) =
      if W ≠ 0x04 then none
      else P384.curve.partialPublicKeyValidation
        (.affine (octetsToInteger (XY.take 48)) (octetsToInteger (XY.drop 48))) := by
  have hne : XY ≠ [] := by intro h'; simp [h'] at h
  by_cases hW : W = 0x04
  · subst hW
    unfold Curve.partialPublicKeyValidation
    by_cases ha : octetsToInteger (XY.take 48) < P384.curve.p <;>
      by_cases hb : octetsToInteger (XY.drop 48) < P384.curve.p <;>
      simp [Curve.decodePoint?, fieldLen_eq, h, hne, Fp.ofOctets?, ha, hb]
  · simp [Curve.decodePoint?, fieldLen_eq, h, hne, hW]

theorem decode_other (M : Bytes) (h1 : M.length ≠ 1) (h49 : M.length ≠ 49)
    (h97 : M.length ≠ 97) : P384.curve.decodePoint? M = none := by
  have : M ≠ [0x00] := fun h => h1 (by rw [h]; rfl)
  simp [Curve.decodePoint?, fieldLen_eq, this, h49, h97]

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

theorem decompress_onCurve {x : P384.curve.F} {t : Nat} {P : Point P384.curve.F}
    (h : P384.curve.decompress? x t = some P) : OnC P :=
  decompress_onCurve_gen P384.curve h

/-- Every point that decoding returns lies on the curve. -/
theorem decodePoint_onCurve {M : Bytes} {P : Point P384.curve.F}
    (h : P384.curve.decodePoint? M = some P) : OnC P := by
  rcases M with _ | ⟨Y, X⟩
  · rw [decode_nil] at h; cases h
  · by_cases h1 : X.length = 0
    · rw [List.eq_nil_of_length_eq_zero h1, decode_one] at h
      split_ifs at h
      cases h; rfl
    · by_cases h49 : X.length = 48
      · rw [decode_compressed _ _ h49] at h
        split at h
        · cases h
        · split_ifs at h
          · exact decompress_onCurve h
          · exact decompress_onCurve h
      · by_cases h97 : X.length = 96
        · rw [decode_uncompressed _ _ h97] at h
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

/-- SEC 1 v2.0 §2.3.4 action 2.4.1 on the 48 octets of `X`. -/
theorem decompress_spec (x : Slice Std.U8) (hlen : x.val.length = 48) (odd : Bool) (t : Nat)
    (ht : t = if odd then 1 else 0) :
    sec1.decompress x odd ⦃ r =>
      AffRes r (match (Fp.ofOctets? (_root_.ecc_field.toBytes x) : Option P384.curve.F) with
        | none => none
        | some xe => P384.curve.decompress? xe t) ⦄ := by
  subst ht
  unfold sec1.decompress
  step with from_be_bytesB x hlen as ⟨x1, below, hmask, hx⟩
  step with to_bool_spec' below as ⟨b, hb⟩
  cases hX : (Fp.ofOctets? (_root_.ecc_field.toBytes x) : Option P384.curve.F) with
  | none =>
    rw [hX] at hx
    rw [if_neg (by rw [hb, decide_eq_true_eq]; exact fun h => h hx), WP.spec_ok]
    exact ⟨_, rfl⟩
  | some xe =>
    rw [hX] at hx
    obtain ⟨hb0, hx1⟩ := hx
    rw [if_pos (by rw [hb, decide_eq_true_eq]; exact hb0)]
    dsimp only
    rw [decompress_eq_gen, sqrt_eq]
    step with equation_right_spec hx1 as ⟨f, hf⟩
    generalize xe * xe * xe + P384.curve.aF * xe + P384.curve.bF = α at hf ⊢
    step with sqrt_spec f _ hf as ⟨beta, sq, hbeta, hsqm, hsq⟩
    generalize hβ : (Fp.pow α ((P384.p + 1) / 4) : P384.curve.F) = β
    replace hbeta : ReprB beta β := by rw [← hβ]; exact hbeta
    replace hsq : sq.val ≠ 0 ↔ β * β = α := by rw [← hβ]; exact hsq
    clear hβ
    step with to_bool_spec' sq as ⟨b1, hb1⟩
    by_cases hs : β * β = α
    · rw [if_pos hs, Option.map_some, if_pos (by rw [hb1, decide_eq_true_eq]; exact hsq.mpr hs)]
      step with is_oddB beta _ hbeta as ⟨c, hcm, hc⟩
      step with to_bool_spec' c as ⟨b2, hb2⟩
      have key : (b2 = odd) ↔ (β.val % 2 = if odd then 1 else 0) := by
        rw [hb2]
        have h2 := Nat.mod_two_eq_zero_or_one β.val
        cases odd <;> by_cases hco : c.val = 0 <;> simp_all <;> omega
      split
      · rename_i h
        rw [WP.spec_ok]
        exact ⟨_, rfl, hx1, by rw [if_pos (key.mp h)]; exact hbeta⟩
      · rename_i h
        step with negB beta _ hbeta as ⟨y, hy⟩
        exact ⟨_, rfl, hx1, by rw [if_neg (fun h' => h (key.mpr h'))]; exact hy⟩
    · rw [if_neg hs, Option.map_none, if_neg (by rw [hb1, decide_eq_true_eq]; exact fun h => hs (hsq.mp h)),
        WP.spec_ok]
      exact ⟨_, rfl⟩

/-- SP 800-56A Rev. 3 §5.6.2.3.4 steps 2 and 3 on big-endian coordinates: an error exactly
where partial validation fails, and otherwise the validated point. -/
theorem from_coordinates_spec (x y : Array Std.U8 48#usize) :
    sec1.AffinePoint.from_coordinates x y ⦃ r =>
      AffRes r (P384.curve.partialPublicKeyValidation
        (.affine (octetsToInteger (x.val.map fun b => UInt8.ofNat b.val))
          (octetsToInteger (y.val.map fun b => UInt8.ofNat b.val)))) ⦄ := by
  unfold sec1.AffinePoint.from_coordinates
  simp only [lift, bind_ok]
  have hxl : (Array.to_slice x).val.length = 48 := by simp [Array.to_slice]
  have hyl : (Array.to_slice y).val.length = 48 := by simp [Array.to_slice]
  step with from_be_bytesB _ hxl as ⟨x1, xb, hxm, hx⟩
  step with from_be_bytesB _ hyl as ⟨y1, yb, hym, hy⟩
  step with choice_and_spec xb yb hxm hym as ⟨c, hc⟩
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
  by_cases hX : octetsToInteger (x.val.map fun b => UInt8.ofNat b.val) < P384.curve.p
  · by_cases hY : octetsToInteger (y.val.map fun b => UInt8.ofNat b.val) < P384.curve.p
    · rw [dif_pos hX] at hx ⊢
      rw [dif_pos hY] at hy ⊢
      rw [if_pos (by simp [hb, hc, hx.1, hy.1])]
      step with satisfies_equation_spec hx.2 hy.2 as ⟨c1, hc1m, hc1⟩
      step with to_bool_spec' c1 as ⟨b1, hb1⟩
      by_cases hE : P384.curve.satisfiesEquation ⟨_, hX⟩ ⟨_, hY⟩ = true
      · rw [if_pos (by rw [hb1, decide_eq_true_eq]; exact hc1.mpr hE), if_pos hE, WP.spec_ok]
        exact ⟨_, rfl, hx.2, hy.2⟩
      · rw [if_neg (by rw [hb1, decide_eq_true_eq]; exact fun h => hE (hc1.mp h)), if_neg hE, WP.spec_ok]
        exact ⟨_, rfl⟩
    · rw [dif_neg hY] at hy
      rw [dif_pos hX, dif_neg hY, if_neg (by simp [hb, hc, hy]), WP.spec_ok]
      exact ⟨_, rfl⟩
  · rw [dif_neg hX] at hx
    rw [dif_neg hX, if_neg (by simp [hb, hc, hx]), WP.spec_ok]
    exact ⟨_, rfl⟩

/-- **`Point::from_sec1` is SEC 1 v2.0 §2.3.4**: an error exactly where `decodePoint?` says
"invalid", and otherwise the point it decodes. -/
theorem from_sec1_spec (bytes : Slice Std.U8) :
    sec1.Point.from_sec1 bytes ⦃ r =>
      PtRes r (P384.curve.decodePoint? (_root_.ecc_field.toBytes bytes)) ⦄ := by
  unfold sec1.Point.from_sec1
  step as ⟨e, he⟩
  cases hbv : bytes.val with
  | nil =>
    rw [if_pos (by simp [he, Slice.length, hbv]), WP.spec_ok]
    have : _root_.ecc_field.toBytes bytes = [] := by simp [_root_.ecc_field.toBytes, hbv]
    rw [this, decode_nil]
    exact ⟨_, rfl⟩
  | cons t rest =>
    rw [if_neg (by simp [he, Slice.length, hbv])]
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
      · rw [WP.spec_ok, if_pos (by decide)]
        exact ⟨_, rfl, rfl⟩
      · rename_i h0
        rw [WP.spec_ok, if_neg]
        · exact ⟨_, rfl⟩
        · intro h
          exact h0 (u8_eq_of_ofNat tag 0#u8 h)
    · rename_i h49
      have hrl : (rest.map fun b => UInt8.ofNat b.val).length = 48 := by simp; omega
      rw [decode_compressed _ _ hrl]
      have hs : ∀ s : Slice Std.U8, s.val = bytes.val.drop 1 →
          s.val.length = 48 ∧ _root_.ecc_field.toBytes s = rest.map fun b => UInt8.ofNat b.val := by
        intro s hs
        refine ⟨by rw [hs, hbv]; simp; omega, by simp [_root_.ecc_field.toBytes, hs, hbv]⟩
      split
      · step as ⟨s, hs1, hs2⟩
        obtain ⟨hsl, hsb⟩ := hs s hs1
        apply spec_bind (decompress_spec s hsl _ 0 (by unfold sec1.TAG_ODD; decide))
        intro r hr
        rw [map_affine, WP.spec_ok]
        rw [hsb] at hr
        cases hX : (Fp.ofOctets? (rest.map fun b => UInt8.ofNat b.val) : Option P384.curve.F) with
        | none => rw [hX] at hr; exact ptRes_of_affRes hr
        | some xe =>
          rw [hX] at hr
          dsimp only
          rw [if_pos (by decide)]
          exact ptRes_of_affRes hr
      · step as ⟨s, hs1, hs2⟩
        obtain ⟨hsl, hsb⟩ := hs s hs1
        apply spec_bind (decompress_spec s hsl _ 1 (by unfold sec1.TAG_ODD; decide))
        intro r hr
        rw [map_affine, WP.spec_ok]
        rw [hsb] at hr
        cases hX : (Fp.ofOctets? (rest.map fun b => UInt8.ofNat b.val) : Option P384.curve.F) with
        | none => rw [hX] at hr; exact ptRes_of_affRes hr
        | some xe =>
          rw [hX] at hr
          dsimp only
          rw [if_neg (by decide), if_pos (by decide)]
          exact ptRes_of_affRes hr
      · rename_i h2 h3
        rw [WP.spec_ok]
        have hn2 : UInt8.ofNat tag.val ≠ 0x02 := fun h => h2 (u8_eq_of_ofNat tag 2#u8 h)
        have hn3 : UInt8.ofNat tag.val ≠ 0x03 := fun h => h3 (u8_eq_of_ofNat tag 3#u8 h)
        cases (Fp.ofOctets? (rest.map fun b => UInt8.ofNat b.val) : Option P384.curve.F) with
        | none => exact ⟨_, rfl⟩
        | some xe => dsimp only; rw [if_neg hn2, if_neg hn3]; exact ⟨_, rfl⟩
    · rename_i h97
      have hrl : (rest.map fun b => UInt8.ofNat b.val).length = 96 := by simp; omega
      rw [decode_uncompressed _ _ hrl]
      split
      · rw [if_neg (by decide)]
        step as ⟨s, hs1, hs2⟩
        have hsl : s.length = 96 := by rw [hs2, Slice.length, hbv]; simp; omega
        have hFB : field.FIELD_BYTES = 48#usize := by unfold field.FIELD_BYTES; rfl
        step with core.slice.Slice.split_at.spec s field.FIELD_BYTES
          (by rw [hFB, hsl]; decide) as ⟨xs, ys, hxl, hyl, hxv, hyv⟩
        rw [hFB] at hxl hyl hxv hyv
        have hxl' : Slice.len xs = 48#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact hxl)
        have hyl' : Slice.len ys = 48#usize := by
          apply UScalar.eq_of_val_eq; rw [Slice.len_val, hyl, hsl]; rfl
        simp only [core.array.TryFromSharedArraySlice.try_from, hxl', hyl', eq_self_iff_true,
          ↓reduceDIte, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
          bind_ok]
        apply spec_bind (from_coordinates_spec _ _)
        intro r hr
        rw [map_affine, WP.spec_ok]
        rw [Array.from_val, Array.from_val, hxv, hyv, hs1, hbv, List.drop_one, List.tail_cons,
          List.map_take, List.map_drop] at hr
        have h48 : ((48#usize : Std.Usize).val) = 48 := rfl
        rw [h48] at hr
        exact ptRes_of_affRes hr
      · rename_i h4
        rw [WP.spec_ok, if_pos]
        · exact ⟨_, rfl⟩
        · intro h
          exact h4 (u8_eq_of_ofNat tag 4#u8 (by simpa using h))
    · rename_i n h1 h49 h97
      have h1' : (Slice.len bytes).val ≠ 1 := by assumption
      have h49' : (Slice.len bytes).val ≠ 49 := by assumption
      have h97' : (Slice.len bytes).val ≠ 97 := by assumption
      rw [WP.spec_ok, decode_other _ (by simp only [List.length_cons, List.length_map]; omega)
        (by simp only [List.length_cons, List.length_map]; omega)
        (by simp only [List.length_cons, List.length_map]; omega)]
      exact ⟨_, rfl⟩


/-! ## Public keys -/

/-- The code's public-key result for an optional point of the specification: an error exactly
where the specification has none. -/
def PkRes (r : core.result.Result ecdh.PublicKey Error) : Option (Point P384.curve.F) → Prop
  | none => ∃ e, r = .Err e
  | some P => ∃ pk, r = .Ok pk ∧ AffRepr pk.point P

/-- Partial validation accepts every affine point of the curve, unchanged. -/
theorem partial_of_onCurve {x y : P384.curve.F} (h : OnC (.affine x y)) :
    P384.curve.partialPublicKeyValidation (Point.toCandidate (.affine x y)) =
      some (.affine x y) := by
  unfold Curve.partialPublicKeyValidation Point.toCandidate Fp.toInteger
  dsimp only
  rw [dif_pos x.isLt, dif_pos y.isLt]
  have h' : P384.curve.satisfiesEquation ⟨x.val, x.isLt⟩ ⟨y.val, y.isLt⟩ = true := h
  rw [if_pos h']

/-- Every point partial validation accepts lies on the curve. -/
theorem onCurve_of_partial {Q : Point Nat} {P : Point P384.curve.F}
    (h : P384.curve.partialPublicKeyValidation Q = some P) : OnC P := by
  unfold Curve.partialPublicKeyValidation at h
  split at h
  · cases h
  · split_ifs at h with hx hy hs
    cases h
    exact hs

/-- **`PublicKey::from_sec1` is SEC 1 v2.0 §2.3.4 decoding followed by SP 800-56A Rev. 3
§5.6.2.3.4 partial validation**: an error exactly where either fails, and otherwise the key for
the validated point. -/
theorem public_key_from_sec1_spec (bytes : Slice Std.U8) :
    ecdh.PublicKey.from_sec1 bytes ⦃ r =>
      PkRes r ((P384.curve.decodePoint? (_root_.ecc_field.toBytes bytes)).bind fun P =>
        P384.curve.partialPublicKeyValidation P.toCandidate) ⦄ := by
  unfold ecdh.PublicKey.from_sec1
  apply spec_bind (from_sec1_spec bytes)
  intro r hr
  cases hD : P384.curve.decodePoint? (_root_.ecc_field.toBytes bytes) with
  | none =>
    rw [hD] at hr
    obtain ⟨e, rfl⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from, Option.bind_none]
    rw [bind_tc_ok, WP.spec_ok]
    exact ⟨_, rfl⟩
  | some P =>
    rw [hD] at hr
    have hon := decodePoint_onCurve hD
    obtain ⟨q, rfl, hq⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Option.bind_some]
    cases q with
    | Identity =>
      cases hq
      rw [WP.spec_ok]
      exact ⟨_, rfl⟩
    | Affine ap =>
      cases P with
      | infinity => exact absurd hq (by simp [PointOf, AffRepr])
      | affine x y =>
        rw [WP.spec_ok, partial_of_onCurve hon]
        exact ⟨_, rfl, hq⟩

/-- **`PublicKey::from_coordinates` is SP 800-56A Rev. 3 §5.6.2.3.4 partial validation** of the
big-endian integer coordinates. -/
theorem public_key_from_coordinates_spec (x y : Array Std.U8 48#usize) :
    ecdh.PublicKey.from_coordinates x y ⦃ r =>
      PkRes r (P384.curve.partialPublicKeyValidation
        (.affine (octetsToInteger (x.val.map fun b => UInt8.ofNat b.val))
          (octetsToInteger (y.val.map fun b => UInt8.ofNat b.val)))) ⦄ := by
  unfold ecdh.PublicKey.from_coordinates
  apply spec_bind (from_coordinates_spec x y)
  intro r hr
  cases hV : P384.curve.partialPublicKeyValidation
      (.affine (octetsToInteger (x.val.map fun b => UInt8.ofNat b.val))
        (octetsToInteger (y.val.map fun b => UInt8.ofNat b.val))) with
  | none =>
    rw [hV] at hr
    obtain ⟨e, rfl⟩ := hr
    simp only [core.result.Result.map]
    rw [WP.spec_ok]
    exact ⟨_, rfl⟩
  | some P =>
    rw [hV] at hr
    obtain ⟨ap, rfl, hap⟩ := hr
    simp only [core.result.Result.map,
      ecdh.PublicKey.from_coordinates.closure.Insts.CoreOpsFunctionFnOnceTupleAffinePointPublicKey,
      ecdh.PublicKey.from_coordinates.closure.Insts.CoreOpsFunctionFnOnceTupleAffinePointPublicKey.call_once,
      bind_ok]
    rw [bind_tc_ok, WP.spec_ok]
    exact ⟨_, rfl, hap⟩

/-- A validated key stands for a point of the curve, so `diffie_hellman_spec` applies to it. -/
theorem pkRes_onCurve {r : core.result.Result ecdh.PublicKey Error} {Q : Point Nat}
    {pk : ecdh.PublicKey} (h : PkRes r (P384.curve.partialPublicKeyValidation Q))
    (hr : r = .Ok pk) :
    ∃ x y, ReprB pk.point.x x ∧ ReprB pk.point.y y ∧ OnC (.affine x y) := by
  cases hV : P384.curve.partialPublicKeyValidation Q with
  | none => rw [hV] at h; obtain ⟨e, he⟩ := h; rw [hr] at he; cases he
  | some P =>
    rw [hV] at h
    obtain ⟨pk', hpk, hap⟩ := h
    rw [hr] at hpk
    cases hpk
    cases P with
    | infinity => exact absurd hap (by simp [AffRepr])
    | affine x y => exact ⟨x, y, hap.1, hap.2, onCurve_of_partial hV⟩


/-! ## Encoding -/

theorem toOctets_eq (a : P384.curve.F) : Fp.toOctets a = integerToOctets a.val 48 := by
  rw [Fp.toOctets, byteLen_p]

theorem toBytes_length {s : Slice Std.U8} {v : Nat}
    (h : _root_.ecc_field.toBytes s = integerToOctets v 48) : s.length = 48 := by
  have := congrArg List.length h
  simpa [_root_.ecc_field.toBytes, integerToOctets, Slice.length] using this

/-- **`AffinePoint::to_uncompressed` is SEC 1 v2.0 §2.3.3 with point compression off**:
`04 ∥ X ∥ Y`. -/
theorem to_uncompressed_spec (ap : sec1.AffinePoint) (x y : P384.curve.F) (hx : ReprB ap.x x)
    (hy : ReprB ap.y y) :
    sec1.AffinePoint.to_uncompressed ap ⦃ out =>
      out.val.map (fun b => UInt8.ofNat b.val) = P384.curve.encodePoint false (.affine x y) ⦄ := by
  unfold sec1.AffinePoint.to_uncompressed
  have hFB : field.FIELD_BYTES = 48#usize := by unfold field.FIELD_BYTES; rfl
  step as ⟨out1, hout1⟩
  step as ⟨s, back, hs, hback⟩
  rw [hFB]
  step as ⟨i, hi⟩
  have hsl : s.length = 97 := by simp [Slice.length, hs, hout1]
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
  have e3 : s3.val.map (fun b => UInt8.ofNat b.val) = integerToOctets x.val 48 := hs3
  have e4 : y1.val.map (fun b => UInt8.ofNat b.val) = integerToOctets y.val 48 := hy1
  rw [e3, e4, Curve.encodePoint]
  simp only [Bool.false_eq_true, if_false, toOctets_eq]
  unfold sec1.TAG_UNCOMPRESSED
  rfl

/-- **`AffinePoint::to_compressed` is SEC 1 v2.0 §2.3.3 with point compression on**:
`02 ∥ X` for an even `y` and `03 ∥ X` for an odd one. -/
theorem to_compressed_spec (ap : sec1.AffinePoint) (x y : P384.curve.F) (hx : ReprB ap.x x)
    (hy : ReprB ap.y y) :
    sec1.AffinePoint.to_compressed ap ⦃ out =>
      out.val.map (fun b => UInt8.ofNat b.val) = P384.curve.encodePoint true (.affine x y) ⦄ := by
  unfold sec1.AffinePoint.to_compressed
  step with is_oddB ap.y y hy as ⟨c, hcm, hc⟩
  step with to_bool_spec' c as ⟨b, hb⟩
  simp only [lift, bind_ok]
  have htag : (sec1.TAG_EVEN ||| core.convert.num.FromU8Bool.from b) =
      if y.val % 2 = 0 then 2#u8 else 3#u8 := by
    unfold sec1.TAG_EVEN core.convert.num.FromU8Bool.from
    have h2 := Nat.mod_two_eq_zero_or_one y.val
    by_cases hco : c.val = 0
    · have hb' : b = false := by simp [hb, hco]
      have : y.val % 2 = 0 := Nat.mod_two_ne_one.mp (fun h => (hc.mpr h) hco)
      rw [hb', if_pos this]; decide
    · have hb' : b = true := by simp [hb, hco]
      have : y.val % 2 = 1 := hc.mp hco
      rw [hb', if_neg (show ¬ y.val % 2 = 0 by omega)]; decide
  rw [htag]
  generalize htg : (if y.val % 2 = 0 then 2#u8 else 3#u8) = tg
  step with Array.update_spec (Array.repeat 49#usize 0#u8) 0#usize tg (by simp) as ⟨out1, hout1⟩
  have hle : ((1#usize : Std.Usize) : Nat) ≤ (Array.to_slice out1).length := by
    simp [Array.to_slice, Slice.length]
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    Slice.index_mut_SliceIndexRangeFromUsizeSliceInst,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut, hle, ↓reduceIte, bind_tc_ok,
    bind_ok]
  step with write_be_bytesB ap.x x hx (Slice.drop (Array.to_slice out1) 1#usize)
    (by simp [Array.to_slice, Slice.drop]) as ⟨s1, hs1⟩
  have hl1 : s1.val.length = 48 := by simpa [Slice.length] using toBytes_length hs1
  have e3 : s1.val.map (fun b => UInt8.ofNat b.val) = integerToOctets x.val 48 := hs1
  have hv : (Array.to_slice out1).val.setSlice! (1#usize : Std.Usize).val s1.val = tg :: s1.val := by
    simp [Array.to_slice, hout1, List.setSlice!, Array.set, Array.repeat, hl1]
  have hfin : ∀ (S : Slice Std.U8), S.val = tg :: s1.val →
      (out1.from_slice S).val.map (fun b => UInt8.ofNat b.val) =
        P384.curve.encodePoint true (.affine x y) := by
    intro S hS
    rw [Array.from_slice_val _ _ (by rw [hS]; simp [hl1]), hS, List.map_cons, e3,
      Curve.encodePoint, if_pos rfl, toOctets_eq, ← htg]
    split_ifs <;> rfl
  exact hfin _ (by rw [Slice.from_val]; exact hv)

end ecc_p384
