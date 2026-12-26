/-
Decoding a point's encoding returns the point, for every point on the curve. RFC 8032 §5.1.3's
`recoverX` finds a root whenever `x² = u/v` has one, because for `p = 8 e + 5` the candidate
`w = u v³ (u v⁷)^e` satisfies `v w² = u · x^(4 e + 2)` and `x^(4 e + 2) = ±1` by Fermat's little
theorem. The parity fix-up then picks the point's own `x`.
-/
import Ed25519.Proofs.Ed25519Verify

open Aeneas Aeneas.Std

namespace ed25519

open _root_.ecc_25519

open Ecc25519 Ecc25519.Edwards Ecc.Spec

/-- `2 ^ 255` with the core instance the specification's terms use. -/
local notation "P255" => @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2 255

theorem vOf_ne_zero (y : F) : vOf y ≠ 0 := by
  have h := one_add_d_sq_ne dE_not_sq sqrt_neg_one y
  intro h0
  apply h
  unfold vOf at h0
  linear_combination h0

/-- Every point on the curve has `x² = u/v`, so `sqrt_ratio`'s candidate is a root up to `√−1`. -/
theorem hasRoot_of_onE {x y : F} (h : OnE dE ⟨x, y⟩) : HasRoot y := by
  have h' : -x ^ 2 + y ^ 2 = 1 + dE * x ^ 2 * y ^ 2 := h
  have hv : vOf y * x ^ 2 = uOf y := by unfold vOf uOf; linear_combination -h'
  have he : (p - 5) / 8 * 8 + 4 = p - 1 := by unfold p; norm_num
  have hF : vOf y ^ ((p - 5) / 8 * 8 + 4) = 1 := by
    rw [he]; exact ZMod.pow_card_sub_one_eq_one (vOf_ne_zero y)
  have key : vOf y * cand (uOf y) (vOf y) ^ 2 =
      uOf y * ((vOf y ^ ((p - 5) / 8 * 8 + 4)) ^ 2 * x ^ ((p - 5) / 8 * 4 + 2)) := by
    unfold cand
    rw [← hv]
    ring
  rw [hF, one_pow, one_mul] at key
  unfold HasRoot
  by_cases hx : x = 0
  · left
    rw [key, hx, zero_pow (by omega), mul_zero]
    rw [← hv, hx]; ring
  · have hsq : x ^ ((p - 5) / 8 * 4 + 2) * x ^ ((p - 5) / 8 * 4 + 2) = 1 := by
      rw [← pow_add, show (p - 5) / 8 * 4 + 2 + ((p - 5) / 8 * 4 + 2) = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hx
    rcases mul_self_eq_one_iff.mp hsq with e | e
    · left; rw [key, e, mul_one]
    · right; rw [key, e, mul_neg_one]

/-- The point's `x` is a root of `x² = u/v`, so it is `sqrt_ratio`'s root or its negation. -/
theorem x_eq_root {x y : F} (h : OnE dE ⟨x, y⟩) :
    x = rootOf (uOf y) (vOf y) ∨ x = -rootOf (uOf y) (vOf y) := by
  have h' : -x ^ 2 + y ^ 2 = 1 + dE * x ^ 2 * y ^ 2 := h
  have hv : vOf y * x ^ 2 = uOf y := by unfold vOf uOf; linear_combination -h'
  have hr := rootOf_sq (hasRoot_of_onE h)
  have hsq : x ^ 2 = rootOf (uOf y) (vOf y) ^ 2 :=
    mul_left_cancel₀ (vOf_ne_zero y) (hv.trans hr.symm)
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

theorem leOctets_succ (n k : Nat) :
    Ed25519.leOctets n (k + 1) = UInt8.ofNat (n % 256) :: Ed25519.leOctets (n / 256) k := by
  unfold Ed25519.leOctets
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, pow_succ', Nat.div_div_eq_div_mul]

theorem leInteger_leOctets : ∀ (k n : Nat), Ed25519.leInteger (Ed25519.leOctets n k) = n % 256 ^ k
  | 0, n => by simp [Ed25519.leOctets, Ed25519.leInteger, Nat.mod_one]
  | k + 1, n => by
    rw [leOctets_succ]
    show (UInt8.ofNat (n % 256)).toNat + 256 * Ed25519.leInteger (Ed25519.leOctets (n / 256) k) = _
    rw [leInteger_leOctets k, pow_succ', Nat.mod_mul]
    congr 1
    simp

theorem p_lt : Ed25519.curve.p < 2 ^ 255 := by
  rw [show Ed25519.curve.p = p from rfl]; unfold p; norm_num

theorem encode_length (P : Ed25519.Point) : (Ed25519.encodePoint P).length = Ed25519.octets := by
  simp [Ed25519.encodePoint, Ed25519.leOctets]

theorem encode_int (P : Ed25519.Point) :
    Ed25519.leInteger (Ed25519.encodePoint P) = P.y.val + P255 * (P.x.val % 2) := by
  have hyl : P.y.val < 2 ^ 255 := lt_trans P.y.isLt p_lt
  have hb : P.x.val % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
  have h2 : 2 ^ 255 * (P.x.val % 2) ≤ 2 ^ 255 * 1 := Nat.mul_le_mul_left _ hb
  have h3 : (256 : Nat) ^ Ed25519.octets = 2 ^ 255 + 2 ^ 255 := by unfold Ed25519.octets; norm_num
  have hlt : P.y.val + 2 ^ 255 * (P.x.val % 2) < 256 ^ Ed25519.octets := by omega
  rw [pow255_eq] at hlt
  unfold Ed25519.encodePoint
  rw [leInteger_leOctets]
  exact Nat.mod_eq_of_lt hlt

theorem ofNat_val (a : Ed25519.curve.F) : (Fp.ofNat a.val : Ed25519.F) = a := by
  cases a with
  | mk v hv =>
    show (⟨v % _, _⟩ : Ed25519.F) = ⟨v, hv⟩
    congr 1
    exact Nat.mod_eq_of_lt hv

/-- RFC 8032's decoding of a point's encoding returns the point, for every point on the curve. -/
theorem decode_encode (P : Ed25519.Point) (h : Ed25519.curve.onCurve P = true) :
    Ed25519.decodePointLenient? (Ed25519.encodePoint P) = some P := by
  have hP := (onCurve_iff P).mp h
  have hyl : P.y.val < 2 ^ 255 := lt_trans P.y.isLt p_lt
  have hx0 : (P.y.val + P255 * (P.x.val % 2)) / P255 = P.x.val % 2 := by
    rw [← pow255_eq, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hyl, Nat.zero_add]
  have hy0 : (P.y.val + P255 * (P.x.val % 2)) % P255 = P.y.val := by
    rw [← pow255_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hyl]
  unfold Ed25519.decodePointLenient?
  rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => e (encode_length P)))]
  dsimp only
  rw [encode_int, hx0, hy0, ofNat_val]
  obtain ⟨hnone, hsome⟩ := recoverX_spec P.y
  have hR : HasRoot (Ecc25519.toZ P.y) := hasRoot_of_onE hP
  generalize Ed25519.recoverX = R at hnone hsome ⊢
  rcases hr : R P.y with _ | x
  · exact absurd (hnone.mp hr) (not_not.mpr hR)
  · dsimp only
    congr 1
    obtain ⟨px, py⟩ := P
    show (⟨_, py⟩ : Ed25519.Point) = ⟨px, py⟩
    congr 1
    apply (zE_eq_iff _ _).mpr
    have hs : px.val % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
    have h1 := fix_toZ (hsome x hr) (px.val % 2) hs
    have hX := fix_eq (x_eq_root (x := Ecc25519.toZ px) (y := Ecc25519.toZ py) hP) (px.val % 2) hs
    have hpar : (Ecc25519.toZ px).val % 2 = px.val % 2 := congrArg (· % 2) (val_toZ px)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hpar)] at hX
    unfold fixX at h1
    exact h1.trans hX.symm

theorem mk_val (a : Ed25519.curve.F) (h : a.val < Ed25519.p) : (⟨a.val, h⟩ : Ed25519.F) = a := by
  cases a
  rfl

/-- RFC 8032's strict decoding of a point's encoding returns the point, for every point on the
curve: the encoding's `y` is below `p`, and its sign bit is 0 when `x = 0`. -/
theorem decode_encode_strict (P : Ed25519.Point) (h : Ed25519.curve.onCurve P = true) :
    Ed25519.decodePoint? (Ed25519.encodePoint P) = some P := by
  have hP := (onCurve_iff P).mp h
  have hyl : P.y.val < 2 ^ 255 := lt_trans P.y.isLt p_lt
  have hx0 : (P.y.val + P255 * (P.x.val % 2)) / P255 = P.x.val % 2 := by
    rw [← pow255_eq, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hyl, Nat.zero_add]
  have hy0 : (P.y.val + P255 * (P.x.val % 2)) % P255 = P.y.val := by
    rw [← pow255_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hyl]
  unfold Ed25519.decodePoint?
  rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => e (encode_length P)))]
  dsimp only
  simp only [encode_int, hx0, hy0]
  rw [dite_eq_left_of_eq_true (eq_true (show P.y.val < Ed25519.p from P.y.isLt))]
  rw [mk_val]
  obtain ⟨hnone, hsome⟩ := recoverX_spec P.y
  have hR : HasRoot (Ecc25519.toZ P.y) := hasRoot_of_onE hP
  generalize Ed25519.recoverX = R at hnone hsome ⊢
  rcases hr : R P.y with _ | x
  · exact absurd (hnone.mp hr) (not_not.mpr hR)
  · dsimp only
    obtain ⟨px, py⟩ := P
    have hs : px.val % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
    have hpm := hsome x hr
    have hroot := x_eq_root (x := Ecc25519.toZ px) (y := Ecc25519.toZ py) hP
    have hnz : ¬ (x.val = 0 ∧ px.val % 2 = 1) := by
      rintro ⟨h0, h1⟩
      have hr0 := (root_zero hpm).mp h0
      have hpx : Ecc25519.toZ px = 0 := by rcases hroot with e | e <;> rw [e, hr0]; simp
      have hv := val_toZ px
      rw [hpx, ZMod.val_zero] at hv
      omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnz)]
    congr 1
    show (⟨_, py⟩ : Ed25519.Point) = ⟨px, py⟩
    congr 1
    apply (zE_eq_iff _ _).mpr
    have h1 := fix_toZ hpm (px.val % 2) hs
    have hX := fix_eq hroot (px.val % 2) hs
    have hpar : (Ecc25519.toZ px).val % 2 = px.val % 2 := congrArg (· % 2) (val_toZ px)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hpar)] at hX
    unfold fixX at h1
    exact h1.trans hX.symm

end ed25519
