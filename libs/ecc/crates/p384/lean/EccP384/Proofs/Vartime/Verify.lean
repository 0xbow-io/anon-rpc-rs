/-
`src/vartime/mul.rs` and `src/vartime/mod.rs`: the variable-time double-scalar multiplication
`u1 G + u2 Q` and ECDSA verification against the specification (`Ecc.Spec.Ecdsa.verifyDigest`,
FIPS 186-5 §6.4.2), the theorem `verify_prehash_spec` proves for the constant-time verifier.
-/
import EccP384.Proofs.Vartime.Naf
import EccP384.Proofs.Verify
import EccP384.Proofs.MulBase

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccP384.Group EccP384.Curve

namespace ecc_p384.vartime

open ecc_p384.vartime.base ecc_p384.vartime.point

set_option exponentiation.threshold 1024

/-! ## Table lookups -/

/-- `index_of` halves a positive digit: entry `k` of a table holds `(2k + 1)` times its point. -/
theorem index_of_spec (m : Std.I8) (h0 : 0 < m.val) :
    mul.index_of m ⦃ i => i.val = m.val.toNat / 2 ⦄ := by
  unfold mul.index_of
  have hm := m.hmax
  step with IScalar.hcast_inBounds_spec .Usize m ⟨by omega, by scalar_tac⟩ as ⟨u, hu⟩
  step as ⟨i, hi, _⟩
  case hy => rcases System.Platform.numBits_eq with h | h <;> simp [h]
  rw [hi, Nat.shiftRight_eq_div_pow]
  simp only [pow_one]
  omega

/-- An odd digit's magnitude reads the entry standing for its multiple. -/
theorem odd_entry {d : Int} {B : Nat} (hd : d % 2 = 1) (h0 : 0 < d) (hw : d < 2 * B) :
    d.toNat / 2 < B ∧ ((2 * (d.toNat / 2) + 1 : Nat) : Int) = d := by
  constructor <;> omega

/-- `add_q` adds `d Q` for an odd digit `|d| < 16`. -/
theorem add_q_spec {acc : point.Jacobian} {a : E} (hacc : JE acc a)
    {table : Array point.Jacobian 8#usize} {eQ : E}
    (ht : ∀ k < 8, ∃ x, table.val[k]? = some x ∧ JE x ((2 * k + 1) • eQ))
    (digit : Std.I8) (hodd : digit.val % 2 = 1) (hlo : -16 < digit.val) (hhi : digit.val < 16) :
    mul.add_q acc table digit ⦃ r => JE r (a + digit.val • eQ) ⦄ := by
  unfold mul.add_q
  split
  · rename_i hpos
    have hp : 0 < digit.val := by scalar_tac
    obtain ⟨hk, hkd⟩ := odd_entry (B := 8) hodd hp (by omega)
    step with index_of_spec digit hp as ⟨i, hi⟩
    obtain ⟨x, hx, hxe⟩ := ht _ hk
    step as ⟨j, hj⟩
    have hjx : j = x := by rw [hj]; simp only [hi]; exact get_of_some hx
    subst hjx
    apply spec_mono (JE.add hacc hxe)
    intro r hr
    rwa [← natCast_zsmul, hkd] at hr
  · rename_i hneg
    have hn : digit.val < 0 := by
      have : digit.val ≤ 0 := by scalar_tac
      omega
    step as ⟨m, hm⟩
    have hmp : 0 < m.val := by omega
    obtain ⟨hk, hkd⟩ := odd_entry (B := 8) (d := m.val) (by omega) hmp (by omega)
    step with index_of_spec m hmp as ⟨i, hi⟩
    obtain ⟨x, hx, hxe⟩ := ht _ hk
    step as ⟨j, hj⟩
    have hjx : j = x := by rw [hj]; simp only [hi]; exact get_of_some hx
    subst hjx
    step with JE.neg hxe as ⟨j1, hj1⟩
    apply spec_mono (JE.add hacc hj1)
    intro r hr
    rwa [← natCast_zsmul, hkd, hm, ← neg_zsmul, neg_neg] at hr

/-- `add_g` adds `d G` for an odd digit `|d| < 64`. -/
theorem add_g_spec {acc : point.Jacobian} {a : E} (hacc : JE acc a)
    (digit : Std.I8) (hodd : digit.val % 2 = 1) (hlo : -64 < digit.val) (hhi : digit.val < 64) :
    mul.add_g acc digit ⦃ r => JE r (a + digit.val • ι P384.curve.g) ⦄ := by
  unfold mul.add_g
  split
  · rename_i hpos
    have hp : 0 < digit.val := by scalar_tac
    obtain ⟨hk, hkd⟩ := odd_entry (B := 32) hodd hp (by omega)
    step with g_odd_spec as ⟨t, ht⟩
    step with index_of_spec digit hp as ⟨i, hi⟩
    obtain ⟨x, hx, hxe⟩ := ht _ (Nat.zero_le _) hk
    step as ⟨q, hq⟩
    have hqx : q = x := by rw [hq]; simp only [hi]; exact get_of_some hx
    subst hqx
    apply spec_mono (JE.add_affine hacc hxe)
    intro r hr
    rwa [← natCast_zsmul, hkd] at hr
  · rename_i hneg
    have hn : digit.val < 0 := by
      have : digit.val ≤ 0 := by scalar_tac
      omega
    step with g_odd_spec as ⟨t, ht⟩
    step as ⟨m, hm⟩
    have hmp : 0 < m.val := by omega
    obtain ⟨hk, hkd⟩ := odd_entry (B := 32) (d := m.val) (by omega) hmp (by omega)
    step with index_of_spec m hmp as ⟨i, hi⟩
    obtain ⟨x, hx, hxe⟩ := ht _ (Nat.zero_le _) hk
    step as ⟨q, hq⟩
    have hqx : q = x := by rw [hq]; simp only [hi]; exact get_of_some hx
    subst hqx
    step with AE.neg hxe as ⟨q1, hq1⟩
    apply spec_mono (JE.add_affine hacc hq1)
    intro r hr
    rwa [← natCast_zsmul, hkd, hm, ← neg_zsmul, neg_neg] at hr

/-! ## The double-scalar multiplication -/

/-- The digits from `at` up, as an integer: `Σ_{i ≥ at} dᵢ 2^(i − at)`. -/
def tail (d : Array Std.I8 385#usize) (at' : Nat) : Int :=
  ∑ i ∈ Finset.range (385 - at'), dig d (at' + i) * 2 ^ i

theorem tail_zero (d : Array Std.I8 385#usize) : tail d 0 = digSum d := by
  simp [tail, digSum]

theorem tail_end (d : Array Std.I8 385#usize) : tail d 385 = 0 := by
  simp [tail]

theorem tail_step (d : Array Std.I8 385#usize) (k : Nat) (hk : k < 385) :
    tail d k = dig d k + 2 * tail d (k + 1) := by
  unfold tail
  rw [show 385 - k = (385 - (k + 1)) + 1 by omega, Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.add_zero, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show k + (i + 1) = k + 1 + i by omega, pow_succ]
  ring

/-- A digit of a width-`w` form, read from the array, is that form's digit. -/
theorem dig_index (d : Array Std.I8 385#usize) (at' : Std.Usize) (h : at'.val < 385) (x : Std.I8)
    (hx : x = d.val[at'.val]'(by simp; omega)) : x.val = dig d at'.val := by
  rw [hx, dig, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
  rfl

theorem double_mul_loop_spec (gd qd : Array Std.I8 385#usize) (hg : DigOk gd 7) (hq : DigOk qd 5)
    (table : Array point.Jacobian 8#usize) (eQ : E)
    (ht : ∀ k < 8, ∃ x, table.val[k]? = some x ∧ JE x ((2 * k + 1) • eQ))
    (acc : point.Jacobian) (pos : Std.Usize) (hpos : pos.val ≤ 385)
    (hacc : JE acc (tail gd pos.val • ι P384.curve.g + tail qd pos.val • eQ)) :
    mul.double_mul_loop gd qd table acc pos ⦃ r =>
      JE r (digSum gd • ι P384.curve.g + digSum qd • eQ) ⦄ := by
  unfold mul.double_mul_loop
  apply loop.spec_decr_nat (fun (s : point.Jacobian × Std.Usize) => s.2.val)
    (fun s => s.2.val ≤ 385 ∧
      JE s.1 (tail gd s.2.val • ι P384.curve.g + tail qd s.2.val • eQ))
  · rintro ⟨a, p⟩ ⟨hp, ha⟩
    simp only at hp ha ⊢
    unfold mul.double_mul_loop.body
    split
    · step as ⟨p1, hp1⟩
      have hp1' : p1.val + 1 = p.val := by scalar_tac
      have hp385 : p1.val < 385 := by omega
      set e := tail gd p.val • ι P384.curve.g + tail qd p.val • eQ with he
      -- doubling, skipped at the identity
      step with JE.is_identity ha as ⟨b, hb⟩
      apply spec_bind (Pₘ := fun a1 => JE a1 (e + e))
      · split
        · rename_i hb1
          have h0 : e = 0 := by rw [he]; exact hb.mp hb1
          rw [WP.spec_ok, h0, add_zero]
          rw [h0] at ha
          exact ha
        · exact JE.double ha
      intro a1 ha1
      step as ⟨xq, hxq⟩
      have hxq' := dig_index qd p1 hp385 xq hxq
      apply spec_bind (Pₘ := fun a2 => JE a2 (e + e + dig qd p1.val • eQ))
      · split
        · rename_i hz
          have hz' : dig qd p1.val ≠ 0 := by
            have hne : xq ≠ 0#i8 := by simpa using hz
            rw [← hxq']; intro h; exact hne (IScalar.eq_of_val_eq (by rw [h]; rfl))
          obtain ⟨hodd, hlo, hhi⟩ := hq _ hz'
          rw [← hxq'] at hodd hlo hhi ⊢
          exact add_q_spec ha1 ht xq hodd (by simpa using hlo) (by simpa using hhi)
        · rename_i hz
          have hz' : dig qd p1.val = 0 := by
            rw [← hxq']; simpa using hz
          rw [WP.spec_ok, hz', zero_zsmul, add_zero]
          exact ha1
      intro a2 ha2
      step as ⟨xg, hxg⟩
      have hxg' := dig_index gd p1 hp385 xg hxg
      have hnew : e + e + dig qd p1.val • eQ + dig gd p1.val • ι P384.curve.g =
          tail gd p1.val • ι P384.curve.g + tail qd p1.val • eQ := by
        rw [tail_step gd p1.val hp385, tail_step qd p1.val hp385, hp1', he]
        simp only [two_mul, add_zsmul]
        abel
      split
      · rename_i hz
        have hz' : dig gd p1.val ≠ 0 := by
          have hne : xg ≠ 0#i8 := by simpa using hz
          rw [← hxg']; intro h; exact hne (IScalar.eq_of_val_eq (by rw [h]; rfl))
        obtain ⟨hodd, hlo, hhi⟩ := hg _ hz'
        rw [← hxg'] at hodd hlo hhi
        step with add_g_spec ha2 xg hodd (by simpa using hlo) (by simpa using hhi) as ⟨a3, ha3⟩
        rw [hxg', hnew] at ha3
        exact ⟨by omega, ha3, by omega⟩
      · rename_i hz
        have hz' : dig gd p1.val = 0 := by
          rw [← hxg']; simpa using hz
        rw [WP.spec_ok]
        rw [← add_zero (e + e + _), ← zero_zsmul (ι P384.curve.g), ← hz', hnew] at ha2
        exact ⟨show p1.val ≤ 385 by omega, ha2, show p1.val < p.val by omega⟩
    · rw [WP.spec_ok]
      have : p.val = 0 := by scalar_tac
      rw [this, tail_zero, tail_zero] at ha
      exact ha
  · exact ⟨hpos, hacc⟩

/-- **`double_mul` is `u1 G + u2 Q`** for a key `Q` on the curve. -/
theorem double_mul_spec (u1 u2 : Array Std.U64 6#usize) (q : sec1.AffinePoint)
    (Q : Point P384.curve.F) (hq : AffRepr q Q) (hQ : OnC Q) :
    mul.double_mul u1 u2 q ⦃ r => JE r
      ((_root_.ecc_field.val u1 : Int) • ι P384.curve.g +
        (_root_.ecc_field.val u2 : Int) • ι Q) ⦄ := by
  cases Q with
  | infinity => exact absurd hq (by simp [AffRepr])
  | affine qx qy =>
  obtain ⟨hx, hy⟩ := hq
  obtain ⟨cx, ex⟩ := of_repr hx
  obtain ⟨cy, ey⟩ := of_repr hy
  have hae : AE ({ x := q.x, y := q.y } : point.Affine) (ι (.affine qx qy)) :=
    ae_of_coords cx cy ex ey hQ
  unfold mul.double_mul
  rw [show table.G_WIDTH = 7#u32 by unfold table.G_WIDTH; rfl,
    show mul.Q_WIDTH = 5#u32 by unfold mul.Q_WIDTH; rfl]
  step with naf_spec u1 7#u32 (by simp) (by simp) as ⟨gd, hgs, hgo⟩
  step with naf_spec u2 5#u32 (by simp) (by simp) as ⟨qd, hqs, hqo⟩
  step with q_odd_spec _ _ hae as ⟨t, ht⟩
  step with JE.identity as ⟨acc, hacc⟩
  rw [digits_eq, bind_ok]
  apply spec_mono (double_mul_loop_spec gd qd (by simpa using hgo) (by simpa using hqo) t _ ht
    acc 385#usize (by simp) (by
      rw [show (385#usize : Std.Usize).val = 385 by rfl, tail_end, tail_end, zero_zsmul,
        zero_zsmul, add_zero]
      exact hacc))
  intro r hr
  rwa [hgs, hqs] at hr

/-! ## The x-coordinate check -/

theorem from_bool_val (c : Bool) : (core.convert.num.FromU64Bool.from c).val = c.toNat := by
  cases c <;> rfl

/-- The `x_matches` loop: `r + n` over six limbs, with the carry out. -/
theorem x_matches_loop_spec (r n : Array Std.U64 6#usize) :
    mul.x_matches_loop r n (Array.repeat 6#usize 0#u64) false 0#usize ⦃ res =>
      _root_.ecc_field.val res.1 + 2 ^ 384 * res.2.toNat =
        _root_.ecc_field.val r + _root_.ecc_field.val n ⦄ := by
  unfold mul.x_matches_loop
  apply loop.spec_decr_nat
    (fun (s : Array Std.U64 6#usize × Bool × Std.Usize) => 6 - s.2.2.val)
    (fun s => s.2.2.val ≤ 6 ∧
      _root_.ecc_field.limbSum s.1.val s.2.2.val + 2 ^ (64 * s.2.2.val) * s.2.1.toNat =
        _root_.ecc_field.limbSum r.val s.2.2.val + _root_.ecc_field.limbSum n.val s.2.2.val)
  · rintro ⟨sum, c, i⟩ ⟨hi, hs⟩
    simp only at hi hs ⊢
    unfold mul.x_matches_loop.body
    rw [_root_.ecc_p384.limbs_eq]
    split
    · have hi4 : i.val < 6 := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨s0, c1, hs0⟩
      step with (show lift (core.convert.num.FromU64Bool.from c) ⦃ x => x.val = c.toNat ⦄ by
        simp only [lift, WP.spec_ok]; exact from_bool_val c) as ⟨i3, hi3⟩
      step as ⟨s1, c2, hs1⟩
      step as ⟨a, ha⟩
      step as ⟨i4, hi4'⟩
      have hsz : U64.size = 2 ^ 64 := _root_.ecc_field.u64_size_eq
      have hm : UScalar.max UScalarTy.U64 = 2 ^ 64 - 1 := by scalar_tac
      have := _root_.ecc_field.u64_lt i1; have := _root_.ecc_field.u64_lt i2
      have := _root_.ecc_field.u64_lt s0; have := _root_.ecc_field.u64_lt s1
      have hc3 : i3.val ≤ 1 := by rw [hi3]; exact Bool.toNat_le c
      rw [hm, hsz] at hs0 hs1
      have key : s1.val + 2 ^ 64 * (c1 || c2).toNat = i1.val + i2.val + c.toNat := by
        rw [← hi3]
        split_ifs at hs0 hs1 <;> obtain ⟨e1, rfl⟩ := hs0 <;> obtain ⟨e2, rfl⟩ := hs1 <;> simp <;>
          omega
      have hiv : i4.val = i.val + 1 := by scalar_tac
      refine ⟨by omega, ?_, by omega⟩
      have hr : (r.val.getD i.val 0#u64).val = i1.val := by
        rw [hi1, _root_.ecc_field.getElem_eq_getD]
      have hn : (n.val.getD i.val 0#u64).val = i2.val := by
        rw [hi2, _root_.ecc_field.getElem_eq_getD]
      have hsum : (a.val.getD i.val 0#u64).val = s1.val := by
        rw [ha, Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp; omega)]
        rfl
      rw [hiv, _root_.ecc_field.limbSum_succ, _root_.ecc_field.limbSum_succ,
        _root_.ecc_field.limbSum_succ, hr, hn, hsum, ha, Array.set_val_eq,
        _root_.ecc_field.limbSum_set_lt _ _ _ _ le_rfl, mul_add, pow_add]
      zify at hs key ⊢
      linear_combination hs + (2 : Int) ^ (64 * i.val) * key
    · rw [WP.spec_ok]
      have : i.val = 6 := by scalar_tac
      rw [this] at hs
      exact hs
  · simp [_root_.ecc_field.limbSum_zero]

theorem n_lt_p : P384.n < P384.p := by decide
theorem p_lt_two_n : P384.p < 2 * P384.n := by decide
theorem p_lt_384 : P384.p < 2 ^ 384 := by decide

/-- The Jacobian point standing for `ι R` stands for `R` itself. -/
theorem jrep_of_je {pt : point.Jacobian} {R : Point P384.curve.F} (hR : OnC R)
    (h : JE pt (ι R)) : JRep pt (mapP R) := by
  obtain ⟨P, hj, hP, hPe⟩ := h
  have hR' : OnK bZ (mapP R) := (onCurve_iff R).mp hR
  have : P = mapP R := toW_injective bZ no_root two_ne_zero' hP hR' hPe
  rwa [this] at hj

theorem xval_lt (x : P384.curve.F) : x.val < P384.p := x.isLt

/-- `x_is` against an element standing for `v < p`: whether `R` is affine with `x = v`. -/
theorem x_is_at {pt : point.Jacobian} {R : Point P384.curve.F} (hR : OnC R) (h : JE pt (ι R))
    (a : FeB) (ha : Canon a) (v : Nat) (hv : v < P384.p) (ea : fe a = (v : Z)) :
    point.Jacobian.x_is pt a ⦃ b => (b = true ↔ ∃ x y, R = .affine x y ∧ x.val = v) ⦄ := by
  apply spec_mono (x_is_spec pt _ (jrep_of_je hR h) a ha)
  intro b hb
  rw [hb, ea]
  cases R with
  | infinity => simp [mapP]
  | affine x y =>
    simp only [mapP, Point.affine.injEq]
    constructor
    · rintro ⟨y', hx, -⟩
      exact ⟨x, y, ⟨rfl, rfl⟩, eq_of_natCast (xval_lt x) hv hx⟩
    · rintro ⟨x', y', ⟨rfl, rfl⟩, hx⟩
      exact ⟨_, show EccP384.Curve.toZ x = (v : Z) by rw [EccP384.Curve.toZ, hx], rfl⟩

/-- No `x` coordinate reaches `p`. -/
theorem no_x_above (R : Point P384.curve.F) {m : Nat} (hm : P384.p ≤ m) :
    ¬ ∃ x y, R = .affine x y ∧ x.val = m := by
  rintro ⟨x, y, -, hx⟩
  have := xval_lt x
  omega

/-- `x_is_value`: whether `R` is affine with `x` the value of the limbs `v`, `false` for limbs at
or above `p`. -/
theorem x_is_value_spec {pt : point.Jacobian} {R : Point P384.curve.F} (hR : OnC R)
    (h : JE pt (ι R)) (v : Array Std.U64 6#usize) :
    mul.x_is_value pt v ⦃ b =>
      (b = true ↔ ∃ x y, R = .affine x y ∧ x.val = _root_.ecc_field.val v) ⦄ := by
  unfold mul.x_is_value
  step with from_canonical_fe v as ⟨el, below, hbelow, hel⟩
  step with _root_.ecc_p384.to_bool_spec' below as ⟨b, hb⟩
  split
  · rename_i hb1
    have hlt : _root_.ecc_field.val v < P384.p := hbelow.mp (by simpa [hb] using hb1)
    obtain ⟨cel, eel⟩ := hel hlt
    exact x_is_at hR h el cel _ hlt eel
  · rename_i hb1
    have hge : ¬ _root_.ecc_field.val v < P384.p := fun hlt =>
      hb1 (by rw [hb]; simpa using hbelow.mpr hlt)
    rw [WP.spec_ok]
    simp only [Bool.false_eq_true, false_iff]
    exact no_x_above R (by omega)

/-- `x mod n = r` for `x < p < 2n` and `r < n`: `x` is `r` or `r + n`. -/
theorem mod_n_iff {x r : Nat} (hx : x < P384.p) (hr : r < P384.n) :
    x % P384.n = r ↔ x = r ∨ x = r + P384.n := by
  have h2 := p_lt_two_n
  by_cases hxn : x < P384.n
  · rw [Nat.mod_eq_of_lt hxn]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- The match as `x = r` or `x = r + n`. -/
theorem match_iff (R : Point P384.curve.F) {r : Nat} (hr : r < P384.n) :
    (∃ x y, R = .affine x y ∧ x.val % P384.n = r) ↔
      (∃ x y, R = .affine x y ∧ x.val = r) ∨ (∃ x y, R = .affine x y ∧ x.val = r + P384.n) := by
  constructor
  · rintro ⟨x, y, hxy, hx⟩
    rcases (mod_n_iff (xval_lt x) hr).mp hx with h1 | h1
    · exact .inl ⟨x, y, hxy, h1⟩
    · exact .inr ⟨x, y, hxy, h1⟩
  · rintro (⟨x, y, hxy, hx⟩ | ⟨x, y, hxy, hx⟩)
    · exact ⟨x, y, hxy, (mod_n_iff (xval_lt x) hr).mpr (.inl hx)⟩
    · exact ⟨x, y, hxy, (mod_n_iff (xval_lt x) hr).mpr (.inr hx)⟩

/-- **`x_matches` checks `x(R) mod n = r`**, `false` at the point at infinity. -/
theorem x_matches_spec (pt : point.Jacobian) (R : Point P384.curve.F) (hR : OnC R)
    (h : JE pt (ι R)) (r : Array Std.U64 6#usize) (hr : _root_.ecc_field.val r < P384.n) :
    mul.x_matches pt r ⦃ b =>
      (b = true ↔ ∃ x y, R = .affine x y ∧ x.val % P384.n = _root_.ecc_field.val r) ⦄ := by
  have hnp := n_lt_p
  have hp384 := p_lt_384
  rw [match_iff R hr]
  unfold mul.x_matches
  step with x_is_value_spec hR h r as ⟨b, hb⟩
  split
  · rename_i hb1
    rw [WP.spec_ok]
    simp only [true_iff]
    exact .inl (hb.mp hb1)
  · rename_i hb1
    have hno : ¬ ∃ x y, R = .affine x y ∧ x.val = _root_.ecc_field.val r :=
      fun h => hb1 (hb.mpr h)
    unfold field.order
    rw [bind_ok]
    step with x_matches_loop_spec r field.N as ⟨sum, carry, hsum⟩
    rw [_root_.ecc_p384.val_N] at hsum
    split
    · rename_i hc
      have hc1 : carry.toNat = 1 := by rw [hc]; rfl
      rw [hc1] at hsum
      rw [WP.spec_ok]
      simp only [Bool.false_eq_true, false_iff, not_or]
      exact ⟨hno, no_x_above R (by omega)⟩
    · rename_i hc
      have hc0 : carry.toNat = 0 := by simp at hc; rw [hc]; rfl
      rw [hc0, Nat.mul_zero, Nat.add_zero] at hsum
      apply spec_mono (x_is_value_spec hR h sum)
      intro b2 hb2
      rw [hb2, hsum]
      constructor
      · exact .inr
      · rintro (h1 | h1)
        · exact absurd h1 hno
        · exact h1

/-! ## Verification -/

/-- **The variable-time `verify_prehash` returns the specification's verdict** (FIPS 186-5
§6.4.2) for every key on the curve, every digest and every signature: the theorem
`ecc_p384.verify_prehash_spec` proves for the constant-time verifier. -/
theorem verify_prehash_spec (key : ecdh.PublicKey) (digest : Slice Std.U8)
    (sig : ecdsa.Signature) (Q : Point P384.curve.F) (σ : Ecdsa.Signature)
    (hkey : AffRepr key.point Q) (hQ : OnC Q) (hsig : SigOf sig σ) :
    vartime.verify_prehash key digest sig ⦃ r => r =
      if Ecdsa.verifyDigest P384.curve Q (_root_.ecc_field.toBytes digest) σ
        then .Ok () else .Err Error.VerificationFailed ⦄ := by
  obtain ⟨r, s, hr, hs, hr0, hs0, rfl⟩ := hsig
  unfold vartime.verify_prehash ecdsa.Signature.impl.s ecdsa.Signature.impl.r
    ecdh.PublicKey.impl.point
  simp only [bind_ok]
  set e := Ecdsa.bitsToInt P384.curve.n (_root_.ecc_field.toBytes digest) with he
  step with invertS sig.s s hs as ⟨s_inv, hsi⟩
  step with digest_scalar_spec digest as ⟨f, hf⟩
  step with mulS f s_inv _ _ hf hsi as ⟨u1, hu1⟩
  step with mulS sig.r s_inv _ _ hr hsi as ⟨u2, hu2⟩
  step with to_canonicalS u1 _ hu1 as ⟨a, ha⟩
  step with to_canonicalS u2 _ hu2 as ⟨a1, ha1⟩
  step with double_mul_spec a a1 key.point Q hkey hQ as ⟨sum, hsum⟩
  step with to_canonicalS sig.r r hr as ⟨a2, ha2⟩
  have hu : (Fp.ofNat e * Fp.inv s : P384.Fn).val = e * Ecdsa.invMod P384.n s.val % P384.n := by
    rw [invMod_val]
    show (e % P384.n) * (Fp.inv s).val % P384.n = _
    rw [Nat.mod_mul_mod]
  have hv : (r * Fp.inv s : P384.Fn).val = r.val * Ecdsa.invMod P384.n s.val % P384.n := by
    rw [invMod_val]; rfl
  rw [hu] at ha
  rw [hv] at ha1
  have hin : ¬ (r.val = 0 ∨ r.val ≥ P384.n ∨ s.val = 0 ∨ s.val ≥ P384.n) := by
    have := val_ne_zero.mp hr0
    have := val_ne_zero.mp hs0
    have := r.isLt
    have := s.isLt
    omega
  generalize hR : P384.curve.add
    (P384.curve.smul (e * Ecdsa.invMod P384.n s.val % P384.n) P384.curve.g)
    (P384.curve.smul (r.val * Ecdsa.invMod P384.n s.val % P384.n) Q) = R
  have hRon : OnC R := by
    rw [← hR]; exact onCurve_add (onC_smul onC_g _) (onC_smul hQ _)
  have hRe : ι R = (_root_.ecc_field.val a : Int) • ι P384.curve.g +
      (_root_.ecc_field.val a1 : Int) • ι Q := by
    rw [← hR, ι_add (onC_smul onC_g _) (onC_smul hQ _), ι_smul onC_g, ι_smul hQ, ha, ha1,
      natCast_zsmul, natCast_zsmul]
  rw [← hRe] at hsum
  have hspec : Ecdsa.verifyDigest P384.curve Q (_root_.ecc_field.toBytes digest)
      ⟨r.val, s.val⟩ =
      match R with
      | .infinity => false
      | .affine xR _ => r.val == xR.toInteger % P384.n := by
    unfold Ecdsa.verifyDigest
    dsimp only
    rw [ite_eq_right (show ¬ (r.val = 0 ∨ r.val ≥ P384.curve.n ∨ s.val = 0 ∨ s.val ≥ P384.curve.n)
      from hin)]
    have hR' : P384.curve.add
      (P384.curve.smul (Ecdsa.bitsToInt P384.curve.n (_root_.ecc_field.toBytes digest) *
        Ecdsa.invMod P384.curve.n s.val % P384.curve.n) P384.curve.g)
      (P384.curve.smul (r.val * Ecdsa.invMod P384.curve.n s.val % P384.curve.n) Q) = R := hR
    rw [hR']
    cases R <;> rfl
  step with x_matches_spec sum R hRon hsum a2 (by rw [ha2]; exact r.isLt) as ⟨b, hb⟩
  rw [ha2] at hb
  have hverdict : Ecdsa.verifyDigest P384.curve Q (_root_.ecc_field.toBytes digest)
      ⟨r.val, s.val⟩ = b := by
    rw [hspec]
    cases R with
    | infinity =>
      cases b
      · rfl
      · obtain ⟨x, y, hxy, -⟩ := hb.mp rfl; cases hxy
    | affine xR yR =>
      show (r.val == xR.val % P384.n) = b
      cases b
      · rw [beq_eq_false_iff_ne]
        intro h
        exact absurd (hb.mpr ⟨xR, yR, rfl, h.symm⟩) (by simp)
      · obtain ⟨x, y, hxy, hx⟩ := hb.mp rfl
        cases hxy
        exact beq_iff_eq.mpr hx.symm
  rw [hverdict]
  split <;> rename_i hbv <;> simp

end ecc_p384.vartime
