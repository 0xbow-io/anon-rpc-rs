/-
`src/hybrid.rs`'s `exp_batch` returns, for each element, what `exp` returns for it. Both compute
the same products; `exp_batch` then converts them to affine coordinates together with
`src/point.rs`'s `batch_to_affine`, Montgomery's trick: it inverts the product of every `z` once
and peels one inverse off at a time. The identity's `z` is zero, so the code puts one in its
place, which keeps the product invertible, and masks that point's coordinates.
-/
import EccP384.Proofs.Hybrid

open Aeneas Aeneas.Std Result WP
open Ecc.Spec
open EccP384.Curve

namespace ecc_p384

/-! ## `batch_to_affine` -/

/-- A base-field element standing for `v` in `ZMod p`. -/
def ReprZ (x : FeB) (v : Z) : Prop := ∃ a : P384.Fp, ReprB x a ∧ toZ a = v

theorem mulZ {x y : FeB} {v w : Z} (hx : ReprZ x v) (hy : ReprZ y w) :
    field.mul x y ⦃ r => ReprZ r (v * w) ⦄ := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact spec_mono (mul_spec x y a b ha hb) fun r hr => ⟨_, hr, EccP384.Curve.toZ_mul a b⟩

theorem invertZ {x : FeB} {v : Z} (hx : ReprZ x v) :
    ecc_field.element.Fe.invert field.BaseField.Insts.Ecc_fieldElementFieldParams6 x
      ⦃ r => ReprZ r v⁻¹ ⦄ := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact spec_mono (fe_invert_spec x a ha) fun r hr => ⟨_, hr, EccP384.Curve.toZ_inv a⟩

/-- What `to_affine` and `batch_to_affine` return for the point `P`. -/
def AffOut (t : FeB × FeB × _root_.ct_choice.choice.Choice) : Point P384.curve.F → Prop
  | .infinity => t.2.2.val ≠ 0
  | .affine x y => t.2.2.val = 0 ∧ ReprB t.1 x ∧ ReprB t.2.1 y

/-- The value `v` that `batch_z` takes for the point `p`, standing for `P`: nonzero, and `p`'s `z`
unless `P` is the identity. -/
def ZOk (p : point.ProjectivePoint) (P : Point P384.curve.F) (v : Z) : Prop :=
  v ≠ 0 ∧ ∃ e, ReprP p e ∧ ProjOk e.1 e.2.1 e.2.2 P ∧ (P ≠ .infinity → v = toZ e.2.2)

theorem toZ_one' : toZ (1 : P384.curve.F) = 1 := by
  show toZ (Fp.ofNat 1 : P384.curve.F) = 1
  rw [toZ_ofNat, Nat.cast_one]

theorem batch_z_spec {p : point.ProjectivePoint} {P : Point P384.curve.F} (hp : PointRepr p P) :
    point.batch_z p ⦃ r => ∃ v, ZOk p P v ∧ ReprZ r v ⦄ := by
  have hid := is_identity_spec hp
  obtain ⟨e, he, hok⟩ := hp
  unfold point.batch_z point.ONE
  step with oneB as ⟨o, ho⟩
  apply spec_bind hid
  rintro c ⟨hcm, hc⟩
  apply spec_mono (selectB p.z o e.2.2 1 he.2.2 ho c hcm)
  intro r hr
  by_cases h0 : c.val = 0
  · rw [ite_eq_left h0] at hr
    have hP : P ≠ .infinity := fun h => (hc.mpr h) h0
    refine ⟨toZ e.2.2, ⟨?_, e, he, hok, fun _ => rfl⟩, e.2.2, hr, rfl⟩
    cases P with
    | infinity => exact absurd rfl hP
    | affine x y => exact hok.1
  · rw [ite_eq_right h0] at hr
    exact ⟨1, ⟨one_ne_zero, e, he, hok, fun h => absurd (hc.mp h0) h⟩, 1, hr, toZ_one'⟩

theorem batch_affine_spec {p : point.ProjectivePoint} {P : Point P384.curve.F} {v : Z}
    (hz : ZOk p P v) {zi : FeB} (hzi : ReprZ zi v⁻¹) :
    point.batch_affine p zi ⦃ t => AffOut t P ⦄ := by
  obtain ⟨hv0, e, he, hok, hv⟩ := hz
  obtain ⟨i, hi, hiv⟩ := hzi
  have hid := is_identity_spec ⟨e, he, hok⟩
  unfold point.batch_affine point.ZERO
  apply spec_bind hid
  rintro c ⟨hcm, hc⟩
  step with mul_spec _ _ _ _ he.1 hi as ⟨f, hf⟩
  step with zeroB as ⟨z0, hz0⟩
  step with selectB f z0 _ _ hf hz0 c hcm as ⟨f2, hf2⟩
  step with mul_spec _ _ _ _ he.2.1 hi as ⟨f3, hf3⟩
  step with selectB f3 z0 _ _ hf3 hz0 c hcm as ⟨f4, hf4⟩
  cases P with
  | infinity => exact hc.mpr rfl
  | affine x y =>
    have h0 : c.val = 0 := by
      by_contra h
      cases hc.mp h
    rw [ite_eq_left h0] at hf2 hf4
    have hv' := hv (by intro h; cases h)
    obtain ⟨hz, hX, hY⟩ := hok
    refine ⟨h0, ?_, ?_⟩
    · have : (e.1 * i : P384.Fp) = x := by
        apply toZ_injective
        erw [EccP384.Curve.toZ_mul, hiv, hv', hX, mul_assoc, mul_inv_cancel₀ hz, mul_one]
      rw [← this]; exact hf2
    · have : (e.2.1 * i : P384.Fp) = y := by
        apply toZ_injective
        erw [EccP384.Curve.toZ_mul, hiv, hv', hY, mul_assoc, mul_inv_cancel₀ hz, mul_one]
      rw [← this]; exact hf4

/-- The product of the first `n` values. -/
def prodTo (v : Nat → Z) : Nat → Z
  | 0 => 1
  | n + 1 => prodTo v n * v n

theorem prodTo_ne_zero (v : Nat → Z) (n : Nat) (h : ∀ j < n, v j ≠ 0) : prodTo v n ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih =>
    exact mul_ne_zero (ih fun j hj => h j (by omega)) (h n (by omega))

theorem prodTo_congr (v w : Nat → Z) (n : Nat) (h : ∀ j < n, v j = w j) :
    prodTo v n = prodTo w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prodTo, prodTo, ih fun j hj => h j (by omega), h n (by omega)]

/-- Entry `j` of an array holds. -/
def At {α : Type} {M : Std.Usize} (a : Array α M) (j : Nat) (Q : α → Prop) : Prop :=
  ∃ x, a.val[j]? = some x ∧ Q x

theorem at_index {α : Type} {M : Std.Usize} {a : Array α M} {i : Std.Usize} {Q : α → Prop}
    (h : At a i.val Q) : Array.index_usize a i ⦃ x => Q x ⦄ := by
  obtain ⟨x, hx, hQ⟩ := h
  obtain ⟨hl, hx⟩ := List.getElem?_eq_some_iff.mp hx
  apply spec_mono (Array.index_usize_spec a i hl)
  rintro y rfl
  rw [hx]; exact hQ

theorem at_set_self {α : Type} {M : Std.Usize} {a : Array α M} {i : Std.Usize} {Q : α → Prop}
    (hi : i.val < M.val) {x : α} (h : Q x) : At (a.set i x) i.val Q :=
  ⟨x, by rw [Array.set_val_eq, List.getElem?_set_self (by simpa using hi)], h⟩

theorem at_set_ne {α : Type} {M : Std.Usize} {a : Array α M} {i : Std.Usize} {j : Nat}
    {Q : α → Prop} (hj : j ≠ i.val) {x : α} (h : At a j Q) : At (a.set i x) j Q := by
  obtain ⟨y, hy, hQ⟩ := h
  exact ⟨y, by rw [Array.set_val_eq, List.getElem?_set_ne (Ne.symm hj)]; exact hy, hQ⟩

theorem at_repeat {α : Type} {M : Std.Usize} {x : α} {j : Nat} (hj : j < M.val) {Q : α → Prop}
    (h : Q x) : At (Array.repeat M x) j Q :=
  ⟨x, by rw [Array.repeat_val, List.getElem?_replicate, ite_eq_left hj], h⟩

theorem at_mono {α : Type} {M : Std.Usize} {a : Array α M} {j : Nat} {Q R : α → Prop}
    (h : At a j Q) (hQR : ∀ x, Q x → R x) : At a j R := by
  obtain ⟨x, hx, hQ⟩ := h
  exact ⟨x, hx, hQR x hQ⟩

/-- After `n` points, `z` and `prefix` hold the values `v j` and their running products. -/
def PrefixInv {M : Std.Usize} (points : Array point.ProjectivePoint M)
    (P : Nat → Point P384.curve.F) (z pre : Array FeB M) (n : Nat) (v : Nat → Z) : Prop :=
  ∀ j < n, At points j (fun p => ZOk p (P j) (v j)) ∧ At z j (fun x => ReprZ x (v j)) ∧
    At pre j (fun x => ReprZ x (prodTo v (j + 1)))

theorem prefix_step {M : Std.Usize} {points : Array point.ProjectivePoint M}
    {P : Nat → Point P384.curve.F} {z pre : Array FeB M} {i : Std.Usize} {v : Nat → Z}
    (h : PrefixInv points P z pre i.val v) (hi : i.val < M.val) {w : Z} {f g : FeB}
    (hp : At points i.val (fun p => ZOk p (P i.val) w)) (hf : ReprZ f w)
    (hg : ReprZ g (prodTo v i.val * w)) :
    PrefixInv points P (z.set i f) (pre.set i g) (i.val + 1) (Function.update v i.val w) := by
  have hlt : ∀ j < i.val, Function.update v i.val w j = v j := fun j hj =>
    Function.update_of_ne (by omega) _ _
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · obtain ⟨h1, h2, h3⟩ := h j hj
    rw [hlt j hj, prodTo_congr _ v (j + 1) fun k hk => hlt k (by omega)]
    exact ⟨h1, at_set_ne (by omega) h2, at_set_ne (by omega) h3⟩
  · rw [prodTo, prodTo_congr _ v i.val hlt, Function.update_self]
    exact ⟨hp, at_set_self hi hf, at_set_self hi hg⟩

theorem batch_loop0_spec {M : Std.Usize} (points : Array point.ProjectivePoint M)
    (P : Nat → Point P384.curve.F) (hP : ∀ j < M.val, At points j (PointRepr · (P j)))
    (z pre : Array FeB M) (i : Std.Usize) (hi0 : 0 < i.val) (hi : i.val ≤ M.val) (v : Nat → Z)
    (h : PrefixInv points P z pre i.val v) :
    point.batch_to_affine_loop0 points z pre i ⦃ z' pre' =>
      ∃ v, PrefixInv points P z' pre' M.val v ⦄ := by
  unfold point.batch_to_affine_loop0
  apply loop.spec_decr_nat (fun x : Array FeB M × Array FeB M × Std.Usize => M.val - x.2.2.val)
    (fun x => 0 < x.2.2.val ∧ x.2.2.val ≤ M.val ∧ ∃ v, PrefixInv points P x.1 x.2.1 x.2.2.val v)
  · rintro ⟨z, pre, i⟩ ⟨hi0, hi, v, h⟩
    simp only at hi0 hi h ⊢
    unfold point.batch_to_affine_loop0.body
    split
    · have hiM : i.val < M.val := by scalar_tac
      obtain ⟨p, hpg, hpr⟩ := hP i.val hiM
      apply spec_bind (at_index (Q := fun x => x = p) ⟨p, hpg, rfl⟩)
      rintro _ rfl
      step with batch_z_spec hpr as ⟨f, w, hw, hf⟩
      step with Array.update_spec z i f (by simpa using hiM) as ⟨z1, hz1⟩
      step as ⟨i1, hi1⟩
      have hprev := (h i1.val (by omega)).2.2
      rw [show i1.val + 1 = i.val by omega] at hprev
      step with at_index hprev as ⟨f1, hf1⟩
      step with at_index (Q := fun x => ReprZ x w) (a := z1) (i := i)
        (by rw [hz1]; exact at_set_self hiM hf) as ⟨f2, hf2⟩
      step with mulZ hf1 hf2 as ⟨f3, hf3⟩
      step with Array.update_spec pre i f3 (by simpa using hiM) as ⟨pre1, hpre1⟩
      step as ⟨i2, hi2⟩
      refine ⟨by omega, by omega, ⟨Function.update v i.val w, ?_⟩, by omega⟩
      rw [hi2, hz1, hpre1]
      exact prefix_step h hiM ⟨_, hpg, hw⟩ hf hf3
    · have : i.val = M.val := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨v, this ▸ h⟩
  · exact ⟨hi0, hi, v, h⟩

theorem peel {a b : Z} (hb : b ≠ 0) : (a * b)⁻¹ * b = a⁻¹ := by
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ hb, mul_one]

theorem peel' {a b : Z} (ha : a ≠ 0) : (a * b)⁻¹ * a = b⁻¹ := by
  rw [mul_comm a b, peel ha]

theorem batch_loop1_spec {M : Std.Usize} (points : Array point.ProjectivePoint M)
    (P : Nat → Point P384.curve.F) (z pre : Array FeB M) (v : Nat → Z)
    (h : PrefixInv points P z pre M.val v)
    (out : Array (FeB × FeB × _root_.ct_choice.choice.Choice) M) (rem : FeB) (i : Std.Usize)
    (hi : i.val + 1 = M.val) (hr : ReprZ rem (prodTo v (i.val + 1))⁻¹) :
    point.batch_to_affine_loop1 points out z pre rem i ⦃ out' rem' =>
      ReprZ rem' (v 0)⁻¹ ∧ ∀ j, 0 < j → j < M.val → At out' j (AffOut · (P j)) ⦄ := by
  have hv : ∀ j < M.val, v j ≠ 0 := fun j hj => by
    obtain ⟨_, _, hz⟩ := (h j hj).1
    exact hz.1
  unfold point.batch_to_affine_loop1
  apply loop.spec_decr_nat
    (fun x : Array (FeB × FeB × _root_.ct_choice.choice.Choice) M × FeB × Std.Usize => x.2.2.val)
    (fun x => x.2.2.val < M.val ∧ ReprZ x.2.1 (prodTo v (x.2.2.val + 1))⁻¹ ∧
      ∀ j, x.2.2.val < j → j < M.val → At x.1 j (AffOut · (P j)))
  · rintro ⟨out, rem, i⟩ ⟨hi, hr, ho⟩
    simp only at hi hr ho ⊢
    unfold point.batch_to_affine_loop1.body
    split
    · have hi0 : 0 < i.val := by scalar_tac
      step as ⟨i1, hi1⟩
      have hi1' : i1.val + 1 = i.val := by omega
      have hprev := (h i1.val (by omega)).2.2
      rw [hi1'] at hprev
      step with at_index hprev as ⟨f, hf⟩
      step with mulZ hr hf as ⟨zi, hzi⟩
      rw [prodTo, peel' (prodTo_ne_zero v i.val fun j hj => hv j (by omega))] at hzi
      step with at_index (h i.val hi).2.1 as ⟨f1, hf1⟩
      step with mulZ hr hf1 as ⟨rem1, hrem1⟩
      rw [prodTo, peel (hv i.val hi)] at hrem1
      step with at_index (h i.val hi).1 as ⟨pp, hpp⟩
      step with batch_affine_spec hpp hzi as ⟨t, ht⟩
      step with Array.update_spec out i t (by simpa using hi) as ⟨a, ha⟩
      refine ⟨by omega, by rw [hi1']; exact hrem1, fun j hj hjM => ?_, by omega⟩
      rw [ha]
      by_cases hji : j = i.val
      · subst hji; exact at_set_self hi ht
      · exact at_set_ne hji (ho j (by omega) hjM)
    · have hi0 : i.val = 0 := by scalar_tac
      rw [WP.spec_ok]
      refine ⟨?_, fun j hj hjM => ho j (by omega) hjM⟩
      rw [hi0] at hr
      simpa [prodTo] using hr
  · exact ⟨by simp only; omega, hr, fun j hj hjM => by simp only at hj; omega⟩

/-- **`batch_to_affine` converts every point**, as `to_affine` does one: the mask is set exactly
at the identity, and otherwise the coordinates are the point's. -/
theorem batch_to_affine_spec {M : Std.Usize} (points : Array point.ProjectivePoint M)
    (P : Nat → Point P384.curve.F) (hP : ∀ j < M.val, At points j (PointRepr · (P j))) :
    point.batch_to_affine points ⦃ out => ∀ j < M.val, At out j (AffOut · (P j)) ⦄ := by
  unfold point.batch_to_affine point.ZERO ct_choice.choice.Choice.FALSE
  step with zeroB as ⟨f, hf⟩
  split
  · rename_i h
    rw [WP.spec_ok]
    intro j hj
    rw [h] at hj; simp at hj
  · rename_i h
    have hM : 0 < M.val := by
      rcases Nat.eq_zero_or_pos M.val with h0 | h0
      · exact absurd (UScalar.eq_of_val_eq (by simpa using h0)) h
      · exact h0
    unfold point.ONE
    step with oneB as ⟨o, ho⟩
    obtain ⟨p0, hp0, hp0r⟩ := hP 0 hM
    step with at_index (a := points) (i := 0#usize) (Q := fun x => x = p0) ⟨p0, hp0, rfl⟩
      as ⟨pp, hpp⟩
    subst hpp
    step with batch_z_spec hp0r as ⟨f2, w, hw, hf2⟩
    step with Array.update_spec _ 0#usize f2 (by simpa using hM) as ⟨z1, hz1⟩
    step with at_index (Q := fun x => ReprZ x w) (a := z1) (i := 0#usize)
      (by rw [hz1]; exact at_set_self (i := 0#usize) hM hf2) as ⟨f3, hf3⟩
    step with Array.update_spec _ 0#usize f3 (by simpa using hM) as ⟨a, ha⟩
    have hinv : PrefixInv points P z1 a (1#usize).val (fun _ => w) := by
      intro j hj
      obtain rfl : j = 0 := by simpa using hj
      rw [hz1, ha]
      refine ⟨⟨_, hp0, hw⟩, at_set_self (i := 0#usize) hM hf2, at_set_self (i := 0#usize) hM ?_⟩
      simpa [prodTo] using hf3
    step with batch_loop0_spec points P hP z1 a 1#usize (by decide) (by scalar_tac) _ hinv
      as ⟨z2, pre1, v, hv⟩
    step as ⟨i, hi⟩
    have hiM : i.val + 1 = M.val := by scalar_tac
    step with at_index (hv i.val (by omega)).2.2 as ⟨f4, hf4⟩
    step with invertZ hf4 as ⟨rem, hrem⟩
    step with batch_loop1_spec points P z2 pre1 v hv _ rem i hiM hrem as ⟨out1, rem1, hrem1, ho1⟩
    step with at_index (a := points) (i := 0#usize) (hv 0 hM).1 as ⟨pp1, hpp1⟩
    step with batch_affine_spec hpp1 hrem1 as ⟨t, ht⟩
    apply spec_mono (Array.update_spec out1 0#usize t (by simpa using hM))
    rintro _ rfl j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact at_set_self (i := 0#usize) hM ht
    · exact at_set_ne (by simpa using Nat.pos_iff_ne_zero.mp hj0) (ho1 j hj0 hj)

/-! ## `exp_batch` -/

/-- Slot `j` after the first loop: the product stands for `Q`, and `exp` returns what the slot
holds where `Q` is the identity, and `Q`'s encoding otherwise. -/
def SlotOk (element : Slice Std.U8) (k : ecc_field.element.Fe field.ScalarField 6#usize)
    (r : core.result.Result (Array Std.U8 97#usize) Error) : Point P384.curve.F → Prop
  | .infinity => hybrid.exp element k = ok r
  | .affine x y => ∃ o, hybrid.exp element k = ok (.Ok o) ∧
      octs o = P384.curve.encodePoint false (.affine x y)

theorem slot_of_ok {element : Slice Std.U8} {ap : sec1.AffinePoint}
    {k : ecc_field.element.Fe field.ScalarField 6#usize} {p : point.ProjectivePoint}
    {Q : Point P384.curve.F} (hd : hybrid.decode_element element = ok (.Ok ap))
    (hp : product element ap k = ok p) (hQ : PointRepr p Q) :
    SlotOk element k (.Err .Identity) Q := by
  obtain ⟨r, hr, hres⟩ := eq_ok_of_spec (encode_finite_spec hQ)
  have he : hybrid.exp element k = ok r := by rw [exp_of_ok hd, hp, bind_ok, hr]
  cases Q with
  | infinity => exact he.trans (congrArg ok hres)
  | affine x y =>
    obtain ⟨o, rfl, ho⟩ := hres
    exact ⟨o, he, ho⟩

/-- The first loop's invariant at `n`. -/
def ExpInv {B : Std.Usize} (elements : Array (Array Std.U8 97#usize) B)
    (k : ecc_field.element.Fe field.ScalarField 6#usize)
    (out : Array (core.result.Result (Array Std.U8 97#usize) Error) B)
    (products : Array point.ProjectivePoint B) (n : Nat) (Q : Nat → Point P384.curve.F) : Prop :=
  (∀ j < B.val, At products j (PointRepr · (Q j))) ∧
  (∀ j < n, At elements j fun e => At out j (SlotOk e.to_slice k · (Q j))) ∧
  (∀ j, n ≤ j → j < B.val → Q j = .infinity ∧ At out j (· = .Err .Identity))

theorem exp_loop0_spec {B : Std.Usize} (elements : Array (Array Std.U8 97#usize) B)
    (k : _root_.ecc_field.element.Fe field.ScalarField 6#usize) (a : P384.Fn) (hk : ReprS k a)
    (out : Array (core.result.Result (Array Std.U8 97#usize) Error) B)
    (products : Array point.ProjectivePoint B) (Q : Nat → Point P384.curve.F)
    (h : ExpInv elements k out products 0 Q) :
    hybrid.exp_batch_loop0 elements k out products 0#usize ⦃ out' products' =>
      ∃ Q, ExpInv elements k out' products' B.val Q ⦄ := by
  unfold hybrid.exp_batch_loop0
  apply loop.spec_decr_nat
    (fun x : Array (core.result.Result (Array Std.U8 97#usize) Error) B ×
      Array point.ProjectivePoint B × Std.Usize => B.val - x.2.2.val)
    (fun x => x.2.2.val ≤ B.val ∧ ∃ Q, ExpInv elements k x.1 x.2.1 x.2.2.val Q)
  · rintro ⟨out, products, i⟩ ⟨hi, Q, hprod, hdone, hrest⟩
    simp only at hi hprod hdone hrest ⊢
    unfold hybrid.exp_batch_loop0.body
    split
    · have hiB : i.val < B.val := by scalar_tac
      step as ⟨e, he⟩
      have heg : elements.val[i.val]? = some e := by
        rw [he]; exact List.getElem?_eq_getElem _
      simp only [lift, bind_ok]
      obtain ⟨r, hr, hres⟩ := eq_ok_of_spec (decode_element_spec e.to_slice)
      rw [hr, bind_ok]
      obtain ⟨hQi, hoi⟩ := hrest i.val le_rfl hiB
      cases r with
      | Err err =>
        simp only
        step with Array.update_spec out i _ (by simpa using hiB) as ⟨out1, hout1⟩
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ⟨Q, hprod, fun j hj => ?_, fun j hj hjB => ?_⟩, by omega⟩
        · by_cases hji : j = i.val
          · subst hji
            refine ⟨e, heg, ?_⟩
            rw [hout1, hQi]
            exact at_set_self hiB (exp_of_err hr k)
          · exact at_mono (hdone j (by omega)) fun x hx => by
              rw [hout1]; exact at_set_ne hji hx
        · obtain ⟨h1, h2⟩ := hrest j (by omega) hjB
          exact ⟨h1, by rw [hout1]; exact at_set_ne (by omega) h2⟩
      | Ok ap =>
        cases hP : elementPoint (_root_.ecc_field.toBytes e.to_slice) with
        | none => rw [hP] at hres; obtain ⟨_, h⟩ := hres; cases h
        | some P =>
          rw [hP] at hres
          obtain ⟨ap', hap', hap⟩ := hres
          cases hap'
          obtain ⟨p, hp, hpr⟩ := eq_ok_of_spec (product_spec e.to_slice ap P hP hap k a hk)
          obtain ⟨b, hb, -⟩ := eq_ok_of_spec (is_generator_spec e.to_slice)
          have hp' := hp
          unfold product at hp
          rw [hb, bind_ok] at hp
          dsimp only
          rw [hb, bind_ok, hp, bind_ok]
          step with Array.update_spec products i p (by simpa using hiB) as ⟨pr1, hpr1⟩
          step as ⟨i1, hi1⟩
          refine ⟨by omega, ⟨Function.update Q i.val (P384.curve.smul a.val P), fun j hj => ?_,
            fun j hj => ?_, fun j hj hjB => ?_⟩, by omega⟩
          · rw [hpr1]
            by_cases hji : j = i.val
            · subst hji; rw [Function.update_self]; exact at_set_self hiB hpr
            · rw [Function.update_of_ne hji]; exact at_set_ne hji (hprod j hj)
          · by_cases hji : j = i.val
            · subst hji
              rw [Function.update_self]
              refine ⟨e, heg, at_mono hoi ?_⟩
              rintro _ rfl
              exact slot_of_ok hr hp' hpr
            · rw [Function.update_of_ne hji]; exact hdone j (by omega)
          · rw [Function.update_of_ne (by omega)]; exact hrest j (by omega) hjB
    · have : i.val = B.val := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨Q, hprod, this ▸ hdone, this ▸ hrest⟩
  · exact ⟨Nat.zero_le _, Q, h⟩

theorem exp_loop1_spec {B : Std.Usize} (elements : Array (Array Std.U8 97#usize) B)
    (k : ecc_field.element.Fe field.ScalarField 6#usize) (Q : Nat → Point P384.curve.F)
    (out : Array (core.result.Result (Array Std.U8 97#usize) Error) B)
    (affine : Array (FeB × FeB × _root_.ct_choice.choice.Choice) B)
    (ha : ∀ j < B.val, At affine j (AffOut · (Q j)))
    (ho : ∀ j < B.val, At elements j fun e => At out j (SlotOk e.to_slice k · (Q j))) :
    hybrid.exp_batch_loop1 out affine 0#usize ⦃ out' =>
      ∀ j < B.val, At elements j fun e => At out' j (hybrid.exp e.to_slice k = ok ·) ⦄ := by
  unfold hybrid.exp_batch_loop1
  apply loop.spec_decr_nat
    (fun x : Array (core.result.Result (Array Std.U8 97#usize) Error) B × Std.Usize =>
      B.val - x.2.val)
    (fun x => x.2.val ≤ B.val ∧
      (∀ j < x.2.val, At elements j fun e => At x.1 j (hybrid.exp e.to_slice k = ok ·)) ∧
      (∀ j, x.2.val ≤ j → j < B.val →
        At elements j fun e => At x.1 j (SlotOk e.to_slice k · (Q j))))
  · rintro ⟨out, i⟩ ⟨hi, hdone, hrest⟩
    simp only at hi hdone hrest ⊢
    unfold hybrid.exp_batch_loop1.body
    split
    · have hiB : i.val < B.val := by scalar_tac
      step with at_index (ha i.val hiB) as ⟨t, ht⟩
      obtain ⟨x, y, idm⟩ := t
      step with to_bool_spec' idm as ⟨b, hb⟩
      obtain ⟨e, heg, r, hrg, hslot⟩ := hrest i.val le_rfl hiB
      cases hQ : Q i.val with
      | infinity =>
        rw [hQ] at ht hslot
        rw [ite_eq_left (by rw [hb]; exact decide_eq_true ht)]
        step as ⟨i1, hi1⟩
        refine ⟨by omega, fun j hj => ?_, fun j hj hjB => hrest j (by omega) hjB, by omega⟩
        by_cases hji : j = i.val
        · subst hji; exact ⟨e, heg, r, hrg, hslot⟩
        · exact hdone j (by omega)
      | affine u w =>
        rw [hQ] at ht hslot
        obtain ⟨h0, hx, hy⟩ := ht
        obtain ⟨o, hexp, hoct⟩ := hslot
        rw [ite_eq_right (by rw [hb]; simpa using h0)]
        unfold sec1.AffinePoint.from_coordinates_unchecked
        simp only [bind_ok]
        step with to_uncompressed_spec ⟨x, y⟩ u w hx hy as ⟨o', ho'⟩
        obtain rfl : o' = o := octs_injective (Eq.trans ho' hoct.symm)
        step with Array.update_spec out i _ (by simpa using hiB) as ⟨out1, hout1⟩
        step as ⟨i1, hi1⟩
        rw [hout1]
        refine ⟨by omega, fun j hj => ?_, fun j hj hjB => ?_, by omega⟩
        · by_cases hji : j = i.val
          · subst hji; exact ⟨e, heg, at_set_self hiB hexp⟩
          · exact at_mono (hdone j (by omega)) fun x hx => at_set_ne hji hx
        · exact at_mono (hrest j (by omega) hjB) fun x hx => at_set_ne (by omega) hx
    · have : i.val = B.val := by scalar_tac
      rw [WP.spec_ok]
      exact this ▸ hdone
  · exact ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _), fun j _ hj => ho j hj⟩

/-- **`exp_batch` returns, for each element, what `exp` returns for it**, for up to `MAX_BATCH`
elements and a scalar below `n`. -/
theorem exp_batch_spec {B : Std.Usize} (elements : Array (Array Std.U8 97#usize) B)
    (k : _root_.ecc_field.element.Fe field.ScalarField 6#usize) (a : P384.Fn) (hk : ReprS k a)
    (hB : B.val ≤ 256) :
    hybrid.exp_batch elements k ⦃ out =>
      ∀ i < B.val, ∀ e r, elements.val[i]? = some e → out.val[i]? = some r →
        hybrid.exp e.to_slice k = ok r ⦄ := by
  unfold hybrid.exp_batch hybrid.MAX_BATCH
  step
  step with guard_set_spec as ⟨g⟩
  step with identity_spec as ⟨pp, hpp⟩
  step with exp_loop0_spec elements k a hk _ _ (fun _ => .infinity)
    ⟨fun j hj => at_repeat hj hpp, fun j hj => absurd hj (Nat.not_lt_zero _),
      fun j _ hj => ⟨rfl, at_repeat hj rfl⟩⟩ as ⟨out1, products1, Q, hinv⟩
  step with batch_to_affine_spec products1 Q hinv.1 as ⟨affine, haff⟩
  apply spec_mono (exp_loop1_spec elements k Q out1 affine haff hinv.2.1)
  intro out h i hi e r he hr
  obtain ⟨e', he', r', hr', hexp⟩ := h i hi
  rw [he] at he'; rw [hr] at hr'
  cases he'; cases hr'
  exact hexp

end ecc_p384
