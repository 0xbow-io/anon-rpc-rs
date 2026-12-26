/-
`src/lanes.rs`'s ladder: in every lane, `ladder` computes `Ecc25519.Ladder.rustLadder` in
`F` for every scalar array `k`, as the one-element ladder does (`Ecc25519.Proofs.LadderCode`).
The swap words are the one-element ladder's own code, so its theorems about them apply.
-/
import X25519.Simd128.Proofs.LanesField
import X25519.Wasm32.Proofs.Carried

open Aeneas Aeneas.Std Result ControlFlow

namespace x25519.wasm32.simd128

open _root_.ecc_25519.wasm32

open Ecc25519 hiding Bounded Carried Elem Loose LooseElem Repr limb
open Ecc25519.Ladder

/-- The lanes of `a` stand for `x`, carried. -/
def Elems (a : lanes.Lanes4) (x : Fin 4 → F) : Prop := ∀ k, Elem (lane k a) (x k)

/-- The lanes of `a` stand for `x`, within the bound of `mul`. -/
def LooseElems (a : lanes.Lanes4) (x : Fin 4 → F) : Prop := ∀ k, LooseElem (lane k a) (x k)

theorem Elems.loose {a : lanes.Lanes4} {x : Fin 4 → F} (h : Elems a x) : LooseElems a x :=
  fun k => by
    refine ⟨fun j hj => ?_, (h k).2⟩
    have := (h k).1 j hj
    have := wid_two j
    omega

theorem elems_congr {a : lanes.Lanes4} {x y : Fin 4 → F} (h : Elems a x) (e : ∀ k, x k = y k) :
    Elems a y := fun k => e k ▸ h k

theorem add_elems {a b : lanes.Lanes4} {x y : Fin 4 → F} (ha : Elems a x) (hb : Elems b y) :
    lanes.Lanes4.add a b ⦃ c => LooseElems c fun k => x k + y k ⦄ :=
  WP.spec_mono (lanes_add_spec a b) fun _ h k => h k _ _ (ha k) (hb k)

theorem sub_elems {a b : lanes.Lanes4} {x y : Fin 4 → F} (ha : Elems a x) (hb : Elems b y) :
    lanes.Lanes4.sub a b ⦃ c => LooseElems c fun k => x k - y k ⦄ :=
  WP.spec_mono (lanes_sub_spec a b) fun _ h k => h k _ _ (ha k) (hb k)

theorem mul_elems {a b : lanes.Lanes4} {x y : Fin 4 → F} (ha : LooseElems a x)
    (hb : LooseElems b y) : lanes.Lanes4.mul a b ⦃ c => Elems c fun k => x k * y k ⦄ :=
  WP.spec_mono (lanes_mul_spec a b) fun _ h k => h k _ _ (ha k) (hb k)

theorem square_elems {a : lanes.Lanes4} {x : Fin 4 → F} (ha : LooseElems a x) :
    lanes.Lanes4.square a ⦃ c => Elems c fun k => x k * x k ⦄ :=
  WP.spec_mono (lanes_square_spec a) fun c h k => by
    have := h k _ (ha k); rwa [pow_two] at this

theorem mul_a24_elems {a : lanes.Lanes4} {x : Fin 4 → F} (ha : LooseElems a x) :
    lanes.Lanes4.mul_a24 a ⦃ c => Elems c fun k => a24F * x k ⦄ :=
  WP.spec_mono (lanes_mul_a24_spec a) fun _ h k => h k _ (ha k)

/-! ## The steps -/

theorem double_elems {x2 z2 : lanes.Lanes4} {x z : Fin 4 → F} (hx : Elems x2 x)
    (hz : Elems z2 z) :
    lanes.double x2 z2 ⦃ r => Elems r.1 (fun k => (dbl a24F (x k) (z k)).1) ∧
      Elems r.2 (fun k => (dbl a24F (x k) (z k)).2) ⦄ := by
  unfold lanes.double
  step with add_elems hx hz as ⟨s, hs⟩
  step with square_elems hs as ⟨aa, haa⟩
  step with sub_elems hx hz as ⟨s1, hs1⟩
  step with square_elems hs1 as ⟨bb, hbb⟩
  step with sub_elems haa hbb as ⟨sp, hsp⟩
  step with mul_elems haa.loose hbb.loose as ⟨x21, hx21⟩
  step with mul_a24_elems hsp as ⟨fe, hfe⟩
  step with add_elems haa hfe as ⟨s2, hs2⟩
  step with mul_elems hs2 hsp as ⟨z21, hz21⟩
  exact ⟨hx21, elems_congr hz21 fun k => by simp only [dbl]; ring⟩

theorem ladder_step_elems {x1 x2 z2 x3 z3 : lanes.Lanes4} {u a b c d : Fin 4 → F}
    (h1 : Elems x1 u) (h2 : Elems x2 a) (h3 : Elems z2 b) (h4 : Elems x3 c) (h5 : Elems z3 d) :
    lanes.ladder_step x1 x2 z2 x3 z3 ⦃ r =>
      Elems r.1 (fun k => (dbl a24F (a k) (b k)).1) ∧
      Elems r.2.1 (fun k => (dbl a24F (a k) (b k)).2) ∧
      Elems r.2.2.1 (fun k => ((c k - d k) * (a k + b k) + (c k + d k) * (a k - b k)) *
        ((c k - d k) * (a k + b k) + (c k + d k) * (a k - b k))) ∧
      Elems r.2.2.2 (fun k => u k * (((c k - d k) * (a k + b k) - (c k + d k) * (a k - b k)) *
        ((c k - d k) * (a k + b k) - (c k + d k) * (a k - b k)))) ⦄ := by
  unfold lanes.ladder_step
  step with add_elems h2 h3 as ⟨sum2, hsum2⟩
  step with sub_elems h2 h3 as ⟨diff2, hdiff2⟩
  step with add_elems h4 h5 as ⟨sum3, hsum3⟩
  step with sub_elems h4 h5 as ⟨diff3, hdiff3⟩
  step with mul_elems hdiff3 hsum2 as ⟨da, hda⟩
  step with mul_elems hsum3 hdiff2 as ⟨cb, hcb⟩
  step with square_elems hsum2 as ⟨aa, haa⟩
  step with square_elems hdiff2 as ⟨bb, hbb⟩
  step with add_elems hda hcb as ⟨s, hs⟩
  step with square_elems hs as ⟨x31, hx31⟩
  step with sub_elems hda hcb as ⟨s1, hs1⟩
  step with square_elems hs1 as ⟨fe, hfe⟩
  step with mul_elems h1.loose hfe.loose as ⟨z31, hz31⟩
  step with sub_elems haa hbb as ⟨sp, hsp⟩
  step with mul_elems haa.loose hbb.loose as ⟨x21, hx21⟩
  step with mul_a24_elems hsp as ⟨fe1, hfe1⟩
  step with add_elems haa hfe1 as ⟨s2, hs2⟩
  step with mul_elems hsp hs2 as ⟨z21, hz21⟩
  exact ⟨hx21, elems_congr hz21 (fun k => by simp only [dbl]), hx31, hz31⟩

theorem swap_elems {a b : lanes.Lanes4} {x y : Fin 4 → F} (ha : Elems a x) (hb : Elems b y)
    (c : Std.U32) (hc : c.val ≤ 1) :
    lanes.Lanes4.swap a b c ⦃ r => Elems r.1 (fun k => (cs c.val (x k) (y k)).1) ∧
      Elems r.2 (fun k => (cs c.val (x k) (y k)).2) ⦄ := by
  apply WP.spec_mono (lanes_swap_spec a b c hc)
  intro r hr
  subst hr
  rcases (by omega : c.val = 0 ∨ c.val = 1) with h | h
  · simpa [cs, h] using And.intro ha hb
  · simpa [cs, h] using And.intro hb ha

/-! ## The loops -/

theorem lanes_low_bits_eq : simd128.LOW_BITS = 3#usize := by
  unfold simd128.LOW_BITS; rfl

theorem lanes_top_step_eq : simd128.TOP_STEP = 253#usize := by
  unfold simd128.TOP_STEP; rfl

/-- The four `v128` arrays stand for the ladder states `s`, one per lane. -/
def Reps (x2 z2 x3 z3 : lanes.Lanes4) (s : Fin 4 → St p) : Prop :=
  Elems x2 (fun k => (s k).x₂) ∧ Elems z2 (fun k => (s k).z₂) ∧
    Elems x3 (fun k => (s k).x₃) ∧ Elems z3 (fun k => (s k).z₃)

theorem lanes_loop0_spec (k : Array Std.U8 32#usize) (sw : Array Std.U32 254#usize)
    (hsw : SwapsOk k sw) {x1 : lanes.Lanes4} {u : Fin 4 → F} (h1 : Elems x1 u)
    (x2 z2 x3 z3 : lanes.Lanes4) (t : Std.Usize) (s : Fin 4 → St p) (h2 : 2 ≤ t.val)
    (h253 : t.val ≤ 253) (hs : ∀ l, (s l).swap = prevB k t.val) (hr : Reps x2 z2 x3 z3 s) :
    lanes.ladder_loop0 x1 x2 z2 x3 z3 sw t ⦃ r => Reps r.1 r.2.1 r.2.2.1 r.2.2.2
      (fun l => range a24F (u l) (leNat k) 3 (t.val - 2) (s l)) ⦄ := by
  unfold lanes.ladder_loop0
  apply loop.spec_decr_nat
    (fun (x : lanes.Lanes4 × lanes.Lanes4 × lanes.Lanes4 × lanes.Lanes4 × Std.Usize) =>
      x.2.2.2.2.val)
    (fun x => 2 ≤ x.2.2.2.2.val ∧ x.2.2.2.2.val ≤ 253 ∧ ∃ s' : Fin 4 → St p,
      (∀ l, (s' l).swap = prevB k x.2.2.2.2.val) ∧ Reps x.1 x.2.1 x.2.2.1 x.2.2.2.1 s' ∧
      ∀ l, range a24F (u l) (leNat k) 3 (x.2.2.2.2.val - 2) (s' l) =
        range a24F (u l) (leNat k) 3 (t.val - 2) (s l))
  · rintro ⟨x2, z2, x3, z3, t'⟩ ⟨h2', h253', s', hs', ⟨hx2, hz2, hx3, hz3⟩, hrange⟩
    simp only at h2' h253' hs' hx2 hz2 hx3 hz3 hrange ⊢
    unfold lanes.ladder_loop0.body
    rw [lanes_low_bits_eq]
    split
    · rename_i hge
      have h3 : 3 ≤ t'.val := by scalar_tac
      step with swap_at_spec k sw hsw t' (by omega) h253' as ⟨v, hv⟩
      have hvv : ∀ l, v.val = (s' l).swap ^^^ bit (leNat k) t'.val := by
        intro l
        rw [hv, hs' l]
        unfold sv; rw [ite_eq_right (by omega)]; rfl
      have hvle : v.val ≤ 1 := by
        rw [hvv 0, hs' 0]; exact xor_le_one (prevB_le _ _) (bit_le_one _ _)
      step with swap_elems hx2 hx3 _ hvle as ⟨x21, x31, hx21, hx31⟩
      step with swap_elems hz2 hz3 _ hvle as ⟨z21, z31, hz21, hz31⟩
      step with ladder_step_elems h1 hx21 hz21 hx31 hz31 as ⟨x22, z22, x32, z32, ha, hb, hc, hd⟩
      step as ⟨t1, ht1⟩
      refine ⟨by scalar_tac, by scalar_tac,
        ⟨fun l => step a24F (u l) (bit (leNat k) t'.val) (s' l), ?_, ?_, ?_⟩, by scalar_tac⟩
      · intro l
        show bit (leNat k) t'.val = prevB k t1.val
        unfold prevB; rw [ite_eq_right (by scalar_tac), show t1.val + 1 = t'.val by scalar_tac]
        rfl
      · refine ⟨fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_⟩
        · have := ha l; rw [hvv l] at this; exact this
        · have := hb l; rw [hvv l] at this; exact this
        · have := hc l; rw [hvv l] at this; exact this
        · have := hd l; rw [hvv l] at this; exact this
      · intro l
        rw [← hrange l, show t'.val - 2 = (t1.val - 2) + 1 by scalar_tac, range_succ,
          show 3 + (t1.val - 2) = t'.val by scalar_tac]
    · rw [WP.spec_ok]
      have : t'.val = 2 := by scalar_tac
      rw [this] at hrange
      simp only [← hrange]
      exact ⟨hx2, hz2, hx3, hz3⟩
  · exact ⟨h2, h253, s, hs, hr, fun _ => rfl⟩

theorem lanes_loop1_spec (x2 z2 : lanes.Lanes4) (xz : Fin 4 → F × F) (j : Std.Usize)
    (hj : j.val ≤ 3) (hx : Elems x2 fun l => (dblN j.val (xz l)).1)
    (hz : Elems z2 fun l => (dblN j.val (xz l)).2) :
    lanes.ladder_loop1 x2 z2 j ⦃ r => Elems r.1 (fun l => (dblN 3 (xz l)).1) ∧
      Elems r.2 (fun l => (dblN 3 (xz l)).2) ⦄ := by
  unfold lanes.ladder_loop1
  apply loop.spec_decr_nat
    (fun (x : lanes.Lanes4 × lanes.Lanes4 × Std.Usize) => 3 - x.2.2.val)
    (fun x => x.2.2.val ≤ 3 ∧ Elems x.1 (fun l => (dblN x.2.2.val (xz l)).1) ∧
      Elems x.2.1 (fun l => (dblN x.2.2.val (xz l)).2))
  · rintro ⟨x2, z2, j'⟩ ⟨hj', hx', hz'⟩
    simp only at hj' hx' hz' ⊢
    unfold lanes.ladder_loop1.body
    rw [lanes_low_bits_eq]
    split
    · step with double_elems hx' hz' as ⟨x21, z21, ha, hb⟩
      step as ⟨j1, hj1⟩
      have hd : ∀ l, dblN j1.val (xz l) =
          dbl a24F (dblN j'.val (xz l)).1 (dblN j'.val (xz l)).2 := by
        intro l
        rw [show j1.val = j'.val + 1 by scalar_tac, dblN, Function.iterate_succ_apply']; rfl
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩ <;> simp only [hd] <;> assumption
    · rw [WP.spec_ok]
      have : j'.val = 3 := by scalar_tac
      rw [this] at hx' hz'
      exact ⟨hx', hz'⟩
  · exact ⟨hj, hx, hz⟩

/-! ## The ladder -/

theorem one_eq : lanes.Lanes4.ONE = field.radix25.FieldElement.ONE := by
  unfold lanes.Lanes4.ONE field.radix25.FieldElement.ONE; rfl

/-- `ladder` computes the Rust ladder `rustLadder` in every lane, for every scalar array. -/
theorem lanes_ladder_spec (k : Array Std.U8 32#usize) {x1 : lanes.Lanes4} {u : Fin 4 → F}
    (h1 : Elems x1 u) :
    lanes.ladder k x1 ⦃ r => Elems r.1 (fun l => (rustLadder a24F (leNat k) (u l)).1) ∧
      Elems r.2 (fun l => (rustLadder a24F (leNat k) (u l)).2) ⦄ := by
  unfold lanes.ladder
  step with splat_spec lanes.Lanes4.ONE as ⟨one, hone⟩
  have e1 : Elems one fun _ => 1 := fun l => by rw [hone l, one_eq]; exact elem_one
  step with double_elems h1 e1 as ⟨x11, z2, hx11, hz2⟩
  step with swap_words_spec k (Array.repeat 254#usize 0#u32) as ⟨sw, hsw⟩
  rw [lanes_top_step_eq]
  step with lanes_loop0_spec k sw hsw h1 x11 z2 x1 one 253#usize
    (fun l => rustInit a24F (u l)) (by simp) (by simp) (fun _ => rfl) ⟨hx11, hz2, h1, e1⟩
    as ⟨x2, z21, x3, z3, hR⟩
  rw [show (253 : Nat) - 2 = 251 from rfl] at hR
  have hrs : ∀ l, (range a24F (u l) (leNat k) 3 251 (rustInit a24F (u l))).swap = kbit k 3 :=
    fun l => range_swap a24F (u l) (leNat k) 3 250 (rustInit a24F (u l))
  obtain ⟨hx2, hz21, hx3, hz3⟩ := hR
  rw [lanes_low_bits_eq]
  step as ⟨i, hi⟩
  step with swap_at_spec k sw hsw i (by scalar_tac) (by scalar_tac) as ⟨v, hv⟩
  step with wipe_spec U32.Insts.Ct_wipeWipePlain 0#u32 rfl sw
  have hvv : v.val = kbit k 3 := by rw [hv, show i.val = 2 by scalar_tac]; rfl
  have hvle : v.val ≤ 1 := by rw [hvv]; exact bit_le_one _ _
  step with swap_elems hx2 hx3 _ hvle as ⟨x21, x31, hx21, _⟩
  step with swap_elems hz21 hz3 _ hvle as ⟨z22, z31, hz22, _⟩
  step with lanes_wipe_spec x31
  step with lanes_wipe_spec z31
  apply WP.spec_mono (lanes_loop1_spec x21 z22 (fun l =>
    ((cs v.val (range a24F (u l) (leNat k) 3 251 (rustInit a24F (u l))).x₂
        (range a24F (u l) (leNat k) 3 251 (rustInit a24F (u l))).x₃).1,
      (cs v.val (range a24F (u l) (leNat k) 3 251 (rustInit a24F (u l))).z₂
        (range a24F (u l) (leNat k) 3 251 (rustInit a24F (u l))).z₃).1)) 0#usize (by simp)
    hx21 hz22)
  intro r hr
  rw [hvv] at hr
  simp only [rustLadder_eq, hrs]
  exact hr

end x25519.wasm32.simd128
