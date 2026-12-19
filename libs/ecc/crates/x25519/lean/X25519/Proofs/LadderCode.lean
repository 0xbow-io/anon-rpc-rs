/-
`src/lib.rs`'s ladder on the extracted code: `position_bits`, `swap_words`, `swap_at`, the
two loops and `ladder` compute `Ecc25519.Ladder.rustLadder` in `F` for every scalar array `k`.
-/
import X25519.Proofs.LadderStep
import Ecc25519.Proofs.Octets

open Aeneas Aeneas.Std Result ControlFlow

namespace x25519

open _root_.ecc_25519

open Ecc25519 Ecc25519.Ladder

/-! ## Bits -/

theorem bit_le_one (k t : Nat) : bit k t ≤ 1 := by unfold bit; omega

theorem xor_le_one {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) : a ^^^ b ≤ 1 := by
  interval_cases a <;> interval_cases b <;> decide

theorem mod_two_testBit (n : Nat) : n % 2 = if n.testBit 0 then 1 else 0 := by
  rw [Nat.testBit_zero]; split <;> simp_all

theorem xor_mod_two (a b : Nat) : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
  rw [mod_two_testBit, mod_two_testBit a, mod_two_testBit b, Nat.testBit_xor]
  cases a.testBit 0 <;> cases b.testBit 0 <;> decide

theorem or_mod_two (a b : Nat) : (a ||| b) % 2 = (a % 2) ||| (b % 2) := by
  rw [mod_two_testBit, mod_two_testBit a, mod_two_testBit b, Nat.testBit_or]
  cases a.testBit 0 <;> cases b.testBit 0 <;> decide

theorem and_mod_two (a b : Nat) : (a &&& b) % 2 = (a % 2) &&& (b % 2) := by
  rw [mod_two_testBit, mod_two_testBit a, mod_two_testBit b, Nat.testBit_and]
  cases a.testBit 0 <;> cases b.testBit 0 <;> decide

theorem div_two_pow_cons (x r t : Nat) (hx : x < 256) :
    (x + 256 * r) / 2 ^ t % 2 = if t < 8 then x / 2 ^ t % 2 else r / 2 ^ (t - 8) % 2 := by
  split
  · rename_i ht
    have h : (256 : Nat) = 2 ^ t * 2 ^ (8 - t) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]; rfl
    rw [h, mul_assoc, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mod, Nat.mul_mod]
    have h2 : 2 ^ (8 - t) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
    simp [h2]
  · rename_i ht
    have h : 2 ^ t = 256 * 2 ^ (t - 8) := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [h, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by norm_num),
      Nat.div_eq_of_lt hx, zero_add]

theorem bit_leL : ∀ (l : List Std.U8) (t : Nat), t < 8 * l.length →
    bit (leL l) t = (l[t / 8]!).val / 2 ^ (t % 8) % 2
  | [], t, h => by simp at h
  | x :: l, t, h => by
    show (x.val + 256 * leL l) / 2 ^ t % 2 = _
    rw [div_two_pow_cons _ _ _ (by scalar_tac)]
    split
    · rename_i ht
      rw [Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht]; rfl
    · rename_i ht
      have ih := bit_leL l (t - 8) (by simp at h; omega)
      unfold bit at ih
      rw [ih]
      have h8 : t / 8 = (t - 8) / 8 + 1 := by omega
      have h8' : t % 8 = (t - 8) % 8 := by omega
      rw [h8, h8', List.getElem!_cons_succ]

/-- Bit `t` of the scalar array `k`, little-endian. -/
def kbit (k : Array Std.U8 32#usize) (t : Nat) : Nat := bit (leNat k) t

/-- The swap state before step `t`: the previous bit, bit 254 (set) before step 253. -/
def prevB (k : Array Std.U8 32#usize) (t : Nat) : Nat := if t = 253 then 1 else kbit k (t + 1)

/-- The swap bit stored for step `t`, and for the final swap back in entry 2. -/
def sv (k : Array Std.U8 32#usize) (t : Nat) : Nat :=
  if t = 2 then kbit k 3 else prevB k t ^^^ kbit k t

theorem prevB_le (k : Array Std.U8 32#usize) (t : Nat) : prevB k t ≤ 1 := by
  unfold prevB; split
  · exact le_refl _
  · exact bit_le_one _ _

theorem sv_le (k : Array Std.U8 32#usize) (t : Nat) : sv k t ≤ 1 := by
  unfold sv; split
  · exact bit_le_one _ _
  · exact xor_le_one (prevB_le _ _) (bit_le_one _ _)

/-- Bit 0 of each swap word is the swap bit `sv`. -/
def SwapsOk (k : Array Std.U8 32#usize) (sw : Array Std.U32 254#usize) : Prop :=
  ∀ t, 2 ≤ t → t ≤ 253 → (sw.val[t]!).val % 2 = sv k t

/-! ## `position_bits`, `swap_at` -/

theorem position_bits_spec (t : Std.Usize) : x25519.position_bits t ⦃ m => m.val % 2 = 0 ⦄ := by
  unfold x25519.position_bits
  simp only [lift, bind_ok]
  step as ⟨i2, hi2⟩
  simp [UScalar.val_and, and_mod_two]

theorem swap_at_spec (k : Array Std.U8 32#usize) (sw : Array Std.U32 254#usize)
    (h : SwapsOk k sw) (t : Std.Usize) (h2 : 2 ≤ t.val) (h253 : t.val ≤ 253) :
    x25519.swap_at sw t ⦃ r => r.val = sv k t.val ⦄ := by
  unfold x25519.swap_at
  simp only [lift, bind_ok]
  step as ⟨i, hi⟩
  step with position_bits_spec t as ⟨i1, hi1⟩
  rw [UScalar.val_and, show (1#u32 : Std.U32).val = 1 from rfl, Nat.and_one_is_mod,
    UScalar.val_xor, xor_mod_two, hi1, hi, ← getElem!_pos, h _ h2 h253, Nat.xor_zero]

/-! ## `swap_words` -/

theorem getElem!_set_eq {α : Type _} [Inhabited α] (l : List α) (i j : Nat) (v : α)
    (hi : i < l.length) : (l.set i v)[j]! = if j = i then v else l[j]! := by
  by_cases h : j = i
  · subst h; rw [if_pos rfl, getElem!_pos _ _ (by simpa using hi), List.getElem_set_self]
  · rw [if_neg h, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
      List.getElem?_set_ne (Ne.symm h)]

theorem low_bits_eq : x25519.LOW_BITS = 3#usize := by unfold x25519.LOW_BITS; rfl

theorem top_step_eq : x25519.TOP_STEP = 253#usize := by unfold x25519.TOP_STEP; rfl

theorem index0_le_bytes (x : Std.U64) :
    Array.index_usize (core.num.U64.to_le_bytes x) 0#usize = ok ⟨x.bv.setWidth 8⟩ := by
  simp [core.num.U64.to_le_bytes, Array.index_usize, BitVec.toLEBytes]

theorem kbit_eq (k : Array Std.U8 32#usize) (t : Nat) (ht : t < 256) :
    kbit k t = (k.val[t / 8]!).val / 2 ^ (t % 8) % 2 := by
  unfold kbit
  rw [leNat_eq, bit_leL _ _ (by simp; omega)]

theorem swap_words_loop_spec (k : Array Std.U8 32#usize) (sw : Array Std.U32 254#usize)
    (prev : Std.U32) (t : Std.Usize) (h2 : 2 ≤ t.val) (h253 : t.val ≤ 253)
    (hp : prev.val = prevB k t.val)
    (hs : ∀ j, t.val < j → j ≤ 253 → (sw.val[j]!).val % 2 = sv k j) :
    x25519.swap_words_loop k sw prev t ⦃ r => r.2.val = kbit k 3 ∧
      ∀ j, 2 < j → j ≤ 253 → (r.1.val[j]!).val % 2 = sv k j ⦄ := by
  unfold x25519.swap_words_loop
  apply loop.spec_decr_nat
    (fun (x : Array Std.U32 254#usize × Std.U32 × Std.Usize) => x.2.2.val)
    (fun x => 2 ≤ x.2.2.val ∧ x.2.2.val ≤ 253 ∧ x.2.1.val = prevB k x.2.2.val ∧
      ∀ j, x.2.2.val < j → j ≤ 253 → (x.1.val[j]!).val % 2 = sv k j)
  · rintro ⟨sw, prev, t⟩ ⟨h2, h253, hp, hs⟩
    simp only at h2 h253 hp hs ⊢
    unfold x25519.swap_words_loop.body
    rw [low_bits_eq]
    split
    · rename_i hge
      have h3 : 3 ≤ t.val := by scalar_tac
      simp only [lift, bind_ok, ct_choice.barrier.hide]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      rw [index0_le_bytes, bind_ok]
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5, hi5'⟩
      step with position_bits_spec t as ⟨i8, hi8⟩
      step as ⟨a1, ha1⟩
      step as ⟨t1, ht1⟩
      have hi1' : i1 = k.val[t.val / 8]! := by rw [← hi, hi1, getElem!_pos]
      have hbyte : (⟨(core.convert.num.FromU64U8.from i1).bv.setWidth 8⟩ : Std.U8).val =
          i1.val := by
        show (BitVec.setWidth 8 (core.convert.num.FromU64U8.from i1).bv).toNat = _
        rw [BitVec.toNat_setWidth]
        have := core.convert.num.FromU64U8.from_val_eq i1
        have hlt := i1.hBounds
        simp only [UScalar.val] at this hlt ⊢
        rw [this]; exact Nat.mod_eq_of_lt hlt
      have hb : (core.convert.num.FromU32U8.from (i5 &&& 1#u8)).val = kbit k t.val := by
        rw [core.convert.num.FromU32U8.from_val_eq, UScalar.val_and,
          show (1#u8 : Std.U8).val = 1 from rfl, Nat.and_one_is_mod, hi5,
          Nat.shiftRight_eq_div_pow, kbit_eq k t.val (by omega), hi4, hbyte, hi1']
      refine ⟨by scalar_tac, by scalar_tac, ?_, ?_, by scalar_tac⟩
      · rw [hb, ht1]
        unfold prevB
        rw [if_neg (by omega), show t.val - 1 + 1 = t.val by omega]
      · intro j hj hj'
        rw [ha1]
        simp only [Array.set_val_eq]
        rw [getElem!_set_eq _ _ _ _ (by simp; omega)]
        by_cases hjt : j = t.val
        · subst hjt
          rw [if_pos rfl, UScalar.val_or, or_mod_two, hi8, Nat.or_zero,
            UScalar.val_xor, hb, hp, Nat.xor_comm]
          unfold sv
          have := xor_le_one (prevB_le k t.val) (bit_le_one (leNat k) t.val)
          change prevB k t.val ^^^ kbit k t.val ≤ 1 at this
          rw [if_neg (by omega)]
          exact Nat.mod_eq_of_lt (by omega)
        · rw [if_neg hjt]
          exact hs j (by scalar_tac) hj'
    · rw [WP.spec_ok]
      have : t.val = 2 := by scalar_tac
      refine ⟨?_, fun j hj hj' => hs j (by omega) hj'⟩
      rw [hp, this]; rfl
  · exact ⟨h2, h253, hp, hs⟩

theorem swap_words_spec (k : Array Std.U8 32#usize) (sw : Array Std.U32 254#usize) :
    x25519.swap_words k sw ⦃ r => SwapsOk k r ⦄ := by
  unfold x25519.swap_words
  rw [top_step_eq]
  step with swap_words_loop_spec k sw 1#u32 253#usize (by simp) (by simp) (by rfl)
    (fun j hj hj' => by simp at hj; omega) as ⟨sw1, prev, hprev, hsw1⟩
  rw [low_bits_eq]
  step as ⟨i, hi⟩
  step with position_bits_spec i as ⟨i1, hi1⟩
  simp only [lift, bind_ok]
  step as ⟨sw2, hsw2⟩
  simp only [core.hint.black_box, bind_ok]
  show ok (id sw2) ⦃ r => SwapsOk k r ⦄
  rw [WP.spec_ok]
  intro j hj hj'
  have hi2 : i.val = 2 := by scalar_tac
  rw [show (id sw2) = sw2 from rfl, hsw2]
  simp only [Array.set_val_eq]
  rw [getElem!_set_eq _ _ _ _ (by simp; omega), hi2]
  by_cases hj2 : j = 2
  · subst hj2
    rw [if_pos rfl, UScalar.val_or, or_mod_two, hi1, hprev, Nat.or_zero]
    unfold sv
    rw [if_pos rfl]
    have := bit_le_one (leNat k) 3
    change kbit k 3 ≤ 1 at this
    exact Nat.mod_eq_of_lt (by omega)
  · rw [if_neg hj2]
    exact hsw1 j (by omega) hj'

/-! ## Wipes -/

/-- A wipe of an array of `Plain` items returns. -/
theorem wipe_spec {T : Type} {N : Std.Usize} (P : ct_wipe.wipe.Plain T) (d : T)
    (hd : P.coredefaultDefaultInst.default = ok d) (a : Array T N) :
    Array.Insts.Ct_wipeWipeWipe.wipe (ct_wipe.wipe.Wipe.Blanket P) a ⦃ _ => True ⦄ := by
  unfold Array.Insts.Ct_wipeWipeWipe.wipe ct_wipe.wipe.Wipe.Blanket
    ct_wipe.wipe.Wipe.Blanket.wipe
  simp only [hd, mapM_const, bind_ok, List.length_replicate]
  rw [dif_pos (by simp), WP.spec_ok]; trivial

/-! ## The ladder -/

theorem elem_one : Elem field.radix51.FieldElement.ONE 1 := by
  unfold field.radix51.FieldElement.ONE
  refine ⟨fun i hi => ?_, ?_⟩
  · interval_cases i <;> simp [limb]
  · simp [Ecc25519.Repr, val51, limb]

theorem swap_elem_spec {a b : field.FieldElement} {x y : F} (ha : Elem a x) (hb : Elem b y)
    (c : Std.U64) (hc : c.val ≤ 1) :
    field.radix51.FieldElement.swap a b c ⦃ r =>
      Elem r.1 (cs c.val x y).1 ∧ Elem r.2 (cs c.val x y).2 ⦄ := by
  apply WP.spec_mono (fe_swap_spec a b c hc)
  intro r hr
  subst hr
  rcases (by omega : c.val = 0 ∨ c.val = 1) with h | h <;> simp [cs, h, ha, hb]

/-- The four elements stand for the ladder state `s`. -/
def Rep (x2 z2 x3 z3 : field.FieldElement) (s : St p) : Prop :=
  Elem x2 s.x₂ ∧ Elem z2 s.z₂ ∧ Elem x3 s.x₃ ∧ Elem z3 s.z₃

theorem range_succ (a24 x₁ : F) (k a b : Nat) (s : St p) :
    range a24 x₁ k a (b + 1) s = range a24 x₁ k a b (step a24 x₁ (bit k (a + b)) s) := rfl

theorem range_swap (a24 x₁ : F) (k a : Nat) :
    ∀ b (s : St p), (range a24 x₁ k a (b + 1) s).swap = bit k a := by
  intro b
  induction b with
  | zero => intro s; rfl
  | succ b ih => intro s; rw [range_succ, ih]

theorem ladder_loop0_spec (k : Array Std.U8 32#usize) (sw : Array Std.U32 254#usize)
    (hsw : SwapsOk k sw) {x1 : field.FieldElement} {u : F} (h1 : Elem x1 u)
    (x2 z2 x3 z3 : field.FieldElement) (t : Std.Usize) (s : St p) (h2 : 2 ≤ t.val)
    (h253 : t.val ≤ 253) (hs : s.swap = prevB k t.val) (hr : Rep x2 z2 x3 z3 s) :
    x25519.ladder_loop0 x1 x2 z2 x3 z3 sw t ⦃ r =>
      Rep r.1 r.2.1 r.2.2.1 r.2.2.2 (range a24F u (leNat k) 3 (t.val - 2) s) ⦄ := by
  unfold x25519.ladder_loop0
  apply loop.spec_decr_nat
    (fun (x : field.FieldElement × field.FieldElement × field.FieldElement ×
      field.FieldElement × Std.Usize) => x.2.2.2.2.val)
    (fun x => 2 ≤ x.2.2.2.2.val ∧ x.2.2.2.2.val ≤ 253 ∧ ∃ s' : St p,
      s'.swap = prevB k x.2.2.2.2.val ∧ Rep x.1 x.2.1 x.2.2.1 x.2.2.2.1 s' ∧
      range a24F u (leNat k) 3 (x.2.2.2.2.val - 2) s' =
        range a24F u (leNat k) 3 (t.val - 2) s)
  · rintro ⟨x2, z2, x3, z3, t'⟩ ⟨h2', h253', s', hs', ⟨hx2, hz2, hx3, hz3⟩, hrange⟩
    simp only at h2' h253' hs' hx2 hz2 hx3 hz3 hrange ⊢
    unfold x25519.ladder_loop0.body
    rw [low_bits_eq]
    split
    · rename_i hge
      have h3 : 3 ≤ t'.val := by scalar_tac
      step with swap_at_spec k sw hsw t' (by omega) h253' as ⟨v, hv⟩
      simp only [lift, bind_ok]
      have hvv : (core.convert.num.FromU64U32.from v).val = s'.swap ^^^ bit (leNat k) t'.val := by
        rw [core.convert.num.FromU64U32.from_val_eq, hv, hs']
        unfold sv; rw [if_neg (by omega)]; rfl
      have hvle : (core.convert.num.FromU64U32.from v).val ≤ 1 := by
        rw [hvv, hs']; exact xor_le_one (prevB_le _ _) (bit_le_one _ _)
      step with swap_elem_spec hx2 hx3 _ hvle as ⟨x21, x31, hx21, hx31⟩
      step with swap_elem_spec hz2 hz3 _ hvle as ⟨z21, z31, hz21, hz31⟩
      step with ladder_step_spec h1 hx21 hz21 hx31 hz31 as ⟨x22, z22, x32, z32, ha, hb, hc, hd⟩
      step as ⟨t1, ht1⟩
      refine ⟨by scalar_tac, by scalar_tac, ⟨step a24F u (bit (leNat k) t'.val) s', ?_, ?_, ?_⟩,
        by scalar_tac⟩
      · show bit (leNat k) t'.val = prevB k t1.val
        unfold prevB; rw [if_neg (by scalar_tac), show t1.val + 1 = t'.val by scalar_tac]; rfl
      · rw [hvv] at ha hb hc hd
        exact ⟨ha, hb, hc, hd⟩
      · rw [← hrange, show t'.val - 2 = (t1.val - 2) + 1 by scalar_tac, range_succ,
          show 3 + (t1.val - 2) = t'.val by scalar_tac]
    · rw [WP.spec_ok]
      have : t'.val = 2 := by scalar_tac
      rw [this] at hrange
      rw [← hrange]
      exact ⟨hx2, hz2, hx3, hz3⟩
  · exact ⟨h2, h253, s, hs, hr, rfl⟩

/-- `n` doublings. -/
def dblN (n : Nat) (xz : F × F) : F × F := (fun xz => dbl a24F xz.1 xz.2)^[n] xz

theorem ladder_loop1_spec (x2 z2 : field.FieldElement) (xz : F × F) (j : Std.Usize)
    (hj : j.val ≤ 3) (hx : Elem x2 (dblN j.val xz).1) (hz : Elem z2 (dblN j.val xz).2) :
    x25519.ladder_loop1 x2 z2 j ⦃ r => Elem r.1 (dblN 3 xz).1 ∧ Elem r.2 (dblN 3 xz).2 ⦄ := by
  unfold x25519.ladder_loop1
  apply loop.spec_decr_nat
    (fun (x : field.FieldElement × field.FieldElement × Std.Usize) => 3 - x.2.2.val)
    (fun x => x.2.2.val ≤ 3 ∧ Elem x.1 (dblN x.2.2.val xz).1 ∧ Elem x.2.1 (dblN x.2.2.val xz).2)
  · rintro ⟨x2, z2, j'⟩ ⟨hj', hx', hz'⟩
    simp only at hj' hx' hz' ⊢
    unfold x25519.ladder_loop1.body
    rw [low_bits_eq]
    split
    · step with double_spec hx' hz' as ⟨x21, z21, ha, hb⟩
      step as ⟨j1, hj1⟩
      have hd : dblN j1.val xz = dbl a24F (dblN j'.val xz).1 (dblN j'.val xz).2 := by
        rw [show j1.val = j'.val + 1 by scalar_tac, dblN, Function.iterate_succ_apply']; rfl
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩ <;> rw [hd] <;> assumption
    · rw [WP.spec_ok]
      have : j'.val = 3 := by scalar_tac
      rw [this] at hx' hz'
      exact ⟨hx', hz'⟩
  · exact ⟨hj, hx, hz⟩

theorem rustLadder_eq (k : Nat) (u : F) :
    rustLadder a24F k u =
      dbl3 a24F ((cs (range a24F u k 3 251 (rustInit a24F u)).swap
          (range a24F u k 3 251 (rustInit a24F u)).x₂ (range a24F u k 3 251 (rustInit a24F u)).x₃).1,
        (cs (range a24F u k 3 251 (rustInit a24F u)).swap
          (range a24F u k 3 251 (rustInit a24F u)).z₂
            (range a24F u k 3 251 (rustInit a24F u)).z₃).1) := rfl

/-- `x25519::ladder` computes the Rust ladder `rustLadder` in `F` for every scalar array. -/
theorem ladder_spec (k : Array Std.U8 32#usize) {x1 : field.FieldElement} {u : F}
    (h1 : Elem x1 u) :
    x25519.ladder k x1 ⦃ r =>
      Elem r.1 (rustLadder a24F (leNat k) u).1 ∧ Elem r.2 (rustLadder a24F (leNat k) u).2 ⦄ := by
  unfold x25519.ladder ecc_25519.field.radix51.FieldElement.ONE
  simp only [bind_ok]
  step with double_spec h1 elem_one as ⟨x11, z2, hx11, hz2⟩
  step with swap_words_spec k (Array.repeat 254#usize 0#u32) as ⟨sw, hsw⟩
  rw [top_step_eq]
  step with ladder_loop0_spec k sw hsw h1 x11 z2 x1 field.radix51.FieldElement.ONE 253#usize
    (rustInit a24F u) (by simp) (by simp) rfl ⟨hx11, hz2, h1, elem_one⟩
    as ⟨x2, z21, x3, z3, hR⟩
  rw [show (253 : Nat) - 2 = 251 from rfl] at hR
  have hrs : (range a24F u (leNat k) 3 251 (rustInit a24F u)).swap = kbit k 3 :=
    range_swap a24F u (leNat k) 3 250 (rustInit a24F u)
  rw [rustLadder_eq]
  generalize range a24F u (leNat k) 3 251 (rustInit a24F u) = st at hR hrs ⊢
  obtain ⟨hx2, hz21, hx3, hz3⟩ := hR
  rw [low_bits_eq]
  step as ⟨i, hi⟩
  step with swap_at_spec k sw hsw i (by scalar_tac) (by scalar_tac) as ⟨v, hv⟩
  simp only [lift, bind_ok]
  step with wipe_spec U32.Insts.Ct_wipeWipePlain 0#u32 rfl sw
  have hvv : (core.convert.num.FromU64U32.from v).val = st.swap := by
    rw [core.convert.num.FromU64U32.from_val_eq, hv, hrs, show i.val = 2 by scalar_tac]; rfl
  have hvle : (core.convert.num.FromU64U32.from v).val ≤ 1 := by
    rw [hvv, hrs]; exact bit_le_one _ _
  step with swap_elem_spec hx2 hx3 _ hvle as ⟨x21, x31, hx21, _⟩
  step with swap_elem_spec hz21 hz3 _ hvle as ⟨z22, z31, hz22, _⟩
  rw [hvv] at hx21 hz22
  apply WP.spec_mono (ladder_loop1_spec x21 z22
    ((cs st.swap st.x₂ st.x₃).1, (cs st.swap st.z₂ st.z₃).1) 0#usize (by simp) hx21 hz22)
  intro r hr
  exact hr

end x25519
