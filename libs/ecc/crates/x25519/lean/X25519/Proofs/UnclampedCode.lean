/-
`src/unclamped.rs`'s ladder on the extracted code: for `N` of 254 or 257, `swap_words`,
`swap_at`, the loop and `ladder` compute RFC 7748 §5's ladder over `N − 1` bits in `F`, from the
same start state, so `multiply` returns the octets of `Montgomery.ladder a24 (N − 1) k u`. The
byte shifts `shift_left` and `shift_right` multiply and divide the integer of 32 octets by 8.
-/
import X25519.Proofs.LadderX25519
import Ecc25519.Proofs.Scalar

open Aeneas Aeneas.Std Result ControlFlow

namespace x25519

open _root_.ecc_25519

open Ecc25519 Ecc25519.Ladder

/-! ## Constants -/

theorem scalar_bits_eq : unclamped.SCALAR_BITS = 253#usize := by
  unfold unclamped.SCALAR_BITS; rfl

theorem cofactor_shift_eq : unclamped.COFACTOR_SHIFT = 3#u32 := by
  unfold unclamped.COFACTOR_SHIFT; rfl

/-! ## Swap bits -/

/-- The swap state before step `t` of a ladder over `B` bits: 0 before the first. -/
def uPrev (k : Array Std.U8 32#usize) (B t : Nat) : Nat := if t = B then 0 else kbit k t

/-- The swap bit stored for step `t`, and for the final swap back in entry 0. -/
def uSv (k : Array Std.U8 32#usize) (B t : Nat) : Nat :=
  if t = 0 then kbit k 0 else uPrev k B t ^^^ kbit k (t - 1)

theorem uPrev_le (k : Array Std.U8 32#usize) (B t : Nat) : uPrev k B t ≤ 1 := by
  unfold uPrev; split
  · exact Nat.zero_le _
  · exact bit_le_one _ _

/-- Bit 0 of each swap word is the swap bit `uSv`. -/
def USwapsOk {N : Std.Usize} (k : Array Std.U8 32#usize) (sw : Array Std.U32 N) : Prop :=
  ∀ t, t < N.val → (sw.val[t]!).val % 2 = uSv k (N.val - 1) t

theorem u_swap_at_spec {N : Std.Usize} (k : Array Std.U8 32#usize) (sw : Array Std.U32 N)
    (h : USwapsOk k sw) (t : Std.Usize) (ht : t.val < N.val) :
    unclamped.swap_at sw t ⦃ r => r.val = uSv k (N.val - 1) t.val ⦄ := by
  unfold unclamped.swap_at
  simp only [lift, bind_ok]
  step as ⟨i, hi⟩
  step with position_bits_spec t as ⟨i1, hi1⟩
  rw [core.convert.num.FromU64U32.from_val_eq, UScalar.val_and,
    show (1#u32 : Std.U32).val = 1 from rfl, Nat.and_one_is_mod, UScalar.val_xor, xor_mod_two,
    hi1, hi, ← getElem!_pos, h _ ht, Nat.xor_zero]

theorem u_swap_words_loop_spec {N : Std.Usize} (hN2 : 2 ≤ N.val) (hN : N.val ≤ 257)
    (k : Array Std.U8 32#usize) (sw : Array Std.U32 N) (prev : Std.U32) (t : Std.Usize)
    (ht : t.val < N.val) (hp : prev.val = uPrev k (N.val - 1) t.val)
    (hs : ∀ j, t.val < j → j < N.val → (sw.val[j]!).val % 2 = uSv k (N.val - 1) j) :
    unclamped.swap_words_loop k sw prev t ⦃ r => r.2.val = kbit k 0 ∧
      ∀ j, 0 < j → j < N.val → (r.1.val[j]!).val % 2 = uSv k (N.val - 1) j ⦄ := by
  unfold unclamped.swap_words_loop
  apply loop.spec_decr_nat
    (fun (x : Array Std.U32 N × Std.U32 × Std.Usize) => x.2.2.val)
    (fun x => x.2.2.val < N.val ∧ x.2.1.val = uPrev k (N.val - 1) x.2.2.val ∧
      ∀ j, x.2.2.val < j → j < N.val → (x.1.val[j]!).val % 2 = uSv k (N.val - 1) j)
  · rintro ⟨sw, prev, t⟩ ⟨ht, hp, hs⟩
    simp only at ht hp hs ⊢
    unfold unclamped.swap_words_loop.body
    split
    · rename_i hgt
      simp only [lift, bind_ok, ct_choice.barrier.hide]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      rw [index0_le_bytes, bind_ok]
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6, hi6'⟩
      step with position_bits_spec t as ⟨i9, hi9⟩
      step as ⟨a1, ha1⟩
      have hi2' : i2 = k.val[i.val / 8]! := by rw [← hi1, hi2, getElem!_pos]
      have hbyte : (⟨(core.convert.num.FromU64U8.from i2).bv.setWidth 8⟩ : Std.U8).val =
          i2.val := by
        show (BitVec.setWidth 8 (core.convert.num.FromU64U8.from i2).bv).toNat = _
        rw [BitVec.toNat_setWidth]
        have := core.convert.num.FromU64U8.from_val_eq i2
        have hlt := i2.hBounds
        simp only [UScalar.val] at this hlt ⊢
        rw [this]; exact Nat.mod_eq_of_lt hlt
      have hb : (core.convert.num.FromU32U8.from (i6 &&& 1#u8)).val = kbit k i.val := by
        rw [core.convert.num.FromU32U8.from_val_eq, UScalar.val_and,
          show (1#u8 : Std.U8).val = 1 from rfl, Nat.and_one_is_mod, hi6,
          Nat.shiftRight_eq_div_pow, kbit_eq k i.val (by scalar_tac), hi5, hbyte, hi2']
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · rw [hb]
        unfold uPrev
        rw [if_neg (by scalar_tac)]
      · intro j hj hj'
        rw [ha1]
        simp only [Array.set_val_eq]
        rw [getElem!_set_eq _ _ _ _ (by simp; omega)]
        by_cases hjt : j = t.val
        · subst hjt
          rw [if_pos rfl, UScalar.val_or, or_mod_two, hi9, Nat.or_zero,
            UScalar.val_xor, hb, hp, Nat.xor_comm]
          unfold uSv
          have := xor_le_one (uPrev_le k (N.val - 1) t.val) (bit_le_one (leNat k) i.val)
          change uPrev k (N.val - 1) t.val ^^^ kbit k i.val ≤ 1 at this
          rw [if_neg (by scalar_tac), show t.val - 1 = i.val by scalar_tac]
          exact Nat.mod_eq_of_lt (by omega)
        · rw [if_neg hjt]
          exact hs j (by scalar_tac) hj'
    · rw [WP.spec_ok]
      have : t.val = 0 := by scalar_tac
      refine ⟨?_, fun j hj hj' => hs j (by omega) hj'⟩
      rw [hp, this]
      unfold uPrev
      rw [if_neg (by omega)]
  · exact ⟨ht, hp, hs⟩

theorem u_assert_spec {N : Std.Usize} (hN : N.val = 254 ∨ N.val = 257) (i : Std.Usize)
    (hi : i.val = 254) :
    (if N = i then (ok () : Result Unit) else do
        let i1 ← unclamped.INTEGER_BITS
        let i2 ← i1 + 1#usize
        massert (N = i2)) ⦃ _ => True ⦄ := by
  split
  · rw [WP.spec_ok]; trivial
  · rename_i hne
    have h257 : N.val = 257 := by
      rcases hN with h | h
      · exact absurd (UScalar.eq_of_val_eq (by rw [h, hi])) hne
      · exact h
    unfold unclamped.INTEGER_BITS
    rw [field_bytes_eq]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    unfold massert
    rw [if_pos (UScalar.eq_of_val_eq (by rw [h257, hi2, hi1])), WP.spec_ok]
    trivial

theorem u_swap_words_spec {N : Std.Usize} (hN : N.val = 254 ∨ N.val = 257)
    (k : Array Std.U8 32#usize) (sw : Array Std.U32 N) :
    unclamped.swap_words k sw ⦃ r => USwapsOk k r ⦄ := by
  have hN2 : 2 ≤ N.val := by omega
  have hN257 : N.val ≤ 257 := by omega
  unfold unclamped.swap_words
  rw [scalar_bits_eq]
  step as ⟨i, hi⟩
  step with u_assert_spec hN i (by scalar_tac)
  step as ⟨t, ht⟩
  step with u_swap_words_loop_spec hN2 hN257 k sw 0#u32 t (by scalar_tac)
    (by unfold uPrev; rw [if_pos (by scalar_tac)]; rfl)
    (fun j hj hj' => by scalar_tac) as ⟨sw1, prev, hprev, hsw1⟩
  step with position_bits_spec 0#usize as ⟨i1, hi1⟩
  simp only [lift, bind_ok]
  step as ⟨sw2, hsw2⟩
  simp only [core.hint.black_box, bind_ok]
  show ok (id sw2) ⦃ r => USwapsOk k r ⦄
  rw [WP.spec_ok]
  intro j hj
  rw [show (id sw2) = sw2 from rfl, hsw2]
  simp only [Array.set_val_eq]
  rw [getElem!_set_eq _ _ _ _ (by simp; omega), show (0#usize : Std.Usize).val = 0 from rfl]
  by_cases hj0 : j = 0
  · subst hj0
    rw [if_pos rfl, UScalar.val_or, or_mod_two, hi1, hprev, Nat.or_zero]
    unfold uSv
    rw [if_pos rfl]
    have := bit_le_one (leNat k) 0
    change kbit k 0 ≤ 1 at this
    exact Nat.mod_eq_of_lt (by omega)
  · rw [if_neg hj0]
    exact hsw1 j (by omega) hj

/-! ## The ladder -/

/-- RFC 7748 §5's start state. -/
def uInit (u : F) : St p := { x₂ := 1, z₂ := 0, x₃ := u, z₃ := 1, swap := 0 }

/-- RFC 7748 §5's ladder over `B` bits in `F`, before the inversion: the projective `(x₂, z₂)`
after the final `cswap`. -/
def uLadder (B K : Nat) (u : F) : F × F :=
  let st := loop a24F u K B (uInit u)
  ((cs st.swap st.x₂ st.x₃).1, (cs st.swap st.z₂ st.z₃).1)

theorem loop_eq_range (a24 x₁ : F) (K B : Nat) (st : St p) :
    loop a24 x₁ K B st = range a24 x₁ K 0 B st := by
  have h := loop_add a24 x₁ K 0 B st
  rw [Nat.zero_add] at h
  exact h

theorem u_ladder_loop_spec {N : Std.Usize} (k : Array Std.U8 32#usize) (sw : Array Std.U32 N)
    (hsw : USwapsOk k sw) {x1 : field.FieldElement} {u : F} (h1 : Elem x1 u)
    (x2 z2 x3 z3 : field.FieldElement) (t : Std.Usize) (s : St p) (ht : t.val < N.val)
    (hs : s.swap = uPrev k (N.val - 1) t.val) (hr : Rep x2 z2 x3 z3 s) :
    unclamped.ladder_loop x1 x2 z2 x3 z3 sw t ⦃ r =>
      Rep r.1 r.2.1 r.2.2.1 r.2.2.2 (range a24F u (leNat k) 0 t.val s) ⦄ := by
  unfold unclamped.ladder_loop
  apply loop.spec_decr_nat
    (fun (x : field.FieldElement × field.FieldElement × field.FieldElement ×
      field.FieldElement × Std.Usize) => x.2.2.2.2.val)
    (fun x => x.2.2.2.2.val < N.val ∧ ∃ s' : St p,
      s'.swap = uPrev k (N.val - 1) x.2.2.2.2.val ∧ Rep x.1 x.2.1 x.2.2.1 x.2.2.2.1 s' ∧
      range a24F u (leNat k) 0 x.2.2.2.2.val s' = range a24F u (leNat k) 0 t.val s)
  · rintro ⟨x2, z2, x3, z3, t'⟩ ⟨ht', s', hs', ⟨hx2, hz2, hx3, hz3⟩, hrange⟩
    simp only at ht' hs' hx2 hz2 hx3 hz3 hrange ⊢
    unfold unclamped.ladder_loop.body
    split
    · rename_i hgt
      step with u_swap_at_spec k sw hsw t' ht' as ⟨v, hv⟩
      have hvv : v.val = s'.swap ^^^ bit (leNat k) (t'.val - 1) := by
        rw [hv, hs']
        unfold uSv; rw [if_neg (by scalar_tac)]; rfl
      have hvle : v.val ≤ 1 := by
        rw [hvv, hs']; exact xor_le_one (uPrev_le _ _ _) (bit_le_one _ _)
      step with swap_elem_spec hx2 hx3 _ hvle as ⟨x21, x31, hx21, hx31⟩
      step with swap_elem_spec hz2 hz3 _ hvle as ⟨z21, z31, hz21, hz31⟩
      step with ladder_step_spec h1 hx21 hz21 hx31 hz31 as ⟨x22, z22, x32, z32, ha, hb, hc, hd⟩
      step as ⟨t1, ht1⟩
      refine ⟨by scalar_tac, ⟨step a24F u (bit (leNat k) (t'.val - 1)) s', ?_, ?_, ?_⟩,
        by scalar_tac⟩
      · show bit (leNat k) (t'.val - 1) = uPrev k (N.val - 1) t1.val
        unfold uPrev; rw [if_neg (by scalar_tac), show t1.val = t'.val - 1 by scalar_tac]; rfl
      · rw [hvv] at ha hb hc hd
        exact ⟨ha, hb, hc, hd⟩
      · rw [← hrange]
        have e : t'.val = t1.val + 1 := by scalar_tac
        rw [e, range_succ, Nat.zero_add, Nat.add_sub_cancel]
    · rw [WP.spec_ok]
      have : t'.val = 0 := by scalar_tac
      rw [this] at hrange
      rw [← hrange]
      exact ⟨hx2, hz2, hx3, hz3⟩
  · exact ⟨ht, s, hs, hr, rfl⟩

/-- `unclamped::ladder` computes RFC 7748 §5's ladder over `N − 1` bits in `F`. -/
theorem u_ladder_spec {N : Std.Usize} (hN : N.val = 254 ∨ N.val = 257)
    (k : Array Std.U8 32#usize) {x1 : field.FieldElement} {u : F} (h1 : Elem x1 u) :
    unclamped.ladder N k x1 ⦃ r =>
      Elem r.1 (uLadder (N.val - 1) (leNat k) u).1 ∧
        Elem r.2 (uLadder (N.val - 1) (leNat k) u).2 ⦄ := by
  have hN2 : 2 ≤ N.val := by omega
  unfold unclamped.ladder ecc_25519.field.radix51.FieldElement.ONE
    ecc_25519.field.radix51.FieldElement.ZERO
  simp only [bind_ok]
  step with u_swap_words_spec hN k (Array.repeat N 0#u32) as ⟨sw, hsw⟩
  step as ⟨t, ht⟩
  step with u_ladder_loop_spec k sw hsw h1 field.radix51.FieldElement.ONE
    field.radix51.FieldElement.ZERO x1 field.radix51.FieldElement.ONE t (uInit u)
    (by scalar_tac) (by unfold uPrev; rw [if_pos (by scalar_tac)]; rfl)
    ⟨elem_one, zero_elem, h1, elem_one⟩ as ⟨x2, z2, x3, z3, hR⟩
  rw [show t.val = N.val - 1 by scalar_tac, ← loop_eq_range] at hR
  have hrs0 : (loop a24F u (leNat k) (N.val - 1) (uInit u)).swap = kbit k 0 := by
    rw [loop_eq_range, show N.val - 1 = (N.val - 2) + 1 by omega]
    exact range_swap a24F u (leNat k) 0 (N.val - 2) (uInit u)
  unfold uLadder
  generalize loop a24F u (leNat k) (N.val - 1) (uInit u) = st at hR hrs0 ⊢
  have hrs : st.swap = kbit k 0 := hrs0
  obtain ⟨hx2, hz2, hx3, hz3⟩ := hR
  step with u_swap_at_spec k sw hsw 0#usize (by scalar_tac) as ⟨v, hv⟩
  step with wipe_spec U32.Insts.Ct_wipeWipePlain 0#u32 rfl sw
  have hvv : v.val = st.swap := by
    rw [hv, hrs]; unfold uSv; rw [if_pos rfl]
  have hvle : v.val ≤ 1 := by rw [hvv, hrs]; exact bit_le_one _ _
  step with swap_elem_spec hx2 hx3 _ hvle as ⟨x21, x31, hx21, _⟩
  step with swap_elem_spec hz2 hz3 _ hvle as ⟨z21, z31, hz21, _⟩
  rw [hvv] at hx21 hz21
  exact ⟨hx21, hz21⟩

end x25519
