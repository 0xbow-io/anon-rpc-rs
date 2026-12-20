import Sha1.Proofs.Word

/-!
# The SHA-1 compression function

`sha1.portable` (`src/lib.rs`) equals the specification's `Spec.compress` on every state and
every 64-byte block, and returns normally. `sha1.compress` runs it over every block in order,
unless the CPU has `FEAT_SHA1`, where it calls the kernel: `compress_spec` covers that path under
`KernelOk`, and `compress_portable_spec` the portable path outright.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec

namespace Sha1

/-- Section 6.1.2 step 1's `W_t`, by recursion on `t`. -/
def sch (M : Block32) (t : Nat) : UInt32 :=
  if h : t < 16 then M[t] else
    Spec.rotl32 1 (sch M (t - 3) ^^^ sch M (t - 8) ^^^ sch M (t - 14) ^^^ sch M (t - 16))
termination_by t
decreasing_by all_goals omega

theorem sch_lt (M : Block32) (t : Nat) (h : t < 16) : sch M t = M[t] := by
  rw [sch]; simp [h]

theorem sch_ge (M : Block32) (t : Nat) (h : 16 ≤ t) :
    sch M t =
      Spec.rotl32 1 (sch M (t - 3) ^^^ sch M (t - 8) ^^^ sch M (t - 14) ^^^ sch M (t - 16)) := by
  rw [sch]; simp [show ¬ t < 16 by omega]

/-- An invariant through a left fold, indexed by how many elements it has taken. -/
theorem foldl_inv {α β : Type _} (P : Nat → β → Prop) (f : β → α → β) :
    ∀ (l : List α) (k : Nat) (b : β), P k b →
      (∀ i (hi : i < l.length) b, P (k + i) b → P (k + i + 1) (f b l[i])) →
      P (k + l.length) (l.foldl f b)
  | [], k, b, h0, _ => by simpa using h0
  | a :: l, k, b, h0, hs => by
    have h1 : P (k + 1) (f b a) := by
      have := hs 0 (by simp) b (by simpa using h0)
      simpa only [List.getElem_cons_zero, Nat.add_zero] using this
    have := foldl_inv P f l (k + 1) (f b a) h1 (fun i hi b' hb' => by
      have e : k + (i + 1) = k + 1 + i := by omega
      have := hs (i + 1) (by simp; omega) b' (by rw [e]; exact hb')
      rw [e] at this
      simpa only [List.getElem_cons_succ] using this)
    have e : k + (a :: l).length = k + 1 + l.length := by simp; omega
    rw [e, List.foldl_cons]
    exact this

theorem schedule_eq (M : Block32) (t : Nat) (ht : t < 80) : (Spec.schedule M)[t] = sch M t := by
  have key := foldl_inv
    (fun k (W : Vector UInt32 80) => ∀ t (ht : t < 80), W[t] = if t < 16 + k then sch M t else 0)
    (fun W (j : Fin 64) => W.set (j.val + 16)
        (Spec.rotl32 1 (W[j.val + 16 - 3] ^^^ W[j.val + 16 - 8] ^^^ W[j.val + 16 - 14] ^^^
          W[j.val + 16 - 16])))
    (List.finRange 64) 0
    (Vector.ofFn fun t : Fin 80 => if h : t.val < 16 then M[t.val] else 0)
    (by
      intro t ht
      by_cases h : t < 16
      · simp [h, sch_lt]
      · simp [h])
    (by
      intro i hi W hW t ht
      simp only [List.getElem_finRange, Fin.cast_mk, Nat.zero_add] at hW ⊢
      simp only [List.length_finRange] at hi
      rw [Vector.getElem_set]
      by_cases e : i + 16 = t
      · subst e
        simp only [ite_true, show i + 16 < 16 + (i + 1) by omega]
        rw [sch_ge M (i + 16) (by omega), hW _ (by omega), hW _ (by omega), hW _ (by omega),
          hW _ (by omega)]
        simp [show i + 13 < 16 + i by omega, show i + 8 < 16 + i by omega,
          show i + 2 < 16 + i by omega, show i < 16 + i by omega]
      · simp only [e, ite_false, hW t ht]
        by_cases h1 : t < 16 + i
        · simp [h1, show t < 16 + (i + 1) by omega]
        · simp [h1, show ¬ t < 16 + (i + 1) by omega])
  have := key t ht
  simp only [List.length_finRange, Nat.zero_add, show t < 16 + 64 by omega, ite_true] at this
  exact this

theorem rounds_succ (H : Spec.HashValue) (M : Block32) (n : Nat) (hn : n < 80) :
    Spec.rounds (n + 1) H M = Spec.round n (Spec.rounds n H M) (sch M n) := by
  simp only [Spec.rounds, List.take_add_one, List.foldl_append]
  rw [List.getElem?_eq_getElem (by simpa using hn)]
  simp [schedule_eq M n hn]

theorem rounds_zero (H : Spec.HashValue) (M : Block32) :
    Spec.rounds 0 H M = Spec.Vars.ofHash H := by
  simp [Spec.rounds]

/-- A Rust hash state as the specification's hash value. -/
def hv (s : Array Std.U32 5#usize) : Spec.HashValue := Vector.ofFn fun j => w32 (s.val.getD j 0#u32)

/-- The specification's block from the first 64 bytes of `block`. -/
def blockOf (block : List Std.U8) : Block32 := Sha2Hmac.Model.block32 (block.map w8) 0

/-- Five Rust words as the specification's working variables. -/
def vars (a b c d e : Std.U32) : Spec.Vars := ⟨w32 a, w32 b, w32 c, w32 d, w32 e⟩

theorem take4 {α} (l : List α) (i : Nat) (h : i + 4 ≤ l.length) :
    (l.drop i).take 4 = [l[i], l[i + 1], l[i + 2], l[i + 3]] := by
  apply List.ext_getElem
  · simp; omega
  · intro k h1 h2
    simp only [List.length_take, List.length_drop] at h1
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp

theorem sch_load (block : Array Std.U8 64#usize) (j : Nat) (hj : j < 16) :
    sch (blockOf block.val) j = Sha2Hmac.Model.word32 (block.val.map w8) (4 * j) := by
  simp [sch_lt _ j hj, blockOf, Sha2Hmac.Model.block32]

/-- Section 6.1.2 step 1 for `t < 16`: the block's big-endian words. -/
theorem load_spec (block : Array Std.U8 64#usize) (w : Array Std.U32 80#usize) (t : Std.Usize)
    (ht : t.val ≤ 16) (hw : ∀ j < t.val, w32 (w.val[j]!) = sch (blockOf block.val) j) :
    sha1.portable_loop0 block w t ⦃ w' t' =>
      t'.val = 16 ∧ ∀ j < 16, w32 (w'.val[j]!) = sch (blockOf block.val) j ⦄ := by
  unfold sha1.portable_loop0
  apply loop.spec_decr_nat (fun (x : Array Std.U32 80#usize × Std.Usize) => 16 - x.2.val)
    (fun x => x.2.val ≤ 16 ∧ ∀ j < x.2.val, w32 (x.1.val[j]!) = sch (blockOf block.val) j)
  · rintro ⟨w, t⟩ ⟨ht, hw⟩
    simp only at ht hw ⊢
    unfold sha1.portable_loop0.body
    split
    · step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro j hj
      rw [a_post]
      by_cases hjt : j = t.val
      · subst hjt
        have e : w32 i8 = w32 (core.num.U32.from_be_bytes (Array.make 4#usize [i1, i3, i5, i7]
            (by simp))) := by
          simp only [w32, i8_post]; rfl
        simp_lists
        rw [e, w32_from_be_bytes, sch_load block _ (by scalar_tac), Sha2Hmac.Model.word32,
          take4 _ _ (by simp; scalar_tac)]
        simp [Array.make, i1_post, i3_post, i5_post, i7_post, i_post, i2_post, i4_post, i6_post]
      · have : j < t.val := by scalar_tac
        simp_lists
        have h := hw j this
        rwa [getElem!_pos w.val j (by scalar_tac)] at h
    · have : t.val = 16 := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨this, by simpa [this] using hw⟩
  · exact ⟨ht, hw⟩

/-- The Rust XORs the schedule words oldest first, section 6.1.2 newest first. -/
theorem xor_rev (a b c d : UInt32) : a ^^^ b ^^^ c ^^^ d = d ^^^ c ^^^ b ^^^ a := by
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_xor]
  ac_rfl

/-- Section 6.1.2 step 1 for `16 ≤ t ≤ 79`. -/
theorem expand_spec (M : Block32) (w : Array Std.U32 80#usize) (t : Std.Usize)
    (ht1 : 16 ≤ t.val) (ht : t.val ≤ 80) (hw : ∀ j < t.val, w32 (w.val[j]!) = sch M j) :
    sha1.portable_loop1 w t ⦃ w' => ∀ j < 80, w32 (w'.val[j]!) = sch M j ⦄ := by
  have hR : sha1.ROUNDS.val = 80 := by simp [sha1.ROUNDS]
  unfold sha1.portable_loop1
  apply loop.spec_decr_nat (fun (x : Array Std.U32 80#usize × Std.Usize) => 80 - x.2.val)
    (fun x => 16 ≤ x.2.val ∧ x.2.val ≤ 80 ∧ ∀ j < x.2.val, w32 (x.1.val[j]!) = sch M j)
  · rintro ⟨w, t⟩ ⟨ht1, ht, hw⟩
    simp only at ht1 ht hw ⊢
    unfold sha1.portable_loop1.body
    split
    · step*
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      intro j hj
      rw [a_post]
      by_cases hjt : j = t.val
      · subst hjt
        simp_lists
        have h3 := hw (t.val - 3) (by scalar_tac)
        have h8 := hw (t.val - 8) (by scalar_tac)
        have h14 := hw (t.val - 14) (by scalar_tac)
        have h16 := hw (t.val - 16) (by scalar_tac)
        have hx : w32 i10 = w32 i1 ^^^ w32 i3 ^^^ w32 i6 ^^^ w32 i9 := by
          simp only [w32, i10_post1, i7_post1, i4_post1]; rfl
        have e1 : w32 i1 = sch M (t.val - 16) := by
          rw [← h16, i1_post, getElem!_pos w.val (t.val - 16) (by scalar_tac)]; simp [i_post]
        have e3 : w32 i3 = sch M (t.val - 14) := by
          rw [← h14, i3_post, getElem!_pos w.val (t.val - 14) (by scalar_tac)]; simp [i2_post]
        have e6 : w32 i6 = sch M (t.val - 8) := by
          rw [← h8, i6_post, getElem!_pos w.val (t.val - 8) (by scalar_tac)]; simp [i5_post]
        have e9 : w32 i9 = sch M (t.val - 3) := by
          rw [← h3, i9_post, getElem!_pos w.val (t.val - 3) (by scalar_tac)]; simp [i8_post]
        rw [i11_post, w32_rotate_left _ _ (by simp) (by simp), hx, e1, e3, e6, e9,
          sch_ge M _ ht1, xor_rev]
        rfl
      · have : j < t.val := by scalar_tac
        simp_lists
        have h := hw j this
        rwa [getElem!_pos w.val j (by scalar_tac)] at h
    · have : t.val = 80 := by scalar_tac
      rw [WP.spec_ok]
      simpa [this] using hw
  · exact ⟨ht1, ht, hw⟩

@[simp] theorem w32_rotl1 (x : Std.U32) :
    w32 (core.num.U32.rotate_left x 1#u32) = Spec.rotl32 1 (w32 x) :=
  w32_rotate_left x 1#u32 (by simp) (by simp)

@[simp] theorem w32_rotl5 (x : Std.U32) :
    w32 (core.num.U32.rotate_left x 5#u32) = Spec.rotl32 5 (w32 x) :=
  w32_rotate_left x 5#u32 (by simp) (by simp)

@[simp] theorem w32_rotl30 (x : Std.U32) :
    w32 (core.num.U32.rotate_left x 30#u32) = Spec.rotl32 30 (w32 x) :=
  w32_rotate_left x 30#u32 (by simp) (by simp)

/-- One iteration of section 6.1.2 step 3 as the Rust writes it, given `f_t(b, c, d)` and `K_t`. -/
theorem round_eq (t : Nat) (a b c d e x f k : Std.U32) (hf : w32 f = Spec.f t (w32 b) (w32 c) (w32 d))
    (hk : w32 k = Spec.K t) :
    vars (core.num.U32.wrapping_add (core.num.U32.wrapping_add (core.num.U32.wrapping_add
        (core.num.U32.wrapping_add (core.num.U32.rotate_left a 5#u32) f) e) k) x) a
        (core.num.U32.rotate_left b 30#u32) c d =
      Spec.round t (vars a b c d e) (w32 x) := by
  simp only [vars, Spec.round, w32_wrapping_add, w32_rotl5, w32_rotl30, hf, hk]

/-- Section 6.1.2 step 3's iterations `t = 20 PART, …, 20 PART + 19`, from `t` on. -/
theorem rounds_loop_spec (H : Spec.HashValue) (M : Block32) (PART : Std.Usize)
    (hP : PART.val < 4) (w : Array Std.U32 80#usize) (hw : ∀ j < 80, w32 (w.val[j]!) = sch M j)
    (k0 k1 k2 k3 : Std.U32) (hk0 : w32 k0 = 0x5a827999) (hk1 : w32 k1 = 0x6ed9eba1)
    (hk2 : w32 k2 = 0x8f1bbcdc) (hk3 : w32 k3 = 0xca62c1d6)
    (a b c d e : Std.U32) (t : Std.Usize) (ht1 : 20 * PART.val ≤ t.val)
    (ht2 : t.val ≤ 20 * PART.val + 20) (hv : vars a b c d e = Spec.rounds t.val H M) :
    sha1.rounds_loop PART w a b c d e k0 k1 k2 k3 t ⦃ r =>
      vars r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 = Spec.rounds (20 * PART.val + 20) H M ⦄ := by
  have hR : sha1.ROUNDS_PER_PART.val = 20 := by simp [sha1.ROUNDS_PER_PART]
  unfold sha1.rounds_loop
  apply loop.spec_decr_nat
    (fun (x : Std.U32 × Std.U32 × Std.U32 × Std.U32 × Std.U32 × Std.Usize) =>
      20 * PART.val + 20 - x.2.2.2.2.2.val)
    (fun x => 20 * PART.val ≤ x.2.2.2.2.2.val ∧ x.2.2.2.2.2.val ≤ 20 * PART.val + 20 ∧
      vars x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 = Spec.rounds x.2.2.2.2.2.val H M)
  · rintro ⟨a, b, c, d, e, t⟩ ⟨ht1, ht2, hv⟩
    simp only at ht1 ht2 hv ⊢
    unfold sha1.rounds_loop.body
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    split
    · have htl : t.val < 20 * PART.val + 20 := by scalar_tac
      have ht80 : t.val < 80 := by omega
      obtain hP0 | hP0 | hP0 | hP0 :
          PART.val = 0 ∨ PART.val = 1 ∨ PART.val = 2 ∨ PART.val = 3 := by omega
      all_goals
        simp only [hP0, lift, bind_ok]
        step as ⟨x, hx⟩
        step as ⟨t1, ht1'⟩
        have hwx : w32 x = sch M t.val := by
          rw [← hw t.val ht80, hx, getElem!_pos w.val t.val (by scalar_tac)]
        refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
        rw [ht1', rounds_succ H M t.val ht80, ← hv, ← hwx]
        apply round_eq
        · simp only [Spec.f, w32_or, w32_and, w32_not, w32_xor, ch_or, maj_or, Spec.Parity]
          split <;> (try split) <;> (try split) <;> first | rfl | omega
        · simp only [Spec.K, hk0, hk1, hk2, hk3]
          split <;> (try split) <;> (try split) <;> first | rfl | omega
    · have : t.val = 20 * PART.val + 20 := by scalar_tac
      rw [WP.spec_ok]
      simpa [this] using hv
  · exact ⟨ht1, ht2, hv⟩

/-- The working variables of a Rust array of five words. -/
def varsOf (s : Array Std.U32 5#usize) : Spec.Vars :=
  vars s.val[0]! s.val[1]! s.val[2]! s.val[3]! s.val[4]!

theorem K_val : sha1.K.val.map w32 = [0x5a827999, 0x6ed9eba1, 0x8f1bbcdc, 0xca62c1d6] := by
  unfold sha1.K
  rfl

theorem K_get (n : Nat) (hn : n < 4) :
    w32 (sha1.K.val[n]'(by simp; omega)) =
      [0x5a827999, 0x6ed9eba1, 0x8f1bbcdc, 0xca62c1d6][n]'(by simp; omega) := by
  have := congrArg (fun l => l[n]?) K_val
  simp only [List.getElem?_map] at this
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
    at this
  exact Option.some.inj this

/-- Section 6.1.2 step 3's iterations `t = 20 PART, …, 20 PART + 19`. -/
theorem rounds_spec (H : Spec.HashValue) (M : Block32) (PART : Std.Usize) (hP : PART.val < 4)
    (working : Array Std.U32 5#usize) (w : Array Std.U32 80#usize)
    (hw : ∀ j < 80, w32 (w.val[j]!) = sch M j)
    (hv : varsOf working = Spec.rounds (20 * PART.val) H M) :
    sha1.rounds PART working w ⦃ r => varsOf r = Spec.rounds (20 * PART.val + 20) H M ⦄ := by
  have hR : sha1.ROUNDS_PER_PART.val = 20 := by simp [sha1.ROUNDS_PER_PART]
  unfold sha1.rounds
  step as ⟨a, a_post⟩
  step as ⟨b, b_post⟩
  step as ⟨c, c_post⟩
  step as ⟨d, d_post⟩
  step as ⟨e, e_post⟩
  step as ⟨k0, k0_post⟩
  step as ⟨k1, k1_post⟩
  step as ⟨k2, k2_post⟩
  step as ⟨k3, k3_post⟩
  step as ⟨t, t_post⟩
  step with rounds_loop_spec H M PART hP w hw k0 k1 k2 k3
    (by rw [k0_post, K_get 0 (by omega)]; rfl) (by rw [k1_post, K_get 1 (by omega)]; rfl)
    (by rw [k2_post, K_get 2 (by omega)]; rfl) (by rw [k3_post, K_get 3 (by omega)]; rfl)
    a b c d e t (by scalar_tac) (by scalar_tac) (by
      rw [show t.val = 20 * PART.val by scalar_tac, ← hv]
      simp [varsOf, a_post, b_post, c_post, d_post, e_post]) as ⟨a1, b1, c1, d1, e1, h⟩
  simpa [varsOf, Array.make] using h

/-- Section 6.1.2 step 4 from word `i` on: each word of the state plus the working variable. -/
theorem add_spec (s0 state working : Array Std.U32 5#usize) (i : Std.Usize) (hi : i.val ≤ 5)
    (h : ∀ j < 5, w32 (state.val[j]!) =
      if j < i.val then w32 (s0.val[j]!) + w32 (working.val[j]!) else w32 (s0.val[j]!)) :
    sha1.portable_loop2 state working i ⦃ r =>
      ∀ j < 5, w32 (r.val[j]!) = w32 (s0.val[j]!) + w32 (working.val[j]!) ⦄ := by
  unfold sha1.portable_loop2
  apply loop.spec_decr_nat (fun (x : Array Std.U32 5#usize × Std.Usize) => 5 - x.2.val)
    (fun x => x.2.val ≤ 5 ∧ ∀ j < 5, w32 (x.1.val[j]!) =
      if j < x.2.val then w32 (s0.val[j]!) + w32 (working.val[j]!) else w32 (s0.val[j]!))
  · rintro ⟨state, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    unfold sha1.portable_loop2.body
    step as ⟨s, s_post⟩
    split
    · step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro j hj
      rw [a_post]
      by_cases hji : j = i.val
      · subst hji
        simp_lists
        have hs := h i.val hj
        simp only [show ¬ i.val < i.val by omega, ite_false] at hs
        simp only [show i.val < i5.val by scalar_tac, ite_true]
        rw [i4_post, w32_wrapping_add, i2_post, i3_post,
          ← getElem!_pos state.val i.val (by scalar_tac),
          ← getElem!_pos working.val i.val (by scalar_tac), hs]
        simp only [getElem!_pos s0.val i.val (by scalar_tac)]
      · simp_lists
        have hj' := h j hj
        simp only [getElem!_pos state.val j (by scalar_tac), getElem!_pos s0.val j (by scalar_tac),
          getElem!_pos working.val j (by scalar_tac)] at hj'
        rw [hj']
        by_cases hjl : j < i.val
        · simp [hjl, show j < i5.val by scalar_tac]
        · simp [hjl, show ¬ j < i5.val by scalar_tac]
    · rw [WP.spec_ok]
      intro j hj
      rw [h j hj]
      simp [show j < i.val by scalar_tac]
  · exact ⟨hi, h⟩

theorem hv_get (s : Array Std.U32 5#usize) (j : Nat) (hj : j < 5) :
    (hv s)[j] = w32 (s.val[j]!) := by
  unfold hv
  rw [Vector.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
  rfl

/-- The compression function on one block: section 6.1.2 steps 1 to 4. -/
theorem portable_spec (state : Array Std.U32 5#usize) (block : Array Std.U8 64#usize) :
    sha1.portable state block ⦃ r => hv r = Spec.compress (hv state) (blockOf block.val) ⦄ := by
  unfold sha1.portable
  step with load_spec block (Array.repeat 80#usize 0#u32) 0#usize (by simp) (by simp)
    as ⟨w1, t, ht, hw1⟩
  step with expand_spec (blockOf block.val) w1 t (by omega) (by omega)
    (by rw [ht]; exact hw1) as ⟨w2, hw2⟩
  have h0 : varsOf state = Spec.rounds (20 * (0#usize).val) (hv state) (blockOf block.val) := by
    rw [show 20 * (0#usize).val = 0 by simp, rounds_zero]
    simp [varsOf, vars, Spec.Vars.ofHash, hv_get]
  have e1 : 20 * (1#usize).val = 20 * (0#usize).val + 20 := by simp
  have e2 : 20 * (2#usize).val = 20 * (1#usize).val + 20 := by simp
  have e3 : 20 * (3#usize).val = 20 * (2#usize).val + 20 := by simp
  have e4 : 20 * (3#usize).val + 20 = 80 := by simp
  step with rounds_spec _ _ 0#usize (by simp) state w2 hw2 h0 as ⟨r0, h0⟩
  step with rounds_spec _ _ 1#usize (by simp) r0 w2 hw2 (by rw [e1]; exact h0) as ⟨r1, h1⟩
  step with rounds_spec _ _ 2#usize (by simp) r1 w2 hw2 (by rw [e2]; exact h1) as ⟨r2, h2⟩
  step with rounds_spec _ _ 3#usize (by simp) r2 w2 hw2 (by rw [e3]; exact h2) as ⟨r3, h3⟩
  rw [show 20 * 3 + 20 = 80 from rfl] at h3
  apply WP.spec_mono (add_spec state state r3 0#usize (by simp) (by simp))
  intro r hr
  simp only [Spec.compress, ← h3]
  apply Vector.ext; intro j hj
  rw [hv_get r j hj, hr j hj]
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;>
    simp only [varsOf, vars, hv_get] <;> exact UInt32.add_comm _ _

/-- The blocks of a slice of 64-byte arrays as the specification's. -/
def blocksOf (blocks : List (Array Std.U8 64#usize)) : List Block32 :=
  blocks.map fun b => blockOf b.val

/-- The portable loop over the blocks from the iterator's position on. -/
theorem blocks_spec (state : Array Std.U32 5#usize)
    (iter : core.slice.iter.Iter (Array Std.U8 64#usize)) (hi : iter.i ≤ iter.slice.length) :
    sha1.compress_loop0 iter state ⦃ r =>
      hv r = (blocksOf (iter.slice.val.drop iter.i)).foldl Spec.compress (hv state) ⦄ := by
  unfold sha1.compress_loop0
  apply loop.spec_decr_nat
    (fun (x : core.slice.iter.Iter (Array Std.U8 64#usize) × Array Std.U32 5#usize) =>
      x.1.slice.length - x.1.i)
    (fun x => x.1.slice = iter.slice ∧ x.1.i ≤ iter.slice.length ∧
      (blocksOf (x.1.slice.val.drop x.1.i)).foldl Spec.compress (hv x.2) =
        (blocksOf (iter.slice.val.drop iter.i)).foldl Spec.compress (hv state))
  · rintro ⟨it, st⟩ ⟨hs, hi, h⟩
    simp only at hs hi h ⊢
    unfold sha1.compress_loop0.body core.slice.iter.IteratorSliceIter.next
    split
    · rename_i hlt
      have hlt' : it.i < it.slice.val.length := by rw [Slice.len_val] at hlt; exact hlt
      simp only [bind_ok]
      step with portable_spec st _ as ⟨st1, hst1⟩
      refine ⟨hs, ?_, ?_, ?_⟩
      · rw [← hs]; exact hlt'
      · rw [← h, List.drop_eq_getElem_cons hlt']
        simp only [blocksOf, List.map_cons, List.foldl_cons, hst1]
        rfl
      · have : it.slice.length = it.slice.val.length := rfl
        omega
    · rename_i hge
      have hge' : it.slice.val.length ≤ it.i := by
        have : it.slice.length = it.slice.val.length := rfl
        rw [Slice.len_val] at hge; omega
      simp only [bind_ok]
      rw [← h, List.drop_eq_nil_of_le hge']
      simp [blocksOf]
  · exact ⟨rfl, hi, rfl⟩

theorem compress_loop1_eq : sha1.compress_loop1 = sha1.compress_loop0 := by
  funext it st
  unfold sha1.compress_loop1 sha1.compress_loop0
  rfl

/-- `KernelOk`: on a CPU with `FEAT_SHA1`, the kernel computes the compression function over every
block in order. The fuzz differential checks it against the portable code and RustCrypto's
`sha1`; no proof here covers the kernel itself. -/
def KernelOk : Prop :=
  cpuHasSha1 = true → ∀ (state : Array Std.U32 5#usize) (blocks : Slice (Array Std.U8 64#usize)),
    kernelCompress state blocks ⦃ r => hv r = (blocksOf blocks.val).foldl Spec.compress (hv state) ⦄

/-- `compress` with the kernel ruled out: section 6.1.2 over every block, in order. -/
theorem compress_portable_spec (state : Array Std.U32 5#usize)
    (blocks : Slice (Array Std.U8 64#usize)) :
    sha1.compress state blocks false ⦃ r =>
      hv r = (blocksOf blocks.val).foldl Spec.compress (hv state) ⦄ := by
  unfold sha1.compress
  simp only [Bool.false_eq_true, ite_false, compress_loop1_eq]
  step as ⟨iter, hiter, hi0⟩
  apply WP.spec_mono (blocks_spec state iter (by simp [hi0]))
  intro r hr
  simpa [hiter, hi0] using hr

/-- `compress`: section 6.1.2 over every block, in order, by the portable code or, under
`KernelOk`, by the kernel. -/
theorem compress_spec (state : Array Std.U32 5#usize) (blocks : Slice (Array Std.U8 64#usize))
    (kernel : Bool) (hk : KernelOk) :
    sha1.compress state blocks kernel ⦃ r =>
      hv r = (blocksOf blocks.val).foldl Spec.compress (hv state) ⦄ := by
  cases kernel
  · exact compress_portable_spec state blocks
  · unfold sha1.compress
    simp only [ite_true, aarch64.available, bind_ok, aarch64.compress]
    split
    · rename_i hc
      exact hk hc state blocks
    · step as ⟨iter, hiter, hi0⟩
      apply WP.spec_mono (blocks_spec state iter (by simp [hi0]))
      intro r hr
      simpa [hiter, hi0] using hr

end Sha1
