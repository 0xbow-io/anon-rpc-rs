import Sha2Hmac.Proofs.Word

/-!
# The SHA-512 compression function

`sha512.compress_block` (`src/sha512.rs`) equals the specification's `Sha512.compress` on every
state and every 128-byte block, and returns normally.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec sha2_hmac

namespace Sha2Hmac.C512

theorem big_sigma0_eq (x : Std.U64) : sha512.big_sigma0 x = ok (u64 (Sha512.Sigma0 (w64 x))) := by
  simp only [sha512.big_sigma0, lift, bind_ok]
  congr 1

theorem big_sigma1_eq (x : Std.U64) : sha512.big_sigma1 x = ok (u64 (Sha512.Sigma1 (w64 x))) := by
  simp only [sha512.big_sigma1, lift, bind_ok]
  congr 1

theorem small_sigma0_eq (x : Std.U64) :
    sha512.small_sigma0 x = ok (u64 (Sha512.sigma0 (w64 x))) := by
  simp only [sha512.small_sigma0, lift, bind_ok, shr_u64 x 7#i32 7 (by simp) (by omega)]
  congr 1

theorem small_sigma1_eq (x : Std.U64) :
    sha512.small_sigma1 x = ok (u64 (Sha512.sigma1 (w64 x))) := by
  simp only [sha512.small_sigma1, lift, bind_ok, shr_u64 x 6#i32 6 (by simp) (by omega)]
  congr 1

theorem ch_eq (x y z : Std.U64) : sha512.ch x y z = ok (u64 (Sha512.Ch (w64 x) (w64 y) (w64 z))) := by
  simp only [sha512.ch, lift, bind_ok]
  congr 1

/-- Section 6.2.2 step 1's `W_t`, by recursion on `t`. -/
def sch (M : Block64) (t : Nat) : UInt64 :=
  if h : t < 16 then M[t] else
    Sha512.sigma1 (sch M (t - 2)) + sch M (t - 7) + Sha512.sigma0 (sch M (t - 15)) + sch M (t - 16)
termination_by t
decreasing_by all_goals omega

theorem sch_lt (M : Block64) (t : Nat) (h : t < 16) : sch M t = M[t] := by
  rw [sch]; simp [h]

theorem sch_ge (M : Block64) (t : Nat) (h : 16 ≤ t) :
    sch M t = Sha512.sigma1 (sch M (t - 2)) + sch M (t - 7) + Sha512.sigma0 (sch M (t - 15)) +
      sch M (t - 16) := by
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

theorem schedule_eq (M : Block64) (t : Nat) (ht : t < 80) : (Sha512.schedule M)[t] = sch M t := by
  have key := foldl_inv
    (fun k (W : Vector UInt64 80) => ∀ t (ht : t < 80), W[t] = if t < 16 + k then sch M t else 0)
    (fun W (j : Fin 64) => W.set (j.val + 16)
        (Sha512.sigma1 W[j.val + 16 - 2] + W[j.val + 16 - 7] + Sha512.sigma0 W[j.val + 16 - 15] +
          W[j.val + 16 - 16]))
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
        simp [show i + 14 < 16 + i by omega, show i + 9 < 16 + i by omega,
          show i + 1 < 16 + i by omega, show i < 16 + i by omega]
      · simp only [e, ite_false, hW t ht]
        by_cases h1 : t < 16 + i
        · simp [h1, show t < 16 + (i + 1) by omega]
        · simp [h1, show ¬ t < 16 + (i + 1) by omega])
  have := key t ht
  simp only [List.length_finRange, Nat.zero_add, show t < 16 + 64 by omega, ite_true] at this
  exact this

theorem rounds_succ (H : Sha512.HashValue) (M : Block64) (n : Nat) (hn : n < 80) :
    Sha512.rounds (n + 1) H M = Sha512.round (Sha512.rounds n H M) Sha512.K[n] (sch M n) := by
  simp only [Sha512.rounds, List.take_add_one, List.foldl_append]
  rw [List.getElem?_eq_getElem (by simpa using hn)]
  simp [schedule_eq M n hn]

theorem rounds_zero (H : Sha512.HashValue) (M : Block64) :
    Sha512.rounds 0 H M = Sha512.Vars.ofHash H := by
  simp [Sha512.rounds]

/-- The Rust working variables as the specification's; `bc` has no counterpart there. -/
def vars (v : sha512.Vars) : Sha512.Vars :=
  ⟨w64 v.a, w64 v.b, w64 v.c, w64 v.d, w64 v.e, w64 v.f, w64 v.g, w64 v.h⟩

/-- `bc` caches `b ⊕ c` for the next round's `Maj`. -/
def BcOk (v : sha512.Vars) : Prop := w64 v.bc = w64 v.b ^^^ w64 v.c

theorem round_spec (v : sha512.Vars) (kw : Std.U64) (Kt Wt : UInt64) (hkw : w64 kw = Kt + Wt)
    (hbc : BcOk v) :
    sha512.round v kw ⦃ v' => vars v' = Sha512.round (vars v) Kt Wt ∧ BcOk v' ⦄ := by
  simp only [sha512.round, lift, bind_ok, big_sigma1_eq, ch_eq, big_sigma0_eq, WP.spec_ok]
  refine ⟨?_, rfl⟩
  simp only [vars, Sha512.round, Sha512.Maj, BcOk] at hbc ⊢
  simp only [w64_wrapping_add, w64_u64, w64_and, w64_xor, hkw, hbc, maj64, UInt64.add_assoc]

/-- The schedule index slot `j` of the Rust's 16-word window holds before step `n`: `j` itself
until the window first wraps, then the latest `t < n` with `t ≡ j (mod 16)`. -/
def pos (n j : Nat) : Nat := if n ≤ 16 then j else n - 1 - (n - 1 - j) % 16

/-- The window before step `n` holds `W_{pos n j}` in slot `j`. -/
def Window (M : Block64) (n : Nat) (w : Array Std.U64 16#usize) : Prop :=
  w.val = List.ofFn fun j : Fin 16 => u64 (sch M (pos n j.val))

theorem pos_step (n j : Nat) (hj : j < 16) (hne : j ≠ n % 16) : pos (n + 1) j = pos n j := by
  unfold pos; split <;> split <;> omega

theorem pos_self (n : Nat) : pos (n + 1) (n % 16) = n := by
  unfold pos; split <;> omega

theorem window_get (M : Block64) (n : Nat) (w : Array Std.U64 16#usize) (hw : Window M n w)
    (k : Nat) (hk : k < w.val.length) : w.val[k] = u64 (sch M (pos n k)) := by
  simp only [Window] at hw
  simp only [hw, List.getElem_ofFn]

theorem window_succ (M : Block64) (n : Nat) (w : Array Std.U64 16#usize) (hw : Window M n w)
    (i : Std.Usize) (hi : i.val = n % 16) (x : Std.U64) (hx : x = u64 (sch M n)) :
    Window M (n + 1) (w.set i x) := by
  simp only [Window] at hw ⊢
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [Array.set_val_eq, List.getElem_set, List.getElem_ofFn]
    split
    · rename_i e
      rw [hx, ← e, hi, pos_self]
    · rename_i e
      simp only [List.length_ofFn] at h2
      rw [pos_step n k h2 (by omega)]
      simp only [hw, List.getElem_ofFn]

theorem window_same (M : Block64) (n : Nat) (hn : n < 16) (w : Array Std.U64 16#usize)
    (hw : Window M n w) : Window M (n + 1) w := by
  simp only [Window] at hw ⊢
  rw [hw]
  congr 1; funext j
  simp [pos, show n ≤ 16 by omega, show n + 1 ≤ 16 by omega]

theorem word_spec (M : Block64) (w : Array Std.U64 16#usize) (t : Std.Usize) (ht : t.val < 80)
    (hw : Window M t.val w) :
    sha512.word w t ⦃ x w' => w64 x = sch M t.val ∧ Window M (t.val + 1) w' ⦄ := by
  unfold sha512.word
  simp only [small_sigma1_eq, small_sigma0_eq, lift, bind_ok]
  step as ⟨i, hi⟩
  split
  · rename_i h16
    have hn : 16 ≤ t.val := by scalar_tac
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨x2, hx2⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step as ⟨x7, hx7⟩
    step as ⟨i9, hi9⟩
    step as ⟨i10, hi10⟩
    step as ⟨x15, hx15⟩
    step as ⟨x16, hx16⟩
    step as ⟨w1, hw1⟩
    step as ⟨r, hr⟩
    have p2 : pos t.val i3.val = t.val - 2 := by unfold pos; split <;> omega
    have p7 : pos t.val i6.val = t.val - 7 := by unfold pos; split <;> omega
    have p15 : pos t.val i10.val = t.val - 15 := by unfold pos; split <;> omega
    have p16 : pos t.val i.val = t.val - 16 := by unfold pos; split <;> omega
    rw [window_get M _ w hw, p2] at hx2
    rw [window_get M _ w hw, p7] at hx7
    rw [window_get M _ w hw, p15] at hx15
    rw [window_get M _ w hw, p16] at hx16
    have hv : core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (u64 (Sha512.sigma1 (w64 x2))) x7) (u64 (Sha512.sigma0 (w64 x15)))) x16 =
        u64 (sch M t.val) := by
      apply w64_inj
      rw [sch_ge M t.val hn, hx2, hx7, hx15, hx16]
      simp
    rw [hv] at hw1
    subst hw1
    refine ⟨?_, window_succ M t.val w hw i hi _ rfl⟩
    rw [hr]
    simp [Array.set_val_eq]
  · rename_i h16
    have hn : t.val < 16 := by scalar_tac
    step as ⟨r, hr⟩
    refine ⟨?_, window_same M t.val hn w hw⟩
    rw [hr, window_get M _ w hw]
    simp [pos, show t.val ≤ 16 by omega, hi, Nat.mod_eq_of_lt hn]

theorem K_eq : sha512.K.val.map w64 = Sha512.K.toList := by
  unfold sha512.K
  rfl

theorem K_get (n : Nat) (hn : n < sha512.K.val.length) :
    w64 sha512.K.val[n] = Sha512.K[n]'(by simpa using hn) := by
  have := congrArg (fun l => l[n]?) K_eq
  simp only [List.getElem?_map, List.getElem?_eq_getElem hn, Option.map_some,
    Vector.getElem?_toList] at this
  rw [Vector.getElem?_eq_getElem (by simpa using hn)] at this
  exact Option.some.inj this

/-- What holds before step `n`: the specification's working variables after `n` rounds, the
cached `b ⊕ c`, and the schedule window. -/
def Inv (H : Sha512.HashValue) (M : Block64) (n : Nat) (v : sha512.Vars)
    (w : Array Std.U64 16#usize) : Prop :=
  vars v = Sha512.rounds n H M ∧ BcOk v ∧ Window M n w

theorem step_spec (H : Sha512.HashValue) (M : Block64) (v : sha512.Vars)
    (w : Array Std.U64 16#usize) (t : Std.Usize) (ht : t.val < 80) (h : Inv H M t.val v w) :
    sha512.step v w sha512.K t ⦃ v' w' => Inv H M (t.val + 1) v' w' ⦄ := by
  obtain ⟨hv, hbc, hw⟩ := h
  unfold sha512.step
  step as ⟨k, hk⟩
  step with word_spec M w t ht hw as ⟨x, w1, hx, hw1⟩
  simp only [lift, bind_ok]
  step with round_spec v (core.num.U64.wrapping_add k x) Sha512.K[t.val] (sch M t.val) (by
    rw [w64_wrapping_add, hx, hk, K_get]) hbc as ⟨v1, hv1, hbc1⟩
  refine ⟨?_, hbc1, hw1⟩
  rw [hv1, hv, rounds_succ H M t.val ht]

theorem step_spec' {H : Sha512.HashValue} {M : Block64} {v : sha512.Vars}
    {w : Array Std.U64 16#usize} {n : Nat} (h : Inv H M n v w) (t : Std.Usize) (ht : t.val = n)
    (hn : n < 80) :
    sha512.step v w sha512.K t ⦃ v' w' => Inv H M (n + 1) v' w' ⦄ := by
  subst ht; exact step_spec H M v w t hn h

/-- A Rust hash state as the specification's hash value. -/
def hv (s : Array Std.U64 8#usize) : Sha512.HashValue := Vector.ofFn fun j => w64 (s.val.getD j 0#u64)

/-- The specification's block from the first 128 bytes of `block`. -/
def blockOf (block : List Std.U8) : Block64 := Model.block64 (block.map w8) 0

theorem take8 {α} (l : List α) (i : Nat) (h : i + 8 ≤ l.length) :
    (l.drop i).take 8 =
      [l[i], l[i + 1], l[i + 2], l[i + 3], l[i + 4], l[i + 5], l[i + 6], l[i + 7]] := by
  apply List.ext_getElem
  · simp; omega
  · intro k h1 h2
    simp only [List.length_take, List.length_drop] at h1
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem load_block_loop_spec (b : Slice Std.U8) (hb : b.length = 128) (w : Array Std.U64 16#usize)
    (i : Std.Usize) (hi : i.val ≤ 16)
    (hw : ∀ j < i.val, w64 (w.val[j]!) = Model.word64 (b.val.map w8) (8 * j)) :
    sha512.load_block_loop b w i ⦃ w' => ∀ j < 16,
      w64 (w'.val[j]!) = Model.word64 (b.val.map w8) (8 * j) ⦄ := by
  unfold sha512.load_block_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 16#usize × Std.Usize) => 16 - x.2.val)
    (fun x => x.2.val ≤ 16 ∧
      ∀ j < x.2.val, w64 (x.1.val[j]!) = Model.word64 (b.val.map w8) (8 * j))
  · rintro ⟨w, i⟩ ⟨hi, hw⟩
    simp only at hi hw ⊢
    unfold sha512.load_block_loop.body
    split
    · step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro j hj
      rw [a_post]
      by_cases hji : j = i.val
      · subst hji
        have e : w64 i17 = w64 (core.num.U64.from_be_bytes (Array.make 8#usize
            [i2, i4, i6, i8, i10, i12, i14, i16] (by simp))) := by
          simp only [w64, i17_post]; rfl
        simp_lists
        rw [e, w64_from_be_bytes, Model.word64, take8 _ _ (by simp; scalar_tac)]
        simp [Array.make, i2_post, i4_post, i6_post, i8_post, i10_post, i12_post, i14_post,
          i16_post, i1_post, i3_post, i5_post, i7_post, i9_post, i11_post, i13_post, i15_post]
      · have : j < i.val := by scalar_tac
        have h := hw j this
        simp_lists
        rw [← h, getElem!_pos]
    · have : i.val = 16 := by scalar_tac
      rw [WP.spec_ok]
      simpa [this] using hw
  · exact ⟨hi, hw⟩

theorem load_block_spec (block : Slice Std.U8) (hb : 128 ≤ block.length) :
    sha512.load_block block ⦃ w => Window (blockOf block.val) 0 w ⦄ := by
  unfold sha512.load_block
  have hL : sha512.SHA512_BLOCK_LEN.val = 128 := by simp [sha512.SHA512_BLOCK_LEN]
  step*
  apply WP.spec_mono (load_block_loop_spec b (by rw [b_post1, hL]) _ 0#usize (by simp) (by simp))
  intro w hw
  simp only [Window]
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.length_ofFn] at h2
    have := hw k h2
    rw [getElem!_pos w.val k h1] at this
    simp only [List.getElem_ofFn, pos, show (0 : Nat) ≤ 16 by omega, ite_true, sch_lt _ k h2,
      blockOf, Model.block64, Vector.getElem_ofFn]
    apply w64_inj
    rw [this, w64_u64, Model.word64, Model.word64, take8 _ _ (by simp; scalar_tac),
      take8 _ _ (by simp; scalar_tac)]
    simp [b_post, hL, List.slice]

/-- `Vars::new` holds the hash value's words, with `b ⊕ c` cached. -/
theorem vars_new_spec (state : Array Std.U64 8#usize) :
    sha512.Vars.new state ⦃ v => vars v = Sha512.Vars.ofHash (hv state) ∧ BcOk v ⦄ := by
  simp only [sha512.Vars.new, lift, bind_ok]
  step*
  subst_vars
  exact ⟨by simp [Sha512.Vars.ofHash, vars, hv], rfl⟩

set_option maxRecDepth 16384 in
/-- `Vars::add_to` ends the block: step 4 adds the variables after the last round. -/
theorem vars_add_to_spec (v : sha512.Vars) (state : Array Std.U64 8#usize) (M : Block64)
    (hv' : vars v = Sha512.rounds 80 (hv state) M) (hbc : BcOk v) :
    sha512.Vars.add_to v state ⦃ r => hv r = Sha512.compress (hv state) M ⦄ := by
  have hbc' : v.bc = v.b ^^^ v.c := w64_inj (by rw [hbc, w64_xor])
  unfold sha512.Vars.add_to
  step*
  simp only [Sha512.compress, ← hv']
  subst_vars
  apply Vector.ext; intro j hj
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [hv, vars, Array.set_val_eq, UInt64.add_comm]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem compress_block_spec (state : Array Std.U64 8#usize) (block : Slice Std.U8)
    (hb : 128 ≤ block.length) :
    sha512.compress_block state block ⦃ r => hv r = Sha512.compress (hv state) (blockOf block.val) ⦄ := by
  unfold sha512.compress_block
  simp only [sha512.round_constants, core.hint.black_box, bind_ok]
  step with load_block_spec block hb as ⟨w, hw⟩
  step with vars_new_spec state as ⟨v0, hv0, hbc0⟩
  have h : Inv (hv state) (blockOf block.val) 0 v0 w := ⟨by rw [rounds_zero, hv0], hbc0, hw⟩
  iterate 80 (step with step_spec' h as ⟨_, _, h⟩)
  obtain ⟨hvn, hbc, -⟩ := h
  exact vars_add_to_spec _ state _ hvn hbc

end Sha2Hmac.C512
