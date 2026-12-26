import Sha2Hmac.Proofs.Word

/-!
# The SHA-256 compression function

`sha256.compress_block` (`src/sha256.rs`) equals the specification's `Sha256.compress` on every
state and every 64-byte block, and returns normally.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec sha2_hmac

namespace Sha2Hmac.C256

theorem big_sigma0_eq (x : Std.U32) : sha256.big_sigma0 x = ok (u32 (Sha256.Sigma0 (w32 x))) := by
  simp only [sha256.big_sigma0, lift, bind_ok]
  congr 1

theorem big_sigma1_eq (x : Std.U32) : sha256.big_sigma1 x = ok (u32 (Sha256.Sigma1 (w32 x))) := by
  simp only [sha256.big_sigma1, lift, bind_ok]
  congr 1

theorem small_sigma0_eq (x : Std.U32) :
    sha256.small_sigma0 x = ok (u32 (Sha256.sigma0 (w32 x))) := by
  simp only [sha256.small_sigma0, lift, bind_ok, shr_u32 x 3#i32 3 (by simp) (by omega)]
  congr 1

theorem small_sigma1_eq (x : Std.U32) :
    sha256.small_sigma1 x = ok (u32 (Sha256.sigma1 (w32 x))) := by
  simp only [sha256.small_sigma1, lift, bind_ok, shr_u32 x 10#i32 10 (by simp) (by omega)]
  congr 1

theorem ch_eq (x y z : Std.U32) : sha256.ch x y z = ok (u32 (Sha256.Ch (w32 x) (w32 y) (w32 z))) := by
  simp only [sha256.ch, lift, bind_ok]
  congr 1

/-- Section 6.2.2 step 1's `W_t`, by recursion on `t`. -/
def sch (M : Block32) (t : Nat) : UInt32 :=
  if h : t < 16 then M[t] else
    Sha256.sigma1 (sch M (t - 2)) + sch M (t - 7) + Sha256.sigma0 (sch M (t - 15)) + sch M (t - 16)
termination_by t
decreasing_by all_goals omega

theorem sch_lt (M : Block32) (t : Nat) (h : t < 16) : sch M t = M[t] := by
  rw [sch]; simp [h]

theorem sch_ge (M : Block32) (t : Nat) (h : 16 ≤ t) :
    sch M t = Sha256.sigma1 (sch M (t - 2)) + sch M (t - 7) + Sha256.sigma0 (sch M (t - 15)) +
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

theorem schedule_eq (M : Block32) (t : Nat) (ht : t < 64) : (Sha256.schedule M)[t] = sch M t := by
  have key := foldl_inv
    (fun k (W : Vector UInt32 64) => ∀ t (ht : t < 64), W[t] = if t < 16 + k then sch M t else 0)
    (fun W (j : Fin 48) => W.set (j.val + 16)
        (Sha256.sigma1 W[j.val + 16 - 2] + W[j.val + 16 - 7] + Sha256.sigma0 W[j.val + 16 - 15] +
          W[j.val + 16 - 16]))
    (List.finRange 48) 0
    (Vector.ofFn fun t : Fin 64 => if h : t.val < 16 then M[t.val] else 0)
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
  simp only [List.length_finRange, Nat.zero_add, show t < 16 + 48 by omega, ite_true] at this
  exact this

theorem rounds_succ (H : Sha256.HashValue) (M : Block32) (n : Nat) (hn : n < 64) :
    Sha256.rounds (n + 1) H M = Sha256.round (Sha256.rounds n H M) Sha256.K[n] (sch M n) := by
  simp only [Sha256.rounds, List.take_add_one, List.foldl_append]
  rw [List.getElem?_eq_getElem (by simpa using hn)]
  simp [schedule_eq M n hn]

theorem rounds_zero (H : Sha256.HashValue) (M : Block32) :
    Sha256.rounds 0 H M = Sha256.Vars.ofHash H := by
  simp [Sha256.rounds]

/-- The Rust working variables as the specification's; `bc` has no counterpart there. -/
def vars (v : sha256.Vars) : Sha256.Vars :=
  ⟨w32 v.a, w32 v.b, w32 v.c, w32 v.d, w32 v.e, w32 v.f, w32 v.g, w32 v.h⟩

/-- `bc` caches `b ⊕ c` for the next round's `Maj`. -/
def BcOk (v : sha256.Vars) : Prop := w32 v.bc = w32 v.b ^^^ w32 v.c

theorem round_spec (v : sha256.Vars) (kw : Std.U32) (Kt Wt : UInt32) (hkw : w32 kw = Kt + Wt)
    (hbc : BcOk v) :
    sha256.round v kw ⦃ v' => vars v' = Sha256.round (vars v) Kt Wt ∧ BcOk v' ⦄ := by
  simp only [sha256.round, lift, bind_ok, big_sigma1_eq, ch_eq, big_sigma0_eq, WP.spec_ok]
  refine ⟨?_, rfl⟩
  simp only [vars, Sha256.round, Sha256.Maj, BcOk] at hbc ⊢
  simp only [w32_wrapping_add, w32_u32, w32_and, w32_xor, hkw, hbc, maj32, UInt32.add_assoc]

/-- The schedule index slot `j` of the Rust's 16-word window holds before step `n`: `j` itself
until the window first wraps, then the latest `t < n` with `t ≡ j (mod 16)`. -/
def pos (n j : Nat) : Nat := if n ≤ 16 then j else n - 1 - (n - 1 - j) % 16

/-- The window before step `n` holds `W_{pos n j}` in slot `j`. -/
def Window (M : Block32) (n : Nat) (w : Array Std.U32 16#usize) : Prop :=
  w.val = List.ofFn fun j : Fin 16 => u32 (sch M (pos n j.val))

theorem pos_step (n j : Nat) (hj : j < 16) (hne : j ≠ n % 16) : pos (n + 1) j = pos n j := by
  unfold pos; split <;> split <;> omega

theorem pos_self (n : Nat) : pos (n + 1) (n % 16) = n := by
  unfold pos; split <;> omega

theorem window_get (M : Block32) (n : Nat) (w : Array Std.U32 16#usize) (hw : Window M n w)
    (k : Nat) (hk : k < w.val.length) : w.val[k] = u32 (sch M (pos n k)) := by
  simp only [Window] at hw
  simp only [hw, List.getElem_ofFn]

theorem window_succ (M : Block32) (n : Nat) (w : Array Std.U32 16#usize) (hw : Window M n w)
    (i : Std.Usize) (hi : i.val = n % 16) (x : Std.U32) (hx : x = u32 (sch M n)) :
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

theorem window_same (M : Block32) (n : Nat) (hn : n < 16) (w : Array Std.U32 16#usize)
    (hw : Window M n w) : Window M (n + 1) w := by
  simp only [Window] at hw ⊢
  rw [hw]
  congr 1; funext j
  simp [pos, show n ≤ 16 by omega, show n + 1 ≤ 16 by omega]

theorem word_spec (M : Block32) (w : Array Std.U32 16#usize) (t : Std.Usize) (ht : t.val < 64)
    (hw : Window M t.val w) :
    sha256.word w t ⦃ x w' => w32 x = sch M t.val ∧ Window M (t.val + 1) w' ⦄ := by
  unfold sha256.word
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
    have hv : core.num.U32.wrapping_add (core.num.U32.wrapping_add (core.num.U32.wrapping_add
        (u32 (Sha256.sigma1 (w32 x2))) x7) (u32 (Sha256.sigma0 (w32 x15)))) x16 =
        u32 (sch M t.val) := by
      apply w32_inj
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

theorem K_eq : sha256.K.val.map w32 = Sha256.K.toList := by
  unfold sha256.K
  rfl

theorem K_get (n : Nat) (hn : n < sha256.K.val.length) :
    w32 sha256.K.val[n] = Sha256.K[n]'(by simpa using hn) := by
  have := congrArg (fun l => l[n]?) K_eq
  simp only [List.getElem?_map, List.getElem?_eq_getElem hn, Option.map_some,
    Vector.getElem?_toList] at this
  rw [Vector.getElem?_eq_getElem (by simpa using hn)] at this
  exact Option.some.inj this

/-- What holds before step `n`: the specification's working variables after `n` rounds, the
cached `b ⊕ c`, and the schedule window. -/
def Inv (H : Sha256.HashValue) (M : Block32) (n : Nat) (v : sha256.Vars)
    (w : Array Std.U32 16#usize) : Prop :=
  vars v = Sha256.rounds n H M ∧ BcOk v ∧ Window M n w

theorem step_spec (H : Sha256.HashValue) (M : Block32) (v : sha256.Vars)
    (w : Array Std.U32 16#usize) (t : Std.Usize) (ht : t.val < 64) (h : Inv H M t.val v w) :
    sha256.step v w sha256.K t ⦃ v' w' => Inv H M (t.val + 1) v' w' ⦄ := by
  obtain ⟨hv, hbc, hw⟩ := h
  unfold sha256.step
  step as ⟨k, hk⟩
  step with word_spec M w t ht hw as ⟨x, w1, hx, hw1⟩
  simp only [lift, bind_ok]
  step with round_spec v (core.num.U32.wrapping_add k x) Sha256.K[t.val] (sch M t.val) (by
    rw [w32_wrapping_add, hx, hk, K_get]) hbc as ⟨v1, hv1, hbc1⟩
  refine ⟨?_, hbc1, hw1⟩
  rw [hv1, hv, rounds_succ H M t.val ht]

theorem step_spec' {H : Sha256.HashValue} {M : Block32} {v : sha256.Vars}
    {w : Array Std.U32 16#usize} {n : Nat} (h : Inv H M n v w) (t : Std.Usize) (ht : t.val = n)
    (hn : n < 64) :
    sha256.step v w sha256.K t ⦃ v' w' => Inv H M (n + 1) v' w' ⦄ := by
  subst ht; exact step_spec H M v w t hn h

/-- A Rust hash state as the specification's hash value. -/
def hv (s : Array Std.U32 8#usize) : Sha256.HashValue := Vector.ofFn fun j => w32 (s.val.getD j 0#u32)

/-- The specification's block from the first 64 bytes of `block`. -/
def blockOf (block : List Std.U8) : Block32 := Model.block32 (block.map w8) 0

theorem take4 {α} (l : List α) (i : Nat) (h : i + 4 ≤ l.length) :
    (l.drop i).take 4 = [l[i], l[i + 1], l[i + 2], l[i + 3]] := by
  apply List.ext_getElem
  · simp; omega
  · intro k h1 h2
    simp only [List.length_take, List.length_drop] at h1
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp

theorem load_block_loop_spec (b : Slice Std.U8) (hb : b.length = 64) (w : Array Std.U32 16#usize)
    (i : Std.Usize) (hi : i.val ≤ 16)
    (hw : ∀ j < i.val, w32 (w.val[j]!) = Model.word32 (b.val.map w8) (4 * j)) :
    sha256.load_block_loop b w i ⦃ w' => ∀ j < 16,
      w32 (w'.val[j]!) = Model.word32 (b.val.map w8) (4 * j) ⦄ := by
  unfold sha256.load_block_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U32 16#usize × Std.Usize) => 16 - x.2.val)
    (fun x => x.2.val ≤ 16 ∧
      ∀ j < x.2.val, w32 (x.1.val[j]!) = Model.word32 (b.val.map w8) (4 * j))
  · rintro ⟨w, i⟩ ⟨hi, hw⟩
    simp only at hi hw ⊢
    unfold sha256.load_block_loop.body
    split
    · step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro j hj
      rw [a_post]
      by_cases hji : j = i.val
      · subst hji
        have e : w32 i9 = w32 (core.num.U32.from_be_bytes (Array.make 4#usize [i2, i4, i6, i8]
            (by simp))) := by
          simp only [w32, i9_post]; rfl
        simp_lists
        rw [e, w32_from_be_bytes, Model.word32, take4 _ _ (by simp; scalar_tac)]
        simp [Array.make, i2_post, i4_post, i6_post, i8_post, i1_post, i3_post, i5_post, i7_post]
      · have : j < i.val := by scalar_tac
        have h := hw j this
        simp_lists
        rw [← h, getElem!_pos]
    · have : i.val = 16 := by scalar_tac
      rw [WP.spec_ok]
      simpa [this] using hw
  · exact ⟨hi, hw⟩

theorem load_block_spec (block : Slice Std.U8) (hb : 64 ≤ block.length) :
    sha256.load_block block ⦃ w => Window (blockOf block.val) 0 w ⦄ := by
  unfold sha256.load_block
  have hL : sha256.SHA256_BLOCK_LEN.val = 64 := by simp [sha256.SHA256_BLOCK_LEN]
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
      blockOf, Model.block32, Vector.getElem_ofFn]
    apply w32_inj
    rw [this, w32_u32, Model.word32, Model.word32, take4 _ _ (by simp; scalar_tac),
      take4 _ _ (by simp; scalar_tac)]
    simp [b_post, hL, List.slice]

/-- `Vars::new` holds the hash value's words, with `b ⊕ c` cached. -/
theorem vars_new_spec (state : Array Std.U32 8#usize) :
    sha256.Vars.new state ⦃ v => vars v = Sha256.Vars.ofHash (hv state) ∧ BcOk v ⦄ := by
  simp only [sha256.Vars.new, lift, bind_ok]
  step*
  subst_vars
  exact ⟨by simp [Sha256.Vars.ofHash, vars, hv], rfl⟩

set_option maxRecDepth 16384 in
/-- `Vars::add_to` ends the block: step 4 adds the variables after the last round. -/
theorem vars_add_to_spec (v : sha256.Vars) (state : Array Std.U32 8#usize) (M : Block32)
    (hv' : vars v = Sha256.rounds 64 (hv state) M) (hbc : BcOk v) :
    sha256.Vars.add_to v state ⦃ r => hv r = Sha256.compress (hv state) M ⦄ := by
  have hbc' : v.bc = v.b ^^^ v.c := w32_inj (by rw [hbc, w32_xor])
  unfold sha256.Vars.add_to
  step*
  simp only [Sha256.compress, ← hv']
  subst_vars
  apply Vector.ext; intro j hj
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [hv, vars, Array.set_val_eq, UInt32.add_comm]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem compress_block_spec (state : Array Std.U32 8#usize) (block : Slice Std.U8)
    (hb : 64 ≤ block.length) :
    sha256.compress_block state block ⦃ r => hv r = Sha256.compress (hv state) (blockOf block.val) ⦄ := by
  unfold sha256.compress_block
  simp only [sha256.round_constants, core.hint.black_box, bind_ok]
  step with load_block_spec block hb as ⟨w, hw⟩
  step with vars_new_spec state as ⟨v0, hv0, hbc0⟩
  have h : Inv (hv state) (blockOf block.val) 0 v0 w := ⟨by rw [rounds_zero, hv0], hbc0, hw⟩
  iterate 64 (step with step_spec' h as ⟨_, _, h⟩)
  obtain ⟨hvn, hbc, -⟩ := h
  exact vars_add_to_spec _ state _ hvn hbc

end Sha2Hmac.C256
