import Scrypt.Proofs.Salsa
import Scrypt.Proofs.ScryptBytes

open Aeneas Aeneas.Std Result
open Sha2.Spec Sha2Hmac Sha2Hmac.Model

namespace Scrypt.ScryptP

theorem u32_bv_inj {x y : Std.U32} (h : x.bv = y.bv) : x = y := by
  cases x; cases y; simp_all

theorem pair_spec (a b : Std.U32) :
    scrypt.pair a b ⦃ p => p.bv = a.bv.setWidth 64 ||| (b.bv.setWidth 64 <<< 32) ⦄ := by
  unfold scrypt.pair
  simp only [lift, bind_ok, scrypt.ct_choice.barrier.hide]
  step as ⟨i2, _, hi2⟩
  simp [hi2]

theorem xgr_eq (a0 a1 a2 a3 b0 b1 b2 b3 : Std.U32) :
    scrypt.xor_in_general_registers (row a0 a1 a2 a3) (row b0 b1 b2 b3) ⦃ r =>
      r = row (a0 ^^^ b0) (a1 ^^^ b1) (a2 ^^^ b2) (a3 ^^^ b3) ⦄ := by
  unfold scrypt.xor_in_general_registers
  simp only [index_row, bind_ok, lift]
  step with pair_spec as ⟨p0, hp0⟩
  step with pair_spec as ⟨p1, hp1⟩
  step with pair_spec as ⟨p2, hp2⟩
  step with pair_spec as ⟨p3, hp3⟩
  step as ⟨s0, _, hs0⟩
  step as ⟨s1, _, hs1⟩
  simp only [row, WP.spec_ok]
  congr 1
  simp only [List.cons.injEq, and_true]
  refine ⟨u32_bv_inj ?_, u32_bv_inj ?_, u32_bv_inj ?_, u32_bv_inj ?_⟩ <;>
  · simp only [UScalar.cast_bv_eq, UScalar.bv_xor, hs0, hs1, hp0, hp1, hp2, hp3]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h32 : i < 32 := hi
    simp [h32, show 32 + i < 64 by omega, show i < 64 by omega]

/-- Four rows as a Rust block. -/
def blk4 (a b c d : Std.Array Std.U32 4#usize) : Std.Array (Std.Array Std.U32 4#usize) 4#usize :=
  Std.Array.make 4#usize [a, b, c, d]

theorem blk4_eta (x : Std.Array (Std.Array Std.U32 4#usize) 4#usize) :
    x = blk4 x.val[0]! x.val[1]! x.val[2]! x.val[3]! := by
  apply Std.Array.ext
  have h : x.val.length = 4 := by rw [Std.Array.length_eq]; rfl
  simp only [blk4, Std.Array.make_val]
  match x.val, h with
  | [x0, x1, x2, x3], _ => rfl

theorem index_blk4 (a b c d : Std.Array Std.U32 4#usize) :
    Std.Array.index_usize (blk4 a b c d) 0#usize = ok a ∧
    Std.Array.index_usize (blk4 a b c d) 1#usize = ok b ∧
    Std.Array.index_usize (blk4 a b c d) 2#usize = ok c ∧
    Std.Array.index_usize (blk4 a b c d) 3#usize = ok d := by
  simp [blk4, Std.Array.index_usize]

/-- The word-wise xor of two blocks' words. -/
abbrev xw (x y : Array UInt32) : Array UInt32 := Array.zipWith (· ^^^ ·) x y

theorem words_blk4 (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 : Std.U32) :
    words (blk4 (row a0 a1 a2 a3) (row b0 b1 b2 b3) (row c0 c1 c2 c3) (row d0 d1 d2 d3)) =
      #[w32 a0, w32 d1, w32 c2, w32 b3, w32 b0, w32 a1, w32 d2, w32 c3,
        w32 c0, w32 b1, w32 a2, w32 d3, w32 d0, w32 c1, w32 b2, w32 a3] := by
  simp [words, blk4, diag, row_val]

theorem xor_block_spec (x y : Std.Array (Std.Array Std.U32 4#usize) 4#usize) :
    scrypt.xor_block x y ⦃ z => words z = xw (words x) (words y) ⦄ := by
  rw [blk4_eta x, blk4_eta y]
  generalize x.val[0]! = a, x.val[1]! = b, x.val[2]! = c, x.val[3]! = d
  generalize y.val[0]! = a', y.val[1]! = b', y.val[2]! = c', y.val[3]! = d'
  rw [row_eta a, row_eta b, row_eta c, row_eta d, row_eta a', row_eta b', row_eta c', row_eta d']
  simp only [scrypt.xor_block, index_blk4, xor_eq, bind_ok, WP.spec_ok]
  rw [show Std.Array.make 4#usize _ = blk4 _ _ _ _ from rfl, words_blk4, words_blk4, words_blk4]
  simp only [w32_xor, xw, List.zipWith_toArray, List.zipWith_cons_cons, List.zipWith_nil_left]

theorem masked_spec (x y : Std.Array (Std.Array Std.U32 4#usize) 4#usize) :
    scrypt.masked x y ⦃ z => words z = xw (words x) (words y) ⦄ := by
  rw [blk4_eta x, blk4_eta y]
  generalize x.val[0]! = a, x.val[1]! = b, x.val[2]! = c, x.val[3]! = d
  generalize y.val[0]! = a', y.val[1]! = b', y.val[2]! = c', y.val[3]! = d'
  rw [row_eta a, row_eta b, row_eta c, row_eta d, row_eta a', row_eta b', row_eta c', row_eta d']
  simp only [scrypt.masked, index_blk4, bind_ok]
  step with xgr_eq as ⟨r0, h0⟩
  step with xgr_eq as ⟨r1, h1⟩
  step with xgr_eq as ⟨r2, h2⟩
  step with xgr_eq as ⟨r3, h3⟩
  rw [h0, h1, h2, h3, show Std.Array.make 4#usize _ = blk4 _ _ _ _ from rfl, words_blk4, words_blk4,
    words_blk4]
  simp only [w32_xor, xw, List.zipWith_toArray, List.zipWith_cons_cons, List.zipWith_nil_left]

/-- A Rust block. -/
abbrev Blk := Std.Array (Std.Array Std.U32 4#usize) 4#usize

/-- The words of each block of a lane. -/
def lw (L : List Blk) : List (Array UInt32) := L.map words

theorem words_size (x : Blk) : (words x).size = 16 := by simp [words, diag]

theorem lw_size (L : List Blk) : ∀ x ∈ lw L, x.size = 16 := by
  intro x hx
  simp only [lw, List.mem_map] at hx
  obtain ⟨b, -, rfl⟩ := hx
  exact words_size b

theorem lw_length (L : List Blk) : (lw L).length = L.length := by simp [lw]

theorem lw_get (L : List Blk) (k : Nat) (hk : k < L.length) : (lw L)[k]! = words L[k]! := by
  rw [getElem!_pos (lw L) k (by simpa [lw] using hk), getElem!_pos L k hk]
  simp [lw]

theorem set_get! {α : Type} [Inhabited α] (l : List α) (i j : Nat) (x : α) (hi : i < l.length) :
    (l.set i x)[j]! = if i = j then x else l[j]! := by
  by_cases hj : j < l.length
  · rw [getElem!_pos (l.set i x) j (by simpa using hj), getElem!_pos l j hj, List.getElem_set]
  · rw [getElem!_neg (l.set i x) j (by simpa using hj), getElem!_neg l j hj]
    split <;> first | omega | rfl

/-- A lane whose blocks hold `scryptBlockMix`'s outputs, even ones in its first half and odd ones in
its second, is `blockMixW`. -/
theorem blockMixW_of (X : List (Array UInt32)) (h : Nat) (L : List Blk) (hL : L.length = 2 * h)
    (hw : ∀ j < h, words L[j]! = chain X h (2 * j + 1) ∧ words L[h + j]! = chain X h (2 * j + 2)) :
    lw L = blockMixW h X := by
  apply List.ext_getElem
  · rw [lw_length, blockMixW_length, hL]
  · intro t h1 h2
    rw [← getElem!_pos (lw L) t h1, lw_get L t (by rw [lw_length] at h1; exact h1)]
    simp only [blockMixW]
    by_cases ht : t < h
    · rw [List.getElem_append_left (by simpa using ht)]
      rw [(hw t ht).1]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      have := (hw (t - h) (by rw [lw_length] at h1; omega)).2
      rw [show h + (t - h) = t by omega] at this
      rw [this]
      simp

/-- Where `scryptBlockMix`'s loop stands after `i` pairs of steps: the running block is
`chain X h (2 * i)`, and the first `i` outputs of each half are in place. -/
def Mixed (X : List (Array UInt32)) (h : Nat) (o : List Blk) (st : Blk) (i : Nat) : Prop :=
  i ≤ h ∧ o.length = 2 * h ∧ words st = chain X h (2 * i) ∧
    ∀ j < i, words o[j]! = chain X h (2 * j + 1) ∧ words o[h + j]! = chain X h (2 * j + 2)

theorem mixed_step (X : List (Array UInt32)) (h : Nat) (o : List Blk) (st s1 s2 : Blk) (i : Nat)
    (hm : Mixed X h o st i) (hi : i < h)
    (h1 : words s1 = chain X h (2 * i + 1)) (h2 : words s2 = chain X h (2 * i + 2)) :
    Mixed X h ((o.set i s1).set (h + i) s2) s2 (i + 1) := by
  unfold Mixed at hm ⊢
  obtain ⟨-, hl, -, hw⟩ := hm
  refine ⟨by omega, by simp [hl], by rw [h2, show 2 * (i + 1) = 2 * i + 2 by omega], ?_⟩
  intro j hj
  have hl1 : (o.set i s1).length = 2 * h := by simp [hl]
  rw [set_get! (o.set i s1) (h + i) j s2 (by omega), set_get! (o.set i s1) (h + i) (h + j) s2 (by omega),
    set_get! o i j s1 (by omega), set_get! o i (h + j) s1 (by omega)]
  by_cases hji : j = i
  · subst hji
    simp [h1, h2, show h ≠ 0 by omega]
  · have := hw j (by omega)
    simp only [show ¬h + i = j by omega, show ¬i = j by omega, show ¬h + i = h + j by omega,
      show ¬i = h + j by omega, ite_false]
    exact this

theorem chain_succ (X : List (Array UInt32)) (h k : Nat) :
    chain X h (k + 1) = Scrypt.salsa20_8Words (xw (chain X h k) X[k]!) := rfl

theorem block_mix_loop_spec (input output : Slice Blk) (half : Std.Usize)
    (hi : input.length = 2 * half.val) (ho : output.length = 2 * half.val) (state : Blk)
    (hs : words state = chain (lw input.val) half.val 0) :
    scrypt.block_mix_loop input output half state 0#usize ⦃ out =>
      out.length = 2 * half.val ∧ lw out.val = blockMixW half.val (lw input.val) ⦄ := by
  have hil : input.val.length = 2 * half.val := hi
  unfold scrypt.block_mix_loop
  apply loop.spec_decr_nat (fun (x : Slice Blk × Blk × Std.Usize) => half.val - x.2.2.val)
    (fun x => Mixed (lw input.val) half.val x.1.val x.2.1 x.2.2.val)
  · rintro ⟨o, st, i⟩ hm
    simp only at hm ⊢
    have hol : o.val.length = 2 * half.val := hm.2.1
    unfold scrypt.block_mix_loop.body
    split
    case isTrue hlt =>
      have hih : i.val < half.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step with Slice.index_usize_spec input i1 (by scalar_tac) as ⟨a, ha⟩
      step with xor_block_spec as ⟨a1, ha1⟩
      step with salsa20_8_spec as ⟨st1, hst1⟩
      step with Slice.update_spec o i st1 (by scalar_tac) as ⟨o1, ho1⟩
      step as ⟨i2, hi2⟩
      step with Slice.index_usize_spec input i2 (by scalar_tac) as ⟨a2, ha2⟩
      step with xor_block_spec as ⟨a3, ha3⟩
      step with salsa20_8_spec as ⟨st2, hst2⟩
      step as ⟨i3, hi3⟩
      have ho1l : o1.length = 2 * half.val := by rw [ho1]; simp [hol]
      step with Slice.update_spec o1 i3 st2 (by scalar_tac) as ⟨o2, ho2⟩
      step as ⟨i5, hi5⟩
      refine ⟨?_, by scalar_tac⟩
      have e1 : words st1 = chain (lw input.val) half.val (2 * i.val + 1) := by
        rw [hst1, ha1, hm.2.2.1, chain_succ, lw_get _ _ (by omega), ha,
          ← getElem!_pos input.val i1.val (by scalar_tac), hi1]
      have e2 : words st2 = chain (lw input.val) half.val (2 * i.val + 2) := by
        rw [hst2, ha3, e1, show 2 * i.val + 2 = 2 * i.val + 1 + 1 by omega,
          chain_succ _ _ (2 * i.val + 1), lw_get _ _ (by omega), ha2,
          ← getElem!_pos input.val i2.val (by scalar_tac), hi2, hi1]
      have hm2 := mixed_step _ _ _ _ _ _ _ hm hih e1 e2
      have hv : o2.val = (o.val.set i.val st1).set (half.val + i.val) st2 := by
        rw [ho2, Slice.set_val_eq, ho1, Slice.set_val_eq, hi3]
      rw [hv, show i5.val = i.val + 1 by scalar_tac]
      exact hm2
    case isFalse hge =>
      rw [WP.spec_ok]
      obtain ⟨hle, -, -, hw⟩ := hm
      have hih : i.val = half.val := by scalar_tac
      refine ⟨hol, blockMixW_of _ _ _ hol fun j hj => hw j (by omega)⟩
  · refine ⟨by simp, ho, by simpa using hs, by simp⟩

/-- `block_mix` is `scryptBlockMix` on the words of a lane of `2 * h` blocks. -/
theorem block_mix_spec (input output : Slice Blk) (h : Nat) (hh : 1 ≤ h)
    (hi : input.length = 2 * h) (ho : output.length = 2 * h) :
    scrypt.block_mix input output ⦃ out =>
      out.length = 2 * h ∧ lw out.val = blockMixW h (lw input.val) ⦄ := by
  unfold scrypt.block_mix
  step as ⟨half, hhalf⟩
  have hh2 : half.val = h := by scalar_tac
  step
  step as ⟨i2, hi2⟩
  step
  step
  step as ⟨i4, hi4⟩
  have hil : input.val.length = 2 * h := hi
  have hi4' : i4.val = 2 * h - 1 := by omega
  step with Slice.index_usize_spec input i4 (by simp only [Slice.length]; omega) as ⟨st, hst⟩
  have hs : words st = chain (lw input.val) half.val 0 := by
    rw [chain, hh2, lw_get _ _ (by omega), hst, ← getElem!_pos input.val i4.val (by omega), hi4']
  apply WP.spec_mono (block_mix_loop_spec input output half (by rw [hh2]; exact hi)
    (by rw [hh2]; exact ho) st hs)
  rintro out ⟨h1, h2⟩
  rw [hh2] at h1 h2
  exact ⟨h1, h2⟩

/-- The block-wise xor of two lanes' words. -/
def xl (A B : List (Array UInt32)) : List (Array UInt32) := List.zipWith xw A B

theorem xl_get (I M : List Blk) (k : Nat) (hI : k < I.length) (hM : k < M.length) :
    (xl (lw I) (lw M))[k]! = xw (words I[k]!) (words M[k]!) := by
  rw [getElem!_pos (xl (lw I) (lw M)) k (by simp [xl, lw]; omega), getElem!_pos I k hI,
    getElem!_pos M k hM]
  simp [xl, lw]

theorem block_mix_masked_loop_spec (input mask output : Slice Blk) (half : Std.Usize)
    (hi : input.length = 2 * half.val) (hm : mask.length = 2 * half.val)
    (ho : output.length = 2 * half.val) (state : Blk)
    (hs : words state = chain (xl (lw input.val) (lw mask.val)) half.val 0) :
    scrypt.block_mix_masked_loop input mask output half state 0#usize ⦃ out =>
      out.length = 2 * half.val ∧
        lw out.val = blockMixW half.val (xl (lw input.val) (lw mask.val)) ⦄ := by
  have hil : input.val.length = 2 * half.val := hi
  have hml : mask.val.length = 2 * half.val := hm
  unfold scrypt.block_mix_masked_loop
  apply loop.spec_decr_nat (fun (x : Slice Blk × Blk × Std.Usize) => half.val - x.2.2.val)
    (fun x => Mixed (xl (lw input.val) (lw mask.val)) half.val x.1.val x.2.1 x.2.2.val)
  · rintro ⟨o, st, i⟩ hm
    simp only at hm ⊢
    have hol : o.val.length = 2 * half.val := hm.2.1
    unfold scrypt.block_mix_masked_loop.body
    split
    case isTrue hlt =>
      have hih : i.val < half.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step with Slice.index_usize_spec input i1 (by simp only [Slice.length]; omega) as ⟨a, ha⟩
      step with Slice.index_usize_spec mask i1 (by simp only [Slice.length]; omega) as ⟨m, hm'⟩
      step with masked_spec as ⟨a0, ha0⟩
      step with xor_block_spec as ⟨a1, ha1⟩
      step with salsa20_8_spec as ⟨st1, hst1⟩
      step with Slice.update_spec o i st1 (by simp only [Slice.length]; omega) as ⟨o1, ho1⟩
      step as ⟨i2, hi2⟩
      step with Slice.index_usize_spec input i2 (by simp only [Slice.length]; omega) as ⟨a2, ha2⟩
      step as ⟨i2', hi2'⟩
      step with Slice.index_usize_spec mask i2' (by simp only [Slice.length]; omega) as ⟨m2, hm2'⟩
      step with masked_spec as ⟨a4, ha4⟩
      step with xor_block_spec as ⟨a3, ha3⟩
      step with salsa20_8_spec as ⟨st2, hst2⟩
      step as ⟨i3, hi3⟩
      have ho1l : o1.val.length = 2 * half.val := by rw [ho1]; simp [hol]
      step with Slice.update_spec o1 i3 st2 (by simp only [Slice.length]; omega) as ⟨o2, ho2⟩
      step as ⟨i5, hi5⟩
      refine ⟨?_, by scalar_tac⟩
      have e1 : words st1 = chain (xl (lw input.val) (lw mask.val)) half.val (2 * i.val + 1) := by
        rw [hst1, ha1, hm.2.2.1, chain_succ, xl_get _ _ _ (by omega) (by omega), ha0, ha, hm',
          ← getElem!_pos input.val i1.val (by omega), ← getElem!_pos mask.val i1.val (by omega), hi1]
      have e2 : words st2 = chain (xl (lw input.val) (lw mask.val)) half.val (2 * i.val + 2) := by
        rw [hst2, ha3, e1, show 2 * i.val + 2 = 2 * i.val + 1 + 1 by omega,
          chain_succ _ _ (2 * i.val + 1), xl_get _ _ _ (by omega) (by omega), ha4, ha2, hm2',
          ← getElem!_pos input.val i2.val (by omega), ← getElem!_pos mask.val i2'.val (by omega),
          hi2, hi2', hi1]
      have hm2 := mixed_step _ _ _ _ _ _ _ hm hih e1 e2
      have hv : o2.val = (o.val.set i.val st1).set (half.val + i.val) st2 := by
        rw [ho2, Slice.set_val_eq, ho1, Slice.set_val_eq, hi3]
      rw [hv, show i5.val = i.val + 1 by scalar_tac]
      exact hm2
    case isFalse hge =>
      rw [WP.spec_ok]
      obtain ⟨hle, -, -, hw⟩ := hm
      have hih : i.val = half.val := by scalar_tac
      refine ⟨hol, blockMixW_of _ _ _ hol fun j hj => hw j (by omega)⟩
  · refine ⟨by simp, ho, by simpa using hs, by simp⟩

/-- `block_mix_masked` is `scryptBlockMix` of the word-wise xor of two lanes of `2 * h` blocks. -/
theorem block_mix_masked_spec (input mask output : Slice Blk) (h : Nat) (hh : 1 ≤ h)
    (hi : input.length = 2 * h) (hm : mask.length = 2 * h) (ho : output.length = 2 * h) :
    scrypt.block_mix_masked input mask output ⦃ out =>
      out.length = 2 * h ∧ lw out.val = blockMixW h (xl (lw input.val) (lw mask.val)) ⦄ := by
  unfold scrypt.block_mix_masked
  step as ⟨half, hhalf⟩
  have hh2 : half.val = h := by scalar_tac
  step
  step as ⟨i2, hi2⟩
  step
  step
  step
  have hil : input.val.length = 2 * h := hi
  have hml : mask.val.length = 2 * h := hm
  step as ⟨i5, hi5⟩
  step with Slice.index_usize_spec input i5 (by simp only [Slice.length]; omega) as ⟨a, ha⟩
  step as ⟨i6, hi6⟩
  step with Slice.index_usize_spec mask i6 (by simp only [Slice.length]; omega) as ⟨m, hm'⟩
  step with masked_spec as ⟨st, hst⟩
  have hs : words st = chain (xl (lw input.val) (lw mask.val)) half.val 0 := by
    rw [chain, hh2, xl_get _ _ _ (by omega) (by omega), hst, ha, hm',
      ← getElem!_pos input.val i5.val (by omega), ← getElem!_pos mask.val i6.val (by omega),
      show i5.val = 2 * h - 1 by omega, show i6.val = 2 * h - 1 by omega]
  apply WP.spec_mono (block_mix_masked_loop_spec input mask output half (by rw [hh2]; exact hi)
    (by rw [hh2]; exact hm) (by rw [hh2]; exact ho) st hs)
  rintro out ⟨h1, h2⟩
  rw [hh2] at h1 h2
  exact ⟨h1, h2⟩

/-- The octets of a lane: its blocks' words, each little-endian (RFC 7914 section 3). -/
def lb (L : List Blk) : ByteArray := bytes (cw (lw L))

theorem xl_size (A B : List Blk) : ∀ x ∈ xl (lw A) (lw B), x.size = 16 := by
  intro x hx
  simp only [xl, List.mem_iff_getElem, List.length_zipWith] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  simp only [List.getElem_zipWith, xw, Array.size_zipWith]
  rw [lw_size A _ (List.getElem_mem ..), lw_size B _ (List.getElem_mem ..)]
  rfl

/-- `block_mix` is `scryptBlockMix` (RFC 7914 section 4) on the lane's octets. -/
theorem block_mix_bytes (input output : Slice Blk) (h : Nat) (hh : 1 ≤ h)
    (hi : input.length = 2 * h) (ho : output.length = 2 * h) :
    scrypt.block_mix input output ⦃ out =>
      out.length = 2 * h ∧ lb out.val = Scrypt.blockMix h (lb input.val) ⦄ := by
  apply WP.spec_mono (block_mix_spec input output h hh hi ho)
  rintro out ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  rw [lb, lb, h2, blockMix_eq h hh _ (by rw [lw_length]; exact hi) (lw_size _)]

/-- `block_mix_masked` is `scryptBlockMix` of `input xor mask` (RFC 7914 section 5, step 3). -/
theorem block_mix_masked_bytes (input mask output : Slice Blk) (h : Nat) (hh : 1 ≤ h)
    (hi : input.length = 2 * h) (hm : mask.length = 2 * h) (ho : output.length = 2 * h) :
    scrypt.block_mix_masked input mask output ⦃ out =>
      out.length = 2 * h ∧
        lb out.val = Scrypt.blockMix h (xorBytes (lb input.val) (lb mask.val)) ⦄ := by
  apply WP.spec_mono (block_mix_masked_spec input mask output h hh hi hm ho)
  rintro out ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  have hil : input.val.length = 2 * h := hi
  have hml : mask.val.length = 2 * h := hm
  rw [lb, lb, lb, h2, xorBytes_cw _ _ (lw_size _) (lw_size _) (by simp [lw, hil, hml]),
    show List.zipWith (fun x y => Array.zipWith (fun x1 x2 => x1 ^^^ x2) x y) (lw input.val)
      (lw mask.val) = xl (lw input.val) (lw mask.val) from rfl,
    blockMix_eq h hh _ (by simp [xl, lw, hil, hml]) (xl_size _ _)]

theorem toNat_or_shift (a b : BitVec 32) :
    (a.setWidth 64 ||| b.setWidth 64 <<< 32).toNat = a.toNat + 2 ^ 32 * b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  rw [← BitVec.add_eq_or_of_and_eq_zero]
  · simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (a := a.toNat) (by omega), Nat.mod_eq_of_lt (a := b.toNat) (by omega)]
    omega
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_zero]
    by_cases h : i < 32
    · simp [h]
    · simp [h, BitVec.getLsbD_of_ge a i (by omega)]

theorem w32_toNat' (x : Std.U32) : (w32 x).toNat = x.val := rfl

/-- `integerify` is `Integerify (X) mod N` (RFC 7914 section 5, step 3) for `N` a power of two. -/
theorem integerify_spec (lane : Slice Blk) (h : Nat) (hh : 1 ≤ h) (hl : lane.length = 2 * h)
    (rounds : Std.Usize) (k : Nat) (hk : rounds.val = 2 ^ k) :
    scrypt.integerify lane rounds ⦃ j => j.val = Scrypt.integerify h (lb lane.val) % rounds.val ⦄ := by
  have hll : lane.val.length = 2 * h := hl
  have hbits : rounds.val < 2 ^ UScalarTy.Usize.numBits := rounds.hBounds
  have hn : UScalarTy.Usize.numBits = 32 ∨ UScalarTy.Usize.numBits = 64 := by
    simp only [UScalarTy.numBits]; exact System.Platform.numBits_eq
  have h64 : rounds.val < 2 ^ 64 := by rcases hn with hn | hn <;> rw [hn] at hbits <;> omega
  have hk64 : k < 64 := by
    rw [hk] at h64
    exact (Nat.pow_lt_pow_iff_right (by omega)).mp h64
  unfold scrypt.integerify
  step as ⟨i1, hi1⟩
  rw [Slice.len_val] at hi1
  step with Slice.index_usize_spec lane i1 (by simp only [Slice.length]; omega) as ⟨last, hlast⟩
  step with Std.Array.index_usize_spec last 0#usize (by scalar_tac) as ⟨a, ha⟩
  step with Std.Array.index_usize_spec a 0#usize (by scalar_tac) as ⟨i2, hi2⟩
  simp only [lift, bind_ok]
  step with Std.Array.index_usize_spec last 3#usize (by scalar_tac) as ⟨a1, ha1⟩
  step with Std.Array.index_usize_spec a1 1#usize (by scalar_tac) as ⟨i4, hi4⟩
  step as ⟨i6, _, hi6⟩
  have hc : (UScalar.cast .U64 rounds).val = rounds.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simpa using h64)
  have hr1 : 1 ≤ rounds.val := by rw [hk]; exact Nat.one_le_two_pow
  step as ⟨i8, hi8⟩
  have hlow : (core.convert.num.FromU64U32.from i2 ||| i6).val = i2.val + 2 ^ 32 * i4.val := by
    rw [UScalar.val, UScalar.bv_or, hi6]
    simp only [core.convert.num.FromU64U32.from_bv_eq]
    exact toNat_or_shift i2.bv i4.bv
  have hand : ((core.convert.num.FromU64U32.from i2 ||| i6) &&& i8).val =
      (i2.val + 2 ^ 32 * i4.val) % rounds.val := by
    rw [UScalar.val_and, hlow, hi8, hc, hk, Nat.and_two_pow_sub_one_eq_mod]
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
      rw [hand]; exact lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (le_of_lt hbits)), hand, lb,
    integerify_eq h hh (lw lane.val) (by simp [lw, hll]) (lw_size _) rounds.val
      (by rw [hk]; exact Nat.pow_dvd_pow 2 (by omega)),
    lw_get _ _ (by omega)]
  have hlv : last.val.length = 4 := by rw [Std.Array.length_eq]; rfl
  have hav : a.val.length = 4 := by rw [Std.Array.length_eq]; rfl
  have ha1v : a1.val.length = 4 := by rw [Std.Array.length_eq]; rfl
  have he : lane.val[2 * h - 1]! = last := by
    rw [hlast, getElem!_pos lane.val _ (by omega)]
    congr 1; simp only [Slice.length] at hi1; omega
  have e0 : (words last)[0]! = w32 i2 := by
    rw [hi2, ha]; simp [words, diag, getElem!_pos last.val 0 (by omega), getElem!_pos a.val 0 (by omega)]
  have e1 : (words last)[1]! = w32 i4 := by
    rw [hi4, ha1]; simp [words, diag, getElem!_pos last.val 3 (by omega), getElem!_pos a1.val 1 (by omega)]
  rw [he, e0, e1, w32_toNat', w32_toNat']

end Scrypt.ScryptP
