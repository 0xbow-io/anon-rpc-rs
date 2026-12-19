import Scrypt.Funs
import Sha2Hmac.Proofs.Word
import Sha2.Spec.Scrypt

/-!
# Salsa20/8 Core

The Rust keeps a block as four rows of four words along the diagonals: row `a` holds
`x[0], x[5], x[10], x[15]`, row `b` holds `x[4], x[9], x[14], x[3]`, row `c` holds
`x[8], x[13], x[2], x[7]` and row `d` holds `x[12], x[1], x[6], x[11]`. `diag` reads the
specification's sixteen words from that layout and `trans` from the one each loop pass leaves
before the next: one pass is the column round read through `diag` and the row round read through
`trans`, and it moves the words from either layout to the other.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec Sha2Hmac

namespace Scrypt.ScryptP

theorem w32_rotate_left (x : Std.U32) (n : Std.U32) (h0 : 0 < n.val) (h : n.val < 32) :
    w32 (core.num.U32.rotate_left x n) = Scrypt.R (w32 x) (UInt32.ofNat n.val) := by
  apply UInt32.toBitVec_inj.mp
  have e1 : ((UInt32.ofNat n.val).toBitVec % 32).toNat = n.val := by
    simp [BitVec.toNat_umod]; omega
  have e2 : ((32 - UInt32.ofNat n.val).toBitVec % 32).toNat = 32 - n.val := by
    simp [BitVec.toNat_umod, BitVec.toNat_sub, UInt32.toBitVec_sub]; omega
  have e3 : UScalarTy.U32.numBits = 32 := rfl
  simp only [w32, core.num.U32.rotate_left, UScalar.rotate_left, Scrypt.R,
    UInt32.toBitVec_ofBitVec, UInt32.toBitVec_or, UInt32.toBitVec_shiftRight,
    UInt32.toBitVec_shiftLeft, BitVec.rotateLeft_def, BitVec.ushiftRight_eq',
    BitVec.shiftLeft_eq', e1, e2, e3, Nat.mod_eq_of_lt h]

/-- Four words as a Rust row. -/
def row (x0 x1 x2 x3 : Std.U32) : Std.Array Std.U32 4#usize := Std.Array.make 4#usize [x0, x1, x2, x3]

theorem row_eta (a : Std.Array Std.U32 4#usize) :
    a = row a.val[0]! a.val[1]! a.val[2]! a.val[3]! := by
  apply Std.Array.ext
  have h : a.val.length = 4 := by rw [Std.Array.length_eq]; rfl
  simp only [row, Std.Array.make_val]
  match a.val, h with
  | [x0, x1, x2, x3], _ => rfl

theorem add_eq (a0 a1 a2 a3 b0 b1 b2 b3 : Std.U32) :
    scrypt.add (row a0 a1 a2 a3) (row b0 b1 b2 b3) = ok (row (core.num.U32.wrapping_add a0 b0)
      (core.num.U32.wrapping_add a1 b1) (core.num.U32.wrapping_add a2 b2)
      (core.num.U32.wrapping_add a3 b3)) := by
  simp [scrypt.add, row, Std.Array.index_usize, lift]

theorem xor_eq (a0 a1 a2 a3 b0 b1 b2 b3 : Std.U32) :
    scrypt.xor (row a0 a1 a2 a3) (row b0 b1 b2 b3) =
      ok (row (a0 ^^^ b0) (a1 ^^^ b1) (a2 ^^^ b2) (a3 ^^^ b3)) := by
  simp [scrypt.xor, row, Std.Array.index_usize, lift]

theorem rotl_eq (a0 a1 a2 a3 k : Std.U32) :
    scrypt.rotl (row a0 a1 a2 a3) k = ok (row (core.num.U32.rotate_left a0 k)
      (core.num.U32.rotate_left a1 k) (core.num.U32.rotate_left a2 k)
      (core.num.U32.rotate_left a3 k)) := by
  simp [scrypt.rotl, row, Std.Array.index_usize, lift]

theorem index_row (x0 x1 x2 x3 : Std.U32) :
    Std.Array.index_usize (row x0 x1 x2 x3) 0#usize = ok x0 ∧
    Std.Array.index_usize (row x0 x1 x2 x3) 1#usize = ok x1 ∧
    Std.Array.index_usize (row x0 x1 x2 x3) 2#usize = ok x2 ∧
    Std.Array.index_usize (row x0 x1 x2 x3) 3#usize = ok x3 := by
  simp [row, Std.Array.index_usize]

theorem row_val (x0 x1 x2 x3 : Std.U32) : (row x0 x1 x2 x3).val = [x0, x1, x2, x3] := by
  simp [row]

/-- The sixteen words of rows `a b c d` in the diagonal layout. -/
def diag (a b c d : Std.Array Std.U32 4#usize) : Array UInt32 :=
  #[w32 a.val[0]!, w32 d.val[1]!, w32 c.val[2]!, w32 b.val[3]!,
    w32 b.val[0]!, w32 a.val[1]!, w32 d.val[2]!, w32 c.val[3]!,
    w32 c.val[0]!, w32 b.val[1]!, w32 a.val[2]!, w32 d.val[3]!,
    w32 d.val[0]!, w32 c.val[1]!, w32 b.val[2]!, w32 a.val[3]!]

/-- The sixteen words of rows `a b c d` in the layout one loop pass moves the diagonal one to. -/
def trans (a b c d : Std.Array Std.U32 4#usize) : Array UInt32 :=
  #[w32 a.val[0]!, w32 b.val[0]!, w32 c.val[0]!, w32 d.val[0]!,
    w32 d.val[1]!, w32 a.val[1]!, w32 b.val[1]!, w32 c.val[1]!,
    w32 c.val[2]!, w32 d.val[2]!, w32 a.val[2]!, w32 b.val[2]!,
    w32 b.val[3]!, w32 c.val[3]!, w32 d.val[3]!, w32 a.val[3]!]

theorem rotl7 (x : Std.U32) : w32 (core.num.U32.rotate_left x 7#u32) = Scrypt.R (w32 x) 7 :=
  w32_rotate_left x 7#u32 (by simp) (by simp)
theorem rotl9 (x : Std.U32) : w32 (core.num.U32.rotate_left x 9#u32) = Scrypt.R (w32 x) 9 :=
  w32_rotate_left x 9#u32 (by simp) (by simp)
theorem rotl13 (x : Std.U32) : w32 (core.num.U32.rotate_left x 13#u32) = Scrypt.R (w32 x) 13 :=
  w32_rotate_left x 13#u32 (by simp) (by simp)
theorem rotl18 (x : Std.U32) : w32 (core.num.U32.rotate_left x 18#u32) = Scrypt.R (w32 x) 18 :=
  w32_rotate_left x 18#u32 (by simp) (by simp)

set_option maxHeartbeats 1000000 in
/-- One loop pass is the column round read through `diag` and the row round read through
`trans`. -/
theorem pass_spec (a b c d : Std.Array Std.U32 4#usize) (round : Std.I32) (h : round.val < 8) :
    scrypt.salsa20_8_loop.body a b c d round ⦃ r => ∃ a' b' c' d' round',
      r = ControlFlow.cont (a', b', c', d', round') ∧ round'.val = round.val + 1 ∧
      trans a' b' c' d' = Scrypt.colRound (diag a b c d) ∧
      diag a' b' c' d' = Scrypt.rowRound (trans a b c d) ⦄ := by
  rw [row_eta a, row_eta b, row_eta c, row_eta d]
  generalize a.val[0]! = a0, a.val[1]! = a1, a.val[2]! = a2, a.val[3]! = a3
  generalize b.val[0]! = b0, b.val[1]! = b1, b.val[2]! = b2, b.val[3]! = b3
  generalize c.val[0]! = c0, c.val[1]! = c1, c.val[2]! = c2, c.val[3]! = c3
  generalize d.val[0]! = d0, d.val[1]! = d1, d.val[2]! = d2, d.val[3]! = d3
  unfold scrypt.salsa20_8_loop.body
  split
  case isFalse hge => exact absurd h (by scalar_tac)
  simp only [add_eq, rotl_eq, xor_eq, index_row, bind_ok]
  step as ⟨r1, hr1⟩
  refine ⟨_, _, _, _, r1, rfl, by scalar_tac, ?_, ?_⟩ <;>
  · simp only [diag, trans, row_val, Std.Array.make_val, List.getElem!_cons_succ, List.getElem!_cons_zero, w32_xor,
      w32_wrapping_add, rotl7, rotl9, rotl13, rotl18, Scrypt.colRound, Scrypt.rowRound,
      Scrypt.step, Array.set!_eq_setIfInBounds, List.setIfInBounds_toArray, List.getElem!_toArray,
      List.set_cons_succ, List.set_cons_zero]

/-- Where the loop stands after `k` passes from the diagonal layout of `x`: an even count leaves
`k / 2` double rounds in the diagonal layout, an odd count a column round more in the other. -/
def Passes (x : Array UInt32) (k : Nat) (a b c d : Std.Array Std.U32 4#usize) : Prop :=
  if k % 2 = 0 then diag a b c d = Scrypt.doubleRound^[k / 2] x
  else trans a b c d = Scrypt.colRound (Scrypt.doubleRound^[k / 2] x)

theorem passes_succ (x : Array UInt32) (k : Nat) (a b c d a' b' c' d' : Std.Array Std.U32 4#usize)
    (h : Passes x k a b c d) (hc : trans a' b' c' d' = Scrypt.colRound (diag a b c d))
    (hr : diag a' b' c' d' = Scrypt.rowRound (trans a b c d)) : Passes x (k + 1) a' b' c' d' := by
  unfold Passes at h ⊢
  by_cases hk : k % 2 = 0
  · simp only [hk, ite_true] at h
    simp only [show ¬(k + 1) % 2 = 0 by omega, ite_false, show (k + 1) / 2 = k / 2 by omega, hc, h]
  · simp only [hk, ite_false] at h
    simp only [show (k + 1) % 2 = 0 by omega, ite_true, show (k + 1) / 2 = k / 2 + 1 by omega, hr,
      h, Function.iterate_succ_apply', Scrypt.doubleRound]

/-- The eight passes are four double rounds. -/
theorem loop_spec (a b c d : Std.Array Std.U32 4#usize) :
    scrypt.salsa20_8_loop a b c d 0#i32 ⦃ r =>
      diag r.1 r.2.1 r.2.2.1 r.2.2.2 = Scrypt.doubleRound^[4] (diag a b c d) ⦄ := by
  unfold scrypt.salsa20_8_loop
  apply loop.spec_decr_nat (fun (x : _ × _ × _ × _ × Std.I32) => 8 - x.2.2.2.2.val.toNat)
    (fun x => 0 ≤ x.2.2.2.2.val ∧ x.2.2.2.2.val ≤ 8 ∧
      Passes (diag a b c d) x.2.2.2.2.val.toNat x.1 x.2.1 x.2.2.1 x.2.2.2.1)
  · rintro ⟨a1, b1, c1, d1, k⟩ ⟨hk0, hk8, hp⟩
    simp only at hk0 hk8 hp ⊢
    by_cases hlt : k.val < 8
    · apply WP.spec_mono (pass_spec a1 b1 c1 d1 k hlt)
      rintro r ⟨a', b', c', d', k', rfl, hk', hc, hr⟩
      dsimp only
      refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
      rw [hk', show (k.val + 1).toNat = k.val.toNat + 1 by omega]
      exact passes_succ _ _ _ _ _ _ _ _ _ _ hp hc hr
    · unfold scrypt.salsa20_8_loop.body
      split
      case isTrue h => exact absurd h (by scalar_tac)
      rw [WP.spec_ok]
      have h8 : k.val.toNat = 8 := by omega
      rw [h8] at hp
      exact hp
  · exact ⟨by simp, by simp, by simp [Passes]⟩

/-- The words of a Rust block, rows in the diagonal layout. -/
def words (x : Std.Array (Std.Array Std.U32 4#usize) 4#usize) : Array UInt32 :=
  diag x.val[0]! x.val[1]! x.val[2]! x.val[3]!

theorem add_diag (a b c d a' b' c' d' : Std.Array Std.U32 4#usize) :
    ∃ a2 b2 c2 d2, scrypt.add a a' = ok a2 ∧ scrypt.add b b' = ok b2 ∧ scrypt.add c c' = ok c2 ∧
      scrypt.add d d' = ok d2 ∧
      diag a2 b2 c2 d2 = Array.zipWith (· + ·) (diag a b c d) (diag a' b' c' d') := by
  rw [row_eta a, row_eta b, row_eta c, row_eta d, row_eta a', row_eta b', row_eta c', row_eta d']
  refine ⟨_, _, _, _, add_eq .., add_eq .., add_eq .., add_eq .., ?_⟩
  simp only [diag, row_val, List.getElem!_cons_succ, List.getElem!_cons_zero,
    w32_wrapping_add, List.zipWith_toArray, List.zipWith_cons_cons, List.zipWith_nil_left]

/-- `salsa20_8` is the Salsa20/8 Core of RFC 7914 section 3 on the block's words. -/
theorem salsa20_8_spec (input : Std.Array (Std.Array Std.U32 4#usize) 4#usize) :
    scrypt.salsa20_8 input ⦃ out => words out = Scrypt.salsa20_8Words (words input) ⦄ := by
  have hlen : input.val.length = 4 := by rw [Std.Array.length_eq]; rfl
  unfold scrypt.salsa20_8
  step with Std.Array.index_usize_spec input 0#usize (by scalar_tac) as ⟨a, ha⟩
  step with Std.Array.index_usize_spec input 1#usize (by scalar_tac) as ⟨b, hb⟩
  step with Std.Array.index_usize_spec input 2#usize (by scalar_tac) as ⟨c, hc⟩
  step with Std.Array.index_usize_spec input 3#usize (by scalar_tac) as ⟨d, hd⟩
  apply WP.spec_bind (loop_spec a b c d)
  rintro ⟨a1, b1, c1, d1⟩ hr
  obtain ⟨x0, x1, x2, x3, e0, e1, e2, e3, hx⟩ := add_diag a1 b1 c1 d1 a b c d
  step with Std.Array.index_usize_spec input 0#usize (by scalar_tac) as ⟨a', ha'⟩
  rw [show a' = a by rw [ha', ha], e0, bind_ok]
  step with Std.Array.index_usize_spec input 1#usize (by scalar_tac) as ⟨b', hb'⟩
  rw [show b' = b by rw [hb', hb], e1, bind_ok]
  step with Std.Array.index_usize_spec input 2#usize (by scalar_tac) as ⟨c', hc'⟩
  rw [show c' = c by rw [hc', hc], e2, bind_ok]
  step with Std.Array.index_usize_spec input 3#usize (by scalar_tac) as ⟨d', hd'⟩
  rw [show d' = d by rw [hd', hd], e3, bind_ok, WP.spec_ok]
  dsimp only at hr
  have hw : words (Std.Array.make 4#usize [x0, x1, x2, x3]) = diag x0 x1 x2 x3 := by
    simp [words, diag]
  have hi : words input = diag a b c d := by
    rw [words, ha, hb, hc, hd, getElem!_pos input.val 0 (by omega),
      getElem!_pos input.val 1 (by omega), getElem!_pos input.val 2 (by omega),
      getElem!_pos input.val 3 (by omega)]
  rw [hw, hx, hr, hi]
  simp only [Scrypt.salsa20_8Words, Function.iterate_succ_apply', Function.iterate_zero_apply]

end Scrypt.ScryptP
