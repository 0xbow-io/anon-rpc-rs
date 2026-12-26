import Chacha20Poly1305.Funs
import Aead.Spec.ChaCha20
import Mathlib.Tactic.IntervalCases

/-!
# ChaCha20's block function against RFC 8439 sections 2.1 to 2.3

`quarter_round`, `qround` and `rounds` (`src/chacha20.rs`) compute section 2.1's quarter round,
section 2.2's `QUARTERROUND` and section 2.3's twenty rounds on the words of the state, and
`block_state` adds the input state back.
-/

open Aeneas Aeneas.Std Result
open chacha20_poly1305

namespace Chacha20Poly1305.ChaCha20

open Aead.Spec.ChaCha20 (State)

/-- An extracted word as a Lean `UInt32`. -/
def wd (x : Std.U32) : UInt32 := ⟨x.bv⟩

/-- An extracted state as the spec's state. -/
def sv (s : Array Std.U32 16#usize) : State := ⟨(s.val.map wd).toArray, by simp⟩

theorem sv_toList (s : Array Std.U32 16#usize) : (sv s).toList = s.val.map wd := by
  simp [sv]

theorem sv_eq (s : Array Std.U32 16#usize) (v : State) : sv s = v ↔ s.val.map wd = v.toList := by
  rw [← sv_toList]
  exact ⟨fun h => h ▸ rfl, fun h => Vector.toList_inj.mp h⟩

theorem wd_add (x y : Std.U32) : wd (core.num.U32.wrapping_add x y) = wd x + wd y := by
  apply UInt32.toBitVec_inj.mp
  simp [wd]

theorem wd_xor (x y : Std.U32) : wd (x ^^^ y) = wd x ^^^ wd y := by
  apply UInt32.toBitVec_inj.mp
  simp [wd]

theorem wd_rotl (x n : Std.U32) (h0 : 0 < n.val) (h1 : n.val < 32) :
    wd (core.num.U32.rotate_left x n) = Aead.Spec.ChaCha20.rotl (wd x) (wd n) := by
  apply UInt32.toBitVec_inj.mp
  simp only [wd, core.num.U32.rotate_left, UScalar.rotate_left, Aead.Spec.ChaCha20.rotl,
    UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight, UInt32.toBitVec_sub,
    BitVec.rotateLeft_def, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
  have hn : n.bv.toNat = n.val := rfl
  simp [BitVec.toNat_umod, BitVec.toNat_sub, hn]
  rw [show (4294967296 - n.val) % 32 = 32 - n.val % 32 by omega]

@[step] theorem quarter_round_spec (a b c d : Std.U32) :
    chacha20.quarter_round a b c d ⦃ r =>
      (wd r.1, wd r.2.1, wd r.2.2.1, wd r.2.2.2) =
        Aead.Spec.ChaCha20.quarterRound (wd a) (wd b) (wd c) (wd d) ⦄ := by
  unfold chacha20.quarter_round
  step*
  simp only [Aead.Spec.ChaCha20.quarterRound, b2_post, c2_post, d2_post, a2_post, b1_post, c1_post,
    d1_post, a1_post, UScalar.eq_of_val_eq i_post, UScalar.eq_of_val_eq i1_post,
    UScalar.eq_of_val_eq i2_post, UScalar.eq_of_val_eq i3_post, wd_add]
  -- The rotations agree by definition: both are `BitVec.rotateLeft`'s shifts and `or`.
  rfl

theorem getElem_sv (s : Array Std.U32 16#usize) (k : Nat) (hk : k < 16) :
    (sv s)[k] = wd (s.val[k]'(by simp; omega)) := by
  simp [sv]

theorem sv_set (s : Array Std.U32 16#usize) (j : Std.Usize) (x : Std.U32) (k : Nat) (hk : k < 16) :
    (sv (s.set j x))[k] = if j.val = k then wd x else (sv s)[k] := by
  simp only [getElem_sv, Array.set_val_eq]
  rw [List.getElem_set]
  split <;> rfl

@[step] theorem qround_spec (s : Array Std.U32 16#usize) (ia ib ic id : Std.Usize)
    (ha : ia.val < 16) (hb : ib.val < 16) (hc : ic.val < 16) (hd : id.val < 16) :
    chacha20.qround s ia ib ic id ⦃ r => sv r = Aead.Spec.ChaCha20.qround (sv s)
      ⟨ia.val, ha⟩ ⟨ib.val, hb⟩ ⟨ic.val, hc⟩ ⟨id.val, hd⟩ ⦄ := by
  unfold chacha20.qround
  have hl : s.val.length = 16 := by simp
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  step as ⟨t, ht⟩
  step as ⟨a, b, c, d, hq⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  step as ⟨s3, hs3⟩
  step as ⟨s4, hs4⟩
  have ex : (sv s)[(⟨ia.val, ha⟩ : Fin 16)] = wd x := by
    rw [Fin.getElem_fin, getElem_sv, hx]
  have ey : (sv s)[(⟨ib.val, hb⟩ : Fin 16)] = wd y := by
    rw [Fin.getElem_fin, getElem_sv, hy]
  have ez : (sv s)[(⟨ic.val, hc⟩ : Fin 16)] = wd z := by
    rw [Fin.getElem_fin, getElem_sv, hz]
  have et : (sv s)[(⟨id.val, hd⟩ : Fin 16)] = wd t := by
    rw [Fin.getElem_fin, getElem_sv, ht]
  simp only [Aead.Spec.ChaCha20.qround, ex, ey, ez, et, ← hq]
  apply Vector.ext
  intro k hk
  simp only [hs4, hs3, hs2, hs1, sv_set _ _ _ k hk, Vector.getElem_set]

theorem rounds_loop_spec (input s : Array Std.U32 16#usize) (i : Std.Usize) (hi : i.val ≤ 10)
    (hs : sv s = Nat.repeat Aead.Spec.ChaCha20.innerBlock i.val (sv input)) :
    chacha20.rounds_loop s i ⦃ r => sv r = Aead.Spec.ChaCha20.rounds (sv input) ⦄ := by
  unfold chacha20.rounds_loop
  apply loop.spec_decr_nat (fun (p : Array Std.U32 16#usize × Std.Usize) => 10 - p.2.val)
    (fun p => p.2.val ≤ 10 ∧ sv p.1 = Nat.repeat Aead.Spec.ChaCha20.innerBlock p.2.val (sv input))
  · rintro ⟨t, j⟩ ⟨hj, ht⟩
    simp only at hj ht ⊢
    unfold chacha20.rounds_loop.body
    have hD : chacha20.DOUBLE_ROUNDS = 10#usize := by simp [chacha20.DOUBLE_ROUNDS]
    simp only [hD]
    split
    · step as ⟨s1, h1⟩
      step as ⟨s2, h2⟩
      step as ⟨s3, h3⟩
      step as ⟨s4, h4⟩
      step as ⟨s5, h5⟩
      step as ⟨s6, h6⟩
      step as ⟨s7, h7⟩
      step as ⟨s8, h8⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [h8, h7, h6, h5, h4, h3, h2, h1, ht, hj1]
      rfl
    · simp only [WP.spec_ok]
      have : j.val = 10 := by scalar_tac
      rw [ht, this]
      rfl
  · exact ⟨hi, hs⟩

/-- `rounds(input)`: section 2.3's twenty rounds. -/
@[step] theorem rounds_spec (input : Array Std.U32 16#usize) :
    chacha20.rounds input ⦃ r => sv r = Aead.Spec.ChaCha20.rounds (sv input) ⦄ :=
  rounds_loop_spec input input 0#usize (by simp) rfl

theorem block_state_loop_spec (input r s : Array Std.U32 16#usize) (i : Std.Usize)
    (hi : i.val ≤ 16)
    (hs : ∀ k (hk : k < 16), (sv s)[k] = if k < i.val then (sv r)[k] + (sv input)[k] else (sv r)[k]) :
    chacha20.block_state_loop input s i ⦃ t => sv t = Vector.zipWith (· + ·) (sv r) (sv input) ⦄ := by
  unfold chacha20.block_state_loop
  apply loop.spec_decr_nat (fun (p : Array Std.U32 16#usize × Std.Usize) => 16 - p.2.val)
    (fun p => p.2.val ≤ 16 ∧ ∀ k (hk : k < 16),
      (sv p.1)[k] = if k < p.2.val then (sv r)[k] + (sv input)[k] else (sv r)[k])
  · rintro ⟨t, j⟩ ⟨hj, ht⟩
    simp only at hj ht ⊢
    unfold chacha20.block_state_loop.body
    have hW : chacha20.STATE_WORDS = 16#usize := by simp [chacha20.STATE_WORDS]
    simp only [hW]
    split
    · rename_i hlt
      have hj16 : j.val < 16 := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      step as ⟨a, ha⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro k hk
      rw [ha, sv_set _ _ _ k hk, hj1]
      split
      · rename_i e
        subst e
        have e1 := ht j.val hk
        simp only [lt_irrefl, ↓reduceIte] at e1
        simp only [show j.val < j.val + 1 by omega, ↓reduceIte]
        rw [hz, wd_add, ← e1, getElem_sv, getElem_sv, hx, hy]
      · rename_i e
        rw [ht k hk]
        by_cases hkj : k < j.val
        · simp only [hkj, show k < j.val + 1 by omega, ↓reduceIte]
        · simp only [hkj, show ¬ k < j.val + 1 by omega, ↓reduceIte]
    · simp only [WP.spec_ok]
      have : j.val = 16 := by scalar_tac
      apply Vector.ext
      intro k hk
      rw [ht k hk, this, Vector.getElem_zipWith]
      simp only [hk, ↓reduceIte]
  · exact ⟨hi, hs⟩

/-- The input state of `init_state`: section 2.3's constants, then the key words, the counter
and the nonce words. -/
def initW (key : Array Std.U32 8#usize) (counter : Std.U32) (nonce : Array Std.U32 3#usize) :
    State :=
  Vector.ofFn fun i =>
    if i.val < 4 then Aead.Spec.ChaCha20.constants[i.val]!
    else if i.val < 12 then wd key.val[i.val - 4]!
    else if i.val = 12 then wd counter
    else wd nonce.val[i.val - 13]!

@[step] theorem init_state_spec (key : Array Std.U32 8#usize) (counter : Std.U32)
    (nonce : Array Std.U32 3#usize) :
    chacha20.init_state key counter nonce ⦃ s => sv s = initW key counter nonce ⦄ := by
  unfold chacha20.init_state chacha20.CONSTANTS
  step*
  apply Vector.ext
  intro k hk
  rw [getElem_sv]
  simp only [initW, Vector.getElem_ofFn]
  interval_cases k <;> simp [Array.make, *, getElem!_pos] <;> rfl

/-- `block_state(key, counter, nonce)`: the twenty rounds on the input state, plus the input
state (section 2.3). -/
@[step] theorem block_state_spec (key : Array Std.U32 8#usize) (counter : Std.U32)
    (nonce : Array Std.U32 3#usize) :
    chacha20.block_state key counter nonce ⦃ t => sv t = Vector.zipWith (· + ·)
      (Aead.Spec.ChaCha20.rounds (initW key counter nonce)) (initW key counter nonce) ⦄ := by
  unfold chacha20.block_state
  step as ⟨input, hin⟩
  step as ⟨r, hr⟩
  step with block_state_loop_spec input r r 0#usize (by simp) (by intro k hk; simp) as ⟨t, ht⟩
  rw [ht, hr, hin]

end Chacha20Poly1305.ChaCha20
