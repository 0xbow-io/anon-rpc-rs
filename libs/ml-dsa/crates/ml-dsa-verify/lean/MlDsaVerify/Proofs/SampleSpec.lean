/-
FIPS 204's RejNTTPoly (Algorithm 30) under `Bounds.profile` in closed form: over an XOF stream
`g`, triple `t` is bytes `3t` to `3t + 2`, `rejState g t` is the coefficients kept from the first
`t` triples, and the sampler succeeds exactly when the first 336 triples (six SHAKE128 blocks)
keep 256 coefficients. The proofs of `src/sample.rs` meet the specification here.
-/
import MlDsaVerify.Proofs.Keccak
import MlDsa.Spec.Sample

open MlDsa.Spec

namespace MlDsaVerify

/-- The coefficient FIPS 204 Algorithm 14 makes of triple `t` of `g`, or `none`. -/
def coeffAt (g : Nat → Nat) (t : Nat) : Option Nat :=
  if 65536 * (g (3 * t + 2) % 128) + 256 * g (3 * t + 1) + g (3 * t) < 8380417 then
    some (65536 * (g (3 * t + 2) % 128) + 256 * g (3 * t + 1) + g (3 * t))
  else none

/-- One triple of Algorithm 30: keep its coefficient while fewer than 256 are kept. -/
def rejStep (g : Nat → Nat) (t : Nat) (st : Nat × (Nat → Nat)) : Nat × (Nat → Nat) :=
  if st.1 < 256 then
    match coeffAt g t with
    | some z => (st.1 + 1, Function.update st.2 st.1 z)
    | none => st
  else st

/-- The count and the coefficients kept from the first `t` triples. -/
def rejState (g : Nat → Nat) : Nat → Nat × (Nat → Nat)
  | 0 => (0, fun _ => 0)
  | t + 1 => rejStep g t (rejState g t)

theorem rejState_le (g : Nat → Nat) (t : Nat) : (rejState g t).1 ≤ 256 := by
  induction t with
  | zero => simp [rejState]
  | succ t ih =>
    simp only [rejState, rejStep]
    split
    · split <;> (try simp only []) <;> omega
    · exact ih

theorem rejState_stable (g : Nat → Nat) (t : Nat) (h : (rejState g t).1 = 256) :
    ∀ n, rejState g (t + n) = rejState g t := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, rejState, ih, rejStep, h]
    simp

theorem coeff_eq (b0 b1 b2 : UInt8) :
    (CoeffFromThreeBytes b0 b1 b2).map (·.val) =
      if 65536 * (b2.toNat % 128) + 256 * b1.toNat + b0.toNat < 8380417 then
        some (65536 * (b2.toNat % 128) + 256 * b1.toNat + b0.toNat)
      else none := by
  have hb2 := b2.toNat_lt
  have e : (if b2.toNat > 127 then b2.toNat - 128 else b2.toNat) = b2.toNat % 128 := by
    split <;> omega
  unfold CoeffFromThreeBytes
  simp only [e]
  by_cases h : 65536 * (b2.toNat % 128) + 256 * b1.toNat + b0.toNat < 8380417 <;> simp [h, q]

theorem vec_set!_get' {α : Type} [Inhabited α] (v : Vector α 256) (a j : Nat) (x : α)
    (hj : j < 256) : (v.set! a x)[j]! = if a = j then x else v[j]! := by
  rw [getElem!_pos (v.set! a x) j hj, getElem!_pos v j hj, Vector.getElem_set!]

/-- Algorithm 30's loop from triple `t`, with `3n` bytes of the limit left. -/
theorem rejLoop_spec (g : Nat → Nat) (n : Nat) :
    ∀ (t : Nat) (ctx : XofCtx) (aHat : Poly), XofIs Gx.f ctx.input g → StreamOK ctx g →
      ctx.pos = 3 * t → (∀ x < (rejState g t).1, (aHat[x]!).val = (rejState g t).2 x) →
      ((rejState g (t + n)).1 < 256 ∧
          RejNTTPoly.loop (some (3 * n)) ctx (rejState g t).1 aHat = some (.error .reached)) ∨
        ((rejState g (t + n)).1 = 256 ∧ ∃ V : Poly,
          RejNTTPoly.loop (some (3 * n)) ctx (rejState g t).1 aHat = some (.ok V) ∧
          ∀ x < 256, (V[x]!).val = (rejState g (t + n)).2 x) := by
  induction n with
  | zero =>
    intro t ctx aHat _ _ _ ha
    rw [RejNTTPoly.loop]
    by_cases hj : (rejState g t).1 < 256
    · left
      refine ⟨by simpa using hj, ?_⟩
      simp [hj, spend]
    · right
      have h256 : (rejState g t).1 = 256 := by have := rejState_le g t; omega
      refine ⟨h256, aHat, by simp [hj], fun x hx => ?_⟩
      exact ha x (by omega)
  | succ n ih =>
    intro t ctx aHat hX hs hpos ha
    by_cases hj : (rejState g t).1 < 256
    · rw [RejNTTPoly.loop]
      have hsp : spend (some (3 * (n + 1))) 3 = .ok (some (3 * n)) := by
        simp only [spend]; rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
          show 3 * (n + 1) - 3 = 3 * n by omega]
      simp only [hj, ite_true, hsp]
      obtain ⟨q1, q2, q3, q4, q5⟩ := xof_squeeze Gx ctx g hX hs 3
      generalize Gx.Squeeze ctx 3 = r at q1 q2 q3 q4 q5
      obtain ⟨ctx', s⟩ := r
      simp only at q1 q2 q3 q4 q5 ⊢
      have hc := coeff_eq s[0]! s[1]! s[2]!
      rw [q5 0 (by omega), q5 1 (by omega), q5 2 (by omega), hpos] at hc
      have hca : coeffAt g t = (CoeffFromThreeBytes s[0]! s[1]! s[2]!).map (·.val) := by
        rw [hc, coeffAt]; simp only [Nat.add_zero]
      have hrs : rejState g (t + 1) = rejStep g t (rejState g t) := rfl
      have hX' : XofIs Gx.f ctx'.input g := by rw [q1]; exact hX
      have hpos' : ctx'.pos = 3 * (t + 1) := by omega
      cases hco : CoeffFromThreeBytes s[0]! s[1]! s[2]! with
      | none =>
        rw [hco, Option.map_none] at hca
        have e : rejState g (t + 1) = rejState g t := by
          rw [hrs, rejStep, ite_eq_left_of_eq_true _ _ (eq_true hj), hca]
        have := ih (t + 1) ctx' aHat hX' q3 hpos' (by rw [e]; exact ha)
        rw [e, show t + 1 + n = t + (n + 1) by omega] at this
        exact this
      | some x =>
        rw [hco, Option.map_some] at hca
        have e : rejState g (t + 1) =
            ((rejState g t).1 + 1, Function.update (rejState g t).2 (rejState g t).1 x.val) := by
          rw [hrs, rejStep, ite_eq_left_of_eq_true _ _ (eq_true hj), hca]
        have := ih (t + 1) ctx' (aHat.set! (rejState g t).1 x) hX' q3 hpos' (by
          rw [e]
          intro y hy
          simp only at hy ⊢
          rw [vec_set!_get' _ _ _ _ (by omega)]
          by_cases hyj : (rejState g t).1 = y
          · subst hyj; simp
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hyj), Function.update_of_ne (Ne.symm hyj)]
            exact ha y (by omega))
        rw [e, show t + 1 + n = t + (n + 1) by omega] at this
        exact this
    · right
      have h256 : (rejState g t).1 = 256 := by have := rejState_le g t; omega
      have hst := rejState_stable g t h256 (n + 1)
      rw [hst]
      refine ⟨h256, aHat, ?_, fun x hx => ha x (by omega)⟩
      rw [RejNTTPoly.loop]
      simp [hj]

/-- FIPS 204 Algorithm 30 RejNTTPoly(ρ) under `Bounds.profile`, over an XOF stream `g` of
SHAKE128(ρ): it succeeds exactly when the first 336 triples keep 256 coefficients, and then
coefficient `x` is the `x`-th kept. -/
theorem rejNTTPoly_spec (ρ : Bytes) (g : Nat → Nat) (hX : XofIs SHAKE128 ρ g) :
    ((rejState g 336).1 < 256 ∧
        (RejNTTPolyWith Bounds.profile ρ).run = some (.error .reached)) ∨
      ((rejState g 336).1 = 256 ∧ ∃ V : Poly, (RejNTTPolyWith Bounds.profile ρ).run = some (.ok V) ∧
        ∀ x < 256, (V[x]!).val = (rejState g 336).2 x) := by
  have := rejLoop_spec g 336 0 (Gx.Absorb Gx.Init ρ) (Vector.replicate 256 0)
    (by simpa [Xof.Absorb, Xof.Init, Gx] using hX)
    (fun k hk => by simp [Xof.Absorb, Xof.Init] at hk) rfl (fun x hx => by simp [rejState] at hx)
  have e1 : (RejNTTPolyWith Bounds.profile ρ).run = RejNTTPoly.loop (some (3 * 336))
      (Gx.Absorb Gx.Init ρ) (rejState g 0).1 (Vector.replicate 256 0) := rfl
  rw [e1]
  simpa only [Nat.zero_add] using this

end MlDsaVerify
