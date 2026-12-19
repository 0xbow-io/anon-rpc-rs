/-
FIPS 204's SampleInBall (Algorithm 29) under `Bounds.profile` in closed form: over an XOF stream
`g`, the eight sign bytes come first, each draw reads bytes until one is at most `i`, and the
sampler reaches its bound exactly when a draw would read past byte 272 (two SHAKE256 blocks). The
proofs of `src/sample.rs` meet the specification here.
-/
import MlDsaVerify.Proofs.SampleSpec
import MlDsaVerify.Proofs.EncodeSpec

open MlDsa.Spec

namespace MlDsaVerify

/-- Sign bit `m` of the challenge: bit `m mod 8` of byte `m / 8` of the stream. -/
def sgn (g : Nat → Nat) (m : Nat) : Bool := (g (m / 8)).testBit (m % 8)

/-- The first byte at or after `k`, within `n` bytes, that is at most `i`. -/
def ballDraw (g : Nat → Nat) (i : Nat) : Nat → Nat → Option Nat
  | _, 0 => none
  | k, n + 1 => if g k ≤ i then some k else ballDraw g i (k + 1) n

/-- Step `m` of the shuffle: draw `j` for `i = 256 - τ + m`, move coefficient `j` to `i` and set
coefficient `j` to the sign. -/
def ballStep (g : Nat → Nat) (τ m : Nat) (st : Nat × (Nat → Int)) : Option (Nat × (Nat → Int)) :=
  match ballDraw g (256 - τ + m) st.1 (272 - st.1) with
  | none => none
  | some p => some (p + 1, Function.update (Function.update st.2 (256 - τ + m) (st.2 (g p)))
      (g p) (if sgn g m then -1 else 1))

/-- The byte position and the coefficients after `m` steps, `none` once a draw reached the bound. -/
def ballRun (g : Nat → Nat) (τ : Nat) : Nat → Option (Nat × (Nat → Int))
  | 0 => some (8, fun _ => 0)
  | m + 1 => (ballRun g τ m).bind (ballStep g τ m)

theorem ballRun_none (g : Nat → Nat) (τ m : Nat) (h : ballRun g τ m = none) :
    ∀ m', m ≤ m' → ballRun g τ m' = none := by
  intro m' hm
  induction m' with
  | zero => have : m = 0 := by omega
            subst this; exact h
  | succ m' ih =>
    by_cases e : m = m' + 1
    · subst e; exact h
    · rw [ballRun, ih (by omega), Option.bind_none]

theorem ballDraw_some (g : Nat → Nat) (i : Nat) :
    ∀ n k p, ballDraw g i k n = some p → k ≤ p ∧ p < k + n ∧ g p ≤ i := by
  intro n
  induction n with
  | zero => intro k p h; simp [ballDraw] at h
  | succ n ih =>
    intro k p h
    simp only [ballDraw] at h
    split at h
    · cases h; refine ⟨le_rfl, by omega, by assumption⟩
    · have := ih (k + 1) p h; omega

/-- Algorithm 29's draw against `ballDraw`, with `n` bytes of the limit left. -/
theorem draw_spec (g : Nat → Nat) (i : Nat) :
    ∀ n (ctx : XofCtx), XofIs Hx.f ctx.input g → StreamOK ctx g →
      (ballDraw g i ctx.pos n = none ∧
          SampleInBall.draw (some n) ctx i = some (.error .reached)) ∨
        ∃ p ctx', ballDraw g i ctx.pos n = some p ∧
          SampleInBall.draw (some n) ctx i = some (.ok (some (n - (p + 1 - ctx.pos)), ctx', g p)) ∧
          XofIs Hx.f ctx'.input g ∧ StreamOK ctx' g ∧ ctx'.pos = p + 1 := by
  intro n
  induction n with
  | zero =>
    intro ctx _ _
    left
    refine ⟨rfl, ?_⟩
    rw [SampleInBall.draw]
    simp [spend]
  | succ n ih =>
    intro ctx hX hs
    obtain ⟨q1, q2, q3, q4, q5⟩ := xof_squeeze Hx ctx g hX hs 1
    have hsp : spend (some (n + 1)) 1 = .ok (some n) := by simp [spend]
    have hb : ((Hx.Squeeze ctx 1).2[0]!).toNat = g ctx.pos := by
      simpa using q5 0 (by omega)
    have hX' : XofIs Hx.f (Hx.Squeeze ctx 1).1.input g := by rw [q1]; exact hX
    by_cases hle : g ctx.pos ≤ i
    · right
      refine ⟨ctx.pos, (Hx.Squeeze ctx 1).1, by simp [ballDraw, hle], ?_, hX', q3, q2⟩
      rw [SampleInBall.draw]
      simp only [hsp, hb]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      simp
    · have hd : ballDraw g i ctx.pos (n + 1) = ballDraw g i (ctx.pos + 1) n := by
        simp [ballDraw, hle]
      have hdr : SampleInBall.draw (some (n + 1)) ctx i =
          SampleInBall.draw (some n) (Hx.Squeeze ctx 1).1 i := by
        rw [SampleInBall.draw]
        simp only [hsp, hb]
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      rcases ih (Hx.Squeeze ctx 1).1 hX' q3 with ⟨h1, h2⟩ | ⟨p, ctx', h1, h2, h3, h4, h5⟩
      · left
        rw [hd, ← q2, h1, hdr, h2]; exact ⟨rfl, rfl⟩
      · right
        refine ⟨p, ctx', by rw [hd, ← q2, h1], ?_, h3, h4, h5⟩
        rw [hdr, h2, q2]
        have := ballDraw_some g i n _ _ (by rw [q2] at h1; exact h1)
        congr 4
        omega

/-- A `for` loop over `[a, a + n)` in `Sampled`, by an invariant `I`: each step either fails with
`e`, where `B` starts to hold for good, or keeps `I`. -/
theorem forIn_range'_inv {ε β : Type} (f : Nat → β → ExceptT ε Option (ForInStep β))
    (I : Nat → β → Prop) (B : Nat → Prop) (e : ε) (hB : ∀ i, B i → B (i + 1)) (top : Nat)
    (step : ∀ i b, i < top → I i b → ((f i b).run = some (.error e) ∧ B (i + 1)) ∨
      ∃ b', (f i b).run = some (.ok (.yield b')) ∧ I (i + 1) b') :
    ∀ n a b, a + n ≤ top → I a b →
      ((forIn (List.range' a n) b f).run = some (.error e) ∧ B (a + n)) ∨
      ∃ b', (forIn (List.range' a n) b f).run = some (.ok b') ∧ I (a + n) b' := by
  have hBk : ∀ d i, B i → B (i + d) := by
    intro d; induction d with
    | zero => intro i h; exact h
    | succ d ih => intro i h; rw [← Nat.add_assoc]; exact hB _ (ih i h)
  intro n
  induction n with
  | zero => intro a b _ h; right; exact ⟨b, rfl, h⟩
  | succ n ih =>
    intro a b ht h
    rw [List.range'_succ, List.forIn_cons]
    rcases step a b (by omega) h with ⟨h1, h2⟩ | ⟨b', h1, h2⟩
    · left
      refine ⟨?_, by rw [show a + (n + 1) = a + 1 + n by omega]; exact hBk n _ h2⟩
      simp only [ExceptT.run_bind, h1]
      rfl
    · have hr : ∀ (k : ForInStep β → ExceptT ε Option β), (f a b >>= k).run = (k (.yield b')).run :=
        fun k => by simp only [ExceptT.run_bind, h1]; rfl
      rw [hr, show a + (n + 1) = a + 1 + n by omega]
      exact ih (a + 1) b' (by omega) h2

/-- Algorithm 29's loop body, lines 6 to 14, with the signs `h` of the bytes `s8`. -/
def ballBody (τ : Nat) (s8 : Bytes) (i : Nat) (st : IntPoly × Option Nat × XofCtx) :
    ExceptT SamplingBound Option (ForInStep (IntPoly × Option Nat × XofCtx)) := do
  let x ← ExceptT.mk (SampleInBall.draw st.2.1 st.2.2 i)
  pure (ForInStep.yield ((Vector.set! st.1 i st.1[x.2.2]!).set! x.2.2
    (if (BytesToBits s8)[i + τ - 256]! = true then -1 else 1), x.1, x.2.1))

/-- Algorithm 29's loop state before iteration `a` against `ballRun`. -/
def ballInv (g : Nat → Nat) (τ a : Nat) (b : IntPoly × Option Nat × XofCtx) : Prop :=
  256 - τ ≤ a ∧ ∃ k c, ballRun g τ (a + τ - 256) = some (k, c) ∧ b.2.1 = some (272 - k) ∧
    b.2.2.pos = k ∧ k ≤ 272 ∧ XofIs Hx.f b.2.2.input g ∧ StreamOK b.2.2 g ∧
    ∀ x < 256, b.1[x]! = c x

/-- `ballRun` has reached the bound by iteration `a`. -/
def ballBad (g : Nat → Nat) (τ a : Nat) : Prop := ∀ m, a + τ - 256 ≤ m → ballRun g τ m = none

/-- FIPS 204 Algorithm 29 SampleInBall(ρ) under `Bounds.profile`, over an XOF stream `g` of
SHAKE256(ρ): it reaches its bound exactly when `ballRun` does, and otherwise returns the
coefficients `ballRun` gives. -/
theorem sampleInBall_spec (P : ParamSet) (ρ : Bytes) (g : Nat → Nat) (hX : XofIs SHAKE256 ρ g)
    (hτ : P.τ ≤ 64) :
    (ballRun g P.τ P.τ = none ∧
        (SampleInBallWith Bounds.profile P ρ).run = some (.error .reached)) ∨
      ∃ k c, ballRun g P.τ P.τ = some (k, c) ∧ ∃ V : IntPoly,
        (SampleInBallWith Bounds.profile P ρ).run = some (.ok V) ∧ ∀ x < 256, V[x]! = c x := by
  have hX0 : XofIs Hx.f (Hx.Absorb Hx.Init ρ).input g := by
    simpa [Xof.Absorb, Xof.Init, Hx] using hX
  have hs0 : StreamOK (Hx.Absorb Hx.Init ρ) g := fun k hk => by
    simp [Xof.Absorb, Xof.Init] at hk
  obtain ⟨q1, q2, q3, q4, q5⟩ := xof_squeeze Hx (Hx.Absorb Hx.Init ρ) g hX0 hs0 8
  have hpos0 : (Hx.Absorb Hx.Init ρ).pos = 0 := rfl
  rw [hpos0] at q2 q5
  simp only [Nat.zero_add] at q2 q5
  set s8 := (Hx.Squeeze (Hx.Absorb Hx.Init ρ) 8).2 with hs8
  set ctx0 := (Hx.Squeeze (Hx.Absorb Hx.Init ρ) 8).1 with hctx0
  have hsign : ∀ m < P.τ, (BytesToBits s8)[m]! = sgn g m := by
    intro m hm
    obtain ⟨_, hb⟩ := bytesToBits_get s8
    rw [hb m (by rw [q4]; omega), show m = 8 * (m / 8) + m % 8 by omega,
      testBit_leNat s8 _ _ (by rw [q4]; omega) (by omega), q5 _ (by omega), sgn]
    congr 2 <;> omega
  have e : (SampleInBallWith Bounds.profile P ρ).run =
      (do let st ← forIn (List.range' (256 - P.τ) P.τ) (Vector.replicate 256 0, some 264, ctx0)
            (ballBody P.τ s8)
          pure st.1 : ExceptT SamplingBound Option IntPoly).run := by
    simp only [SampleInBallWith, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      ← hs8, ← hctx0]
    rw [show (256 - (256 - P.τ) + 1 - 1) / 1 = P.τ by omega]
    have hsp : spend Bounds.profile.sampleInBallBytes 8 = .ok (some 264) := by
      simp [spend, Bounds.profile]
    rw [hsp]
    rfl
  rw [e]
  clear e
  clear_value s8 ctx0
  clear hs8 hctx0
  have hI0 : ballInv g P.τ (256 - P.τ) (Vector.replicate 256 0, some 264, ctx0) := by
    refine ⟨le_rfl, 8, fun _ => 0, by rw [show 256 - P.τ + P.τ - 256 = 0 by omega]; rfl, rfl, q2,
      by omega, by rw [q1]; exact hX0, q3, fun x hx => ?_⟩
    show (Vector.replicate 256 (0 : Int))[x]! = 0
    rw [getElem!_pos _ x hx, Vector.getElem_replicate]
  have hB : ∀ a, ballBad g P.τ a → ballBad g P.τ (a + 1) := by
    intro a h m hm
    unfold ballBad at h
    exact h m (Nat.le_trans
      (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.le_succ a) P.τ) 256) hm)
  have hstep : ∀ a b, a < 256 → ballInv g P.τ a b →
      ((ballBody P.τ s8 a b).run = some (.error .reached) ∧ ballBad g P.τ (a + 1)) ∨
      ∃ b', (ballBody P.τ s8 a b).run = some (.ok (.yield b')) ∧ ballInv g P.τ (a + 1) b' := by
    rintro a ⟨cv, left, ctx⟩ hat ⟨ha, k, c, hrun, hleft, hpos, hk, hXc, hsc, hcv⟩
    simp only at hleft hpos hXc hsc hcv
    subst hleft
    rcases draw_spec g a (272 - k) ctx hXc hsc with ⟨h1, h2⟩ | ⟨p, ctx', h1, h2, h3, h4, h5⟩
    · left
      refine ⟨?_, fun m hm => ?_⟩
      · simp only [ballBody, ExceptT.run_bind, ExceptT.run_mk, h2]; rfl
      · apply ballRun_none g P.τ (a + P.τ - 256 + 1) _ m (by omega)
        rw [ballRun, hrun, Option.bind_some, ballStep]
        rw [hpos] at h1
        simp only [show 256 - P.τ + (a + P.τ - 256) = a by omega, h1]
    · right
      rw [hpos] at h1 h2
      obtain ⟨hkp, hpn, hgp⟩ := ballDraw_some g a _ _ _ h1
      refine ⟨((Vector.set! cv a cv[g p]!).set! (g p)
          (if (BytesToBits s8)[a + P.τ - 256]! = true then -1 else 1),
          some (272 - k - (p + 1 - k)), ctx'),
        by simp only [ballBody, ExceptT.run_bind, ExceptT.run_mk, h2]; rfl, ?_⟩
      refine ⟨by clear * - ha; omega, p + 1, Function.update (Function.update c a (c (g p))) (g p)
        (if sgn g (a + P.τ - 256) then -1 else 1), ?_, ?_, h5, by clear * - hpn hk; omega, h3, h4,
        ?_⟩
      · rw [show a + 1 + P.τ - 256 = (a + P.τ - 256) + 1 by omega, ballRun, hrun,
          Option.bind_some, ballStep]
        simp only [show 256 - P.τ + (a + P.τ - 256) = a by omega, h1]
      · show some (272 - k - (p + 1 - k)) = some (272 - (p + 1))
        exact congrArg some (by clear * - hkp hk; omega)
      · intro x hx
        show ((Vector.set! cv a cv[g p]!).set! (g p)
          (if (BytesToBits s8)[a + P.τ - 256]! = true then -1 else 1))[x]! = _
        rw [hsign _ (by clear * - hat ha; omega)]
        rw [vec_set!_get' _ _ _ _ hx, vec_set!_get' _ _ _ _ hx]
        by_cases e1 : g p = x
        · subst e1; simp
        · rw [ite_eq_right_of_eq_false _ _ (eq_false e1), Function.update_of_ne (Ne.symm e1)]
          by_cases e2 : a = x
          · subst e2
            rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), Function.update_self,
              hcv _ (by omega)]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false e2), Function.update_of_ne (Ne.symm e2)]
            exact hcv x hx
  have main := forIn_range'_inv (ballBody P.τ s8) (ballInv g P.τ) (ballBad g P.τ)
    SamplingBound.reached hB 256 hstep P.τ
    (256 - P.τ) _ (by omega) hI0
  rw [show 256 - P.τ + P.τ = 256 by omega] at main
  rcases main with ⟨h1, h2⟩ | ⟨⟨cv, left, ctx⟩, h1, h2⟩
  · left
    refine ⟨h2 P.τ (by omega), ?_⟩
    simp only [ExceptT.run_bind, h1]; rfl
  · right
    obtain ⟨_, k, c, hrun, -, -, -, -, -, hcv⟩ := h2
    rw [show 256 + P.τ - 256 = P.τ by omega] at hrun
    refine ⟨k, c, hrun, cv, ?_, hcv⟩
    simp only [ExceptT.run_bind, h1]; rfl

end MlDsaVerify
