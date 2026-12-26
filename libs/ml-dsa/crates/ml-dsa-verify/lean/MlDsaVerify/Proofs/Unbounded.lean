/-
FIPS 204's sampling loops with a limit against the loops without one: where a run under any
`Bounds` ends without reaching a limit, the unbounded algorithm gives the same value.
-/
import MlDsaVerify.Proofs.VerifySpec

open MlDsa.Spec

namespace MlDsaVerify

/-- `y` has every value that `x` has. -/
def Ref {α : Type} (x y : MlDsa.Spec.Sampled α) : Prop :=
  ∀ v, x.run = some (.ok v) → y.run = some (.ok v)

theorem Ref.rfl' {α : Type} (x : MlDsa.Spec.Sampled α) : Ref x x := fun _ h => h

theorem run_bind_ok {α β : Type} (x : MlDsa.Spec.Sampled α) (f : α → MlDsa.Spec.Sampled β) (v : β) :
    (x >>= f).run = some (.ok v) ↔ ∃ a, x.run = some (.ok a) ∧ (f a).run = some (.ok v) := by
  rw [ExceptT.run_bind]
  cases h : x.run with
  | none => simp
  | some r => cases r <;> simp

theorem Ref.bind {α β : Type} {x y : MlDsa.Spec.Sampled α} {f g : α → MlDsa.Spec.Sampled β}
    (h : Ref x y) (hf : ∀ a, Ref (f a) (g a)) : Ref (x >>= f) (y >>= g) := by
  intro v hv
  obtain ⟨a, h1, h2⟩ := (run_bind_ok _ _ _).mp hv
  exact (run_bind_ok _ _ _).mpr ⟨a, h a h1, hf a v h2⟩

theorem Ref.forIn {σ : Type} (l : List Nat) (f g : Nat → σ → MlDsa.Spec.Sampled (ForInStep σ))
    (h : ∀ x s, Ref (f x s) (g x s)) (s : σ) : Ref (forIn l s f) (forIn l s g) := by
  induction l generalizing s with
  | nil => exact Ref.rfl' _
  | cons x l ih =>
    rw [List.forIn_cons, List.forIn_cons]
    apply Ref.bind (h x s)
    intro a
    cases a with
    | done b => exact Ref.rfl' _
    | yield b => exact ih b

/-! ## RejNTTPoly and ExpandA -/

theorem rejLoop_unbounded : ∀ (n : Nat) (ctx : XofCtx) (j : Nat) (a v : Poly),
    RejNTTPoly.loop (some n) ctx j a = some (.ok v) →
      RejNTTPoly.loop none ctx j a = some (.ok v) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ctx j a v h
    rw [RejNTTPoly.loop] at h ⊢
    by_cases hj : j < 256
    · simp only [hj, ite_true] at h ⊢
      by_cases hn : 3 ≤ n
      · simp only [spend, hn, ite_true] at h ⊢
        cases hc : CoeffFromThreeBytes (Gx.Squeeze ctx 3).2[0]! (Gx.Squeeze ctx 3).2[1]!
            (Gx.Squeeze ctx 3).2[2]! <;>
        · simp only [hc] at h ⊢
          exact ih (n - 3) (by omega) _ _ _ _ h
      · simp [spend, hn] at h
    · simp only [hj, ite_false] at h ⊢
      exact h

theorem rejNTTPoly_unbounded (b : Bounds) (ρ : Bytes) :
    Ref (RejNTTPolyWith b ρ) (RejNTTPolyWith Bounds.fips204 ρ) := by
  intro v h
  rcases hb : b.rejNTTPolyBytes with _ | n
  · simp only [RejNTTPolyWith, hb] at h; exact h
  · simp only [RejNTTPolyWith, hb] at h
    exact rejLoop_unbounded n _ _ _ _ h

theorem expandA_unbounded (b : Bounds) (P : ParamSet) (ρ : Bytes) :
    Ref (ExpandAWith b P ρ) (ExpandAWith Bounds.fips204 P ρ) := by
  rw [expandA_eq, expandA_eq]
  apply Ref.forIn
  intro r A
  apply Ref.bind _ fun _ => Ref.rfl' _
  apply Ref.forIn
  intro s row
  exact Ref.bind (rejNTTPoly_unbounded b _) fun _ => Ref.rfl' _

/-! ## SampleInBall -/

theorem draw_unbounded : ∀ (n : Nat) (ctx : XofCtx) (i : Nat) (l : Option Nat) (c : XofCtx) (j : Nat),
    SampleInBall.draw (some n) ctx i = some (.ok (l, c, j)) →
      SampleInBall.draw none ctx i = some (.ok (none, c, j)) := by
  intro n
  induction n with
  | zero => intro ctx i l c j h; rw [SampleInBall.draw] at h; simp [spend] at h
  | succ n ih =>
    intro ctx i l c j h
    rw [SampleInBall.draw] at h ⊢
    have hs : spend (some (n + 1)) 1 = .ok (some n) := by simp [spend]
    have hs' : spend none 1 = .ok none := rfl
    simp only [hs] at h
    simp only [hs']
    split at h
    · rename_i hgt
      simp only [hgt, ite_true]
      exact ih _ _ _ _ _ h
    · rename_i hgt
      simp only [hgt, ite_false]
      simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h ⊢
      exact ⟨trivial, h.2.1, h.2.2⟩

/-- A limited draw leaves a limit. -/
theorem draw_left : ∀ (n : Nat) (ctx : XofCtx) (i : Nat) (l : Option Nat) (c : XofCtx) (j : Nat),
    SampleInBall.draw (some n) ctx i = some (.ok (l, c, j)) → ∃ m, l = some m := by
  intro n
  induction n with
  | zero => intro ctx i l c j h; rw [SampleInBall.draw] at h; simp [spend] at h
  | succ n ih =>
    intro ctx i l c j h
    rw [SampleInBall.draw] at h
    have hs : spend (some (n + 1)) 1 = .ok (some n) := by simp [spend]
    simp only [hs] at h
    split at h
    · exact ih _ _ _ _ _ h
    · simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨n, h.1.symm⟩

/-- SampleInBall under any limits, as its loop from the bytes left after the signs. -/
theorem ball_eq (b : Bounds) (P : ParamSet) (ρ : Bytes) (hτ : P.τ ≤ 256) :
    SampleInBallWith b P ρ = (do
      let left ← ExceptT.mk (some (spend b.sampleInBallBytes 8))
      let st ← forIn (List.range' (256 - P.τ) P.τ) (Vector.replicate 256 0, left,
        (Hx.Squeeze (Hx.Absorb Hx.Init ρ) 8).1) (ballBody P.τ (Hx.Squeeze (Hx.Absorb Hx.Init ρ) 8).2)
      pure st.1) := by
  simp only [SampleInBallWith, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  rw [show (256 - (256 - P.τ) + 1 - 1) / 1 = P.τ by omega]
  rfl

theorem ballLoop_unbounded (τ : Nat) (s8 : Bytes) (l : List Nat) :
    ∀ (n : Nat) (c : IntPoly) (ctx : XofCtx) (v : IntPoly × Option Nat × XofCtx),
      (forIn l (c, some n, ctx) (ballBody τ s8)).run = some (.ok v) →
        (forIn l (c, none, ctx) (ballBody τ s8)).run = some (.ok (v.1, none, v.2.2)) := by
  induction l with
  | nil =>
    intro n c ctx v h
    simp only [List.forIn_nil, ExceptT.run_pure] at h ⊢
    have : (c, some n, ctx) = v := by simpa using h
    rw [← this]; rfl
  | cons i l ih =>
    intro n c ctx v h
    rw [List.forIn_cons] at h ⊢
    obtain ⟨st, h1, h2⟩ := (run_bind_ok _ _ _).mp h
    obtain ⟨⟨left, ctx', j⟩, h3, h4⟩ := (run_bind_ok _ _ _).mp h1
    have h5 := draw_unbounded n ctx i left ctx' j h3
    have hl : ∃ m, left = some m := draw_left n ctx i left ctx' j h3
    obtain ⟨m, rfl⟩ := hl
    have h4' : ForInStep.yield ((Vector.set! c i c[j]!).set! j
        (if (BytesToBits s8)[i + τ - 256]! = true then -1 else 1), some m, ctx') = st := by
      simpa using h4
    subst h4'
    refine (run_bind_ok _ _ _).mpr ⟨_, (run_bind_ok _ _ _).mpr ⟨_, h5, rfl⟩, ?_⟩
    exact ih m _ ctx' v h2

theorem ball_unbounded (b : Bounds) (P : ParamSet) (ρ : Bytes) (hτ : P.τ ≤ 256) :
    Ref (SampleInBallWith b P ρ) (SampleInBallWith Bounds.fips204 P ρ) := by
  intro v h
  rw [ball_eq _ _ _ hτ] at h ⊢
  rcases hb : b.sampleInBallBytes with _ | n
  · rw [hb] at h; exact h
  · rw [hb] at h
    obtain ⟨left, h1, h2⟩ := (run_bind_ok _ _ _).mp h
    obtain ⟨st, h3, h4⟩ := (run_bind_ok _ _ _).mp h2
    by_cases hn : 8 ≤ n
    · have hl : some (n - 8) = left := by simpa [spend, hn] using h1
      subst hl
      refine (run_bind_ok _ _ _).mpr ⟨none, rfl, (run_bind_ok _ _ _).mpr
        ⟨_, ballLoop_unbounded _ _ _ _ _ _ _ h3, ?_⟩⟩
      simpa using h4
    · simp [spend, hn] at h1

/-! ## Verification -/

theorem muVerify_unbounded (b : Bounds) (P : ParamSet) (pk μ σ : Bytes) (hτ : P.τ ≤ 256) :
    Ref (muVerify b P pk μ σ) (muVerify Bounds.fips204 P pk μ σ) := by
  by_cases hc : pk.length ≠ P.pkLen ∨ σ.length ≠ P.sigLen
  · simp only [muVerify, hc, ite_true]; exact Ref.rfl' _
  · rw [not_or, not_not, not_not] at hc
    have hs : ∃ cT y z, sigDecode P σ = (cT, z, HintBitUnpack P y) := ⟨_, _, _, rfl⟩
    obtain ⟨cT, y, z, hs⟩ := hs
    rw [muVerify_eq b P pk μ σ cT y z hc.1 hc.2 hs, muVerify_eq _ P pk μ σ cT y z hc.1 hc.2 hs]
    cases HintBitUnpack P y with
    | none => exact Ref.rfl' _
    | some h =>
      exact Ref.bind (expandA_unbounded b P _) fun A =>
        Ref.bind (ball_unbounded b P _ hτ) fun c => Ref.rfl' _

theorem unbounded_of_ok {α : Type} (x : MlDsa.Spec.Sampled α) (v : α) (h : x.run = some (.ok v)) :
    x.unbounded = some v := by
  rw [MlDsa.Spec.Sampled.unbounded, h]; rfl

/-- Where ML-DSA.Verify ends within the limits of `b`, FIPS 204's ML-DSA.Verify gives the same
answer. -/
theorem verify_unbounded (b : Bounds) (P : ParamSet) (pk M σ ctx : Bytes) (hτ : P.τ ≤ 256) (v : Bool)
    (h : VerifyWith b P pk M σ ctx = pure v) : Verify P pk M σ ctx = some v := by
  by_cases hc : ctx.length > 255
  · simp only [VerifyWith, hc, ite_true] at h
    exact absurd (congrArg ExceptT.run h) (by simp)
  · simp only [VerifyWith, hc, ite_false, verify_internal_mu] at h
    simp only [Verify, VerifyWith, hc, ite_false, verify_internal_mu]
    exact unbounded_of_ok _ _ (muVerify_unbounded b P _ _ _ hτ v (by rw [h]; rfl))

theorem hashVerify_unbounded (b : Bounds) (P : ParamSet) (pk M σ ctx : Bytes) (PH : PreHash)
    (hτ : P.τ ≤ 256) (v : Bool) (h : HashVerifyWith b P pk M σ ctx PH = pure v) :
    HashVerify P pk M σ ctx PH = some v := by
  by_cases hc : ctx.length > 255
  · simp only [HashVerifyWith, hc, ite_true] at h
    simp only [HashVerify, HashVerifyWith, hc, ite_true]
    exact unbounded_of_ok _ _ (by rw [h]; rfl)
  · simp only [HashVerifyWith, hc, ite_false, verify_internal_mu] at h
    simp only [HashVerify, HashVerifyWith, hc, ite_false, verify_internal_mu]
    exact unbounded_of_ok _ _ (muVerify_unbounded b P _ _ _ hτ v (by rw [h]; rfl))

end MlDsaVerify
