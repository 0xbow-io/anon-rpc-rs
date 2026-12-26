/-
Closed forms of FIPS 204's matrix steps: Algorithm 32 ExpandA as one RejNTTPoly per entry, and
Algorithm 48 MatrixVectorNTT as a partial sum per coefficient.
-/
import MlDsaVerify.Proofs.SampleSpec
import MlDsaVerify.Proofs.HintSpec
import MlDsa.Spec.Ntt

open MlDsa.Spec

namespace MlDsaVerify

/-! ## Loops that push one sample each -/

theorem except_ext {ε α : Type} {x y : ExceptT ε Option α} (h : x.run = y.run) : x = y := h

/-- A loop pushing `g x` for each `x`, when every `g x` succeeds. -/
theorem forIn_push_ok {β : Type} (l : List Nat) (g : Nat → Sampled β) (V : Nat → β)
    (h : ∀ x ∈ l, g x = pure (V x)) (acc : Array β) :
    (forIn l acc fun x a => do
      let y ← g x
      pure (ForInStep.yield (a.push y))) = (pure (acc ++ (l.map V).toArray) : Sampled (Array β)) := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih =>
    rw [List.forIn_cons, h x (by simp)]
    simp only [pure_bind]
    rw [ih (fun y hy => h y (by simp [hy]))]
    simp

/-- The same loop when some `g x` reaches its limit, and none runs forever. -/
theorem forIn_push_err {β : Type} (l : List Nat) (g : Nat → Sampled β)
    (h : ∀ x ∈ l, (∃ V, g x = pure V) ∨ g x = throw .reached)
    (hx : ∃ x ∈ l, g x = throw .reached) (acc : Array β) :
    (forIn l acc fun x a => do
      let y ← g x
      pure (ForInStep.yield (a.push y))) = (throw .reached : Sampled (Array β)) := by
  induction l generalizing acc with
  | nil => simp at hx
  | cons x l ih =>
    rw [List.forIn_cons]
    rcases h x (by simp) with ⟨V, hV⟩ | hV
    · rw [hV]
      simp only [pure_bind]
      apply ih (fun y hy => h y (by simp [hy]))
      obtain ⟨y, hy, e⟩ := hx
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [hV] at e
        exact absurd (congrArg ExceptT.run e) (by simp [throw, throwThe, MonadExceptOf.throw])
      · exact ⟨y, hy, e⟩
    · rw [hV]; rfl

/-! ## ExpandA -/

/-- Algorithm 32's seed of entry `Â[r, s]`. -/
def entrySeed (ρ : Bytes) (r s : Nat) : Bytes := ρ ++ IntegerToBytes s 1 ++ IntegerToBytes r 1

theorem expandA_eq (b : Bounds) (P : ParamSet) (ρ : Bytes) :
    ExpandAWith b P ρ = (forIn (List.range' 0 P.k) (#[] : PolyMat) fun r A => do
      let row ← forIn (List.range' 0 P.ℓ) (#[] : PolyVec) fun s row => do
        let y ← RejNTTPolyWith b (entrySeed ρ r s)
        pure (ForInStep.yield (row.push y))
      pure (ForInStep.yield (A.push row))) := by
  simp only [ExpandAWith, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, entrySeed, bind_pure]

/-- ExpandA when every entry's sampling succeeds with `V r s`. -/
theorem expandA_ok (b : Bounds) (P : ParamSet) (ρ : Bytes) (V : Nat → Nat → Poly)
    (h : ∀ r < P.k, ∀ s < P.ℓ, (RejNTTPolyWith b (entrySeed ρ r s)).run = some (.ok (V r s))) :
    ∃ A : PolyMat, ExpandAWith b P ρ = pure A ∧
      ∀ r < P.k, ∀ s < P.ℓ, (A[r]!)[s]! = V r s := by
  rw [expandA_eq]
  refine ⟨#[] ++ ((List.range' 0 P.k).map fun r =>
    (#[] ++ ((List.range' 0 P.ℓ).map (V r)).toArray : PolyVec)).toArray, ?_, ?_⟩
  · refine forIn_push_ok _ _ _ (fun r hr => ?_) _
    refine forIn_push_ok _ _ _ (fun s hs => except_ext ?_) _
    simp only [List.mem_range'_1] at hr hs
    exact h r (by omega) s (by omega)
  · intro r hr s hs
    simp [hr, hs]

/-- ExpandA when some entry's sampling reaches its limit. -/
theorem expandA_err (b : Bounds) (P : ParamSet) (ρ : Bytes)
    (h : ∀ r s, (∃ V, (RejNTTPolyWith b (entrySeed ρ r s)).run = some (.ok V)) ∨
      (RejNTTPolyWith b (entrySeed ρ r s)).run = some (.error .reached))
    (hx : ∃ r < P.k, ∃ s < P.ℓ,
      (RejNTTPolyWith b (entrySeed ρ r s)).run = some (.error .reached)) :
    ExpandAWith b P ρ = throw .reached := by
  have h' : ∀ r s, (∃ V, RejNTTPolyWith b (entrySeed ρ r s) = pure V) ∨
      RejNTTPolyWith b (entrySeed ρ r s) = throw .reached := fun r s =>
    (h r s).imp (fun ⟨V, e⟩ => ⟨V, except_ext e⟩) (fun e => except_ext e)
  have rowErr : ∀ r, (∃ s < P.ℓ, RejNTTPolyWith b (entrySeed ρ r s) = throw .reached) →
      (forIn (List.range' 0 P.ℓ) (#[] : PolyVec) fun s row => do
        let y ← RejNTTPolyWith b (entrySeed ρ r s)
        pure (ForInStep.yield (row.push y))) = (throw .reached : Sampled PolyVec) :=
    fun r ⟨s, hs, e⟩ => forIn_push_err _ _ (fun s _ => h' r s)
      ⟨s, by simp only [List.mem_range'_1]; omega, e⟩ _
  rw [expandA_eq]
  obtain ⟨r, hr, s, hs, e⟩ := hx
  apply forIn_push_err
  · intro r _
    by_cases hr : ∃ s < P.ℓ, RejNTTPolyWith b (entrySeed ρ r s) = throw .reached
    · exact .inr (rowErr r hr)
    · have hV : ∀ s, ∃ V, s < P.ℓ → RejNTTPolyWith b (entrySeed ρ r s) = pure V := fun s => by
        rcases h' r s with ⟨V, e⟩ | he
        · exact ⟨V, fun _ => e⟩
        · exact ⟨polyZero, fun hs => absurd ⟨s, hs, he⟩ hr⟩
      choose V hV using hV
      exact .inl ⟨_, forIn_push_ok _ _ V (fun s hs => hV s (by
        simp only [List.mem_range'_1] at hs; omega)) _⟩
  · exact ⟨r, by simp only [List.mem_range'_1]; omega, rowErr r ⟨s, hs, except_ext e⟩⟩

/-! ## MatrixVectorNTT -/

/-- `Σ_{j < m} M[i, j] ∘ v[j]`, at coefficient `n`. -/
def dot (M : PolyMat) (v : PolyVec) (i n : Nat) : Nat → Zq
  | 0 => 0
  | m + 1 => dot M v i n m + ((M[i]!)[m]!)[n]! * (v[m]!)[n]!

/-- The inner loop's step, adding entry `j`'s product to row `i`. -/
def mvStep (M : PolyMat) (v : PolyVec) (i j : Nat) (w : PolyVec) : PolyVec :=
  w.set! i (AddNTT w[i]! (MultiplyNTT (M[i]!)[j]! v[j]!))

theorem forIn_yield {σ : Type} (step : Nat → σ → σ) (s n : Nat) (st : σ) :
    (forIn (List.range' s n) st fun i w => (pure (ForInStep.yield (step i w)) : Id _)) =
      pure (iter step s n st) := by
  induction n generalizing s st with
  | zero => rfl
  | succ n ih => rw [List.range'_succ, List.forIn_cons]; simp only [pure_bind, ih, iter]

theorem matrixVector_eq (k ℓ : Nat) (M : PolyMat) (v : PolyVec) :
    MatrixVectorNTT k ℓ M v =
      iter (fun i w => iter (mvStep M v i) 0 ℓ w) 0 k (Array.replicate k polyZero) := by
  have h := fun (i : Nat) (w : PolyVec) => forIn_yield (mvStep M v i) 0 ℓ w
  simp only [mvStep] at h
  simp only [MatrixVectorNTT, Id.run, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, bind_pure, h, pure_bind]
  exact forIn_yield _ _ _ _

theorem mvRow (M : PolyMat) (v : PolyVec) (i m : Nat) (w : PolyVec) (hi : i < w.size)
    (h0 : w[i]! = polyZero) :
    (iter (mvStep M v i) 0 m w).size = w.size ∧
    (∀ i' < w.size, i' ≠ i → (iter (mvStep M v i) 0 m w)[i']! = w[i']!) ∧
    ∀ n < 256, ((iter (mvStep M v i) 0 m w)[i]!)[n]! = dot M v i n m := by
  induction m with
  | zero =>
    refine ⟨rfl, fun _ _ _ => rfl, fun n hn => ?_⟩
    rw [iter, h0]; simp [polyZero, dot, hn]
  | succ m ih =>
    obtain ⟨hs, ho, hr⟩ := ih
    rw [iter_succ', Nat.zero_add]
    generalize iter (mvStep M v i) 0 m w = u at *
    refine ⟨by simp [mvStep, hs], fun i' hi' hne => ?_, fun n hn => ?_⟩
    · rw [← ho i' hi' hne, mvStep]
      rw [getElem!_pos _ i' (by simp; omega), getElem!_pos u i' (by omega)]
      simp only [Array.set!_eq_setIfInBounds]
      exact Array.getElem_setIfInBounds_ne (by omega) (Ne.symm hne)
    · rw [mvStep, getElem!_pos _ i (by simp; omega)]
      simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds_self]
      rw [dot, ← hr n hn]
      simp [AddNTT, MultiplyNTT, hn]

/-- Algorithm 48: coefficient `n` of row `i` is the full sum over the row. -/
theorem matrixVector_get (k ℓ : Nat) (M : PolyMat) (v : PolyVec) :
    (MatrixVectorNTT k ℓ M v).size = k ∧
    ∀ i < k, ∀ n < 256, ((MatrixVectorNTT k ℓ M v)[i]!)[n]! = dot M v i n ℓ := by
  rw [matrixVector_eq]
  have key : ∀ m ≤ k,
      (iter (fun i w => iter (mvStep M v i) 0 ℓ w) 0 m (Array.replicate k polyZero)).size = k ∧
      (∀ i < k, m ≤ i →
        (iter (fun i w => iter (mvStep M v i) 0 ℓ w) 0 m (Array.replicate k polyZero))[i]! =
          polyZero) ∧
      ∀ i < m, ∀ n < 256,
        ((iter (fun i w => iter (mvStep M v i) 0 ℓ w) 0 m
          (Array.replicate k polyZero))[i]!)[n]! = dot M v i n ℓ := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨by simp [iter], fun i hi _ => by simp [iter, hi], by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨hs, hz, hd⟩ := ih (by omega)
      rw [iter_succ', Nat.zero_add]
      generalize iter (fun i w => iter (mvStep M v i) 0 ℓ w) 0 m (Array.replicate k polyZero) = u at *
      obtain ⟨rs, ro, rr⟩ := mvRow M v m ℓ u (by omega) (hz m (by omega) (by omega))
      refine ⟨by omega, fun i hi hmi => ?_, fun i hi n hn => ?_⟩
      · rw [ro i (by omega) (by omega)]; exact hz i hi (by omega)
      · by_cases e : i = m
        · subst e; exact rr n hn
        · rw [ro i (by omega) e]; exact hd i (by omega) n hn
  obtain ⟨a, _, c⟩ := key k (Nat.le_refl k)
  exact ⟨a, c⟩

end MlDsaVerify
