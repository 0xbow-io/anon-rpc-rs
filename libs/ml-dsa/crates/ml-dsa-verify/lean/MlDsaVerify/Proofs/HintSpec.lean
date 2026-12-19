/-
FIPS 204's HintBitUnpack (Algorithm 21) in closed form: it accepts exactly the encodings whose
counts never decrease and stay within `ω`, whose positions strictly increase within each
polynomial, and whose unused position bytes are zero, and row `i` of the hint it returns has its
ones at the positions `y[y[ω + i - 1]]` to `y[y[ω + i] - 1]`. The proof of `src/encode.rs`'s
hint checks meets the specification here.
-/
import MlDsa.Spec.Encode
import MlDsaVerify.Proofs.EncodeSpec

open MlDsa.Spec
open Classical

namespace MlDsaVerify

/-- A loop over `s` to `s + n - 1` that stops with `e` at the first index failing `ok`. -/
def runEarly {ρ σ : Type} (ok : Nat → σ → Bool) (step fail : Nat → σ → σ) (e : ρ) :
    Nat → Nat → σ → Option ρ × σ
  | _, 0, st => (none, st)
  | s, n + 1, st =>
    if ok s st then runEarly ok step fail e (s + 1) n (step s st) else (some e, fail s st)

/-- `step` applied at `s` to `s + n - 1`. -/
def iter {σ : Type} (step : Nat → σ → σ) (s : Nat) : Nat → σ → σ
  | 0, st => st
  | n + 1, st => iter step (s + 1) n (step s st)

theorem iter_succ' {σ : Type} (step : Nat → σ → σ) (s n : Nat) (st : σ) :
    iter step s (n + 1) st = step (s + n) (iter step s n st) := by
  induction n generalizing s st with
  | zero => rfl
  | succ n ih =>
    show iter step (s + 1) (n + 1) (step s st) = step (s + (n + 1)) (iter step (s + 1) n (step s st))
    rw [ih, show s + 1 + n = s + (n + 1) by omega]

theorem runEarly_spec {ρ σ : Type} (ok : Nat → σ → Bool) (step fail : Nat → σ → σ) (e : ρ)
    (s n : Nat) (st : σ) :
    (runEarly ok step fail e s n st).1 =
        (if ∀ j < n, ok (s + j) (iter step s j st) = true then none else some e) ∧
      ((∀ j < n, ok (s + j) (iter step s j st) = true) →
        (runEarly ok step fail e s n st).2 = iter step s n st) := by
  induction n generalizing s st with
  | zero => simp [runEarly, iter]
  | succ n ih =>
    have hall : (∀ j < n + 1, ok (s + j) (iter step s j st) = true) ↔
        ok s st = true ∧ ∀ j < n, ok (s + 1 + j) (iter step (s + 1) j (step s st)) = true := by
      constructor
      · intro h
        refine ⟨by simpa [iter] using h 0 (by omega), fun j hj => ?_⟩
        have := h (j + 1) (by omega)
        rwa [show s + (j + 1) = s + 1 + j by omega] at this
      · rintro ⟨h0, h⟩ j hj
        cases j with
        | zero => simpa [iter] using h0
        | succ j =>
          have := h j (by omega)
          rwa [show s + 1 + j = s + (j + 1) by omega] at this
    obtain ⟨ih1, ih2⟩ := ih (s + 1) (step s st)
    by_cases h0 : ok s st = true
    · simp only [runEarly, h0, ite_true]
      refine ⟨by rw [ih1]; simp only [hall, h0, true_and], fun h => ih2 (hall.mp h).2⟩
    · simp only [runEarly, h0]
      refine ⟨?_, fun h => absurd (hall.mp h).1 h0⟩
      simp [hall, h0]

/-- A `for` loop over a range that leaves early with `e`, in `Id`, is `runEarly`. -/
theorem forIn_early {ρ σ : Type} (ok : Nat → σ → Bool) (step fail : Nat → σ → σ) (e : ρ)
    (f : Nat → Option ρ × σ → Id (ForInStep (Option ρ × σ)))
    (hf : ∀ i st, f i (none, st) =
      if ok i st then pure (.yield (none, step i st)) else pure (.done (some e, fail i st)))
    (s n : Nat) (st : σ) :
    forIn (List.range' s n) (none, st) f = pure (runEarly ok step fail e s n st) := by
  induction n generalizing s st with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.forIn_cons, hf]
    by_cases h : ok s st = true
    · simp only [h, ite_true, runEarly, pure_bind, ih]
    · simp only [h, runEarly, pure_bind, Bool.false_eq_true, ite_false]

/-! ## The hint encoding -/

/-- Count `y[ω + i]`: the end of row `i`'s positions. -/
def hcnt (y : Array Nat) (ω i : Nat) : Nat := y[ω + i]!

/-- The start of row `i`'s positions: the count before it, or 0. -/
def hst (y : Array Nat) (ω i : Nat) : Nat := if i = 0 then 0 else y[ω + i - 1]!

/-- Row `i` passes lines 4 and 9 of Algorithm 21. -/
def rowOK (y : Array Nat) (ω i : Nat) : Prop :=
  hst y ω i ≤ hcnt y ω i ∧ hcnt y ω i ≤ ω ∧
    ∀ idx, hst y ω i < idx → idx < hcnt y ω i → y[idx - 1]! < y[idx]!

/-- The encodings Algorithm 21 accepts. -/
def hintValid (y : Array Nat) (ω k : Nat) : Prop :=
  (∀ i < k, rowOK y ω i) ∧ ∀ idx, hst y ω k ≤ idx → idx < ω → y[idx]! = 0

/-- Line 9's check at `idx` in a row starting at `first`. -/
def okI (y : Array Nat) (first idx : Nat) : Bool := !(decide (idx > first) && decide (y[idx - 1]! ≥ y[idx]!))

/-- Line 10 at `idx` for row `i`. -/
def stepI (y : Array Nat) (i : Nat) (idx : Nat) (st : Hint × Nat) : Hint × Nat :=
  (st.1.set! i (st.1[i]!.set! y[idx]! true), idx + 1)

/-- The inner loop of row `i` from `index`. -/
def innerRun (y : Array Nat) (ω i : Nat) (st : Hint × Nat) :
    Option (Option Hint) × (Hint × Nat) :=
  runEarly (fun idx _ => okI y st.2 idx) (stepI y i) (fun _ st => st) none st.2 (y[ω + i]! - st.2) st

/-- Row `i` passes line 4 and the inner loop. -/
def okO (y : Array Nat) (ω : Nat) (i : Nat) (st : Hint × Nat) : Bool :=
  decide (¬(y[ω + i]! < st.2 ∨ y[ω + i]! > ω)) && (innerRun y ω i st).1.isNone

def stepO (y : Array Nat) (ω : Nat) (i : Nat) (st : Hint × Nat) : Hint × Nat :=
  (innerRun y ω i st).2

def failO (y : Array Nat) (ω : Nat) (i : Nat) (st : Hint × Nat) : Hint × Nat :=
  if y[ω + i]! < st.2 ∨ y[ω + i]! > ω then st else (innerRun y ω i st).2

/-- The hint Algorithm 21 returns when it accepts. -/
def hintVal (y : Array Nat) (ω k : Nat) : Hint :=
  (iter (stepO y ω) 0 k (Array.replicate k (Vector.replicate 256 false), 0)).1

theorem vec_set!_get (v : Vector Bool 256) (a j : Nat) (x : Bool) (hj : j < 256) :
    (v.set! a x)[j]! = if a = j then x else v[j]! := by
  rw [getElem!_pos (v.set! a x) j hj, getElem!_pos v j hj, Vector.getElem_set!]

/-- The inner loop's steps set row `i`'s bits at the positions it reads. -/
theorem iter_stepI (y : Array Nat) (i s n : Nat) (st : Hint × Nat) :
    (iter (stepI y i) s n st).2 = (if n = 0 then st.2 else s + n) ∧
    (iter (stepI y i) s n st).1.size = st.1.size ∧
    ∀ i' < st.1.size, ∀ j < 256, (iter (stepI y i) s n st).1[i']![j]! =
      (st.1[i']![j]! || (decide (i' = i) && decide (∃ idx, s ≤ idx ∧ idx < s + n ∧ y[idx]! = j))) := by
  induction n with
  | zero => simp [iter]; intros; omega
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [iter_succ']
    refine ⟨by simp [stepI, Nat.add_assoc], by simp [stepI, h2], ?_⟩
    intro i' hi' j hj
    simp only [stepI]
    rw [arr_set!_get _ _ _ _ (by rw [h2]; exact hi')]
    split
    · rename_i hii; subst hii
      rw [vec_set!_get _ _ _ _ hj, h3 _ hi' _ hj]
      by_cases hy : y[s + n]! = j
      · simp only [hy, ite_true]
        have : ∃ idx, s ≤ idx ∧ idx < s + (n + 1) ∧ y[idx]! = j := ⟨s + n, by omega, by omega, hy⟩
        simp [this]
      · simp only [hy, ite_false]
        congr 2
        rw [decide_eq_decide]
        constructor
        · rintro ⟨idx, h1, h2, h3⟩; exact ⟨idx, h1, by omega, h3⟩
        · rintro ⟨idx, h1, h2, h3⟩
          refine ⟨idx, h1, ?_, h3⟩
          rcases Nat.lt_or_ge idx (s + n) with h | h
          · exact h
          · exact absurd (show idx = s + n by omega ▸ h3) hy
    · rename_i hii
      rw [h3 _ hi' _ hj]
      simp [Ne.symm hii]

/-- The inner loop of row `i` from `first` accepts exactly a row whose positions strictly
increase, and then ends at `y[ω + i]` with the row's bits set. -/
theorem innerRun_spec (y : Array Nat) (ω i : Nat) (st : Hint × Nat) :
    (innerRun y ω i st).1.isNone =
        decide (∀ idx, st.2 < idx → idx < y[ω + i]! → y[idx - 1]! < y[idx]!) ∧
      ((∀ idx, st.2 < idx → idx < y[ω + i]! → y[idx - 1]! < y[idx]!) →
        (innerRun y ω i st).2 = iter (stepI y i) st.2 (y[ω + i]! - st.2) st) := by
  obtain ⟨h1, h2⟩ := runEarly_spec (fun idx (_ : Hint × Nat) => okI y st.2 idx) (stepI y i) (fun _ st => st) (none : Option Hint)
    st.2 (y[ω + i]! - st.2) st
  have hall : (∀ j < y[ω + i]! - st.2, okI y st.2 (st.2 + j) = true) ↔
      ∀ idx, st.2 < idx → idx < y[ω + i]! → y[idx - 1]! < y[idx]! := by
    simp only [okI, Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not,
      Nat.not_le]
    constructor
    · intro h idx h1 h2
      have := h (idx - st.2) (by omega)
      rw [show st.2 + (idx - st.2) = idx by omega] at this
      exact this h1
    · intro h j hj hgt
      exact h _ hgt (by omega)
  refine ⟨?_, fun h => h2 (hall.mpr h)⟩
  unfold innerRun
  rw [h1]
  by_cases h : ∀ idx, st.2 < idx → idx < y[ω + i]! → y[idx - 1]! < y[idx]!
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hall.mpr h))]
    simpa using h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h (hall.mp h'))]
    simp [h]

/-- Line 17's check at `i`. -/
def okZ (y : Array Nat) (i : Nat) (_ : Unit) : Bool := !(decide (y[i]! ≠ 0))

/-- Algorithm 21 as the two early-leaving loops it runs. -/
def hintRun (y : Array Nat) (ω k : Nat) : Option Hint :=
  let r := runEarly (okO y ω) (stepO y ω) (failO y ω) (none : Option Hint) 0 k
    (Array.replicate k (Vector.replicate 256 false), 0)
  match r.1 with
  | some x => x
  | none =>
    match (runEarly (okZ y) (fun _ st => st) (fun _ st => st) (none : Option Hint) r.2.2
        (ω - r.2.2) ()).1 with
    | some x => x
    | none => some r.2.1

theorem hintBitUnpack_eq (P : ParamSet) (yBytes : Bytes) :
    HintBitUnpack P yBytes = hintRun (yBytes.map UInt8.toNat).toArray P.ω P.k := by
  simp only [HintBitUnpack, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.add_sub_cancel, Nat.div_one, Nat.sub_zero]
  set y := (List.map UInt8.toNat yBytes).toArray with hy
  rw [forIn_early (okO y P.ω) (stepO y P.ω) (failO y P.ω) (none : Option Hint)]
  · simp only [pure_bind]
    rw [forIn_early (okZ y) (fun _ st => st) (fun _ st => st) (none : Option Hint)]
    · simp only [pure_bind, hintRun]
      generalize runEarly (okO y P.ω) (stepO y P.ω) (failO y P.ω) (none : Option Hint) 0 P.k
        (Array.replicate P.k (Vector.replicate 256 false), 0) = r
      generalize runEarly (okZ y) (fun _ st => st) (fun _ st => st) (none : Option Hint) r.2.2
        (P.ω - r.2.2) () = z
      rcases r with ⟨_ | x, st⟩ <;> rcases z with ⟨_ | x', u⟩ <;> rfl
    · intro i st
      cases st
      simp only [okZ]
      by_cases h : y[i]! ≠ 0 <;> simp [h]
  · intro i st
    obtain ⟨h, index⟩ := st
    dsimp only
    by_cases hc : y[P.ω + i]! < index ∨ y[P.ω + i]! > P.ω
    · simp [hc, okO, failO]
    · rw [forIn_early (fun idx _ => okI y index idx) (stepI y i) (fun _ st => st) (none : Option Hint)]
      · obtain ⟨h1, _⟩ := runEarly_spec (fun idx (_ : Hint × Nat) => okI y index idx) (stepI y i)
          (fun _ st => st) (none : Option Hint) index (y[P.ω + i]! - index) (h, index)
        have hrun : runEarly (fun idx (_ : Hint × Nat) => okI y index idx) (stepI y i) (fun _ st => st)
            (none : Option Hint) index (y[P.ω + i]! - index) (h, index) = innerRun y P.ω i (h, index) := rfl
        rw [hrun] at h1 ⊢
        simp only [hc, ite_false, pure_bind, okO, stepO, failO]
        rw [h1]
        by_cases hall : ∀ j, j < y[P.ω + i]! - index → okI y index (index + j) = true
        · simp [eq_true hall]
        · simp [eq_false hall]
      · intro idx st
        obtain ⟨h', ind'⟩ := st
        dsimp only
        simp only [okI, stepI]
        by_cases h1 : idx > index <;> by_cases h2 : y[idx - 1]! ≥ y[idx]! <;> simp [h1, h2]

/-- The hint's rows `0` to `n - 1` as Algorithm 21 fills them. -/
theorem outer_iter (y : Array Nat) (ω k n : Nat) (hrows : ∀ i < n, rowOK y ω i) :
    let st := iter (stepO y ω) 0 n (Array.replicate k (Vector.replicate 256 false), 0)
    st.2 = hst y ω n ∧ st.1.size = k ∧ ∀ i < k, ∀ j < 256, st.1[i]![j]! =
      decide (i < n ∧ ∃ idx, hst y ω i ≤ idx ∧ idx < hcnt y ω i ∧ y[idx]! = j) := by
  induction n with
  | zero =>
    refine ⟨by simp [iter, hst], by simp [iter], fun i hi j hj => ?_⟩
    simp only [iter, Nat.not_lt_zero, false_and, decide_false]
    rw [getElem!_pos _ i (by simpa using hi)]
    simp only [Array.getElem_replicate]
    rw [getElem!_pos (Vector.replicate 256 false) j hj]
    simp
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun i hi => hrows i (by omega))
    obtain ⟨r1, r2, r3⟩ := hrows n (by omega)
    rw [iter_succ', Nat.zero_add]
    generalize hS : iter (stepO y ω) 0 n (Array.replicate k (Vector.replicate 256 false), 0) = S at h1 h2 h3
    have hin := (innerRun_spec y ω n S).2 (by rw [h1]; exact r3)
    have hstep : stepO y ω n S = iter (stepI y n) S.2 (y[ω + n]! - S.2) S := hin
    rw [hstep]
    obtain ⟨g1, g2, g3⟩ := iter_stepI y n S.2 (y[ω + n]! - S.2) S
    have hc : hcnt y ω n = y[ω + n]! := rfl
    refine ⟨?_, by rw [g2, h2], fun i hi j hj => ?_⟩
    · have e1 : hst y ω (n + 1) = y[ω + n]! := by
        simp only [hst, Nat.add_one_ne_zero, ite_false]; rfl
      rw [g1, h1, e1]
      rw [hc] at r1
      split <;> omega
    · rw [g3 i (by rw [h2]; exact hi) j hj, h3 i hi j hj, h1, ← hc,
        show hst y ω n + (hcnt y ω n - hst y ω n) = hcnt y ω n by omega]
      by_cases hin : i = n
      · subst hin; simp
      · have : i < n + 1 ↔ i < n := by omega
        simp [hin, this]

theorem okO_iff (y : Array Nat) (ω k n : Nat) (hrows : ∀ i < n, rowOK y ω i) :
    okO y ω n (iter (stepO y ω) 0 n (Array.replicate k (Vector.replicate 256 false), 0)) = true ↔
      rowOK y ω n := by
  obtain ⟨h1, -, -⟩ := outer_iter y ω k n hrows
  generalize iter (stepO y ω) 0 n (Array.replicate k (Vector.replicate 256 false), 0) = S at h1
  have hin := (innerRun_spec y ω n S).1
  simp only [okO, Bool.and_eq_true, decide_eq_true_eq, hin, h1]
  unfold rowOK hcnt
  constructor
  · rintro ⟨hc, hall⟩; exact ⟨by omega, by omega, hall⟩
  · rintro ⟨a, b, c⟩; exact ⟨by omega, c⟩

theorem allRows_iff (y : Array Nat) (ω k : Nat) :
    (∀ j < k, okO y ω (0 + j)
        (iter (stepO y ω) 0 j (Array.replicate k (Vector.replicate 256 false), 0)) = true) ↔
      ∀ i < k, rowOK y ω i := by
  constructor
  · intro h i hi
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      exact (okO_iff y ω k i (fun i' hi' => ih i' hi' (by omega))).mp (by simpa using h i hi)
  · intro h j hj
    simpa using (okO_iff y ω k j (fun i hi => h i (by omega))).mpr (h j hj)

theorem hintRun_spec (y : Array Nat) (ω k : Nat) :
    hintRun y ω k = if hintValid y ω k then some (hintVal y ω k) else none := by
  obtain ⟨r1, r2⟩ := runEarly_spec (okO y ω) (stepO y ω) (failO y ω) (none : Option Hint) 0 k
    (Array.replicate k (Vector.replicate 256 false), 0)
  simp only [hintRun, hintVal]
  rw [r1]
  by_cases hrows : ∀ i < k, rowOK y ω i
  · have hall := (allRows_iff y ω k).mpr hrows
    simp only [eq_true hall, ite_true]
    rw [r2 hall]
    obtain ⟨o1, -, -⟩ := outer_iter y ω k k hrows
    rw [o1]
    obtain ⟨z1, -⟩ := runEarly_spec (okZ y) (fun _ st => st) (fun _ st => st) (none : Option Hint)
      (hst y ω k) (ω - hst y ω k) ()
    rw [z1]
    have hz : (∀ j < ω - hst y ω k, okZ y (hst y ω k + j) (iter (fun _ st => st) (hst y ω k) j ()) = true) ↔
        ∀ idx, hst y ω k ≤ idx → idx < ω → y[idx]! = 0 := by
      simp only [okZ, Bool.not_eq_true', decide_eq_false_iff_not, not_not]
      constructor
      · intro h idx h1 h2
        have := h (idx - hst y ω k) (by omega)
        rwa [show hst y ω k + (idx - hst y ω k) = idx by omega] at this
      · intro h j hj
        exact h _ (by omega) (by omega)
    by_cases hzero : ∀ idx, hst y ω k ≤ idx → idx < ω → y[idx]! = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hz.mpr hzero)),
        ite_eq_left_of_eq_true _ _ (eq_true (show hintValid y ω k from ⟨hrows, hzero⟩))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hzero (hz.mp h)),
        ite_eq_right_of_eq_false _ _ (eq_false fun (h : hintValid y ω k) => hzero h.2)]
  · have hall : ¬ ∀ j < k, okO y ω (0 + j)
        (iter (stepO y ω) 0 j (Array.replicate k (Vector.replicate 256 false), 0)) = true :=
      fun h => hrows ((allRows_iff y ω k).mp h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hall),
      ite_eq_right_of_eq_false _ _ (eq_false fun (h : hintValid y ω k) => hrows h.1)]

/-- FIPS 204 Algorithm 21 HintBitUnpack accepts exactly `hintValid` and returns `hintVal`. -/
theorem hintBitUnpack_spec (P : ParamSet) (yBytes : Bytes) :
    HintBitUnpack P yBytes =
      if hintValid (yBytes.map UInt8.toNat).toArray P.ω P.k then
        some (hintVal (yBytes.map UInt8.toNat).toArray P.ω P.k)
      else none := by
  rw [hintBitUnpack_eq, hintRun_spec]

/-- Row `i` of `hintVal` has its ones at the positions `y[hst i]` to `y[hcnt i - 1]`. -/
theorem hintVal_get (y : Array Nat) (ω k : Nat) (hrows : ∀ i < k, rowOK y ω i) :
    (hintVal y ω k).size = k ∧ ∀ i < k, ∀ j < 256, (hintVal y ω k)[i]![j]! =
      decide (∃ idx, hst y ω i ≤ idx ∧ idx < hcnt y ω i ∧ y[idx]! = j) := by
  obtain ⟨-, h2, h3⟩ := outer_iter y ω k k hrows
  refine ⟨h2, fun i hi j hj => ?_⟩
  unfold hintVal
  rw [h3 i hi j hj]
  simp [hi]

end MlDsaVerify
