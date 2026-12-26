import X509Verify.Proofs.Scan
import X509.Spec.Path

/-!
# Loops that spend a budget

The specification counts name constraint comparisons in a state that a refusal leaves as it
stands. `run` is a step's result and the count left, and the library's loops run the
specification's `foldlM`.
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

/-- What a counted step gives from `k` comparisons, and the comparisons it leaves. -/
def run {α : Type} (m : Checked α) (k : Nat) : Except X509.Spec.Error α × Nat :=
  StateT.run (ExceptT.run m) k

@[simp] theorem run_pure {α : Type} (a : α) (k : Nat) : run (pure a) k = (.ok a, k) := rfl

@[simp] theorem run_pure' {α : Type} (a : α) (k : Nat) :
    run (ExceptT.pure a : Checked α) k = (.ok a, k) := rfl

@[simp] theorem run_throw {α : Type} (e : X509.Spec.Error) (k : Nat) :
    run (throw e : Checked α) k = (.error e, k) := rfl

@[simp] theorem run_lift {α : Type} (r : Except X509.Spec.Error α) (k : Nat) :
    run (Checked.lift r) k = (r, k) := rfl

theorem run_bind {α β : Type} (m : Checked α) (f : α → Checked β) (k : Nat) :
    run (m >>= f) k = match run m k with
      | (.ok a, k') => run (f a) k'
      | (.error e, k') => (.error e, k') := by
  show StateT.run (ExceptT.run (m >>= f)) k = _
  rw [ExceptT.run_bind, StateT.run_bind]
  unfold run
  show (match StateT.run (ExceptT.run m) k with | (a, s) => _) = _
  rcases StateT.run (ExceptT.run m) k with ⟨_ | a, s⟩ <;> rfl

theorem forIn_foldlM {α β : Type} {f : α → β → Checked (ForInStep β)} {g : β → α → Checked β}
    (h : ∀ a b, f a b = g b a >>= fun r => pure (.yield r)) (l : List α) (b : β) :
    forIn l b f = l.foldlM g b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, h, List.foldlM_cons, bind_assoc]
    congr 1
    funext r
    rw [pure_bind]
    exact ih r

/-- A loop's result and state against the specification's: `R` relates the states after a pass,
`E` the state and the count after a refusal. -/
def Ran {S σ : Type} (R : S → σ → Nat → Prop) (E : S → Nat → Prop)
    (x : core.result.Result Unit error.Error × S) (y : Except X509.Spec.Error σ × Nat) : Prop :=
  match x.1, y.1 with
  | .Ok _, .ok a => R x.2 a y.2
  | .Err e, .error e' => errE e = e' ∧ E x.2 y.2
  | _, _ => False

theorem ran_cases {S σ : Type} {R : S → σ → Nat → Prop} {E : S → Nat → Prop}
    {x : core.result.Result Unit error.Error × S} {y : Except X509.Spec.Error σ × Nat}
    (h : Ran R E x y) : (∃ s a k, x = (.Ok (), s) ∧ y = (.ok a, k) ∧ R s a k) ∨
      ∃ e s k, x = (.Err e, s) ∧ y = (.error (errE e), k) ∧ E s k := by
  rcases x with ⟨_ | e, s⟩ <;> rcases y with ⟨e' | a, k⟩
  · exact h.elim
  · exact Or.inl ⟨s, a, k, rfl, rfl, h⟩
  · obtain ⟨rfl, h⟩ := h
    exact Or.inr ⟨e, s, k, rfl, rfl, h⟩
  · exact h.elim

theorem forall₂_split {α β : Type} {R : α → β → Prop} : ∀ {a : List α} {b : List β}
    {a' : List α} {b' : List β}, List.Forall₂ R (a ++ a') (b ++ b') → a.length = b.length →
    List.Forall₂ R a' b'
  | [], [], _, _, h, _ => h
  | _ :: _, _ :: _, _, _, .cons _ h, hl => forall₂_split h (by simpa using hl)

/-- The loop over a list that decoded is the specification's fold over the decoded elements. -/
theorem each_element_run {S T β σ : Type} (inst : scan.ElementStep T S) (contents : Slice Std.U8)
    (comp : T) (s : S) {ts : List X509.Spec.Der.Tlv} (ht : Elems (bytes contents.val) ts)
    {q : X509.Spec.Der.Tlv → Except X509.Spec.Error β} {l : List β}
    (hq : List.Forall₂ (fun t b => q t = .ok b) ts l)
    (f : σ → β → Checked σ) (a : σ) (k : Nat) {R : S → σ → Nat → Prop} {E : S → Nat → Prop}
    (h0 : R s a k)
    (hstep : ∀ e b s a k, q (elt e) = .ok b → b ∈ l → Whole e → R s a k →
      inst.element comp e s ⦃ x => Ran R E x (run (f a b) k) ⦄) :
    scan.each_element inst contents comp s ⦃ x => Ran R E x (run (l.foldlM f a) k) ⦄ := by
  refine WP.spec_mono (each_element_spec inst contents comp s ht
    (fun pre s => ∃ lp lq a' k', l = lp ++ lq ∧ lp.length = pre.length ∧
      run (lp.foldlM f a) k = (.ok a', k') ∧ R s a' k')
    (fun e s => ∃ k', run (l.foldlM f a) k = (.error (errE e), k') ∧ E s k')
    ⟨[], l, a, k, rfl, rfl, rfl, h0⟩ ?_) ?_
  · rintro pre e post s hts hw ⟨lp, lq, a', k', hl, hlen, hr, hR⟩
    rw [hts, hl] at hq
    have hq2 := forall₂_split hq hlen.symm
    cases hq2 with
    | cons hb hrest =>
      rename_i b lq'
      refine WP.spec_mono (hstep e b s a' k' hb (by rw [hl]; simp) hw hR) ?_
      rintro x hx
      rcases ran_cases hx with ⟨s2, a2, k2, rfl, h1, h2⟩ | ⟨er, s2, k2, rfl, h1, h2⟩
      · refine ⟨lp ++ [b], lq', a2, k2, by simp [hl], by simp [hlen], ?_, h2⟩
        rw [List.foldlM_append, run_bind, hr]
        simp only [List.foldlM_cons, List.foldlM_nil, bind_pure, h1]
      · refine ⟨k2, ?_, h2⟩
        rw [hl, List.foldlM_append, run_bind, hr]
        simp only [List.foldlM_cons, run_bind, h1]
  · rintro ⟨_ | er, s2⟩ hx
    · obtain ⟨lp, lq, a', k', hl, hlen, hr, hR⟩ := hx
      have : lq = [] := by
        have h1 := hq.length_eq
        rw [hl, List.length_append] at h1
        exact List.length_eq_zero_iff.mp (by omega)
      rw [this, List.append_nil] at hl
      rw [hl, hr]; exact hR
    · obtain ⟨k', h1, h2⟩ := hx
      rw [h1]; exact ⟨rfl, h2⟩

/-- The loop over indices is the specification's fold over the items at them. -/
theorem each_run {S T β σ : Type} (inst : scan.Step T S) (comp : T) (i0 count : Std.Usize) (s : S)
    (l : List β) (hl : i0.val + l.length = count.val)
    (f : σ → β → Checked σ) (a : σ) (k : Nat) {R : S → σ → Nat → Prop} {E : S → Nat → Prop}
    (h0 : R s a k)
    (hstep : ∀ (i : Std.Usize) b s a k, i0.val ≤ i.val → l[i.val - i0.val]? = some b → R s a k →
      inst.«at» comp i s ⦃ x => Ran R E x (run (f a b) k) ⦄) :
    scan.each inst comp i0 count s ⦃ x => Ran R E x (run (l.foldlM f a) k) ⦄ := by
  refine WP.spec_mono (each_spec inst comp i0 count s (by omega)
    (fun i s => ∃ a' k', run ((l.take (i - i0.val)).foldlM f a) k = (.ok a', k') ∧ R s a' k')
    (fun e s => ∃ k', run (l.foldlM f a) k = (.error (errE e), k') ∧ E s k')
    ⟨a, k, by simp, h0⟩ ?_) ?_
  · rintro i s hi hlt ⟨a', k', hr, hR⟩
    have hj : i.val - i0.val < l.length := by omega
    refine WP.spec_mono (hstep i l[i.val - i0.val] s a' k' hi (List.getElem?_eq_getElem hj) hR) ?_
    rintro x hx
    rcases ran_cases hx with ⟨s2, a2, k2, rfl, h1, h2⟩ | ⟨er, s2, k2, rfl, h1, h2⟩
    · refine ⟨a2, k2, ?_, h2⟩
      rw [show i.val + 1 - i0.val = i.val - i0.val + 1 by omega, List.take_add_one,
        List.getElem?_eq_getElem hj, List.foldlM_append, run_bind, hr]
      simp only [Option.toList_some, List.foldlM_cons, List.foldlM_nil, bind_pure, h1]
    · refine ⟨k2, ?_, h2⟩
      conv_lhs => rw [← List.take_append_drop (i.val - i0.val) l]
      rw [List.foldlM_append, run_bind, hr, List.drop_eq_getElem_cons hj]
      simp only [List.foldlM_cons, run_bind, h1]
  · rintro ⟨_ | er, s2⟩ hx
    · obtain ⟨a', k', hr, hR⟩ := hx
      rw [List.take_of_length_le (by omega)] at hr
      rw [hr]; exact hR
    · obtain ⟨k', h1, h2⟩ := hx
      rw [h1]; exact ⟨rfl, h2⟩

end X509Verify
