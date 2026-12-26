import TlsClient.Proofs.Codec

/-!
# Structures and lists of the presentation language

How `Tls.Spec.Decoder`'s sequencing, `run` and `many` read a cursor, and the one loop theorem the
list decoders use: a Rust loop that decodes one element per pass until its reader is empty, and
carries a failure out instead of returning, is the specification's `many`.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.CodecP

open TlsClient.RecordP (errAlert)
open Tls.Spec (Decoder DecodeError Cursor)

theorem run_bind {α β : Type} (d : Decoder α) (k : α → Decoder β) (c : Cursor) :
    StateT.run (d >>= k) c =
      match StateT.run d c with
      | .ok (a, c') => StateT.run (k a) c'
      | .error e => .error e := by
  simp only [StateT.run_bind]
  cases StateT.run d c <;> rfl

theorem run_bind_ok {α β : Type} {d : Decoder α} {k : α → Decoder β} {c c' : Cursor} {a : α}
    (h : StateT.run d c = .ok (a, c')) : StateT.run (d >>= k) c = StateT.run (k a) c' := by
  rw [run_bind, h]

theorem run_bind_err {α β : Type} {d : Decoder α} {k : α → Decoder β} {c : Cursor}
    {e : DecodeError} (h : StateT.run d c = .error e) : StateT.run (d >>= k) c = .error e := by
  rw [run_bind, h]

theorem run_map {α β : Type} (f : α → β) (d : Decoder α) (c : Cursor) :
    StateT.run (f <$> d) c =
      match StateT.run d c with
      | .ok (a, c') => .ok (f a, c')
      | .error e => .error e := by
  simp only [StateT.run_map]
  cases StateT.run d c <;> rfl

theorem run_pure {α : Type} (a : α) (c : Cursor) :
    StateT.run (pure a : Decoder α) c = .ok (a, c) := rfl

theorem run_require (b : Bool) (e : DecodeError) (c : Cursor) :
    StateT.run (Decoder.require b e) c = if b then .ok ((), c) else .error e := by
  cases b <;> rfl

/-- `Decoder.run` from the result on a fresh cursor. -/
theorem decoder_run {α : Type} (d : Decoder α) (b : ByteArray) :
    Decoder.run d b =
      match StateT.run d ⟨b, 0⟩ with
      | .ok (a, c) => if c.pos = b.size then .ok a else .error .trailingBytes
      | .error e => .error e := by
  simp only [Decoder.run]
  cases StateT.run d ⟨b, 0⟩ <;> rfl

theorem run_within {α : Type} (d : Decoder α) (b : ByteArray) (c : Cursor) :
    StateT.run (Decoder.within b d) c =
      match Decoder.run d b with
      | .ok a => .ok (a, c)
      | .error e => .error e := by
  simp only [Decoder.within]
  cases Decoder.run d b <;> rfl

/-! ## `many` -/

/-- A cursor's unread bytes. -/
def left (c : Cursor) : Nat := c.buf.size - c.pos

theorem run_remaining (c : Cursor) : StateT.run Decoder.remaining c = .ok (left c, c) := rfl

theorem manyAux_zero {α : Type} (elem : Decoder α) (acc : List α) (c : Cursor) :
    StateT.run (Decoder.manyAux elem 0 acc) c =
      if left c = 0 then .ok (acc.reverse, c) else .error .truncated := by
  rw [Decoder.manyAux, run_bind, run_remaining]
  simp only [run_bind, run_require, run_pure]
  by_cases h : left c = 0 <;> simp [h]

theorem manyAux_succ {α : Type} (elem : Decoder α) (fuel : Nat) (acc : List α) (c : Cursor) :
    StateT.run (Decoder.manyAux elem (fuel + 1) acc) c =
      if left c = 0 then .ok (acc.reverse, c)
      else match StateT.run elem c with
        | .ok (x, c') =>
          if left c' < left c then StateT.run (Decoder.manyAux elem fuel (x :: acc)) c'
          else .error .illegal
        | .error e => .error e := by
  have hs : StateT.run (Decoder.manyAux elem (fuel + 1) acc) c =
      StateT.run (if left c = 0 then pure acc.reverse else do
        let x ← elem
        Decoder.require ((← Decoder.remaining) < left c) .illegal
        Decoder.manyAux elem fuel (x :: acc)) c := rfl
  rw [hs]
  by_cases h : left c = 0
  · rw [ite_of_pos h, ite_of_pos h]; rfl
  · rw [ite_of_neg h, ite_of_neg h, run_bind]
    cases hx : StateT.run elem c with
    | error e => rfl
    | ok p =>
      obtain ⟨x, c'⟩ := p
      simp only [run_bind, run_remaining, run_require]
      by_cases hl : left c' < left c <;> simp [hl]

theorem manyAux_acc {α : Type} (elem : Decoder α) : ∀ (fuel : Nat) (acc : List α) (c : Cursor),
    StateT.run (Decoder.manyAux elem fuel acc) c =
      match StateT.run (Decoder.manyAux elem fuel []) c with
      | .ok (xs, c') => .ok (acc.reverse ++ xs, c')
      | .error e => .error e
  | 0, acc, c => by
    rw [manyAux_zero, manyAux_zero]
    by_cases h : left c = 0 <;> simp [h]
  | fuel + 1, acc, c => by
    rw [manyAux_succ, manyAux_succ]
    by_cases h : left c = 0
    · simp [h]
    · simp only [h, ite_false]
      cases hx : StateT.run elem c with
      | error e => rfl
      | ok p =>
        obtain ⟨x, c'⟩ := p
        simp only
        by_cases hl : left c' < left c
        · simp only [hl, ite_true]
          rw [manyAux_acc elem fuel (x :: acc), manyAux_acc elem fuel [x]]
          cases StateT.run (Decoder.manyAux elem fuel []) c' with
          | error e => rfl
          | ok q => simp
        · simp only [hl, ite_false]

theorem manyAux_fuel {α : Type} (elem : Decoder α) : ∀ (fuel : Nat) (c : Cursor),
    left c ≤ fuel → StateT.run (Decoder.manyAux elem fuel []) c =
      StateT.run (Decoder.manyAux elem (left c) []) c := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
    intro c hc
    rcases Nat.eq_zero_or_pos (left c) with h0 | hpos
    · cases fuel with
      | zero => rw [h0]
      | succ f => rw [manyAux_succ, h0, manyAux_zero]; simp [h0]
    · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      obtain ⟨g, hg⟩ : ∃ g, left c = g + 1 := ⟨left c - 1, by omega⟩
      by_cases he : left c = f + 1
      · rw [he]
      · rw [manyAux_succ, hg, manyAux_succ, hg]
        simp only [Nat.add_one_ne_zero, ite_false]
        cases hx : StateT.run elem c with
        | error e => rfl
        | ok p =>
          obtain ⟨x, c'⟩ := p
          simp only
          by_cases hl : left c' < g + 1
          · simp only [hl, ite_true]
            rw [manyAux_acc elem f, manyAux_acc elem g, ih f (by omega) c' (by omega),
              ih g (by omega) c' (by omega)]
          · simp only [hl, ite_false]

theorem many_run {α : Type} (elem : Decoder α) (c : Cursor) :
    StateT.run (Decoder.many elem) c = StateT.run (Decoder.manyAux elem (left c) []) c := rfl

theorem many_nil {α : Type} (elem : Decoder α) (c : Cursor) (h : left c = 0) :
    StateT.run (Decoder.many elem) c = .ok ([], c) := by
  rw [many_run, h, manyAux_zero]; simp [h]

theorem many_err {α : Type} (elem : Decoder α) (c : Cursor) (e : DecodeError) (h : left c ≠ 0)
    (hx : StateT.run elem c = .error e) : StateT.run (Decoder.many elem) c = .error e := by
  obtain ⟨g, hg⟩ : ∃ g, left c = g + 1 := ⟨left c - 1, by omega⟩
  rw [many_run, hg, manyAux_succ, hx]; simp [hg]

theorem many_cons {α : Type} (elem : Decoder α) (c c' : Cursor) (x : α)
    (hx : StateT.run elem c = .ok (x, c')) (hl : left c' < left c) :
    StateT.run (Decoder.many elem) c =
      match StateT.run (Decoder.many elem) c' with
      | .ok (xs, c'') => .ok (x :: xs, c'')
      | .error e => .error e := by
  obtain ⟨g, hg⟩ : ∃ g, left c = g + 1 := ⟨left c - 1, by omega⟩
  rw [many_run, many_run, hg, manyAux_succ, hx]
  simp only [hg, Nat.add_one_ne_zero, ite_false]
  rw [ite_of_pos (by omega), manyAux_acc, manyAux_fuel elem g c' (by omega)]
  cases StateT.run (Decoder.manyAux elem (left c') []) c' with
  | error e => rfl
  | ok q => simp

/-- What is left of `many` after the elements `xs`: from `c0`, `many` is `xs` and then `many`
from `c`. -/
def After {α : Type} (elem : Decoder α) (c0 c : Cursor) (xs : List α) : Prop :=
  StateT.run (Decoder.many elem) c0 =
    match StateT.run (Decoder.many elem) c with
    | .ok (ys, c') => .ok (xs ++ ys, c')
    | .error e => .error e

theorem After.refl {α : Type} (elem : Decoder α) (c : Cursor) : After elem c c [] := by
  unfold After; cases StateT.run (Decoder.many elem) c <;> rfl

theorem After.snoc {α : Type} {elem : Decoder α} {c0 c c' : Cursor} {xs : List α} {x : α}
    (h : After elem c0 c xs) (hx : StateT.run elem c = .ok (x, c')) (hl : left c' < left c) :
    After elem c0 c' (xs ++ [x]) := by
  unfold After at h ⊢
  rw [h, many_cons elem c c' x hx hl]
  cases StateT.run (Decoder.many elem) c' <;> simp

theorem left_cur (r : codec.Reader) : left (cur r) = r.input.length - r.pos.val := by
  simp [left, cur, Slice.length]

/-- A loop that decodes one `elem` per pass from the reader `rd s` until it is empty, and stops
once `fl s` holds an error, is `many elem`. `I s xs` relates the loop's state to the elements
decoded so far. `L e` holds for a refusal of the client's alone, such as a full array, and `Q e ys`
is what it says of the whole list `ys` when the specification accepts one. -/
theorem many_loop {S T β : Type} (elem : Decoder β) (body : S → Result (ControlFlow S T))
    (rd : S → codec.Reader) (fl : S → Option error.Error) (out : S → T)
    (I : S → List β → Prop) (L : error.Error → Prop) (Q : error.Error → List β → Prop) (s0 : S)
    (hdone : ∀ s, (fl s ≠ none ∨ (rd s).pos.val = (rd s).input.length) → body s = ok (.done (out s)))
    (hstep : ∀ s xs, fl s = none → Wf (rd s) → (rd s).pos.val < (rd s).input.length → I s xs →
      (rd s).input = (rd s0).input →
      body s ⦃ cf => ∃ s', cf = .cont s' ∧
        match fl s' with
        | none => ∃ x, StateT.run elem (cur (rd s)) = .ok (x, cur (rd s')) ∧
            (rd s').input = (rd s).input ∧ Wf (rd s') ∧ (rd s).pos.val < (rd s').pos.val ∧
            I s' (xs ++ [x])
        | some e => (∃ de, StateT.run elem (cur (rd s)) = .error de ∧ errAlert e = some de.alert) ∨
            (L e ∧ ∀ x c', StateT.run elem (cur (rd s)) = .ok (x, c') →
              left c' < left (cur (rd s)) ∧ ∀ ys, Q e (xs ++ [x] ++ ys)) ⦄)
    (h0 : fl s0 = none) (hw0 : Wf (rd s0)) (hI0 : I s0 []) :
    loop body s0 ⦃ t => ∃ s, t = out s ∧
      match fl s with
      | none => ∃ xs, StateT.run (Decoder.many elem) (cur (rd s0)) = .ok (xs, cur (rd s)) ∧
          (rd s).input = (rd s0).input ∧ (rd s).pos.val = (rd s).input.length ∧ I s xs
      | some e =>
          (∃ de, StateT.run (Decoder.many elem) (cur (rd s0)) = .error de ∧
            errAlert e = some de.alert) ∨
          (L e ∧ ∀ ys c, StateT.run (Decoder.many elem) (cur (rd s0)) = .ok (ys, c) → Q e ys) ⦄ := by
  apply loop.spec_decr_nat
    (fun s => match fl s with
      | none => (rd s).input.length - (rd s).pos.val + 1
      | some _ => 0)
    (fun s => match fl s with
      | none => ∃ xs, After elem (cur (rd s0)) (cur (rd s)) xs ∧ (rd s).input = (rd s0).input ∧
          Wf (rd s) ∧ I s xs
      | some e =>
          (∃ de, StateT.run (Decoder.many elem) (cur (rd s0)) = .error de ∧
            errAlert e = some de.alert) ∨
          (L e ∧ ∀ ys c, StateT.run (Decoder.many elem) (cur (rd s0)) = .ok (ys, c) → Q e ys))
  · intro s hs
    cases hf : fl s with
    | some e =>
      rw [hdone s (Or.inl (by rw [hf]; simp)), WP.spec_ok]
      simp only [hf] at hs
      refine ⟨s, rfl, ?_⟩
      simp only [hf]; exact hs
    | none =>
      simp only [hf] at hs
      obtain ⟨xs, haf, hin, hwf, hI⟩ := hs
      by_cases he : (rd s).pos.val = (rd s).input.length
      · rw [hdone s (Or.inr he), WP.spec_ok]
        refine ⟨s, rfl, ?_⟩
        simp only [hf]
        refine ⟨xs, ?_, hin, he, hI⟩
        unfold After at haf
        rw [haf, many_nil elem _ (by rw [left_cur]; omega)]
        simp
      · have hlt : (rd s).pos.val < (rd s).input.length := by unfold Wf at hwf; omega
        apply WP.spec_mono (hstep s xs hf hwf hlt hI hin)
        rintro cf ⟨s', rfl, hs'⟩
        simp only [hf]
        cases hf' : fl s' with
        | none =>
          simp only [hf'] at hs' ⊢
          obtain ⟨x, hx, hin', hwf', hadv, hI'⟩ := hs'
          have hl : left (cur (rd s')) < left (cur (rd s)) := by
            rw [left_cur, left_cur, hin']; omega
          exact ⟨⟨xs ++ [x], haf.snoc hx hl, hin'.trans hin, hwf', hI'⟩, by rw [hin']; omega⟩
        | some e =>
          simp only [hf'] at hs' ⊢
          have hne : left (cur (rd s)) ≠ 0 := by rw [left_cur]; omega
          refine ⟨?_, by omega⟩
          unfold After at haf
          rcases hs' with ⟨de, hx, ha⟩ | ⟨hL, hQ⟩
          · left
            exact ⟨de, by rw [haf, many_err elem _ de hne hx], ha⟩
          · refine Or.inr ⟨hL, ?_⟩
            intro ys c hys
            cases hx : StateT.run elem (cur (rd s)) with
            | error e => rw [haf, many_err elem _ e hne hx] at hys; simp at hys
            | ok p =>
            obtain ⟨x, c'⟩ := p
            obtain ⟨hl, hQ⟩ := hQ x c' hx
            rw [haf, many_cons elem _ c' x hx hl] at hys
            cases hm : StateT.run (Decoder.many elem) c' with
            | error e => rw [hm] at hys; simp at hys
            | ok q =>
              rw [hm] at hys
              simp only [Except.ok.injEq, Prod.mk.injEq] at hys
              rw [← hys.1]
              simpa using hQ q.1
  · simp only [h0]
    exact ⟨[], After.refl _ _, trivial, hw0, hI0⟩

/-- The first elements `many elem` decodes from `c0`, each from where the one before it ended,
leaving the cursor at `c`: what the decoder has read when it stops before the end. -/
inductive Prefix {α : Type} (elem : Decoder α) (c0 : Cursor) : List α → Cursor → Prop where
  | nil : Prefix elem c0 [] c0
  | snoc {xs : List α} {c c' : Cursor} {x : α} (h : Prefix elem c0 xs c)
      (hx : StateT.run elem c = .ok (x, c')) (hl : left c' < left c) :
      Prefix elem c0 (xs ++ [x]) c'

/-- `many_loop` for a loop whose own refusals come after an element is decoded: the refusal also
names the elements decoded up to it, the one it refused included. -/
theorem many_loop_prefix {S T β : Type} (elem : Decoder β) (body : S → Result (ControlFlow S T))
    (rd : S → codec.Reader) (fl : S → Option error.Error) (out : S → T)
    (I : S → List β → Prop) (L : error.Error → Prop) (Q : error.Error → List β → Prop) (s0 : S)
    (hdone : ∀ s, (fl s ≠ none ∨ (rd s).pos.val = (rd s).input.length) → body s = ok (.done (out s)))
    (hstep : ∀ s xs, fl s = none → Wf (rd s) → (rd s).pos.val < (rd s).input.length → I s xs →
      (rd s).input = (rd s0).input →
      body s ⦃ cf => ∃ s', cf = .cont s' ∧
        match fl s' with
        | none => ∃ x, StateT.run elem (cur (rd s)) = .ok (x, cur (rd s')) ∧
            (rd s').input = (rd s).input ∧ Wf (rd s') ∧ (rd s).pos.val < (rd s').pos.val ∧
            I s' (xs ++ [x])
        | some e => (∃ de, StateT.run elem (cur (rd s)) = .error de ∧ errAlert e = some de.alert) ∨
            (L e ∧ ∃ x c', StateT.run elem (cur (rd s)) = .ok (x, c') ∧
              left c' < left (cur (rd s)) ∧ ∀ ys, Q e (xs ++ [x] ++ ys)) ⦄)
    (h0 : fl s0 = none) (hw0 : Wf (rd s0)) (hI0 : I s0 []) :
    loop body s0 ⦃ t => ∃ s, t = out s ∧
      match fl s with
      | none => ∃ xs, StateT.run (Decoder.many elem) (cur (rd s0)) = .ok (xs, cur (rd s)) ∧
          (rd s).input = (rd s0).input ∧ (rd s).pos.val = (rd s).input.length ∧ I s xs
      | some e =>
          (∃ de, StateT.run (Decoder.many elem) (cur (rd s0)) = .error de ∧
            errAlert e = some de.alert) ∨
          (L e ∧ (∀ ys c, StateT.run (Decoder.many elem) (cur (rd s0)) = .ok (ys, c) → Q e ys) ∧
            ∃ xs c, Prefix elem (cur (rd s0)) xs c ∧ ∀ ys, Q e (xs ++ ys)) ⦄ := by
  apply loop.spec_decr_nat
    (fun s => match fl s with
      | none => (rd s).input.length - (rd s).pos.val + 1
      | some _ => 0)
    (fun s => match fl s with
      | none => ∃ xs, After elem (cur (rd s0)) (cur (rd s)) xs ∧ (rd s).input = (rd s0).input ∧
          Wf (rd s) ∧ I s xs ∧ Prefix elem (cur (rd s0)) xs (cur (rd s))
      | some e =>
          (∃ de, StateT.run (Decoder.many elem) (cur (rd s0)) = .error de ∧
            errAlert e = some de.alert) ∨
          (L e ∧ (∀ ys c, StateT.run (Decoder.many elem) (cur (rd s0)) = .ok (ys, c) → Q e ys) ∧
            ∃ xs c, Prefix elem (cur (rd s0)) xs c ∧ ∀ ys, Q e (xs ++ ys)))
  · intro s hs
    cases hf : fl s with
    | some e =>
      rw [hdone s (Or.inl (by rw [hf]; simp)), WP.spec_ok]
      simp only [hf] at hs
      refine ⟨s, rfl, ?_⟩
      simp only [hf]; exact hs
    | none =>
      simp only [hf] at hs
      obtain ⟨xs, haf, hin, hwf, hI, hpre⟩ := hs
      by_cases he : (rd s).pos.val = (rd s).input.length
      · rw [hdone s (Or.inr he), WP.spec_ok]
        refine ⟨s, rfl, ?_⟩
        simp only [hf]
        refine ⟨xs, ?_, hin, he, hI⟩
        unfold After at haf
        rw [haf, many_nil elem _ (by rw [left_cur]; omega)]
        simp
      · have hlt : (rd s).pos.val < (rd s).input.length := by unfold Wf at hwf; omega
        apply WP.spec_mono (hstep s xs hf hwf hlt hI hin)
        rintro cf ⟨s', rfl, hs'⟩
        simp only [hf]
        cases hf' : fl s' with
        | none =>
          simp only [hf'] at hs' ⊢
          obtain ⟨x, hx, hin', hwf', hadv, hI'⟩ := hs'
          have hl : left (cur (rd s')) < left (cur (rd s)) := by
            rw [left_cur, left_cur, hin']; omega
          exact ⟨⟨xs ++ [x], haf.snoc hx hl, hin'.trans hin, hwf', hI', hpre.snoc hx hl⟩,
            by rw [hin']; omega⟩
        | some e =>
          simp only [hf'] at hs' ⊢
          have hne : left (cur (rd s)) ≠ 0 := by rw [left_cur]; omega
          refine ⟨?_, by omega⟩
          unfold After at haf
          rcases hs' with ⟨de, hx, ha⟩ | ⟨hL, x, c', hx, hl, hQ⟩
          · left
            exact ⟨de, by rw [haf, many_err elem _ de hne hx], ha⟩
          · refine Or.inr ⟨hL, ?_, xs ++ [x], c', hpre.snoc hx hl, hQ⟩
            intro ys c hys
            rw [haf, many_cons elem _ c' x hx hl] at hys
            cases hm : StateT.run (Decoder.many elem) c' with
            | error e => rw [hm] at hys; simp at hys
            | ok q =>
              rw [hm] at hys
              simp only [Except.ok.injEq, Prod.mk.injEq] at hys
              rw [← hys.1]
              simpa using hQ q.1
  · simp only [h0]
    exact ⟨[], After.refl _ _, trivial, hw0, hI0, .nil⟩

end TlsClient.CodecP
