/-
The stack machine of `src/scan.rs`, `value_end`, proved on the extracted code to accept exactly the
values of RFC 8259 at any depth: it reads every value to its end, never fails, and reads nothing
that isn't a value.
-/
module
public import Aeneas
public import Json.Funs
public import Json.Proofs.Grammar
public import Json.Proofs.Scan
public import Json.Proofs.Text
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.scan
open rfc8259

/-! ## Scalars -/

/-- A value that opens no container. -/
def Scalar (t : Text) : Prop := Literal t ∨ Number t ∨ Str t

theorem unsigned_head {t} (h : Unsigned t) : ∃ b r, t = b :: r ∧ isDigit b := by
  obtain ⟨n, f, e, rfl, hn, _⟩ := h
  rcases hn with rfl | ⟨d, ds, rfl, h1, h9, _⟩
  · exact ⟨_, _, rfl, by decide⟩
  · exact ⟨_, _, rfl, by omega, h9⟩

theorem literal_complete {src i t r} (word : Slice Std.U8) (fits : Fits src) (hw : word.val = t)
    (h : rest src i = t ++ r) : ReadsTo (literal_end src i word) src i t r :=
  (literal_loop fits t 0#usize i (by simpa using hw)).1 r h

theorem literal_sound {src i t} (word : Slice Std.U8) (fits : Fits src) (hw : word.val = t) :
    Reads (literal_end src i word) src i (· = t) :=
  (literal_loop fits t 0#usize i (by simpa using hw)).2

theorem ReadsTo.cons {src i b t r} {j : Std.Usize}
    {m : Result (core.result.Result Std.Usize Refusal)} (hm : ReadsTo m src j t r)
    (hs : Span src i [b] j) : ReadsTo m src i (b :: t) r := by
  obtain ⟨k, hk, hu, hr⟩ := hm
  exact ⟨k, hk, hs.trans hu, hr⟩

theorem Reads.cons {src i b} {p q : Text → Prop} {j : Std.Usize}
    {m : Result (core.result.Result Std.Usize Refusal)} (hm : Reads m src j p)
    (hs : Span src i [b] j) (hpq : ∀ t, p t → q (b :: t)) : Reads m src i q := by
  obtain ⟨res, hres, h⟩ := hm
  refine ⟨res, hres, fun k hk => ?_⟩
  obtain ⟨t, ht, hp⟩ := h k hk
  exact ⟨b :: t, hs.trans ht, hpq t hp⟩

theorem scalar_digit {src i b} (hb : isDigit b) :
    scalar_end src i b = number_end src i := by
  have h1 : 48#u8 ≤ b := (digit_iff.mp hb).1
  have h2 : b ≤ 57#u8 := (digit_iff.mp hb).2
  unfold scalar_end
  split <;> first
    | (exact absurd hb (by decide))
    | simp only [h1, h2, ite_true]

theorem scalar_complete {src i b t r} (fits : Fits src) (h : rest src i = b :: t ++ r)
    (ht : Scalar (b :: t)) (stop : Stopped continues r) :
    ReadsTo (scalar_end src i b) src i (b :: t) r := by
  rw [List.cons_append] at h
  obtain ⟨j, hj, hs, hr⟩ := advance_one fits h
  rcases ht with (ht | ht | ht) | (ht | ⟨u, hu, ht⟩) | ⟨cs, ht, hcs⟩
  all_goals try (simp only [List.cons.injEq] at ht; obtain ⟨rfl, rfl⟩ := ht)
  · unfold scalar_end
    simp only [oct, hj, bind_ok, lift]
    exact (literal_complete _ fits rfl hr).cons hs
  · unfold scalar_end
    simp only [oct, hj, bind_ok, lift]
    exact (literal_complete _ fits rfl hr).cons hs
  · unfold scalar_end
    simp only [oct, hj, bind_ok, lift]
    exact (literal_complete _ fits rfl hr).cons hs
  · obtain ⟨b', r', he, hb⟩ := unsigned_head ht
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [scalar_digit hb]
    exact number_complete fits h ht stop
  · simp only [List.cons.injEq] at hu; obtain ⟨rfl, rfl⟩ := hu
    unfold scalar_end
    simp only [oct, hj, bind_ok]
    exact (number_complete fits hr ht stop).cons hs
  · unfold scalar_end
    simp only [oct, hj, bind_ok]
    exact (string_complete fits hcs (by rw [hr]; simp)).cons hs

theorem scalar_sound {src i b r} (fits : Fits src) (h : rest src i = b :: r) :
    Reads (scalar_end src i b) src i Scalar := by
  obtain ⟨j, hj, hs, hr⟩ := advance_one fits h
  have hi := hs.le (lt_of_rest h).le
  by_cases hd : isDigit b
  · rw [scalar_digit hd]
    obtain ⟨res, hres, hk⟩ := number_sound (i := i) fits
    refine ⟨res, hres, fun k h => ?_⟩
    obtain ⟨t, ht, hp⟩ := hk k h
    exact ⟨t, ht, .inr (.inl (.inl hp))⟩
  · unfold scalar_end
    split
    · simp only [hj, bind_ok]
      refine Reads.cons (string_sound fits _ j rfl hi) hs ?_
      rintro _ ⟨cs, rfl, hcs⟩; exact .inr (.inr ⟨cs, rfl, hcs⟩)
    · simp only [hj, bind_ok]
      refine Reads.cons (number_sound (i := j) fits) hs ?_
      exact fun t ht => .inr (.inl (.inr ⟨t, rfl, ht⟩))
    · simp only [hj, bind_ok, lift]
      refine Reads.cons (literal_sound _ fits rfl) hs ?_
      rintro _ rfl; exact .inl (.inl rfl)
    · simp only [hj, bind_ok, lift]
      refine Reads.cons (literal_sound _ fits rfl) hs ?_
      rintro _ rfl; exact .inl (.inr (.inl rfl))
    · simp only [hj, bind_ok, lift]
      refine Reads.cons (literal_sound _ fits rfl) hs ?_
      rintro _ rfl; exact .inl (.inr (.inr rfl))
    · refine .refused (e := ⟨.ExpectedSomeValue, i, true⟩) ?_
      by_cases h1 : 48#u8 ≤ b
      · have h2 : ¬ b ≤ 57#u8 := fun h2 => hd (digit_iff.mpr ⟨h1, h2⟩)
        simp [h1, h2, peeked]
      · simp [h1, peeked]

/-! ## Member names -/

theorem name_complete {src i t r} (fits : Fits src) (h : rest src i = t ++ r) (ht : Name t) :
    ReadsTo (name_end src i) src i t r := by
  obtain ⟨w, s, u, rfl, hw, ⟨cs, rfl, hcs⟩, hu⟩ := ht
  have h : rest src i = w ++ 0x22#u8 :: (cs ++ 0x22#u8 :: (u ++ 0x3A#u8 :: r)) := by
    rw [h]; simp
  obtain ⟨j, hj, hs, hrj⟩ := blank_complete fits w i h hw (.cons (by decide))
  obtain ⟨k, hk, hs1, hrk⟩ := advance_one fits hrj
  obtain ⟨l, hl, hs2, hrl⟩ := string_complete fits hcs hrk
  obtain ⟨m, hm, hs3, hrm⟩ := blank_complete fits u l hrl hu (.cons (by decide))
  obtain ⟨n, hn, hs4, hrn⟩ := advance_one fits hrm
  refine ⟨n, ?_, ?_, hrn⟩
  · unfold name_end
    rw [hj, bind_ok, get_eq, hrj]
    simp only [List.head?_cons, bind_ok, oct, hk]
    unfold string_end
    simp only [hl, bind_ok, branch_ok, hm, get_eq, hrm, List.head?_cons, oct, hn]
  · have := hs.trans (hs1.trans (hs2.trans (hs3.trans hs4)))
    simpa using this

theorem name_sound {src i} (fits : Fits src) (hi : i.val ≤ src.val.length) :
    Reads (name_end src i) src i Name := by
  obtain ⟨w, j, hj, hs, hw, _⟩ := blank_total fits i
  unfold name_end
  rw [hj, bind_ok, get_eq]
  cases hrj : rest src j with
  | nil => exact .refused (e := ⟨.EofWhileParsingObject, j, true⟩) (by simp [peeked])
  | cons b r =>
  obtain ⟨k, hk, hs1, hrk⟩ := advance_one fits hrj
  simp only [List.head?_cons, bind_ok]
  split
  swap
  · exact .refused (e := ⟨.KeyMustBeAString, j, true⟩) (by simp [peeked])
  obtain ⟨res, hres, hsound⟩ := string_sound fits _ k rfl (hs1.le (hs.le hi))
  unfold string_end
  cases res with
  | Err e => exact .refused (e := e) (by simp [hk, hres, branch_err, residual_err])
  | Ok l =>
  obtain ⟨_, hs2, cs, rfl, hcs⟩ := hsound l rfl
  obtain ⟨u, m, hm, hs3, hu, _⟩ := blank_total fits l
  simp only [hk, bind_ok, hres, branch_ok, hm, get_eq]
  cases hrm : rest src m with
  | nil => exact .refused (e := ⟨.EofWhileParsingObject, m, true⟩) (by simp [peeked])
  | cons b r =>
  obtain ⟨n, hn, hs4, hrn⟩ := advance_one fits hrm
  simp only [List.head?_cons, bind_ok]
  split
  · refine ReadsTo.reads (t := w ++ (_ :: (cs ++ [_]) ++ (u ++ [_])))
      ⟨n, by simp [hn], ?_, hrn⟩ ⟨w, _, u, rfl, hw, ⟨cs, rfl, hcs⟩, hu⟩
    have := hs.trans (hs1.trans (hs2.trans (hs3.trans hs4)))
    simpa [oct] using this
  · exact .refused (e := ⟨.ExpectedColon, m, true⟩) (by simp [peeked])

/-! ## The open containers -/

/-- The octets that open a container, and the one that closes each. -/
def Opens (b : Std.U8) : Prop := b = 0x5B#u8 ∨ b = 0x7B#u8
def closer (b : Std.U8) : Std.U8 := if b = 0x5B#u8 then 0x5D#u8 else 0x7D#u8

/-- The machine's `open` and `outer` hold the open containers `fs`, innermost first. -/
def Stack («open» : Std.U8) (outer : alloc.vec.Vec Std.U8) (fs : List Std.U8) : Prop :=
  («open» = TOP ∧ outer.val = [] ∧ fs = []) ∨
    (Opens «open» ∧ fs = «open» :: outer.val.reverse ∧ ∀ b ∈ outer.val, Opens b)

theorem opens_ne_top {b : Std.U8} (h : Opens b) : b ≠ TOP := by
  unfold TOP; rcases h with rfl | rfl <;> decide

theorem Stack.open_eq {o outer f fs} (h : Stack o outer (f :: fs)) :
    o = f ∧ Opens f ∧ fs = outer.val.reverse ∧ ∀ b ∈ outer.val, Opens b := by
  rcases h with ⟨_, _, h⟩ | ⟨h1, h2, h3⟩
  · simp at h
  · simp only [List.cons.injEq] at h2
    exact ⟨h2.1.symm, h2.1 ▸ h1, h2.2, h3⟩

theorem Stack.empty {o outer} (h : Stack o outer []) : o = TOP := by
  rcases h with ⟨h, _⟩ | ⟨_, h, _⟩
  · exact h
  · simp at h

theorem blank_skip {src i w j} (fits : Fits src) (hs : Span src i w j) (hw : Ws w) :
    blank_end src i = blank_end src j := by
  obtain ⟨w', k, hk, hs', hw', stop⟩ := blank_total fits j
  obtain ⟨k', hk', hs'', _⟩ := blank_complete (r := rest src k) fits (w ++ w') i
    (hs.trans hs').1 (by intro b hb; rcases List.mem_append.mp hb with h | h
                         exacts [hw b h, hw' b h]) stop
  rw [hk, hk', hs''.unique (hs.trans hs')]

/-- One step of `next_value`, where the whitespace ends at `j`. -/
theorem next_step {src i j o first outer} (ho : Opens o) (hj : blank_end src i = ok j) :
    next_value_loop src i o first outer = (match (rest src j).head? with
      | none => ok (.Err ⟨if o = 0x5B#u8 then .EofWhileParsingList else .EofWhileParsingObject,
          j, true⟩, outer)
      | some b =>
        if b = closer o then (do
          let k ← j + 1#usize
          let (o1, outer1) ← alloc.vec.Vec.pop alloc.alloc.Global outer
          next_value_loop src k (core.option.Option.unwrap_or o1 TOP) false outer1)
        else if first = true then ok (.Ok (o, j), outer)
        else if b = 0x2C#u8 then (do let k ← j + 1#usize; ok (.Ok (o, k), outer))
        else ok (.Err ⟨if o = 0x5B#u8 then .ExpectedListCommaOrEnd
          else .ExpectedObjectCommaOrEnd, j, true⟩, outer)) := by
  have hne : (o != TOP) = true := by simpa using opens_ne_top ho
  have body : next_value_loop.body src i o first outer = (match (rest src j).head? with
      | none => ok (done (.Err ⟨if o = 0x5B#u8 then .EofWhileParsingList
          else .EofWhileParsingObject, j, true⟩, outer))
      | some b =>
        if b = closer o then (do
          let k ← j + 1#usize
          let (o1, outer1) ← alloc.vec.Vec.pop alloc.alloc.Global outer
          ok (cont (k, core.option.Option.unwrap_or o1 TOP, false, outer1)))
        else if first = true then ok (done (.Ok (o, j), outer))
        else if b = 0x2C#u8 then (do let k ← j + 1#usize; ok (done (.Ok (o, k), outer)))
        else ok (done (.Err ⟨if o = 0x5B#u8 then .ExpectedListCommaOrEnd
          else .ExpectedObjectCommaOrEnd, j, true⟩, outer))) := by
    unfold next_value_loop.body
    simp only [hne, ite_true, hj, bind_ok, get_eq]
    cases (rest src j).head? with
    | none => rcases ho with rfl | rfl <;> simp [peeked]
    | some b =>
      have hc : (if o = 91#u8 then ok 93#u8 else ok 125#u8) = ok (closer o) := by
        unfold closer; split <;> rfl
      simp only [bind_ok, hc]
      by_cases hb : b = closer o
      · simp only [hb, ite_true, lift, bind_ok]
      · simp only [hb, ite_false]
        by_cases hf : first = true
        · simp [hf]
        · by_cases hm : b = 0x2C#u8
          · simp [hf, hm]
          · rcases ho with rfl | rfl <;> simp [hf, hm, peeked]
  conv_lhs => unfold next_value_loop; rw [loop_unfold]
  dsimp only
  rw [body]
  cases (rest src j).head? with
  | none => simp
  | some b =>
    by_cases hb : b = closer o
    · simp only [hb, ite_true, next_value_loop, alloc.vec.Vec.pop]; simp
    · simp only [hb, ite_false]
      by_cases hf : first = true
      · simp [hf]
      · by_cases hm : b = 0x2C#u8
        · simp [hf, hm]
        · simp [hf, hm]

theorem next_skip {src i w j o first outer} (fits : Fits src) (ho : Opens o)
    (hs : Span src i w j) (hw : Ws w) :
    next_value_loop src i o first outer = next_value_loop src j o first outer := by
  obtain ⟨_, k, hk, _⟩ := blank_total fits j
  rw [next_step ho ((blank_skip fits hs hw).trans hk), next_step ho hk]

theorem closer_not_ws {o} (ho : Opens o) : ¬ isWs (closer o) := by
  rcases ho with rfl | rfl <;> decide

/-- A container closes and the machine is past a value of the container around it. -/
theorem next_close {src i w r o first outer fs} (fits : Fits src) (hst : Stack o outer (o :: fs))
    (h : rest src i = w ++ closer o :: r) (hw : Ws w) :
    ∃ j o' outer', Span src i (w ++ [closer o]) j ∧ rest src j = r ∧ Stack o' outer' fs ∧
      next_value_loop src i o first outer = next_value_loop src j o' false outer' := by
  obtain ⟨_, ho, rfl, hall⟩ := hst.open_eq
  obtain ⟨j, hj, hs, hrj⟩ := blank_complete fits w i h hw (.cons (closer_not_ws ho))
  obtain ⟨k, hk, hs1, hrk⟩ := advance_one fits hrj
  refine ⟨k, core.option.Option.unwrap_or outer.val.getLast? TOP,
    .from outer.val.dropLast (by have := outer.property; simp; omega), hs.trans hs1, hrk, ?_, ?_⟩
  · rcases List.eq_nil_or_concat outer.val with hnil | ⟨l, b, hl⟩
    · exact .inl ⟨by simp [hnil, core.option.Option.unwrap_or], by simp [hnil], by simp [hnil]⟩
    · refine .inr ⟨?_, ?_, ?_⟩
      · simpa [hl, core.option.Option.unwrap_or] using hall b (by simp [hl])
      · simp [hl, core.option.Option.unwrap_or]
      · intro x hx; exact hall x (by simp [hl] at hx ⊢; exact .inl hx)
  · rw [next_step ho hj, hrj]
    simp [hk, alloc.vec.Vec.pop]

/-! ## The machine -/

/-- What `value_end` does with `next_value`'s answer. -/
def resume (src : Slice Std.U8)
    (m : Result ((core.result.Result (Std.U8 × Std.Usize) Refusal) × alloc.vec.Vec Std.U8)) :
    Result (core.result.Result Std.Usize Refusal) := do
  let (r, outer) ← m
  match r with
  | .Err e => ok (.Err e)
  | .Ok (o, i) =>
    if o = TOP then ok (.Ok i)
    else if o = 0x7B#u8 then do
      let r ← name_end src i
      match r with
      | .Err e => ok (.Err e)
      | .Ok j => value_end_loop src j o outer
    else value_end_loop src i o outer

theorem opens_true {b : Std.U8} : Opens b → (match b with
    | 91#uscalar => ok true
    | 123#uscalar => ok true
    | _ => (ok false : Result Bool)) = ok true := by
  rintro (rfl | rfl) <;> rfl

theorem opens_false {b : Std.U8} : ¬ Opens b → (match b with
    | 91#uscalar => ok true
    | 123#uscalar => ok true
    | _ => (ok false : Result Bool)) = ok false := by
  intro h
  split
  · exact absurd (.inl rfl) h
  · exact absurd (.inr rfl) h
  · rfl

/-- `resume` as the loop's body answers it. -/
def tail (src : Slice Std.U8)
    (m : Result ((core.result.Result (Std.U8 × Std.Usize) Refusal) × alloc.vec.Vec Std.U8)) :
    Result (ControlFlow (Std.Usize × Std.U8 × alloc.vec.Vec Std.U8)
      (core.result.Result Std.Usize Refusal)) := do
  let (r, outer) ← m
  match r with
  | .Err e => ok (done (.Err e))
  | .Ok (o, i) =>
    if o = TOP then ok (done (.Ok i))
    else if o = 0x7B#u8 then do
      let r ← name_end src i
      match r with
      | .Err e => ok (done (.Err e))
      | .Ok j => ok (cont (j, o, outer))
    else ok (cont (i, o, outer))

/-- What the loop does with one pass's answer. -/
def finish (src : Slice Std.U8) (r : ControlFlow (Std.Usize × Std.U8 × alloc.vec.Vec Std.U8)
    (core.result.Result Std.Usize Refusal)) : Result (core.result.Result Std.Usize Refusal) :=
  match r with
  | cont y => value_end_loop src y.1 y.2.1 y.2.2
  | done y => ok y

theorem value_loop_eq {src i o outer} : value_end_loop src i o outer =
    (do let r ← value_end_loop.body src i o outer; finish src r) := by
  conv_lhs => unfold value_end_loop; rw [loop_unfold]
  dsimp only
  congr 1; funext r
  cases r <;> rfl

theorem tail_resume (src : Slice Std.U8) (m) :
    (do let r ← tail src m; finish src r) = resume src m := by
  unfold tail resume
  rw [Std.bind_assoc]
  congr 1; funext x
  obtain ⟨r, outer⟩ := x
  cases r with
  | Err e => simp [finish]
  | Ok p =>
    obtain ⟨o, i⟩ := p
    simp only [Std.uncurry_apply_pair]
    by_cases h1 : o = TOP
    · simp [h1, finish]
    · by_cases h2 : o = 0x7B#u8
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, Std.bind_assoc]
        congr 1; funext r
        cases r <;> simp [finish]
      · simp [h1, h2, finish]

theorem massert_true {p : Prop} [Decidable p] (h : p) : massert p = ok () := by
  simp [massert, h]

/-- One step of `value_end`, where the whitespace ends at `j` and the machine has room there. -/
theorem value_step {src i j o outer fs b r} (fits : Fits src) (hst : Stack o outer fs)
    (hroom : fs.length ≤ i.val) (hj : blank_end src i = ok j) (hle : i.val ≤ j.val)
    (hr : rest src j = b :: r) :
    (Opens b → ∃ k outer', j + 1#usize = ok k ∧ Stack b outer' (b :: fs) ∧
      value_end_loop src i o outer = resume src (next_value_loop src k b true outer')) ∧
    (¬ Opens b → value_end_loop src i o outer = (do
      let r ← scalar_end src j b
      match r with
      | .Err e => ok (.Err e)
      | .Ok k => resume src (next_value_loop src k o false outer))) := by
  have hmass : o = TOP ∨ outer.val.length < j.val := by
    rcases hst with ⟨rfl, _⟩ | ⟨_, rfl, _⟩
    · exact .inl rfl
    · right; simp at hroom; omega
  constructor
  · intro hb
    obtain ⟨k, hk, _, _⟩ := advance_one fits hr
    obtain ⟨outer', hpush, hst'⟩ : ∃ outer', (if o != TOP then alloc.vec.Vec.push outer o
        else ok outer) = ok outer' ∧ Stack b outer' (b :: fs) := by
      rcases hst with ⟨rfl, h1, rfl⟩ | ⟨ho, rfl, hall⟩
      · exact ⟨outer, by simp, .inr ⟨hb, by simp [h1], by simp [h1]⟩⟩
      · have hne : (o != TOP) = true := by simpa using opens_ne_top ho
        have hl : outer.val.length < Usize.max := by
          have := lt_of_rest hr
          simp at hroom; unfold Fits at fits; omega
        obtain ⟨outer', hp, hv⟩ := ok_of_spec (alloc.vec.Vec.push_spec outer o hl)
        refine ⟨outer', by simp only [hne, ite_true, hp], .inr ⟨hb, by simp [hv], ?_⟩⟩
        intro x hx
        rw [hv] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hall x hx
        · simp at hx; exact hx ▸ ho
    refine ⟨k, outer', hk, hst', ?_⟩
    have body : value_end_loop.body src i o outer =
        tail src (next_value_loop src k b true outer') := by
      unfold value_end_loop.body
      simp only [hj, bind_ok, get_eq, hr, List.head?_cons]
      refine Eq.trans (congrArg (fun m => Std.bind m _) (opens_true hb)) ?_
      simp only [Std.bind_ok]
      rw [massert_true (by
        rcases hmass with rfl | h
        · simp
        · have h : alloc.vec.Vec.len outer < j := by scalar_tac
          simp only [h]; simp)]
      simp only [bind_ok, ite_true, hpush, hk]
      unfold tail
      congr 1; funext x
      obtain ⟨r, outer⟩ := x
      cases r with
      | Err e => simp [branch_err, residual_err]
      | Ok p =>
        obtain ⟨o, i⟩ := p
        simp only [branch_ok, bind_ok, Std.uncurry_apply_pair]
        split
        · rfl
        · split
          · congr 1; funext r; cases r <;> simp [branch_ok, branch_err, residual_err]
          · rfl
    rw [value_loop_eq, body]
    exact tail_resume src _
  · intro hb
    have body : value_end_loop.body src i o outer = (do
        let r ← scalar_end src j b
        match r with
        | .Err e => ok (done (.Err e))
        | .Ok k => tail src (next_value_loop src k o false outer)) := by
      unfold value_end_loop.body
      simp only [hj, bind_ok, get_eq, hr, List.head?_cons]
      refine Eq.trans (congrArg (fun m => Std.bind m _) (opens_false hb)) ?_
      simp only [Std.bind_ok]
      rw [massert_true (by simp)]
      simp only [bind_ok, Bool.false_eq_true, ite_false]
      congr 1; funext r
      cases r with
      | Err e => simp [branch_err, residual_err]
      | Ok k =>
        simp only [branch_ok, bind_ok]
        unfold tail
        congr 1; funext x
        obtain ⟨r, outer⟩ := x
        cases r with
        | Err e => simp [branch_err, residual_err]
        | Ok p =>
          obtain ⟨o, i⟩ := p
          simp only [branch_ok, bind_ok, Std.uncurry_apply_pair]
          split
          · rfl
          · split
            · congr 1; funext r; cases r <;> simp [branch_ok, branch_err, residual_err]
            · rfl
    rw [value_loop_eq, body, Std.bind_assoc]
    congr 1; funext r
    cases r with
    | Err e => simp [finish]
    | Ok k => exact tail_resume src _

theorem value_end_blank {src i j o outer} (hj : blank_end src i = ok j)
    (hr : rest src j = []) : value_end_loop src i o outer =
      ok (.Err ⟨.EofWhileParsingValue, j, true⟩) := by
  have body : value_end_loop.body src i o outer =
      ok (done (.Err ⟨.EofWhileParsingValue, j, true⟩)) := by
    unfold value_end_loop.body
    simp [hj, get_eq, hr, peeked]
  rw [value_loop_eq, body]; simp [finish]

/-! ## Every value is read to its end -/

theorem resume_next {src o i outer} (ho : Opens o) : resume src (ok (.Ok (o, i), outer)) =
    if o = 0x7B#u8 then (do
      let r ← name_end src i
      match r with
      | .Err e => ok (.Err e)
      | .Ok j => value_end_loop src j o outer)
    else value_end_loop src i o outer := by
  unfold resume
  simp [opens_ne_top ho]

/-- The machine reads the value at `i` and is then past a value of the innermost container. -/
def Passes (src : Slice Std.U8) (m : Result (core.result.Result Std.Usize Refusal))
    (i : Std.Usize) (t r : Text) («open» : Std.U8) (outer : alloc.vec.Vec Std.U8) : Prop :=
  ∃ j, Span src i t j ∧ rest src j = r ∧ m = resume src (next_value_loop src j «open» false outer)

theorem value_head {v : Text} (h : Value v) : ∃ b t, v = b :: t ∧ ¬ isWs b ∧ b ≠ 0x5D#u8 := by
  cases h with
  | literal h => rcases h with rfl | rfl | rfl <;> exact ⟨_, _, rfl, by decide, by decide⟩
  | number h =>
    rcases h with h | ⟨u, rfl, _⟩
    · obtain ⟨b, t, rfl, hb⟩ := unsigned_head h
      refine ⟨b, t, rfl, ?_, ?_⟩
      · unfold isDigit at hb; unfold isWs; omega
      · rintro rfl; exact absurd hb (by decide)
    · exact ⟨_, _, rfl, by decide, by decide⟩
  | string h => obtain ⟨cs, rfl, _⟩ := h; exact ⟨_, _, rfl, by decide, by decide⟩
  | noElements => exact ⟨_, _, rfl, by decide, by decide⟩
  | array => exact ⟨_, _, rfl, by decide, by decide⟩
  | noMembers => exact ⟨_, _, rfl, by decide, by decide⟩
  | object => exact ⟨_, _, rfl, by decide, by decide⟩

theorem scalar_head {b t} (h : Scalar (b :: t)) : ¬ Opens b ∧ ¬ isWs b := by
  rcases h with (h | h | h) | (h | ⟨u, h, _⟩) | ⟨cs, h, _⟩
  case inr.inl.inl =>
    obtain ⟨b, t, h, hb⟩ := unsigned_head h
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    constructor
    · rintro (rfl | rfl) <;> exact absurd hb (by decide)
    · unfold isDigit at hb; unfold isWs; omega
  all_goals
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, _⟩ := h
    exact ⟨by rintro (h | h) <;> exact absurd h (by decide), by decide⟩

/-- A container's text follows a value with space, then a comma or the container's end. -/
def Follows (o : Std.U8) (r : Text) : Prop :=
  ∃ u c r', r = u ++ c :: r' ∧ Ws u ∧ (c = 0x2C#u8 ∨ c = closer o)

theorem Follows.stopped {o u r} (ho : Opens o) (hu : Ws u) (h : Follows o r) :
    Stopped continues (u ++ r) := by
  obtain ⟨w, c, r', rfl, hw, hc⟩ := h
  have hws : ∀ b, isWs b → ¬ continues b := by
    intro b hb hcon
    rcases hcon with h | rfl | rfl | rfl
    · unfold isWs at hb; unfold isDigit at h; omega
    all_goals exact absurd hb (by decide)
  have hcc : ¬ continues c := by
    unfold continues isMark
    rcases hc with rfl | rfl
    · decide
    · rcases ho with rfl | rfl <;> decide
  cases u with
  | cons b u => exact .cons (hws b (hu b (by simp)))
  | nil =>
    cases w with
    | cons b w => exact .cons (hws b (hw b (by simp)))
    | nil => exact .cons hcc

/-- The space after a value makes no difference to `next_value`. -/
theorem Passes.blank {src m i t u r o outer} (fits : Fits src) (ho : Opens o) (hu : Ws u)
    (h : Passes src m i t (u ++ r) o outer) (hr : ¬ ∃ b r', r = b :: r' ∧ isWs b) :
    Passes src m i (t ++ u) r o outer := by
  obtain ⟨j, hs, hrj, rfl⟩ := h
  obtain ⟨k, hk, hs', hrk⟩ := blank_complete fits u j hrj hu (by
    intro b hb hw; cases r with
    | nil => simp at hb
    | cons c r => simp at hb; exact hr ⟨c, r, rfl, hb ▸ hw⟩)
  exact ⟨k, hs.trans hs', hrk, by rw [next_skip fits ho hs' hu]⟩

theorem sep_not_ws {o c} (ho : Opens o) (hc : c = 0x2C#u8 ∨ c = closer o) : ¬ isWs c := by
  rcases hc with rfl | rfl
  · decide
  · exact closer_not_ws ho

theorem vl_skip {src i w j o outer} (fits : Fits src) (hs : Span src i w j) (hw : Ws w)
    (hi : j.val ≤ src.val.length) {fs} (hst : Stack o outer fs) (hroom : fs.length ≤ i.val) :
    value_end_loop src i o outer = value_end_loop src j o outer := by
  obtain ⟨_, k, hk, hs', _⟩ := blank_total fits j
  have hk' := (blank_skip fits hs hw).trans hk
  have h1 := hs.2; have h2 := hs'.2
  cases hr : rest src k with
  | nil => rw [value_end_blank hk' hr, value_end_blank hk hr]
  | cons b r =>
    obtain ⟨o1, n1⟩ := value_step fits hst hroom hk' (by omega) hr
    obtain ⟨o2, n2⟩ := value_step fits hst (by omega) hk (by omega) hr
    by_cases hb : Opens b
    · obtain ⟨k1, outer1, e1, st1, h1⟩ := o1 hb
      obtain ⟨k2, outer2, e2, st2, h2⟩ := o2 hb
      rw [e1] at e2
      obtain rfl : k1 = k2 := by simpa using e2
      obtain ⟨_, _, e3, _⟩ := st1.open_eq
      obtain ⟨_, _, e4, _⟩ := st2.open_eq
      have : outer1 = outer2 := alloc.vec.Vec.ext _ _ (List.reverse_injective (e3.symm.trans e4))
      rw [h1, h2, this]
    · rw [n1 hb, n2 hb]

theorem name_skip {src i w j} (fits : Fits src) (hs : Span src i w j) (hw : Ws w) :
    name_end src i = name_end src j := by
  unfold name_end; rw [blank_skip fits hs hw]

/-- A name's scan, then the value after it. -/
def member (src : Slice Std.U8) (i : Std.Usize) (outer : alloc.vec.Vec Std.U8) :
    Result (core.result.Result Std.Usize Refusal) := do
  let r ← name_end src i
  match r with
  | .Err e => ok (.Err e)
  | .Ok j => value_end_loop src j 0x7B#u8 outer

theorem Stack.unique {o o' outer outer' fs} (h : Stack o outer fs) (g : Stack o' outer' fs) :
    o = o' ∧ outer = outer' := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rcases g with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
  · exact ⟨h1.trans g1.symm, alloc.vec.Vec.ext _ _ (h2.trans g2.symm)⟩
  · rw [h3] at g2; simp at g2
  · rw [g3] at h2; simp at h2
  · rw [h2] at g2
    simp only [List.cons.injEq] at g2
    exact ⟨g2.1, alloc.vec.Vec.ext _ _ (List.reverse_injective g2.2)⟩

/-- What the machine does where a container's next item starts. -/
def item (src : Slice Std.U8) (o : Std.U8) (i : Std.Usize) (outer : alloc.vec.Vec Std.U8) :
    Result (core.result.Result Std.Usize Refusal) :=
  if o = 0x7B#u8 then member src i outer else value_end_loop src i o outer

theorem resume_item {src o i outer} (ho : Opens o) :
    resume src (ok (.Ok (o, i), outer)) = item src o i outer := by
  rw [resume_next ho]; unfold item
  split
  · rename_i h; subst h; rfl
  · rfl

/-- The machine goes past a container's first octet. -/
theorem open_step {src i w b r o outer fs} (fits : Fits src) (hst : Stack o outer fs)
    (hroom : fs.length ≤ i.val) (h : rest src i = w ++ b :: r) (hw : Ws w) (hb : Opens b) :
    ∃ k outer', Span src i (w ++ [b]) k ∧ rest src k = r ∧ Stack b outer' (b :: fs) ∧
      value_end_loop src i o outer = resume src (next_value_loop src k b true outer') := by
  obtain ⟨j, hj, hs, hrj⟩ := blank_complete fits w i h hw
    (.cons (by rcases hb with rfl | rfl <;> decide))
  obtain ⟨k, hk, hs1, hrk⟩ := advance_one fits hrj
  obtain ⟨k', outer', hk', hst', he⟩ :=
    (value_step fits hst hroom hj (by have := hs.2; omega) hrj).1 hb
  rw [hk] at hk'
  obtain rfl : k = k' := by simpa using hk'
  exact ⟨k, outer', hs.trans hs1, hrk, hst', he⟩

/-- A container that isn't empty goes on to its first item. -/
theorem first_step {src k w c r b outer fs} (fits : Fits src) (hst : Stack b outer (b :: fs))
    (hroom : fs.length < k.val) (h : rest src k = w ++ c :: r) (hw : Ws w) (hc : ¬ isWs c)
    (hne : c ≠ closer b) :
    resume src (next_value_loop src k b true outer) = item src b k outer := by
  obtain ⟨j, hj, hs, hrj⟩ := blank_complete fits w k h hw (.cons hc)
  have hb := hst.open_eq.2.1
  have hle : j.val ≤ src.val.length := (lt_of_rest hrj).le
  have e : next_value_loop src k b true outer = ok (.Ok (b, j), outer) := by
    rw [next_step hb hj, hrj]; simp [hne]
  rw [e, resume_item hb]
  unfold item member
  rw [name_skip fits hs hw, vl_skip fits hs hw hle hst (by simpa using hroom)]

/-- A comma goes on to the next item. -/
theorem comma_step {src j r o outer} (fits : Fits src) (ho : Opens o)
    (h : rest src j = 0x2C#u8 :: r) : ∃ k, Span src j [0x2C#u8] k ∧ rest src k = r ∧
      resume src (next_value_loop src j o false outer) = item src o k outer := by
  obtain ⟨j', hj, hs, _⟩ := blank_complete fits [] j h (by intro b hb; simp at hb)
    (.cons (by decide))
  obtain rfl := hs.unique .nil
  obtain ⟨k, hk, hs1, hrk⟩ := advance_one fits h
  refine ⟨k, hs1, hrk, ?_⟩
  have hne : (0x2C#u8 : Std.U8) ≠ closer o := by rcases ho with rfl | rfl <;> decide
  have e : next_value_loop src j' o false outer = ok (.Ok (o, k), outer) := by
    rw [next_step ho hj, h]; simp [hne, hk]
  rw [e, resume_item ho]

/-- A container's last octet goes back to the container around it. -/
theorem close_step {src j w r b o first outer outer' fs} (fits : Fits src)
    (hst' : Stack b outer' (b :: fs)) (hst : Stack o outer fs)
    (h : rest src j = w ++ closer b :: r) (hw : Ws w) :
    ∃ k, Span src j (w ++ [closer b]) k ∧ rest src k = r ∧
      next_value_loop src j b first outer' = next_value_loop src k o false outer := by
  obtain ⟨k, o1, outer1, hs, hr, hst1, e⟩ := next_close (first := first) fits hst' h hw
  obtain ⟨rfl, rfl⟩ := hst1.unique hst
  exact ⟨k, hs, hr, e⟩

theorem elements_head {e} (h : Elements e) :
    ∃ w c t, e = w ++ c :: t ∧ Ws w ∧ ¬ isWs c ∧ c ≠ 0x5D#u8 := by
  refine Elements.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun e _ => ∃ w c t, e = w ++ c :: t ∧ Ws w ∧ ¬ isWs c ∧ c ≠ 0x5D#u8)
    (motive_3 := fun _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  case refine_8 =>
    intro w v u hw hv hu _
    obtain ⟨c, t, rfl, h1, h2⟩ := value_head hv
    exact ⟨w, c, t ++ u, by simp, hw, h1, h2⟩
  case refine_9 =>
    intro t w v u _ _ _ _ ih _
    obtain ⟨w', c, t', rfl, h⟩ := ih
    exact ⟨w', c, t' ++ _, by simp; rfl, h⟩
  all_goals intros; trivial

theorem members_head {e} (h : Members e) : ∃ w t, e = w ++ 0x22#u8 :: t ∧ Ws w := by
  refine Members.rec (motive_1 := fun _ _ => True) (motive_2 := fun _ _ => True)
    (motive_3 := fun e _ => ∃ w t, e = w ++ 0x22#u8 :: t ∧ Ws w)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  case refine_10 =>
    intro n w v u hn _ _ _ _
    obtain ⟨w', s, u', rfl, hw', ⟨cs, rfl, _⟩, _⟩ := hn
    exact ⟨w', _, by simp; rfl, hw'⟩
  case refine_11 =>
    intro t n w v u _ _ _ _ _ ih _
    obtain ⟨w', t', rfl, h⟩ := ih
    exact ⟨w', t' ++ _, by simp; rfl, h⟩
  all_goals intros; trivial

theorem Passes.blank' {src m i t u c r o outer} (fits : Fits src) (ho : Opens o) (hu : Ws u)
    (hc : ¬ isWs c) (h : Passes src m i t (u ++ c :: r) o outer) :
    Passes src m i (t ++ u) (c :: r) o outer :=
  h.blank fits ho hu (by rintro ⟨b, r', he, hb⟩; simp only [List.cons.injEq] at he; exact hc (he.1 ▸ hb))

theorem scalar_passes {src : Slice Std.U8} {w t i o outer fs r} (fits : Fits src) (ht : Scalar t)
    (hne : t ≠ []) (hw : Ws w) (h : rest src i = w ++ (t ++ r)) (stop : Stopped continues r)
    (hst : Stack o outer fs) (hroom : fs.length ≤ i.val) :
    Passes src (value_end_loop src i o outer) i (w ++ t) r o outer := by
  obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨hb, hws⟩ := scalar_head ht
  obtain ⟨j, hj, hs, hrj⟩ := blank_complete fits w i h hw (.cons hws)
  obtain ⟨k, hk, hs1, hrk⟩ := scalar_complete fits hrj ht stop
  refine ⟨k, hs.trans hs1, hrk, ?_⟩
  rw [(value_step fits hst hroom hj (by have := hs.2; omega) hrj).2 hb, hk]
  simp only [bind_ok]

/-- A container's items, then its last octet. -/
theorem container_passes {src : Slice Std.U8} {w e i o b outer fs r} (fits : Fits src)
    (hb : Opens b) (hw : Ws w) (h : rest src i = w ++ (b :: (e ++ [closer b]) ++ r))
    (hst : Stack o outer fs) (hroom : fs.length ≤ i.val)
    (head : ∃ w' c t, e = w' ++ c :: t ∧ Ws w' ∧ ¬ isWs c ∧ c ≠ closer b)
    (items : ∀ {k outer'}, rest src k = e ++ closer b :: r → Stack b outer' (b :: fs) →
      fs.length < k.val → Passes src (item src b k outer') k e (closer b :: r) b outer') :
    Passes src (value_end_loop src i o outer) i (w ++ b :: (e ++ [closer b])) r o outer := by
  have h : rest src i = w ++ b :: (e ++ closer b :: r) := by rw [h]; simp
  obtain ⟨k, outer', hs, hrk, hst', he⟩ := open_step fits hst hroom h hw hb
  have hk : fs.length < k.val := by have := hs.2; simp at this; omega
  obtain ⟨w', c, t, rfl, hw', hc, hne⟩ := head
  obtain ⟨j, hs1, hrj, hm⟩ := items hrk hst' hk
  obtain ⟨l, hs2, hrl, hn⟩ := close_step (first := false) (w := []) fits hst' hst hrj
    (by intro b hb; simp at hb)
  refine ⟨l, ?_, hrl, ?_⟩
  · simpa using hs.trans (hs1.trans hs2)
  · rw [he, first_step fits hst' hk (by rw [hrk]; simp; rfl) hw' hc hne, hm, hn]

theorem empty_passes {src : Slice Std.U8} {w u i o b outer fs r} (fits : Fits src)
    (hb : Opens b) (hw : Ws w) (hu : Ws u) (h : rest src i = w ++ (b :: (u ++ [closer b]) ++ r))
    (hst : Stack o outer fs) (hroom : fs.length ≤ i.val) :
    Passes src (value_end_loop src i o outer) i (w ++ b :: (u ++ [closer b])) r o outer := by
  have h : rest src i = w ++ b :: (u ++ closer b :: r) := by rw [h]; simp
  obtain ⟨k, outer', hs, hrk, hst', he⟩ := open_step fits hst hroom h hw hb
  obtain ⟨l, hs2, hrl, hn⟩ := close_step (first := true) fits hst' hst hrk hu
  refine ⟨l, ?_, hrl, by rw [he, hn]⟩
  simpa using hs.trans hs2

/-- The machine reads every value, after any space and in any containers, to its end. -/
theorem passes_value {v} (h : Value v) : ∀ {src : Slice Std.U8} {w i o outer fs r}, Fits src →
    Ws w → rest src i = w ++ (v ++ r) → Stopped continues r → Stack o outer fs →
      fs.length ≤ i.val → Passes src (value_end_loop src i o outer) i (w ++ v) r o outer := by
  have arr : Opens 0x5B#u8 := .inl rfl
  have obj : Opens 0x7B#u8 := .inr rfl
  intro src w i o outer fs r
  refine Value.rec
    (motive_1 := fun v _ => ∀ {src : Slice Std.U8} {w i o outer fs r}, Fits src → Ws w →
      rest src i = w ++ (v ++ r) → Stopped continues r → Stack o outer fs →
        fs.length ≤ i.val → Passes src (value_end_loop src i o outer) i (w ++ v) r o outer)
    (motive_2 := fun e _ => ∀ {src : Slice Std.U8} {i outer fs c r}, Fits src →
      rest src i = e ++ c :: r → (c = 0x2C#u8 ∨ c = closer 0x5B#u8) →
        Stack 0x5B#u8 outer (0x5B#u8 :: fs) → fs.length < i.val →
          Passes src (item src 0x5B#u8 i outer) i e (c :: r) 0x5B#u8 outer)
    (motive_3 := fun m _ => ∀ {src : Slice Std.U8} {i outer fs c r}, Fits src →
      rest src i = m ++ c :: r → (c = 0x2C#u8 ∨ c = closer 0x7B#u8) →
        Stack 0x7B#u8 outer (0x7B#u8 :: fs) → fs.length < i.val →
          Passes src (item src 0x7B#u8 i outer) i m (c :: r) 0x7B#u8 outer)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro t ht src w i o outer fs r fits hw h stop hst hroom
    exact scalar_passes fits (.inl ht) (by rcases ht with rfl | rfl | rfl <;> simp) hw h stop hst hroom
  · intro t ht src w i o outer fs r fits hw h stop hst hroom
    refine scalar_passes fits (.inr (.inl ht)) ?_ hw h stop hst hroom
    obtain ⟨b, t, rfl, _⟩ := value_head (.number ht); simp
  · intro t ht src w i o outer fs r fits hw h stop hst hroom
    exact scalar_passes fits (.inr (.inr ht)) (by obtain ⟨_, rfl, _⟩ := ht; simp) hw h stop hst hroom
  · intro u hu src w i o outer fs r fits hw h _ hst hroom
    exact empty_passes fits arr hw hu h hst hroom
  · intro e he ih src w i o outer fs r fits hw h _ hst hroom
    exact container_passes fits arr hw h hst hroom (elements_head he)
      fun hk hst' hr => ih fits hk (.inr rfl) hst' hr
  · intro u hu src w i o outer fs r fits hw h _ hst hroom
    exact empty_passes fits obj hw hu h hst hroom
  · intro e he ih src w i o outer fs r fits hw h _ hst hroom
    refine container_passes fits obj hw h hst hroom ?_
      fun hk hst' hr => ih fits hk (.inr rfl) hst' hr
    obtain ⟨w', t, he, hw'⟩ := members_head he
    exact ⟨w', _, t, he, hw', by decide, by decide⟩
  · intro w v u hw _ hu ih src i outer fs c r fits h hc hst hroom
    have := ih (r := u ++ c :: r) fits hw (by rw [h]; simp)
      (Follows.stopped arr hu ⟨[], c, r, rfl, by intro b hb; simp at hb, hc⟩) hst (by simpa using hroom)
    have := this.blank' fits arr hu (sep_not_ws arr hc)
    rw [List.append_assoc] at this
    exact this
  · intro t w v u _ hw _ hu ih1 ih2 src i outer fs c r fits h hc hst hroom
    obtain ⟨j, hs, hrj, hm⟩ := ih1 (c := 0x2C#u8) (r := w ++ (v ++ u) ++ c :: r) fits
      (by rw [h]; simp) (.inl rfl) hst hroom
    obtain ⟨k, hs1, hrk, hm1⟩ := comma_step (outer := outer) fits arr hrj
    have := ih2 (r := u ++ c :: r) fits hw (by rw [hrk]; simp)
      (Follows.stopped arr hu ⟨[], c, r, rfl, by intro b hb; simp at hb, hc⟩) hst
      (by have := hs.2; have := hs1.2; simp; omega)
    obtain ⟨l, hs2, hrl, hm2⟩ := this.blank' fits arr hu (sep_not_ws arr hc)
    refine ⟨l, by simpa using hs.trans (hs1.trans hs2), hrl, ?_⟩
    rw [hm, hm1]; exact hm2
  · intro n w v u hn hw _ hu ih src i outer fs c r fits h hc hst hroom
    obtain ⟨j, hj, hs, hrj⟩ := name_complete (r := w ++ (v ++ (u ++ c :: r))) fits
      (by rw [h]; simp) hn
    have := ih (r := u ++ c :: r) fits hw hrj
      (Follows.stopped obj hu ⟨[], c, r, rfl, by intro b hb; simp at hb, hc⟩) hst
      (by have := hs.2; simp; omega)
    obtain ⟨l, hs2, hrl, hm2⟩ := this.blank' fits obj hu (sep_not_ws obj hc)
    refine ⟨l, by simpa using hs.trans hs2, hrl, ?_⟩
    rw [← hm2]; simp [item, member, hj]
  · intro t n w v u _ hn hw _ hu ih1 ih2 src i outer fs c r fits h hc hst hroom
    obtain ⟨j, hs, hrj, hm⟩ := ih1 (c := 0x2C#u8) (r := n ++ (w ++ (v ++ u)) ++ c :: r) fits
      (by rw [h]; simp) (.inl rfl) hst hroom
    obtain ⟨k, hs1, hrk, hm1⟩ := comma_step (outer := outer) fits obj hrj
    obtain ⟨j', hj', hs', hrj'⟩ := name_complete (r := w ++ (v ++ (u ++ c :: r))) fits
      (by rw [hrk]; simp) hn
    have := ih2 (r := u ++ c :: r) fits hw hrj'
      (Follows.stopped obj hu ⟨[], c, r, rfl, by intro b hb; simp at hb, hc⟩) hst
      (by have := hs.2; have := hs1.2; have := hs'.2; simp; omega)
    obtain ⟨l, hs2, hrl, hm2⟩ := this.blank' fits obj hu (sep_not_ws obj hc)
    refine ⟨l, by simpa using hs.trans (hs1.trans (hs'.trans hs2)), hrl, ?_⟩
    rw [hm, hm1, ← hm2]; simp [item, member, hj']

theorem next_top {src i first outer} :
    next_value_loop src i TOP first outer = ok (.Ok (TOP, i), outer) := by
  unfold next_value_loop; rw [loop_unfold]
  unfold next_value_loop.body
  simp

theorem stack_top : Stack TOP (alloc.vec.Vec.new Std.U8) [] := .inl ⟨rfl, rfl, rfl⟩

/-- `value_end` reads every RFC 8259 value, at any depth, and stops right after it. -/
theorem value_complete {src i w v r} (fits : Fits src) (h : rest src i = w ++ (v ++ r)) (hw : Ws w)
    (hv : Value v) (stop : Stopped continues r) : ReadsTo (value_end src i) src i (w ++ v) r := by
  obtain ⟨j, hs, hr, hm⟩ := passes_value hv fits hw h stop stack_top (by simp)
  refine ⟨j, ?_, hs, hr⟩
  unfold value_end
  rw [hm, next_top]; simp [resume]

/-! ## Nothing else is read -/

/-- The text after a value that ends the containers `fs` around it, innermost first. -/
inductive Closes : List Std.U8 → Text → Prop
  | top : Closes [] []
  | close {o fs w t} : Opens o → Ws w → Closes fs t → Closes (o :: fs) (w ++ closer o :: t)
  | element {fs w w' v t} : Ws w → Ws w' → Value v → Closes (0x5B#u8 :: fs) t →
      Closes (0x5B#u8 :: fs) (w ++ 0x2C#u8 :: (w' ++ (v ++ t)))
  | member {fs w n w' v t} : Ws w → Name n → Ws w' → Value v → Closes (0x7B#u8 :: fs) t →
      Closes (0x7B#u8 :: fs) (w ++ 0x2C#u8 :: (n ++ (w' ++ (v ++ t))))

/-- The text of an item of the container `o`, then what ends the containers. -/
def Item (o : Std.U8) (fs : List Std.U8) (t : Text) : Prop :=
  if o = 0x7B#u8 then ∃ n w v u, t = n ++ (w ++ (v ++ u)) ∧ Name n ∧ Ws w ∧ Value v ∧ Closes fs u
  else ∃ w v u, t = w ++ (v ++ u) ∧ Ws w ∧ Value v ∧ Closes fs u

theorem Closes.comma {o fs w t} (ho : Opens o) (hw : Ws w) (h : Item o (o :: fs) t) :
    Closes (o :: fs) (w ++ 0x2C#u8 :: t) := by
  unfold Item at h
  rcases ho with rfl | rfl
  · rw [ite_eq_right (by decide)] at h
    obtain ⟨w', v, u, rfl, hw', hv, hu⟩ := h
    exact .element hw hw' hv hu
  · rw [ite_eq_left rfl] at h
    obtain ⟨n, w', v, u, rfl, hn, hw', hv, hu⟩ := h
    exact .member hw hn hw' hv hu

theorem Ws.append {w u} (hw : Ws w) (hu : Ws u) : Ws (w ++ u) := fun b hb =>
  (List.mem_append.mp hb).elim (hw b) (hu b)

theorem elements_space {e u} (h : Elements e) (hu : Ws u) : Elements (e ++ u) := by
  cases h with
  | one hw hv hu' => simpa using Elements.one hw hv (Ws.append hu' hu)
  | more ht hw hv hu' => simpa using Elements.more ht hw hv (Ws.append hu' hu)

theorem members_space {e u} (h : Members e) (hu : Ws u) : Members (e ++ u) := by
  cases h with
  | one hn hw hv hu' => simpa using Members.one hn hw hv (Ws.append hu' hu)
  | more ht hn hw hv hu' => simpa using Members.more ht hn hw hv (Ws.append hu' hu)

theorem closes_array {gs t} (h : Closes gs t) : ∀ {fs e}, gs = 0x5B#u8 :: fs → Elements e →
    ∃ e' t', e ++ t = e' ++ 0x5D#u8 :: t' ∧ Elements e' ∧ Closes fs t' := by
  induction h with
  | top => intro fs e h; simp at h
  | @close o fs' w t ho hw h _ =>
    intro fs e he hel
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨e ++ w, t, by simp [closer], elements_space hel hw, h⟩
  | @element fs' w w' v t hw hw' hv _ ih =>
    intro fs e he hel
    obtain ⟨e', t', h1, h2, h3⟩ := ih (e := e ++ w ++ 0x2C#u8 :: (w' ++ (v ++ []))) he
      (.more (elements_space hel hw) hw' hv (by intro b hb; simp at hb))
    exact ⟨e', t', by rw [← h1]; simp, h2, h3⟩
  | member => intro fs e h; simp at h

theorem closes_object {gs t} (h : Closes gs t) : ∀ {fs e}, gs = 0x7B#u8 :: fs → Members e →
    ∃ e' t', e ++ t = e' ++ 0x7D#u8 :: t' ∧ Members e' ∧ Closes fs t' := by
  induction h with
  | top => intro fs e h; simp at h
  | @close o fs' w t ho hw h _ =>
    intro fs e he hel
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨e ++ w, t, by simp [closer], members_space hel hw, h⟩
  | element => intro fs e h; simp at h
  | @member fs' w n w' v t hw hn hw' hv _ ih =>
    intro fs e he hel
    obtain ⟨e', t', h1, h2, h3⟩ := ih (e := e ++ w ++ 0x2C#u8 :: (n ++ (w' ++ (v ++ [])))) he
      (.more (members_space hel hw) hn hw' hv (by intro b hb; simp at hb))
    exact ⟨e', t', by rw [← h1]; simp, h2, h3⟩

/-- A container's first item and what ends it make a value and what ends those around it. -/
theorem Item.value {b fs t} (hb : Opens b) (h : Item b (b :: fs) t) :
    ∃ v t', b :: t = v ++ t' ∧ Value v ∧ Closes fs t' := by
  have nil : Ws [] := by intro b hb; simp at hb
  unfold Item at h
  rcases hb with rfl | rfl
  · rw [ite_eq_right (by decide)] at h
    obtain ⟨w, v, u, rfl, hw, hv, hu⟩ := h
    obtain ⟨e, t', h1, h2, h3⟩ := closes_array hu rfl (.one hw hv nil)
    exact ⟨_, t', by simp at h1 ⊢; exact h1, .array h2, h3⟩
  · rw [ite_eq_left rfl] at h
    obtain ⟨n, w, v, u, rfl, hn, hw, hv, hu⟩ := h
    obtain ⟨e, t', h1, h2, h3⟩ := closes_object hu rfl (.one hn hw hv nil)
    exact ⟨_, t', by simp at h1 ⊢; exact h1, .object h2, h3⟩

theorem Reads.after {src i j s} {p q : Text → Prop}
    {m : Result (core.result.Result Std.Usize Refusal)} (hm : Reads m src j p)
    (hs : Span src i s j) (hpq : ∀ t, p t → q (s ++ t)) : Reads m src i q := by
  obtain ⟨res, hres, h⟩ := hm
  refine ⟨res, hres, fun k hk => ?_⟩
  obtain ⟨t, ht, hp⟩ := h k hk
  exact ⟨s ++ t, hs.trans ht, hpq t hp⟩

/-- What the machine reads from where a value goes: a value, then what ends the containers. -/
def Ends (fs : List Std.U8) (t : Text) : Prop :=
  ∃ w v u, t = w ++ (v ++ u) ∧ Ws w ∧ Value v ∧ Closes fs u

theorem item_sound {src : Slice Std.U8} {o outer fs} {k : Std.Usize} (fits : Fits src)
    (ho : Opens o) (hk : k.val ≤ src.val.length)
    (ih : ∀ j : Std.Usize, k.val ≤ j.val → j.val ≤ src.val.length →
      Reads (value_end_loop src j o outer) src j (Ends fs)) :
    Reads (item src o k outer) src k (Item o fs) := by
  rcases ho with rfl | rfl
  · exact ih k le_rfl hk
  · show Reads (member src k outer) src k _
    obtain ⟨res, hres, h⟩ := name_sound (i := k) fits hk
    cases res with
    | Err e => exact .refused (e := e) (by simp [member, hres])
    | Ok j =>
      obtain ⟨t, hs, ht⟩ := h j rfl
      have e : member src k outer = value_end_loop src j 0x7B#u8 outer := by simp [member, hres]
      rw [e]
      refine (ih j (by have := hs.2; omega) (hs.le hk)).after hs ?_
      rintro _ ⟨w, v, u, rfl, hw, hv, hu⟩
      exact ⟨t, w, v, u, rfl, ht, hw, hv, hu⟩

theorem scalar_ne_nil {t} (h : Scalar t) : t ≠ [] := by
  rintro rfl
  have : Value [] := by
    rcases h with h | h | h
    exacts [.literal h, .number h, .string h]
  obtain ⟨_, _, h, _⟩ := value_head this
  simp at h

theorem scalar_value {t} (h : Scalar t) : Value t := by
  rcases h with h | h | h
  exacts [.literal h, .number h, .string h]

theorem empty_value {b w} (hb : Opens b) (hw : Ws w) : Value (b :: (w ++ [closer b])) := by
  rcases hb with rfl | rfl
  exacts [.noElements hw, .noMembers hw]

/-- Whatever the machine reads from a place where a value goes, or from after one, is a value with
what ends the containers around it. -/
theorem machine_sound {src : Slice Std.U8} (fits : Fits src) : ∀ (n : Nat) (i : Std.Usize) o outer fs,
    src.val.length - i.val < n → i.val ≤ src.val.length → Stack o outer fs →
      fs.length ≤ i.val →
        Reads (value_end_loop src i o outer) src i (Ends fs) ∧
        Reads (resume src (next_value_loop src i o false outer)) src i (Closes fs) := by
  intro n
  induction n with
  | zero => intro i o outer fs hn; omega
  | succ n ih =>
    intro i o outer fs hn hi hst hroom
    obtain ⟨w, j, hj, hs, hw, _⟩ := blank_total fits i
    have hjl := hs.le hi
    have hij := hs.2
    constructor
    · cases hrj : rest src j with
      | nil => exact .refused (value_end_blank hj hrj)
      | cons b r =>
      by_cases hb : Opens b
      · obtain ⟨k, outer', hs1, hrk, hst', he⟩ :=
          open_step fits hst hroom (by rw [hs.1, hrj]) hw hb
        have hkl := hs1.le hi
        have hik := hs1.2
        simp only [List.length_append, List.length_singleton] at hik
        rw [he]
        obtain ⟨w', j', hj', hs', hw', _⟩ := blank_total fits k
        cases hrj' : rest src j' with
        | nil =>
          refine .refused (e := ⟨if b = 0x5B#u8 then .EofWhileParsingList
            else .EofWhileParsingObject, j', true⟩) ?_
          rw [next_step hb hj', hrj']; simp [resume]
        | cons c r' =>
        have hc : ¬ isWs c := by
          rename_i stop; exact stop c (by simp [hrj'])
        by_cases hcl : c = closer b
        · subst hcl
          obtain ⟨l, hs2, hrl, hn2⟩ := close_step (first := true) fits hst' hst
            (by rw [hs'.1, hrj']) hw'
          have hl := hs2.2
          simp only [List.length_append, List.length_singleton] at hl
          rw [hn2]
          refine (ih l o outer fs (by have := hs2.le hkl; omega) (hs2.le hkl) hst
            (by omega)).2.after (hs1.trans hs2) ?_
          intro t ht
          exact ⟨w, _, t, by simp, hw, empty_value hb hw', ht⟩
        · rw [first_step fits hst' (by omega) (by rw [hs'.1, hrj']) hw' hc hcl]
          refine (item_sound fits hb hkl fun m hm hml =>
            (ih m b outer' (b :: fs) (by omega) hml hst' (by simp; omega)).1).after hs1 ?_
          intro t ht
          obtain ⟨v, t', he, hv, ht'⟩ := ht.value hb
          exact ⟨w, v, t', by simp [← he], hw, hv, ht'⟩
      · rw [(value_step fits hst hroom hj (by omega) hrj).2 hb]
        obtain ⟨res, hres, h⟩ := scalar_sound fits hrj
        rw [hres]
        cases res with
        | Err e => exact .refused (e := e) (by simp)
        | Ok k =>
          obtain ⟨t, hs1, ht⟩ := h k rfl
          have hk := hs1.2
          have := List.length_pos_iff.mpr (scalar_ne_nil ht)
          simp only [bind_ok]
          refine (ih k o outer fs (by have := hs1.le hjl; omega) (hs1.le hjl) hst
            (by omega)).2.after (hs.trans hs1) ?_
          exact fun u hu => ⟨w, t, u, by simp, hw, scalar_value ht, hu⟩
    · cases fs with
      | nil =>
        rw [hst.empty, next_top]
        exact ⟨.Ok i, by simp [resume], fun k hk => ⟨[], by
          simp only [core.result.Result.Ok.injEq] at hk; exact hk ▸ .nil, .top⟩⟩
      | cons f fs =>
      obtain ⟨rfl, ho, _, _⟩ := hst.open_eq
      cases hrj : rest src j with
      | nil =>
        refine .refused (e := ⟨if o = 0x5B#u8 then .EofWhileParsingList
          else .EofWhileParsingObject, j, true⟩) ?_
        rw [next_step ho hj, hrj]; simp [resume]
      | cons b r =>
      by_cases hcl : b = closer o
      · subst hcl
        obtain ⟨k, o', outer', hs1, hrk, hst', he⟩ := next_close (first := false) fits hst
          (by rw [hs.1, hrj]) hw
        have hk := hs1.2
        simp only [List.length_append, List.length_singleton] at hk
        simp only [List.length_cons] at hroom
        rw [he]
        refine (ih k o' outer' fs (by have := hs1.le hi; omega) (hs1.le hi) hst'
          (by omega)).2.after hs1 ?_
        intro t ht
        simpa using Closes.close ho hw ht
      · by_cases hcm : b = 0x2C#u8
        · subst hcm
          obtain ⟨k, hs1, hrk, he⟩ := comma_step (outer := outer) fits ho hrj
          have hk := hs1.2
          simp only [List.length_singleton] at hk
          rw [next_skip fits ho hs hw, he]
          refine (item_sound fits ho (hs1.le hjl) fun m hm hml =>
            (ih m o outer (o :: fs) (by omega) hml hst (by omega)).1).after (hs.trans hs1) ?_
          intro t ht
          simpa using Closes.comma ho hw ht
        · refine .refused (e := ⟨if o = 0x5B#u8 then .ExpectedListCommaOrEnd
            else .ExpectedObjectCommaOrEnd, j, true⟩) ?_
          rw [next_step ho hj, hrj]; simp [resume, hcl, hcm]

/-- `value_end` always answers, and everything it reads is an RFC 8259 value after any space. -/
theorem value_sound {src i} (fits : Fits src) (hi : i.val ≤ src.val.length) :
    Reads (value_end src i) src i (fun t => ∃ w v, t = w ++ v ∧ Ws w ∧ Value v) := by
  obtain ⟨res, hres, h⟩ :=
    (machine_sound fits _ i _ _ _ (Nat.lt_succ_self _) hi stack_top (by simp)).1
  refine ⟨res, hres, fun k hk => ?_⟩
  obtain ⟨t, hs, w, v, u, rfl, hw, hv, hu⟩ := h k hk
  cases hu
  exact ⟨_, hs, w, v, by simp, hw, hv⟩

/-- Whether a whole text is JSON: `value_end`, then only space. -/
theorem text_iff {src : Slice Std.U8} (fits : Fits src) :
    JsonText src.val ↔ ∃ j, value_end src 0#usize = ok (.Ok j) ∧ Ws (rest src j) := by
  have h0 : rest src 0#usize = src.val := by simp [rest]
  constructor
  · rintro ⟨w, v, u, h, hw, hv, hu⟩
    obtain ⟨j, hj, _, hr⟩ := value_complete fits (h0.trans h) hw hv (by
      intro b hb hcon
      have hb := hu b (List.mem_of_mem_head? hb)
      rcases hcon with h | rfl | rfl | rfl
      · unfold isWs at hb; unfold isDigit at h; omega
      all_goals exact absurd hb (by decide))
    exact ⟨j, hj, hr ▸ hu⟩
  · rintro ⟨j, hj, hu⟩
    obtain ⟨res, hres, h⟩ := value_sound (i := 0#usize) fits (by simp)
    rw [hj] at hres
    obtain ⟨t, hs, w, v, rfl, hw, hv⟩ := h j (by simpa using hres.symm)
    exact ⟨w, v, rest src j, by rw [← h0, hs.1]; simp, hw, hv, hu⟩

end json.scan
