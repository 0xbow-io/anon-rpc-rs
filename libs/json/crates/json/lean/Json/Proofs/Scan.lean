/-
The scans that need no stack: `src/scan.rs`'s whitespace, numbers and literals, proved on the
extracted code to find exactly what RFC 8259 writes.

Each function has two theorems. `*_complete` says that a text of the grammar is read to its end, and
`*_sound` that the function never fails and that what it reads is a text of the grammar.
-/
module
public import Aeneas
public import Json.Funs
public import Json.Proofs.Grammar
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.scan
open rfc8259

/-- What a scan needs of its text: no offset past its end overflows. A Rust slice holds at most
`isize::MAX` octets, which leaves far more room. -/
def Fits (src : Slice Std.U8) : Prop := src.val.length + 8 ≤ Usize.max

/-- The text from `i` on. -/
def rest (src : Slice Std.U8) (i : Std.Usize) : Text := src.val.drop i.val

/-- `t` is the text between `i` and `j`. -/
def Span (src : Slice Std.U8) (i : Std.Usize) (t : Text) (j : Std.Usize) : Prop :=
  rest src i = t ++ rest src j ∧ j.val = i.val + t.length

theorem Span.nil {src i} : Span src i [] i := ⟨rfl, rfl⟩

theorem Span.trans {src i j k s t} (h : Span src i s j) (g : Span src j t k) :
    Span src i (s ++ t) k :=
  ⟨by rw [h.1, g.1, List.append_assoc], by rw [g.2, h.2, List.length_append]; omega⟩

theorem get_eq (src : Slice Std.U8) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) src i =
      ok (rest src i).head? := by
  simp [core.slice.Slice.get, core.slice.index.Usize.get, rest]

theorem ok_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) :
    ∃ x, m = ok x ∧ p x := by
  cases m with
  | ret v => exact ⟨v, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

/-- The position after `t`, for an offset the code adds. -/
theorem advance {src i t r} (n : Std.Usize) (fits : Fits src) (h : rest src i = t ++ r)
    (hn : n.val = t.length) (ht : t ≠ []) : ∃ j, i + n = ok j ∧ Span src i t j ∧ rest src j = r := by
  have hl : src.val.length - i.val = t.length + r.length := by
    have := congrArg List.length h; simpa [rest] using this
  have hp : 0 < t.length := List.length_pos_iff.mpr ht
  have hb : i.val + n.val ≤ Usize.max := by unfold Fits at fits; omega
  obtain ⟨j, hj, hv⟩ := ok_of_spec (Usize.add_spec hb)
  have hr : rest src j = r := by
    have : src.val.drop (i.val + t.length) = r := by
      rw [← List.drop_drop]; show (rest src i).drop _ = r; rw [h]; simp
    simpa [rest, hv, hn] using this
  exact ⟨j, hj, ⟨by rw [hr, h], by omega⟩, hr⟩

theorem advance_one {src i b r} (fits : Fits src) (h : rest src i = b :: r) :
    ∃ j, i + 1#usize = ok j ∧ Span src i [b] j ∧ rest src j = r :=
  advance (t := [b]) 1#usize fits h rfl (by simp)

theorem Span.unique {src i j k t} (h : Span src i t j) (g : Span src i t k) : j = k :=
  UScalar.eq_of_val_eq (by rw [h.2, g.2])

theorem loop_unfold {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    loop body x = (do
      let r ← body x
      match r with
      | cont y => loop body y
      | done y => ok y) := by
  rw [loop.eq_def]; rfl

/-- An octet's literal as the one form that a `match` on literals reduces on. -/
theorem oct (n : Nat) (h) : U8.ofNat n h = (UScalar.mk (BitVec.ofNat 8 n) : Std.U8) := by
  have h' : n < 256 := by scalar_tac
  apply UScalar.eq_of_val_eq
  rw [show (U8.ofNat n h).val = n from UScalar.ofNatCore_val_eq ..]
  show n = (BitVec.ofNat 8 n).toNat
  simp; omega

/-! ## Whitespace and digits -/

/-- Why a scan stops: the text ends, or its next octet isn't one the scan takes. -/
def Stopped (p : Std.U8 → Prop) (t : Text) : Prop := ∀ b ∈ t.head?, ¬ p b

theorem split (p : Std.U8 → Prop) (t : Text) :
    ∃ s r, t = s ++ r ∧ (∀ b ∈ s, p b) ∧ Stopped p r := by
  classical
  refine ⟨t.takeWhile (fun b => decide (p b)), t.dropWhile (fun b => decide (p b)),
    (List.takeWhile_append_dropWhile).symm, fun b hb => ?_, fun b hb => ?_⟩
  · simpa using (List.all_eq_true.mp List.all_takeWhile) b hb
  · have := List.head?_dropWhile_not (fun b => decide (p b)) t
    rw [Option.mem_def] at hb; simpa [hb] using this

theorem Stopped.nil {p} : Stopped p [] := by simp [Stopped]

theorem blank_body {src i} : blank_end_loop.body src i = (match (rest src i).head? with
    | none => ok (done i)
    | some b => if isWs b then (do let j ← i + 1#usize; ok (cont j)) else ok (done i)) := by
  unfold blank_end_loop.body
  rw [get_eq]
  cases (rest src i).head? with
  | none => simp
  | some b =>
    simp only [bind_ok]
    split
    · rw [ite_eq_left (show isWs _ from .inl rfl)]; simp
    · rw [ite_eq_left (show isWs _ from .inr (.inr (.inl rfl)))]; simp
    · rw [ite_eq_left (show isWs _ from .inr (.inl rfl))]; simp
    · rw [ite_eq_left (show isWs _ from .inr (.inr (.inr rfl)))]; simp
    · rename_i h1 h2 h3 h4
      have h : ¬ isWs b := by
        rintro (h | h | h | h)
        · exact h1 (UScalar.eq_of_val_eq h)
        · exact h3 (UScalar.eq_of_val_eq h)
        · exact h2 (UScalar.eq_of_val_eq h)
        · exact h4 (UScalar.eq_of_val_eq h)
      rw [ite_eq_right h]; simp

theorem blank_complete {src} (fits : Fits src) : ∀ (w : Text) (i : Std.Usize) {r},
    rest src i = w ++ r → Ws w → Stopped isWs r →
      ∃ j, blank_end src i = ok j ∧ Span src i w j ∧ rest src j = r := by
  intro w
  induction w with
  | nil =>
    intro i r h _ stop
    refine ⟨i, ?_, Span.nil, h⟩
    unfold blank_end blank_end_loop
    rw [loop_unfold, blank_body, h]
    cases r with
    | nil => simp
    | cons b r => simp [stop b (by simp)]
  | cons b w ih =>
    intro i r h hw stop
    rw [List.cons_append] at h
    obtain ⟨j, hj, hs, hr⟩ := advance_one fits h
    obtain ⟨k, hk, ht, hr'⟩ := ih j hr (fun x hx => hw x (by simp [hx])) stop
    refine ⟨k, ?_, hs.trans ht, hr'⟩
    unfold blank_end blank_end_loop at hk ⊢
    rw [loop_unfold, blank_body, h]
    simp [hw b (by simp), hj, hk]

/-- The whitespace at `i`, all of it. -/
theorem blank_total {src} (fits : Fits src) (i : Std.Usize) :
    ∃ w j, blank_end src i = ok j ∧ Span src i w j ∧ Ws w ∧ Stopped isWs (rest src j) := by
  obtain ⟨w, r, h, hw, hr⟩ := split isWs (rest src i)
  obtain ⟨j, hj, hs, hr'⟩ := blank_complete fits w i h hw hr
  exact ⟨w, j, hj, hs, hw, by rw [hr']; exact hr⟩

theorem digits_body {src i} : digits_end_loop.body src i = (match (rest src i).head? with
    | none => ok (done i)
    | some b => if isDigit b then (do let j ← i + 1#usize; ok (cont j)) else ok (done i)) := by
  unfold digits_end_loop.body
  rw [get_eq]
  cases (rest src i).head? with
  | none => simp
  | some b => simp [core.num.U8.is_ascii_digit, isDigit]

theorem digits_complete {src} (fits : Fits src) : ∀ (w : Text) (i : Std.Usize) {r},
    rest src i = w ++ r → Digits w → Stopped isDigit r →
      ∃ j, digits_end src i = ok j ∧ Span src i w j ∧ rest src j = r := by
  intro w
  induction w with
  | nil =>
    intro i r h _ stop
    refine ⟨i, ?_, Span.nil, h⟩
    unfold digits_end digits_end_loop
    rw [loop_unfold, digits_body, h]
    cases r with
    | nil => simp
    | cons b r => simp [stop b (by simp)]
  | cons b w ih =>
    intro i r h hw stop
    rw [List.cons_append] at h
    obtain ⟨j, hj, hs, hr⟩ := advance_one fits h
    obtain ⟨k, hk, ht, hr'⟩ := ih j hr (fun x hx => hw x (by simp [hx])) stop
    refine ⟨k, ?_, hs.trans ht, hr'⟩
    unfold digits_end digits_end_loop at hk ⊢
    rw [loop_unfold, digits_body, h]
    simp [hw b (by simp), hj, hk]

/-! ## Numbers -/

/-- What a scan that can refuse reads: a text of `p`, when it doesn't refuse. -/
def Reads (m : Result (core.result.Result Std.Usize Refusal)) (src : Slice Std.U8)
    (i : Std.Usize) (p : Text → Prop) : Prop :=
  ∃ r, m = ok r ∧ ∀ j, r = .Ok j → ∃ t, Span src i t j ∧ p t

/-- The scan `m` reads `t`, which is followed by `r`. -/
def ReadsTo (m : Result (core.result.Result Std.Usize Refusal)) (src : Slice Std.U8)
    (i : Std.Usize) (t r : Text) : Prop :=
  ∃ j, m = ok (.Ok j) ∧ Span src i t j ∧ rest src j = r

theorem Reads.refused {m src i p e} (h : m = ok (.Err e)) : Reads m src i p := ⟨_, h, by simp⟩

theorem ReadsTo.reads {m src i t r} {p : Text → Prop} (h : ReadsTo m src i t r) (ht : p t) :
    Reads m src i p := by
  obtain ⟨j, hm, hs, _⟩ := h
  refine ⟨_, hm, fun k hk => ⟨t, ?_, ht⟩⟩
  simp only [core.result.Result.Ok.injEq] at hk
  exact hk ▸ hs

theorem digit_iff {b : Std.U8} : isDigit b ↔ 48#u8 ≤ b ∧ b ≤ 57#u8 := by
  simp only [isDigit]; constructor <;> intro h <;> constructor <;> scalar_tac

theorem integer_complete {src i t r} (fits : Fits src) (h : rest src i = t ++ r) (ht : Int t)
    (stop : Stopped isDigit r) : ReadsTo (integer_end src i) src i t r := by
  unfold integer_end
  rcases ht with rfl | ⟨d, ds, rfl, h1, h9, hds⟩
  · obtain ⟨j, hj, hs, hr⟩ := advance_one fits h
    refine ⟨j, ?_, hs, hr⟩
    rw [List.singleton_append] at h
    change _ = [] ++ r at hr
    rw [List.nil_append] at hr
    rw [get_eq, h]
    simp only [List.head?_cons, bind_ok, hj, get_eq, hr]
    cases r with
    | nil => simp [oct]
    | cons b r =>
      have := stop b (by simp)
      rw [digit_iff] at this
      have h' : 48#u8 ≤ b → ¬ b ≤ 57#u8 := fun h1 h2 => this ⟨h1, h2⟩
      by_cases h1 : 48#u8 ≤ b
      · simp only [List.head?_cons, bind_ok, h1, h' h1, ite_true, ite_false]; rfl
      · simp only [List.head?_cons, bind_ok, h1, ite_false]; rfl
  · obtain ⟨j, hj, hs, hr⟩ := advance_one fits h
    obtain ⟨k, hk, ht, hr'⟩ := digits_complete fits ds j hr hds stop
    refine ⟨k, ?_, hs.trans ht, hr'⟩
    rw [get_eq, h]
    simp only [List.cons_append, List.head?_cons, bind_ok, hj]
    split
    · exact absurd h1 (by decide)
    · rw [ite_eq_left (by scalar_tac), ite_eq_left (by scalar_tac), hk]; simp

theorem integer_sound {src i} (fits : Fits src) : Reads (integer_end src i) src i Int := by
  cases h : rest src i with
  | nil => exact .refused (e := ⟨.InvalidNumber, i, false⟩) (by unfold integer_end; rw [get_eq, h]; simp [stopped])
  | cons b r =>
    obtain ⟨j, hj, hs, hr⟩ := advance_one fits h
    by_cases h0 : b = 48#u8
    · subst h0
      by_cases stop : Stopped isDigit r
      · exact (integer_complete (t := [48#u8]) fits h (.inl rfl) stop).reads (.inl rfl)
      · cases r with
        | nil => exact absurd Stopped.nil stop
        | cons d r =>
          have hd : isDigit d := by
            by_contra hd; exact stop (by intro x hx; simp at hx; exact hx ▸ hd)
          rw [digit_iff] at hd
          refine .refused (e := ⟨.InvalidNumber, j, true⟩) ?_
          unfold integer_end
          simp only [get_eq, h, hj, hr, hd, peeked, List.head?_cons, bind_ok, ite_true]; rfl
    · by_cases hd : 49#u8 ≤ b ∧ b ≤ 57#u8
      · obtain ⟨s, r', rfl, hs', stop⟩ := split isDigit r
        have ht : Int (b :: s) := .inr ⟨b, s, rfl, by scalar_tac, by scalar_tac, hs'⟩
        exact (integer_complete (t := b :: s) fits h ht stop).reads ht
      · refine .refused (e := ⟨.InvalidNumber, j, false⟩) ?_
        unfold integer_end
        rw [get_eq, h]
        simp only [List.head?_cons, bind_ok]
        split
        · exact absurd rfl h0
        · split
          · rw [ite_eq_right (fun h' => hd ⟨‹_›, h'⟩)]; simp [hj, stopped]
          · simp [hj, stopped]

/-- The fraction at `i`, or none when no decimal point is there. -/
theorem fraction_complete {src i t r} (fits : Fits src) (h : rest src i = t ++ r)
    (ht : t = [] ∨ Frac t) (stop : Stopped isDigit r) (point : t = [] → Stopped (· = 0x2E#u8) r) :
    ReadsTo (fraction_end src i) src i t r := by
  unfold fraction_end
  rcases ht with rfl | ⟨d, ds, rfl, hd, hds⟩
  · refine ⟨i, ?_, Span.nil, h⟩
    rw [get_eq, h]
    cases r with
    | nil => simp
    | cons b r =>
      have := point rfl b (by simp)
      simp only [List.nil_append, List.head?_cons, bind_ok]
      split
      · exact absurd rfl this
      · rfl
  · obtain ⟨j, hj, hs, hr⟩ := advance_one fits h
    obtain ⟨k, hk, ht, hr'⟩ := digits_complete (w := d :: ds) fits j hr
      (by intro x hx; simp at hx; rcases hx with rfl | hx; exacts [hd, hds x hx]) stop
    refine ⟨k, ?_, hs.trans ht, hr'⟩
    have hne : ¬ k = j := by
      intro e; have := ht.2; rw [e] at this; simp at this
    rw [get_eq, h]
    simp [hj, hk, hne, oct]

theorem fraction_sound {src i} (fits : Fits src) :
    Reads (fraction_end src i) src i (fun t => t = [] ∨ Frac t) := by
  by_cases h : ∃ r, rest src i = 0x2E#u8 :: r
  · obtain ⟨r, h⟩ := h
    obtain ⟨s, r', rfl, hs', stop⟩ := split isDigit r
    cases s with
    | nil =>
      obtain ⟨j, hj, hs, hr⟩ := advance_one fits h
      obtain ⟨k, hk, ht, hr'⟩ := digits_complete fits [] j hr hs' stop
      obtain rfl : k = j := ht.unique Span.nil
      refine .refused (e := ⟨.InvalidNumber, k, true⟩) ?_
      unfold fraction_end
      rw [get_eq, h]
      simp [hj, hk, oct, peeked]
    | cons d ds =>
      have ht : Frac (0x2E#u8 :: d :: ds) :=
        ⟨d, ds, rfl, hs' d (by simp), fun x hx => hs' x (by simp [hx])⟩
      exact (fraction_complete (t := 0x2E#u8 :: d :: ds) fits h (.inr ht) stop (by simp)).reads
        (.inr ht)
  · refine ReadsTo.reads (t := []) (r := rest src i) ⟨i, ?_, Span.nil, rfl⟩ (.inl rfl)
    unfold fraction_end
    rw [get_eq]
    cases hr : rest src i with
    | nil => simp
    | cons b r =>
      simp only [List.head?_cons, bind_ok]
      split
      · exact absurd ⟨r, hr⟩ h
      · rfl

/-- `exponent_end` past its mark. -/
def exponent_digits (src : Slice Std.U8) (i : Std.Usize) :
    Result (core.result.Result Std.Usize Refusal) := do
  let at1 ← i + 1#usize
  let at2 ← match (rest src at1).head? with
    | none => ok at1
    | some b => if b = 0x2B#u8 ∨ b = 0x2D#u8 then at1 + 1#usize else ok at1
  match (rest src at2).head? with
  | none => ok (.Err ⟨.InvalidNumber, at2, false⟩)
  | some b =>
    if isDigit b then do
      let at3 ← at2 + 1#usize
      let e ← digits_end src at3
      ok (.Ok e)
    else do
      let at3 ← at2 + 1#usize
      ok (.Err ⟨.InvalidNumber, at3, false⟩)

theorem exponent_eq {src i} : exponent_end src i = (match (rest src i).head? with
    | none => ok (.Ok i)
    | some b => if b = 0x65#u8 ∨ b = 0x45#u8 then exponent_digits src i else ok (.Ok i)) := by
  unfold exponent_end
  rw [get_eq]
  cases (rest src i).head? with
  | none => simp
  | some b =>
    simp only [bind_ok]
    have sign : ∀ at1 : Std.Usize, (match (rest src at1).head? with
        | none => ok at1
        | some i1 =>
          match i1 with
          | 43#uscalar => at1 + 1#usize
          | 45#uscalar => at1 + 1#usize
          | _ => ok at1) = (match (rest src at1).head? with
        | none => ok at1
        | some b => if b = 0x2B#u8 ∨ b = 0x2D#u8 then at1 + 1#usize else ok at1) := by
      intro at1
      cases (rest src at1).head? with
      | none => rfl
      | some c =>
        simp only
        split
        · rw [ite_eq_left (.inl rfl)]
        · rw [ite_eq_left (.inr rfl)]
        · rename_i h1 h2
          rw [ite_eq_right (by rintro (h | h); exacts [h1 h, h2 h])]
    have body : (do
        let at1 ← i + 1#usize
        let o1 ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) src at1
        let at2 ← match o1 with
          | none => ok at1
          | some i1 =>
            match i1 with
            | 43#uscalar => at1 + 1#usize
            | 45#uscalar => at1 + 1#usize
            | _ => ok at1
        let o2 ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) src at2
        match o2 with
        | none =>
          let r ← stopped .InvalidNumber at2
          ok (core.result.Result.Err r)
        | some i1 =>
          if 48#u8 <= i1
          then
            if i1 <= 57#u8
            then
              let i2 ← at2 + 1#usize
              let i3 ← digits_end src i2
              ok (core.result.Result.Ok i3)
            else
              let i2 ← at2 + 1#usize
              let r ← stopped .InvalidNumber i2
              ok (core.result.Result.Err r)
          else
            let i2 ← at2 + 1#usize
            let r ← stopped .InvalidNumber i2
            ok (core.result.Result.Err r)) = exponent_digits src i := by
      unfold exponent_digits
      congr 1; funext at1
      simp only [get_eq, bind_ok, sign]
      congr 1; funext at2
      cases (rest src at2).head? with
      | none => simp [stopped]
      | some c =>
        simp only [digit_iff]
        by_cases h1 : 48#u8 ≤ c <;> by_cases h2 : c ≤ 57#u8 <;> simp [h1, h2, stopped]
    split
    · rw [ite_eq_left (.inl rfl)]; exact body
    · rw [ite_eq_left (.inr rfl)]; exact body
    · rename_i h1 h2
      rw [ite_eq_right (by rintro (h | h); exacts [h1 h, h2 h])]

def isMark (b : Std.U8) : Prop := b = 0x65#u8 ∨ b = 0x45#u8

theorem sign_not_digit {b : Std.U8} (h : isDigit b) : ¬ (b = 0x2B#u8 ∨ b = 0x2D#u8) := by
  rintro (rfl | rfl) <;> exact absurd h (by decide)

theorem exponent_digits_complete {src i e sign d ds r} (fits : Fits src)
    (h : rest src i = e :: (sign ++ d :: ds) ++ r)
    (hg : sign = [] ∨ sign = [0x2D#u8] ∨ sign = [0x2B#u8]) (hd : isDigit d) (hds : Digits ds)
    (stop : Stopped isDigit r) :
    ReadsTo (exponent_digits src i) src i (e :: (sign ++ d :: ds)) r := by
  obtain ⟨j, hj, hs, hr⟩ := advance_one fits h
  change rest src j = (sign ++ d :: ds) ++ r at hr
  obtain ⟨k, hk, ht, hr'⟩ : ∃ k, (match (rest src j).head? with
      | none => ok j
      | some b => if b = 0x2B#u8 ∨ b = 0x2D#u8 then j + 1#usize else ok j) = ok k ∧
        Span src j sign k ∧ rest src k = d :: (ds ++ r) := by
    rcases hg with rfl | rfl | rfl
    · refine ⟨j, ?_, Span.nil, by simpa using hr⟩
      rw [hr]; simp only [List.nil_append, List.cons_append, List.head?_cons]
      rw [ite_eq_right (sign_not_digit hd)]
    · obtain ⟨k, hk, ht, hr'⟩ := advance_one fits (by simpa using hr)
      refine ⟨k, ?_, ht, hr'⟩
      rw [hr]; simp [hk]
    · obtain ⟨k, hk, ht, hr'⟩ := advance_one fits (by simpa using hr)
      refine ⟨k, ?_, ht, hr'⟩
      rw [hr]; simp [hk]
  obtain ⟨l, hl, hu, hr''⟩ := advance_one fits hr'
  obtain ⟨m, hm, hv, hr3⟩ := digits_complete fits ds l hr'' hds stop
  refine ⟨m, ?_, ?_, hr3⟩
  · unfold exponent_digits
    simp only [hj, bind_ok, hk, hr', List.head?_cons, hd, ite_true, hl, hm]
  · exact (hs.trans ht).trans (hu.trans hv) |> fun x => by simpa using x

theorem exponent_complete {src i t r} (fits : Fits src) (h : rest src i = t ++ r)
    (ht : t = [] ∨ Exp t) (stop : Stopped isDigit r) (mark : t = [] → Stopped isMark r) :
    ReadsTo (exponent_end src i) src i t r := by
  rw [exponent_eq]
  rcases ht with rfl | ⟨e, sign, d, ds, rfl, he, hg, hd, hds⟩
  · refine ⟨i, ?_, Span.nil, h⟩
    rw [h]
    cases r with
    | nil => rfl
    | cons b r =>
      have := mark rfl b (by simp)
      simp only [List.nil_append, List.head?_cons]
      rw [ite_eq_right (show ¬ (b = 0x65#u8 ∨ b = 0x45#u8) from this)]
  · have := exponent_digits_complete fits h hg hd hds stop
    rw [h]
    simp only [List.cons_append, List.head?_cons]
    rw [ite_eq_left he]
    exact this

theorem exponent_sound {src i} (fits : Fits src) :
    Reads (exponent_end src i) src i (fun t => t = [] ∨ Exp t) := by
  rw [exponent_eq]
  cases h : rest src i with
  | nil => exact ReadsTo.reads (t := []) (r := []) ⟨i, rfl, Span.nil, h⟩ (.inl rfl)
  | cons e r =>
    simp only [List.head?_cons]
    by_cases he : e = 0x65#u8 ∨ e = 0x45#u8
    swap
    · rw [ite_eq_right he]
      exact ReadsTo.reads (t := []) (r := e :: r) ⟨i, rfl, Span.nil, h⟩ (.inl rfl)
    rw [ite_eq_left he]
    obtain ⟨j, hj, hs, hr⟩ := advance_one fits h
    obtain ⟨sign, r', hg, rfl, k, hk, hr'⟩ : ∃ sign r',
        (sign = [] ∨ sign = [0x2D#u8] ∨ sign = [0x2B#u8]) ∧ r = sign ++ r' ∧
        ∃ k, (match (rest src j).head? with
          | none => ok j
          | some b => if b = 0x2B#u8 ∨ b = 0x2D#u8 then j + 1#usize else ok j) = ok k ∧
          rest src k = r' := by
      cases r with
      | nil => exact ⟨[], [], .inl rfl, rfl, j, by rw [hr]; rfl, hr⟩
      | cons b r =>
        by_cases hb : b = 0x2B#u8 ∨ b = 0x2D#u8
        · obtain ⟨k, hk, _, hr'⟩ := advance_one fits hr
          refine ⟨[b], r, ?_, rfl, k, ?_, hr'⟩
          · rcases hb with rfl | rfl
            · exact .inr (.inr rfl)
            · exact .inr (.inl rfl)
          · rw [hr]; simp only [List.head?_cons]; rw [ite_eq_left hb, hk]
        · refine ⟨[], b :: r, .inl rfl, rfl, j, ?_, hr⟩
          rw [hr]; simp only [List.head?_cons]; rw [ite_eq_right hb]
    cases r' with
    | nil =>
      refine .refused (e := ⟨.InvalidNumber, k, false⟩) ?_
      unfold exponent_digits
      simp [hj, hk, hr']
    | cons d r' =>
      by_cases hd : isDigit d
      · obtain ⟨ds, r'', rfl, hds, stop⟩ := split isDigit r'
        exact (exponent_digits_complete (r := r'') fits (by rw [h]; simp) hg hd hds stop).reads
          (.inr ⟨e, sign, d, ds, rfl, he, hg, hd, hds⟩)
      · obtain ⟨l, hl, _, _⟩ := advance_one fits hr'
        refine .refused (e := ⟨.InvalidNumber, l, false⟩) ?_
        unfold exponent_digits
        simp only [hj, bind_ok, hk, hr', List.head?_cons, hd, ite_false, hl]

theorem branch_ok {α ε : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result α ε) =
      ok (.Continue x) := rfl

theorem branch_err {α ε : Type} (e : ε) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α ε) =
      ok (.Break (.Err e)) := rfl

theorem residual_err {α : Type} (e : Refusal) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
      (core.convert.FromSame Refusal) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- `f` and then, where it doesn't refuse, `g` from where it ended. -/
theorem Reads.andThen {src i p q} {m : Result (core.result.Result Std.Usize Refusal)}
    {g : Std.Usize → Result (core.result.Result Std.Usize Refusal)} (hm : Reads m src i p)
    (hg : ∀ j, Reads (g j) src j q) :
    Reads (do
      let r ← m
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue val => g val
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Std.Usize
          (core.convert.FromSame Refusal) residual) src i
      (fun t => ∃ a b, t = a ++ b ∧ p a ∧ q b) := by
  obtain ⟨r, rfl, hr⟩ := hm
  cases r with
  | Err e => exact .refused (e := e) (by simp [branch_err, residual_err])
  | Ok j =>
    obtain ⟨a, ha, hp⟩ := hr j rfl
    obtain ⟨r', hm', hr'⟩ := hg j
    refine ⟨r', by simp [branch_ok, hm'], fun k hk => ?_⟩
    obtain ⟨b, hb, hq⟩ := hr' k hk
    exact ⟨a ++ b, ha.trans hb, a, b, rfl, hp, hq⟩

theorem ReadsTo.andThen {src i a b r} {m : Result (core.result.Result Std.Usize Refusal)}
    {g : Std.Usize → Result (core.result.Result Std.Usize Refusal)}
    (hm : ReadsTo m src i a (b ++ r)) (hg : ∀ j, rest src j = b ++ r → ReadsTo (g j) src j b r) :
    ReadsTo (do
      let r ← m
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue val => g val
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Std.Usize
          (core.convert.FromSame Refusal) residual) src i (a ++ b) r := by
  obtain ⟨j, rfl, ha, hr⟩ := hm
  obtain ⟨k, hk, hb, hr'⟩ := hg j hr
  exact ⟨k, by simp [branch_ok, hk], ha.trans hb, hr'⟩

/-- An octet that can continue a number. -/
def continues (b : Std.U8) : Prop := isDigit b ∨ b = 0x2E#u8 ∨ isMark b

theorem Stopped.mono {p q : Std.U8 → Prop} {t} (h : Stopped p t) (hq : ∀ b, q b → p b) :
    Stopped q t := fun b hb hb' => h b hb (hq b hb')

theorem Stopped.cons {p : Std.U8 → Prop} {b t} (h : ¬ p b) : Stopped p (b :: t) := by
  intro x hx; simp at hx; exact hx ▸ h

theorem mark_not {e : Std.U8} (he : e = 0x65#u8 ∨ e = 0x45#u8) : ¬ isDigit e ∧ ¬ e = 0x2E#u8 := by
  rcases he with rfl | rfl <;> decide

/-- A number past its minus sign is read to its end, where what follows can't continue it. -/
theorem number_complete {src i t r} (fits : Fits src) (h : rest src i = t ++ r) (ht : Unsigned t)
    (stop : Stopped continues r) : ReadsTo (number_end src i) src i t r := by
  obtain ⟨n, f, e, rfl, hn, hf, he⟩ := ht
  have stopE : Stopped isDigit (e ++ r) ∧ Stopped (· = 0x2E#u8) (e ++ r) := by
    rcases he with rfl | ⟨m, g, d, ds, rfl, hm, _⟩
    · exact ⟨stop.mono fun b hb => .inl hb, stop.mono fun b hb => .inr (.inl hb)⟩
    · exact ⟨.cons (mark_not hm).1, .cons (mark_not hm).2⟩
  have stopF : Stopped isDigit (f ++ e ++ r) := by
    rcases hf with rfl | ⟨d, ds, rfl, _⟩
    · exact stopE.1
    · exact .cons (by decide)
  unfold number_end
  refine ReadsTo.andThen (integer_complete fits (by rw [h]; simp) hn stopF) fun j hj => ?_
  refine ReadsTo.andThen (fraction_complete fits (by rw [hj]; simp) hf stopE.1 fun _ => stopE.2)
    fun k hk => ?_
  exact exponent_complete fits hk he (stop.mono fun b hb => .inl hb)
    fun _ => stop.mono fun b hb => .inr (.inr hb)

/-- What the number scan reads past a minus sign is a number. -/
theorem number_sound {src i} (fits : Fits src) : Reads (number_end src i) src i Unsigned := by
  unfold number_end
  have := Reads.andThen (integer_sound (i := i) fits)
    (fun j => Reads.andThen (fraction_sound (i := j) fits) (fun k => exponent_sound (i := k) fits))
  obtain ⟨r, hr, h⟩ := this
  refine ⟨r, hr, fun j hj => ?_⟩
  obtain ⟨t, ht, a, b, rfl, ha, f, e, rfl, hf, he⟩ := h j hj
  exact ⟨_, ht, a, f, e, rfl, ha, hf, he⟩

/-! ## Literals -/

theorem literal_loop {src word} (fits : Fits src) : ∀ (t : Text) (read i : Std.Usize),
    word.val.drop read.val = t →
      (∀ r, rest src i = t ++ r → ReadsTo (literal_end_loop read src i word) src i t r) ∧
      Reads (literal_end_loop read src i word) src i (· = t) := by
  intro t
  induction t with
  | nil =>
    intro read i ht
    have : literal_end_loop read src i word = ok (.Ok i) := by
      unfold literal_end_loop
      rw [loop_unfold]
      simp only [literal_end_loop.body]
      rw [get_eq]
      simp [rest, ht]
    exact ⟨fun r h => ⟨i, this, Span.nil, h⟩,
      ReadsTo.reads (t := []) (r := rest src i) ⟨i, this, Span.nil, rfl⟩ rfl⟩
  | cons b t ih =>
    intro read i ht
    have hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) word read =
        ok (some b) := by rw [get_eq]; simp [rest, ht]
    have hlt : read.val < word.val.length := by
      by_contra hl
      rw [List.drop_eq_nil_of_le (by omega)] at ht; simp at ht
    obtain ⟨read1, hread, hv⟩ := ok_of_spec (Usize.add_spec (x := read) (y := 1#usize) (by
      have := word.property; scalar_tac))
    have ht1 : word.val.drop read1.val = t := by
      rw [hv]; have := congrArg List.tail ht; simpa using this
    have step : ∀ c r, rest src i = c :: r → ∀ j, i + 1#usize = ok j →
        literal_end_loop read src i word =
          if c = b then literal_end_loop read1 src j word
          else ok (.Err ⟨.ExpectedSomeIdent, j, false⟩) := by
      intro c r h j hj
      conv_lhs => unfold literal_end_loop; rw [loop_unfold]
      have hsrc : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) src i =
          ok (some c) := by rw [get_eq, h]; rfl
      simp only [literal_end_loop.body, hget, bind_ok, hsrc, hj]
      by_cases hc : c = b
      · simp only [hc, bne_self_eq_false, hread, literal_end_loop.body, literal_end_loop]
        simp
      · simp [hc, stopped]
    constructor
    · intro r h
      obtain ⟨j, hj, hs, hr⟩ := advance_one fits h
      obtain ⟨k, hk, hu, hr'⟩ := (ih read1 j ht1).1 r hr
      exact ⟨k, by rw [step b _ h j hj]; simpa using hk, hs.trans hu, hr'⟩
    · cases h : rest src i with
      | nil =>
        refine .refused (e := ⟨.EofWhileParsingValue, i, false⟩) ?_
        unfold literal_end_loop; rw [loop_unfold]
        have hsrc : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) src i =
            ok none := by rw [get_eq, h]; rfl
        simp [literal_end_loop.body, hget, hsrc, stopped]
      | cons c r =>
        obtain ⟨j, hj, hs, hr⟩ := advance_one fits h
        by_cases hc : c = b
        · obtain ⟨res, hres, hk⟩ := (ih read1 j ht1).2
          refine ⟨res, by rw [step c r h j hj]; simpa [hc] using hres, fun k hk' => ?_⟩
          obtain ⟨t', hu, rfl⟩ := hk k hk'
          exact ⟨b :: t', hc ▸ hs.trans hu, rfl⟩
        · exact .refused (e := ⟨.ExpectedSomeIdent, j, false⟩) (by
            rw [step c r h j hj]; simp [hc])

end json.scan
