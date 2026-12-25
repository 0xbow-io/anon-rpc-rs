/-
The frames a pass leaves, and the innermost frame after one more element or member.
-/
module
public import Json.Proofs.LoopStep
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-! ## Which frames a pass leaves -/

theorem next_put {src : Slice Std.U8} {i : Std.Usize} {F : value.decode.Building} {L : Lay}
    {rest ls' : List FL} (hN : Next src i ((F, L) :: rest) ls') (hl : ls'.length = rest.length + 1) :
    ∃ F' L', ls' = (F', L') :: rest ∧ L'.opener = L.opener ∧ firstOf F' = false := by
  cases hN with
  | put h1 h2 _ _ => exact ⟨_, _, rfl, h1, h2⟩
  | opn => simp at hl
  | cls => simp at hl

theorem next_cls {src : Slice Std.U8} {i : Std.Usize} {g : FL} {F1 : value.decode.Building} {L1 : Lay}
    {rest ls' : List FL} (hN : Next src i (g :: (F1, L1) :: rest) ls') (hl : ls'.length = rest.length + 1) :
    ∃ F' L', ls' = (F', L') :: rest ∧ L'.opener = L1.opener ∧ firstOf F' = false := by
  cases hN with
  | put => simp at hl
  | opn => simp at hl <;> omega
  | cls h1 h2 _ _ => exact ⟨_, _, rfl, h1, h2⟩

/-! ## The innermost frame's shape -/

theorem shape_arr {top : FL → Prop} {p0 : Parser} {V0 E0} {q : Parser} {fr : Frames}
    {F : value.decode.Building} {L : Lay} {rest : List FL}
    (hI : LoopInv top p0 V0 E0 q fr ((F, L) :: rest)) (ho : L.opener = 0x5B#u8) (hf : firstOf F = false) :
    ∃ st pre T js xs, F = .Array false st ∧ L = .arr pre T js xs := by
  obtain ⟨-, -, ⟨sc, P, -, hpile⟩, -⟩ := hI
  obtain ⟨V', E', -, hc, -⟩ := hpile
  cases F <;> cases L <;> simp only [Core, Lay.opener, firstOf] at hc ho hf
  · subst hf; exact ⟨_, _, _, _, _, rfl, rfl⟩
  · exact absurd ho (by decide)

theorem shape_obj {p0 : Parser} {V0 E0} {q : Parser} {fr : Frames}
    {F : value.decode.Building} {L : Lay} {rest : List FL}
    (hI : LoopInv TopOK p0 V0 E0 q fr ((F, L) :: rest)) (ho : L.opener = 0x7B#u8) (hf : firstOf F = false) :
    ∃ sk slot st large pre T ms C, F = .Object false false sk none slot st large ∧ L = .obj pre T ms C := by
  have hI0 := hI
  obtain ⟨-, -, ⟨sc, P, -, hpile⟩, -, -, ⟨fl, rest', hls, htop⟩, -⟩ := hI0
  cases hls
  obtain ⟨V', E', -, hc, -⟩ := hpile
  cases F <;> cases L <;> simp only [Core, Lay.opener, firstOf] at hc ho hf
  · exact absurd ho (by decide)
  · obtain ⟨-, -, rfl, -⟩ := hc
    obtain ⟨rfl, -⟩ := htop
    subst hf
    exact ⟨_, _, _, _, _, _, _, _, rfl, rfl⟩

/-! ## What follows an element -/

theorem arrFwd_follow {t R : Text} {js : List JVal} (h : ArrFwd false t js) : Follow (t ++ R) := by
  cases h with
  | close hw =>
    intro b hb
    rename_i w
    cases w with
    | nil => simp at hb; subst hb; exact .inr (.inr (.inl rfl))
    | cons c w' => simp at hb; subst hb; exact .inl (hw _ List.mem_cons_self)
  | item hs _ _ =>
    rcases hs with ⟨h1, -⟩ | ⟨-, w, u, rfl, hw, -⟩
    · cases h1
    · intro b hb
      cases w with
      | nil => simp at hb; subst hb; exact .inr (.inl rfl)
      | cons c w' => simp at hb; subst hb; exact .inl (hw _ List.mem_cons_self)

theorem objFwd_follow {t R : Text} {ms : List (Text × JVal)} (h : ObjFwd false t ms) : Follow (t ++ R) := by
  cases h with
  | close hw =>
    intro b hb
    rename_i w
    cases w with
    | nil => simp at hb; subst hb; exact .inr (.inr (.inr rfl))
    | cons c w' => simp at hb; subst hb; exact .inl (hw _ List.mem_cons_self)
  | item hs _ _ _ _ _ =>
    rcases hs with ⟨h1, -⟩ | ⟨-, w, u, rfl, hw, -⟩
    · cases h1
    · intro b hb
      cases w with
      | nil => simp at hb; subst hb; exact .inr (.inl rfl)
      | cons c w' => simp at hb; subst hb; exact .inl (hw _ List.mem_cons_self)

/-! ## Members, one way only -/

theorem memAcc_unique {T : Text} {ms ms' : List (Text × JVal)} (h : MemAcc false T ms)
    (h' : MemAcc false T ms') : ms = ms' := by
  simp only [MemAcc, Bool.false_eq_true, ite_false] at h h'
  have a := h [] ws_nil'
  have b := h' [] ws_nil'
  rw [List.append_nil] at a b
  exact (mems_eq (r := []) (r' := []) (fixed _) a.left b.left (Nat.lt_succ_self _) rfl).2

/-! ## The innermost frame after one more element -/

theorem finish_arr {p0 : Parser} {V0 E0} {p q : Parser} {fr fr' : Frames} {F F' : value.decode.Building}
    {L L' : Lay} {rest : List FL} {E : Text}
    (hI : LoopInv TopOK p0 V0 E0 p fr ((F, L) :: rest)) (hI' : LoopInv TopOK p0 V0 E0 q fr' ((F', L') :: rest))
    (hL : L.opener = 0x5B#u8) (ho : L'.opener = L.opener) (hf : firstOf F' = false)
    (hs : Span p.src p.pos E q.pos) :
    ∃ st' L'', LoopInv TopOK p0 V0 E0 q fr' ((.Array false st', L'') :: rest) ∧ L''.pre = L.pre ∧
      L''.text = L.text ++ E := by
  obtain ⟨st', pre, T, js, xs, rfl, rfl⟩ := shape_arr hI' (ho.trans hL) hf
  obtain ⟨h1, h2⟩ := top_text hI hI' ho hs
  exact ⟨st', _, hI', h1, h2⟩

theorem finish_obj {p0 : Parser} {V0 E0} {p q : Parser} {fr fr' : Frames} {F' : value.decode.Building}
    {L' : Lay} {f sk : Bool} {slot st : Std.Usize} {large : Option (map.Map String value.Value)}
    {pre T : Text} {ms : List (Text × JVal)} {C : List Entry} {rest : List FL}
    (hI : LoopInv TopOK p0 V0 E0 p fr ((.Object f false sk none slot st large, .obj pre T ms C) :: rest))
    (hI' : LoopInv TopOK p0 V0 E0 q fr' ((F', L') :: rest))
    (ho : L'.opener = 0x7B#u8) (hf : firstOf F' = false)
    {sep cs u w v : Text} {j : JVal}
    (hs : Span p.src p.pos ((sep ++ quoted cs) ++ ((u ++ [0x3A#u8]) ++ (w ++ v))) q.pos)
    (hsep : KeySep f sep) (hc : Chars cs) (hu : Ws u) (hw : Ws w) (hv : Den v j) :
    ∃ sk' slot' st' large' C', LoopInv TopOK p0 V0 E0 q fr'
      ((.Object false false sk' none slot' st' large',
        .obj pre (T ++ ((sep ++ quoted cs) ++ ((u ++ [0x3A#u8]) ++ (w ++ v)))) (ms ++ [(cs, j)]) C') ::
        rest) := by
  obtain ⟨sk', slot', st', large', pre', T', ms', C', rfl, rfl⟩ := shape_obj hI' ho hf
  obtain ⟨h1, h2⟩ := top_text hI hI' ho hs
  simp only [Lay.pre, Lay.text] at h1 h2
  subst h1 h2
  have hacc : MemAcc f T ms := by
    obtain ⟨fl, rest', hls, htop⟩ := hI.2.2.2.2.2.1
    cases hls
    exact htop.2
  have h3 := member_acc hacc hsep hc hu hw hv
  obtain ⟨fl, rest', hls, htop⟩ := hI'.2.2.2.2.2.1
  cases hls
  have h4 := memAcc_unique htop.2 h3
  subst h4
  exact ⟨sk', slot', st', large', C', hI'⟩

end json.read
