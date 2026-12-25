/-
Facts of the build loop's invariant: one pass that goes on keeps `LoopInv` (`pass`), the pools
hold no more than the text read (`loop_cap`), and the frames are as deep as the invariant's list.
-/
module
public import Json.Proofs.ValueFwd
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-! ## The loop as a function of a parser and its frames -/

/-- The build loop run from the parser `p` with the frames `fr`. -/
abbrev runL (base : Std.U16) (skip : read.SkipKey) (floats : Slice (Std.Usize × F64)) (p : Parser)
    (fr : Frames) :=
  value.decode.build_loop p.src p.pos p.remaining_depth p.content p.skip_key p.strict p.store
    p.ignored fr floats base skip

/-- One pass of the build loop from `p` and `fr`. -/
abbrev bodyL (base : Std.U16) (skip : read.SkipKey) (floats : Slice (Std.Usize × F64)) (p : Parser)
    (fr : Frames) :=
  value.decode.build_loop.body base skip p.src p.pos p.remaining_depth p.content p.skip_key
    p.strict p.store p.ignored fr floats

/-- The pass goes on from the parser `q` with the frames `fr`. -/
abbrev contOf (q : Parser) (fr : Frames) (floats : Slice (Std.Usize × F64)) :
    ControlFlow LoopSt LoopOut :=
  cont (q.src, q.pos, q.remaining_depth, q.content, q.skip_key, q.strict, q.store, q.ignored, fr,
    floats)

/-- A pass that goes on keeps the loop's answer, reads text, and keeps the invariant. -/
theorem pass {p0 : Parser} {V0 E0} {p q : Parser} {fr fr' : Frames} {ls : List FL}
    {floats : Slice (Std.Usize × F64)} (hfl : floats.val = []) {base : Std.U16} {skip : read.SkipKey}
    (hI : LoopInv TopOK p0 V0 E0 p fr ls) (hb : bodyL base skip floats p fr = ok (contOf q fr' floats)) :
    runL base skip floats p fr = runL base skip floats q fr' ∧ p.pos.val < q.pos.val ∧
      ∃ ls', LoopInv TopOK p0 V0 E0 q fr' ls' ∧ Next p.src p.pos ls ls' := by
  have hs := body_step hfl hI hb
  obtain ⟨hlt, -, ls', hI', hN⟩ := hs
  refine ⟨?_, hlt, ls', hI', hN⟩
  unfold runL value.decode.build_loop
  conv => lhs; rw [loop_unfold]
  simp only [bodyL] at hb
  simp only [hb, bind_ok]

/-! ## How many values and entries the frames hold -/

end json.read

namespace json.rfc8259

theorem DenElements.len_le : ∀ {t es}, DenElements t es → es.length ≤ t.length
  | _, _, .one _ hv _ => by
    have := List.length_pos_iff.mpr hv.ne_nil
    simp only [List.length_append, List.length_singleton]; omega
  | _, _, .more he _ _ _ => by
    have := DenElements.len_le he
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_singleton]; omega

theorem DenMembers.len_le : ∀ {t ms}, DenMembers t ms → ms.length ≤ t.length
  | _, _, .one hn _ _ _ => by
    obtain ⟨w, u, rfl, -⟩ := hn
    simp only [List.length_append, List.length_cons, List.length_singleton]; omega
  | _, _, .more hm _ _ _ _ => by
    have := DenMembers.len_le hm
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_singleton]; omega

theorem DenotesAll.length : ∀ {js xs}, DenotesAll js xs → xs.length = js.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [DenotesAll.length h]

theorem DenotesMembers.length : ∀ {ms es}, DenotesMembers ms es → es.length = ms.length
  | _, _, .nil => rfl
  | _, _, .cons _ _ h => by simp [DenotesMembers.length h]

end json.rfc8259

namespace json.read
open rfc8259 scan

theorem den_zero : Den [0x30#u8] (.num [0x30#u8]) := .number (.inl ⟨[0x30#u8], [], [], rfl, .inl rfl,
  .inl rfl, .inl rfl⟩)

theorem ws_nil' : Ws [] := fun _ h => by cases h

theorem elemAcc_len {f T js} (h : ElemAcc f T js) : js.length ≤ T.length := by
  unfold ElemAcc at h
  split at h
  · obtain ⟨rfl, rfl⟩ := h; simp
  · have := (h [] ws_nil').len_le; simpa using this

theorem memAcc_len {f T ms} (h : MemAcc f T ms) : ms.length ≤ T.length := by
  unfold MemAcc at h
  split at h
  · obtain ⟨rfl, rfl⟩ := h; simp
  · have := (h [] ws_nil').len_le; simpa using this

/-- What a frame holds on the pools is no more than the octets it read. -/
def Holds (fl : FL) : Prop := (vals fl).length + (ents fl).length ≤ fl.2.text.length

theorem core_ents {vs es : Nat} {fl : FL} (hc : Core vs es fl) :
    (ents fl).length ≤ fl.2.ms.length := by
  obtain ⟨F, L⟩ := fl
  cases F <;> cases L <;> simp only [Core] at hc
  · simp [ents]
  · rename_i first skips skipped key slot start large pre T ms C
    obtain ⟨-, -, -, -, -, ⟨ms', hp, hd⟩, -⟩ := hc
    cases large with
    | none => simp only [ents, Lay.ms]; rw [hd.length, hp.length_eq]
    | some m => simp [ents]

theorem holds_top {vs es : Nat} {fl : FL} (hc : Core vs es fl) (ht : TopOK fl) : Holds fl := by
  have he := core_ents hc
  obtain ⟨F, L⟩ := fl
  cases F <;> cases L <;> simp only [Core, TopOK] at hc ht
  · obtain ⟨-, -, hd⟩ := hc
    simp only [Holds, vals, ents, Lay.text, List.length_nil, Nat.add_zero]
    rw [hd.length]; exact elemAcc_len ht
  · simp only [Holds, vals, Lay.text, List.length_nil, Nat.zero_add]
    exact he.trans (memAcc_len ht.2)

theorem holds_waits {vs es : Nat} {fl : FL} (hc : Core vs es fl) (ht : Waits fl) : Holds fl := by
  have he := core_ents hc
  obtain ⟨F, L⟩ := fl
  cases F <;> cases L <;> simp only [Core, Waits] at hc ht
  · obtain ⟨-, -, hd⟩ := hc
    simp only [Holds, vals, ents, Lay.text, List.length_nil, Nat.add_zero]
    rw [hd.length]
    have := elemAcc_len (ht.2 [] _ _ ws_nil' den_zero)
    simp at this; omega
  · obtain ⟨-, k, cs, -, -, -, -, hacc⟩ := ht
    simp only [Holds, vals, Lay.text, List.length_nil, Nat.zero_add]
    have := memAcc_len (hacc [] _ _ ws_nil' den_zero)
    simp only [Lay.ms] at he
    simp at this; omega

theorem textOf_length : ∀ ls : List FL, (textOf ls.reverse).length = (textOf ls).length
  | [] => rfl
  | fl :: rest => by
    rw [textOf_top, List.length_append, textOf_length rest, textOf]
    simp only [List.length_append]; omega

theorem pile_len {V0 E0} : ∀ {ls : List FL} {V E}, Pile V0 E0 ls V E → (∀ fl ∈ ls.head?, Holds fl) →
    V.length + E.length ≤ V0.length + E0.length + (textOf ls).length
  | [], V, E, h, _ => by obtain ⟨rfl, rfl⟩ := h; simp
  | fl :: rest, V, E, h, hh => by
    obtain ⟨V', E', hr, hc, rfl, rfl, hw⟩ := h
    have hrest : ∀ g ∈ rest.head?, Holds g := by
      intro g hg
      cases rest with
      | nil => cases hg
      | cons g' r' =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg
        subst hg
        obtain ⟨V2, E2, -, hc2, -⟩ := hr
        exact holds_waits hc2 (hw _ rfl)
    have ih := pile_len hr hrest
    have h1 := hh fl rfl
    simp only [Holds] at h1
    simp only [textOf, List.length_append, List.length_cons]; omega

theorem textOf_rev_len_le {p0 : Parser} {ls : List FL} {i : Std.Usize}
    (h : Span p0.src p0.pos (textOf ls.reverse) i) : (textOf ls).length ≤ p0.src.val.length := by
  have := congrArg List.length h.1
  simp only [rest, List.length_drop, List.length_append] at this
  rw [textOf_length] at this
  omega

/-- The pools the loop keeps hold no more than the octets it read past `V0` and `E0`. -/
theorem loop_cap {p0 : Parser} {V0 E0} {p : Parser} {fr : Frames} {ls : List FL}
    (hI : LoopInv TopOK p0 V0 E0 p fr ls) : ∃ sc P, p.store = .Text sc P ∧
      P.values.val.length + P.entries.val.length ≤ V0.length + E0.length + p0.src.val.length := by
  obtain ⟨-, -, ⟨sc, P, hst, hpile⟩, -, -, ⟨fl, rest, rfl, htop⟩, hspan, -⟩ := hI
  refine ⟨sc, P, hst, ?_⟩
  have hh : ∀ g ∈ (fl :: rest).head?, Holds g := by
    intro g hg
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg
    subst hg
    obtain ⟨V', E', -, hc, -⟩ := hpile
    exact holds_top hc htop
  have := pile_len hpile hh
  have := textOf_rev_len_le hspan
  omega

/-- The frames the loop keeps are its stack's. -/
theorem loop_depth {top : FL → Prop} {p0 : Parser} {V0 E0} {p : Parser} {fr : Frames} {ls : List FL}
    (hI : LoopInv top p0 V0 E0 p fr ls) : fr.depth.val = ls.length := by
  obtain ⟨-, -, -, hinv, hl, -⟩ := hI
  rw [← stack.depth_spec fr hinv, hl]; simp

theorem opener_not_ws (L : Lay) : ¬ isWs L.opener := by
  cases L <;> simp only [Lay.opener] <;> decide

theorem loop_pre {top : FL → Prop} {p0 : Parser} {V0 E0} {p : Parser} {fr : Frames} {F L rest}
    (hI : LoopInv top p0 V0 E0 p fr ((F, L) :: rest)) : Ws L.pre := by
  obtain ⟨-, -, ⟨sc, P, -, hpile⟩, -⟩ := hI
  obtain ⟨V', E', -, hc, -⟩ := hpile
  cases F <;> cases L <;> simp only [Core] at hc
  · exact hc.1
  · exact hc.1

/-- Two states of the loop with the same frames below the innermost: the innermost one read what
was read between them. -/
theorem top_text {top top' : FL → Prop} {p0 : Parser} {V0 E0} {p q : Parser} {fr fr' : Frames}
    {F F' : value.decode.Building} {L L' : Lay} {rest : List FL} {E : Text}
    (hI : LoopInv top p0 V0 E0 p fr ((F, L) :: rest)) (hI' : LoopInv top' p0 V0 E0 q fr' ((F', L') :: rest))
    (ho : L'.opener = L.opener) (hs : Span p.src p.pos E q.pos) :
    L'.pre = L.pre ∧ L'.text = L.text ++ E := by
  have hw := loop_pre hI
  have hw' := loop_pre hI'
  have h1 := hI.2.2.2.2.2.2.1
  have h2 := hI'.2.2.2.2.2.2.1
  have hps : p.src = p0.src := hI.2.1
  have hqs : q.src = p0.src := hI'.2.1
  rw [textOf_top] at h1 h2
  have e1 := h1.1
  have e2 := h2.1
  have e3 := hs.1
  rw [hps] at e3
  rw [e3] at e1
  rw [e1] at e2
  simp only [List.append_assoc] at e2
  have e4 := List.append_cancel_left e2
  rw [ho] at e4
  have e5 : L.pre ++ L.opener :: (L.text ++ E) ++ scan.rest p0.src q.pos =
      L'.pre ++ L.opener :: L'.text ++ scan.rest p0.src q.pos := by simpa using e4
  have e6 := List.append_cancel_right e5
  obtain ⟨h7, -, h8⟩ := ws_eq hw hw' (opener_not_ws L) (opener_not_ws L) (by simpa using e6)
  exact ⟨h7.symm, h8.symm⟩

end json.read
