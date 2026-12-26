/-
Structs whose `Fields` keeps one slot per field, the form a derived decoder takes: reading field
`i` sets slot `i` and leaves every other slot as it was. For such a `Fields`, a struct read that
answers `Ok` read an object where each field's slot holds the value of the one member whose name
selects it, or is untouched where no member's name does (`slots_sound`). Names are compared as the
strings their escapes stand for, which one text fixes (`Unescapes.unique`), and with `deny` every
member's name selects a field.
-/
module
public import Json.Proofs.Struct
public import Json.Proofs.Unique
@[expose] public section
open Aeneas Aeneas.Std Result

namespace json.read
open rfc8259

/-- What a `Fields` read does to its slots: `S f i j f'` (reading field `i` from a value that
denotes `j`) makes `Has i j` hold of slot `i` and `Keep k` of every other slot `k`; `Keep` is a
preorder, and it carries `Has`. -/
structure SlotSpec {F : Type} (S : F → Nat → JVal → F → Prop) (Keep : Nat → F → F → Prop)
    (Has : Nat → JVal → F → Prop) : Prop where
  refl : ∀ i f, Keep i f f
  trans : ∀ i f g h, Keep i f g → Keep i g h → Keep i f h
  set : ∀ f i j f', S f i j f' → Has i j f'
  other : ∀ f i j f' k, S f i j f' → k ≠ i → Keep k f f'
  keep : ∀ i j f f', Has i j f → Keep i f f' → Has i j f'

/-- A member's name, as the string its escapes stand for, selects field `i`. -/
def Names (idx : Text → Option Std.Usize) (cs : Text) (i : Nat) : Prop :=
  ∃ d k, Unescapes cs d ∧ idx d = some k ∧ k.val = i

/-- What the object's members did to slot `i`: none selects field `i` and the slot is as it started,
or exactly one does and the slot holds what it read. -/
def SlotOut {F : Type} (idx : Text → Option Std.Usize) (Keep : Nat → F → F → Prop)
    (Has : Nat → JVal → F → Prop) (f0 : F) (ms : List (Text × JVal)) (f : F) (i : Nat) : Prop :=
  (Keep i f0 f ∧ ∀ m ∈ ms, ¬ Names idx m.1 i) ∨
    ∃ pre m post, ms = pre ++ m :: post ∧ Names idx m.1 i ∧ Has i m.2 f ∧
      ∀ m' ∈ pre ++ post, ¬ Names idx m'.1 i

theorem names_of {idx : Text → Option Std.Usize} {cs d : Text} {k : Std.Usize} {i : Nat}
    (hd : Unescapes cs d) (hk : idx d = some k) (h : Names idx cs i) : k.val = i := by
  obtain ⟨d', k', hd', hk', rfl⟩ := h
  rw [Unescapes.unique hd hd', hk'] at hk
  cases hk; rfl

theorem fold_slots {F : Type} {idx : Text → Option Std.Usize} {deny : Bool}
    {S : F → Nat → JVal → F → Prop} {Keep : Nat → F → F → Prop} {Has : Nat → JVal → F → Prop}
    (hsl : SlotSpec S Keep Has) {f0 : F} {ms : List (Text × JVal)} {seen : List Nat} {f : F}
    (h : MemberFold idx deny S f0 ms seen f) :
    (∀ i, (i ∉ seen ∧ Keep i f0 f ∧ ∀ m ∈ ms, ¬ Names idx m.1 i) ∨
      (i ∈ seen ∧ ∃ pre m post, ms = pre ++ m :: post ∧ Names idx m.1 i ∧ Has i m.2 f ∧
        ∀ m' ∈ pre ++ post, ¬ Names idx m'.1 i)) ∧
    (deny = true → ∀ m ∈ ms, ∃ i, Names idx m.1 i) := by
  induction h with
  | nil => exact ⟨fun i => .inl ⟨by simp, hsl.refl i f0, by simp⟩, fun _ m hm => by simp at hm⟩
  | @known ms seen f cs d k j f' _ hd hk hnot hS ih =>
    obtain ⟨ih, ihd⟩ := ih
    refine ⟨fun i => ?_, fun hdeny m hm => ?_⟩
    · have hnew : k.val ≠ i → ¬ Names idx cs i := fun hne hn => hne (names_of hd hk hn)
      by_cases hik : k.val = i
      · subst hik
        rcases ih k.val with ⟨-, -, hno⟩ | ⟨hin, -⟩
        · right
          refine ⟨by simp, ms, (cs, j), [], rfl, ⟨d, k, hd, hk, rfl⟩, hsl.set _ _ _ _ hS, ?_⟩
          simpa using hno
        · exact absurd hin hnot
      · rcases ih i with ⟨hi, hkeep, hno⟩ | ⟨hi, pre, m, post, rfl, hn, hhas, hrest⟩
        · left
          refine ⟨by simp [hi, Ne.symm hik], hsl.trans _ _ _ _ hkeep (hsl.other _ _ _ _ _ hS (Ne.symm hik)), ?_⟩
          intro m hm
          simp only [List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | rfl
          · exact hno m hm
          · exact hnew hik
        · right
          refine ⟨by simp [hi], pre, m, post ++ [(cs, j)], by simp, hn,
            hsl.keep _ _ _ _ hhas (hsl.other _ _ _ _ _ hS (Ne.symm hik)), ?_⟩
          intro m' hm'
          simp only [List.mem_append, List.mem_singleton] at hm'
          rcases hm' with hm' | hm' | rfl
          · exact hrest m' (by simp [hm'])
          · exact hrest m' (by simp [hm'])
          · exact hnew hik
    · simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact ihd hdeny m hm
      · exact ⟨k.val, d, k, hd, hk, rfl⟩
  | @unknown ms seen f cs d j _ hd hk hdeny ih =>
    obtain ⟨ih, ihd⟩ := ih
    have hnew : ∀ i, ¬ Names idx cs i := by
      intro i ⟨d', k', hd', hk', _⟩
      rw [Unescapes.unique hd hd', hk'] at hk
      cases hk
    refine ⟨fun i => ?_, fun h => absurd (hdeny.symm.trans h) (by decide)⟩
    rcases ih i with ⟨hi, hkeep, hno⟩ | ⟨hi, pre, m, post, rfl, hn, hhas, hrest⟩
    · left
      refine ⟨hi, hkeep, fun m hm => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact hno m hm
      · exact hnew i
    · right
      refine ⟨hi, pre, m, post ++ [(cs, j)], by simp, hn, hhas, fun m' hm' => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hm'
      rcases hm' with hm' | hm' | rfl
      · exact hrest m' (by simp [hm'])
      · exact hrest m' (by simp [hm'])
      · exact hnew i

/-- **Derived structs.** For a `Fields` that keeps one slot per field, a struct read that answers
`Ok` read an object in which, for every field, either no member's name selects it and its slot is
as it started, or exactly one member's does and the slot holds what that member's value denotes;
where the struct denies unknown fields, every member's name selects a field. -/
theorem slots_sound {F : Type} {FI : de.Fields F} {idx deny S} (hfs : FieldsSpec FI idx deny S)
    {Keep : Nat → F → F → Prop} {Has : Nat → JVal → F → Prop} (hsl : SlotSpec S Keep Has)
    {p q : Parser} {f0 f' : F} (hr : Ready p)
    (h : de.decode_struct_into FI p f0 = ok (.Ok (), q, f')) :
    ReadValue p q (fun j => ∃ ms, j = .obj ms ∧ (∀ i, SlotOut idx Keep Has f0 ms f' i) ∧
      (deny = true → ∀ m ∈ ms, ∃ i, Names idx m.1 i)) := by
  refine (struct_sound hfs hr h).mono ?_
  rintro j ⟨ms, sl, rfl, hf⟩
  obtain ⟨hs, hd⟩ := fold_slots hsl hf
  refine ⟨ms, rfl, fun i => ?_, hd⟩
  rcases hs i with ⟨-, hk, hno⟩ | ⟨-, rest⟩
  · exact .inl ⟨hk, hno⟩
  · exact .inr rest

/-! ## Building the value from its slots -/

/-- `take`, which a derived decoder calls for a field without a default: the slot's value, or the
type's value for an absent field. -/
theorem take_ok {T : Type} (DI : de.Decode T) {slot : Option T} {key : Str} {x : T}
    (h : de.take DI slot key = ok (.Ok x)) :
    slot = some x ∨ (slot = none ∧ DI.absent key = ok (.Ok x)) := by
  unfold de.take at h
  cases slot with
  | none => exact .inr ⟨rfl, h⟩
  | some y => simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; exact .inl (h ▸ rfl)

/-- A type that keeps `Decode`'s default `absent` refuses an absent field. -/
theorem absent_default_refuses {T : Type} {key : Str} {x : T} :
    de.Decode.absent.default T key ≠ ok (.Ok x) := by
  unfold de.Decode.absent.default error.Error.missing_field
  simp

/-- An option reads an absent field as `None`. -/
theorem option_absent {T : Type} (DI : de.Decode T) (key : Str) :
    core.option.Option.Insts.JsonDeDecode.absent DI key = ok (.Ok none) := rfl

end json.read
