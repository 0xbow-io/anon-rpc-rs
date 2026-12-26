/-
What a JSON text denotes. `Den` gives each value of RFC 8259's grammar (`Json.Proofs.Grammar`) its
`JVal`: the literal, the number's text, the string's characters as written, the elements of an
array and the members of an object in order. Every value of the grammar denotes a `JVal`, and only
values denote one (`den_of_value`, `Den.value`), so a decoder's result can be stated in terms of what
the text denotes rather than of its octets. A value denotes only one `JVal`, and a text only one
value (`Den.unique`, `Document.unique` in `Json.Proofs.Unique`).

A string denotes its characters as written; `Unescapes` reads them, with section 7's escapes, into
the UTF-8 octets of the string they stand for. A string with a lone surrogate escape is grammatical
but stands for no string: a decoder that reads one refuses it, and one that only passes over the
value accepts it, as serde_json does.
-/
module
public import Aeneas
public import Json.Proofs.Grammar
public import Json.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std

namespace json.rfc8259

/-- A JSON value as the text denotes it. -/
inductive JVal where
  | null
  | tru
  | fls
  /-- A number, as its text. -/
  | num (t : Text)
  /-- A string, as the characters between its quotation marks, escapes as written. -/
  | str (cs : Text)
  | arr (es : List JVal)
  /-- An object's members in order, each name as the characters between its quotation marks. -/
  | obj (ms : List (Text × JVal))

/-- A member's name and `name-separator`, with the space around them, and the name's characters. -/
def NameDen (n cs : Text) : Prop :=
  ∃ w u, n = w ++ ((0x22#u8 :: (cs ++ [0x22#u8])) ++ (u ++ [0x3A#u8])) ∧ Ws w ∧ Chars cs ∧ Ws u

mutual
/-- `Den v j`: the value `v` denotes `j`. -/
inductive Den : Text → JVal → Prop
  | null : Den [0x6E#u8, 0x75#u8, 0x6C#u8, 0x6C#u8] .null
  | tru : Den [0x74#u8, 0x72#u8, 0x75#u8, 0x65#u8] .tru
  | fls : Den [0x66#u8, 0x61#u8, 0x6C#u8, 0x73#u8, 0x65#u8] .fls
  | number {t} : Number t → Den t (.num t)
  | string {cs} : Chars cs → Den (0x22#u8 :: (cs ++ [0x22#u8])) (.str cs)
  | noElements {w} : Ws w → Den (0x5B#u8 :: (w ++ [0x5D#u8])) (.arr [])
  | array {t es} : DenElements t es → Den (0x5B#u8 :: (t ++ [0x5D#u8])) (.arr es)
  | noMembers {w} : Ws w → Den (0x7B#u8 :: (w ++ [0x7D#u8])) (.obj [])
  | object {t ms} : DenMembers t ms → Den (0x7B#u8 :: (t ++ [0x7D#u8])) (.obj ms)
/-- The elements of an array, with the space around each. -/
inductive DenElements : Text → List JVal → Prop
  | one {w v u j} : Ws w → Den v j → Ws u → DenElements (w ++ (v ++ u)) [j]
  | more {t es w v u j} : DenElements t es → Ws w → Den v j → Ws u →
      DenElements (t ++ 0x2C#u8 :: (w ++ (v ++ u))) (es ++ [j])
/-- The members of an object, with the space around each name and value. -/
inductive DenMembers : Text → List (Text × JVal) → Prop
  | one {n cs w v u j} : NameDen n cs → Ws w → Den v j → Ws u →
      DenMembers (n ++ (w ++ (v ++ u))) [(cs, j)]
  | more {t ms n cs w v u j} : DenMembers t ms → NameDen n cs → Ws w → Den v j → Ws u →
      DenMembers (t ++ 0x2C#u8 :: (n ++ (w ++ (v ++ u)))) (ms ++ [(cs, j)])
end

theorem NameDen.name {n cs} (h : NameDen n cs) : Name n := by
  obtain ⟨w, u, rfl, hw, hc, hu⟩ := h
  exact ⟨w, _, u, rfl, hw, ⟨cs, rfl, hc⟩, hu⟩

theorem name_den {n} (h : Name n) : ∃ cs, NameDen n cs := by
  obtain ⟨w, s, u, rfl, hw, ⟨cs, rfl, hc⟩, hu⟩ := h
  exact ⟨cs, w, u, rfl, hw, hc, hu⟩

mutual
theorem Den.value {v j} : Den v j → Value v
  | .null => .literal (.inl rfl)
  | .tru => .literal (.inr (.inl rfl))
  | .fls => .literal (.inr (.inr rfl))
  | .number h => .number h
  | .string h => .string ⟨_, rfl, h⟩
  | .noElements h => .noElements h
  | .array h => .array h.elements
  | .noMembers h => .noMembers h
  | .object h => .object h.members
theorem DenElements.elements {t es} : DenElements t es → Elements t
  | .one hw hv hu => .one hw hv.value hu
  | .more ht hw hv hu => .more ht.elements hw hv.value hu
theorem DenMembers.members {t ms} : DenMembers t ms → Members t
  | .one hn hw hv hu => .one hn.name hw hv.value hu
  | .more ht hn hw hv hu => .more ht.members hn.name hw hv.value hu
end

mutual
theorem den_of_value {v} : Value v → ∃ j, Den v j
  | .literal h => by
    rcases h with rfl | rfl | rfl
    exacts [⟨_, .null⟩, ⟨_, .tru⟩, ⟨_, .fls⟩]
  | .number h => ⟨_, .number h⟩
  | .string ⟨_, rfl, h⟩ => ⟨_, .string h⟩
  | .noElements h => ⟨_, .noElements h⟩
  | .array h => let ⟨_, h⟩ := den_of_elements h; ⟨_, .array h⟩
  | .noMembers h => ⟨_, .noMembers h⟩
  | .object h => let ⟨_, h⟩ := den_of_members h; ⟨_, .object h⟩
theorem den_of_elements {t} : Elements t → ∃ es, DenElements t es
  | .one hw hv hu => let ⟨_, hv⟩ := den_of_value hv; ⟨_, .one hw hv hu⟩
  | .more ht hw hv hu =>
    let ⟨_, ht⟩ := den_of_elements ht
    let ⟨_, hv⟩ := den_of_value hv
    ⟨_, .more ht hw hv hu⟩
theorem den_of_members {t} : Members t → ∃ ms, DenMembers t ms
  | .one hn hw hv hu =>
    let ⟨_, hn⟩ := name_den hn
    let ⟨_, hv⟩ := den_of_value hv
    ⟨_, .one hn hw hv hu⟩
  | .more ht hn hw hv hu =>
    let ⟨_, ht⟩ := den_of_members ht
    let ⟨_, hn⟩ := name_den hn
    let ⟨_, hv⟩ := den_of_value hv
    ⟨_, .more ht hn hw hv hu⟩
end

/-! ## Strings -/

/-- The UTF-8 octets of the character `c` stands for. -/
def charOctets (c : Nat) : Text := json.utf8 (String.singleton (Char.ofNat c))

/-- `Unescapes cs d`: the characters `cs` of a string, escapes as written, stand for the string of
UTF-8 octets `d`. An unescaped octet stands for itself, and an escape for its character (section
7), a surrogate pair for the one character past the Basic Multilingual Plane. -/
inductive Unescapes : Text → Text → Prop
  | nil : Unescapes [] []
  | plain {b t d} : 0x20 ≤ b.val → b.val ≠ 0x22 → b.val ≠ 0x5C → Unescapes t d →
      Unescapes (b :: t) (b :: d)
  | escape {e c t d} : Decodes e c → Unescapes t d →
      Unescapes (0x5C#u8 :: (e ++ t)) (charOctets c ++ d)

/-- `j` is a string that stands for the UTF-8 octets `d`. -/
def IsString (j : JVal) (d : Text) : Prop := ∃ cs, j = .str cs ∧ Unescapes cs d

end json.rfc8259
