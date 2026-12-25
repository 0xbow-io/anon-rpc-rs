/-
The decided example: `from_slice::<Value>` reads `{"b":1,"a":2}` to `Ok`, with the value it
denotes, from `value_from_slice_denotes` with no evaluation of the loop.
-/
module
public import Json.Proofs.ValueComplete
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json
open rfc8259

/-- The octets of `{"b":1,"a":2}`. -/
def exampleText : List Std.U8 :=
  [0x7B#u8, 0x22#u8, 0x62#u8, 0x22#u8, 0x3A#u8, 0x31#u8, 0x2C#u8, 0x22#u8, 0x61#u8, 0x22#u8,
    0x3A#u8, 0x32#u8, 0x7D#u8]

/-- The text `{"b":1,"a":2}`. -/
def exampleBytes : Slice Std.U8 := Slice.from exampleText (by simp [exampleText]; scalar_tac)

theorem example_val : exampleBytes.val = exampleText := Slice.from_val _ _

theorem example_fits : scan.Fits exampleBytes := by
  unfold scan.Fits; rw [example_val]; simp [exampleText]; scalar_tac

theorem example_valid : utf8.Valid exampleBytes.val := by
  rw [example_val]
  exact ⟨['{', '"', 'b', '"', ':', '1', ',', '"', 'a', '"', ':', '2', '}'], by decide⟩

/-- What `{"b":1,"a":2}` denotes: the members `"b": 1` and `"a": 2`, in that order. -/
def exampleVal : JVal := .obj [([0x62#u8], .num [0x31#u8]), ([0x61#u8], .num [0x32#u8])]

theorem ex_ws : Ws [] := fun _ h => by cases h

theorem ex_name (b : Std.U8) (h1 : 0x20 ≤ b.val) (h2 : b.val ≠ 0x22) (h3 : b.val ≠ 0x5C) :
    NameDen [0x22#u8, b, 0x22#u8, 0x3A#u8] [b] :=
  ⟨[], [], rfl, ex_ws, .unescaped h1 h2 h3 .nil, ex_ws⟩

theorem ex_digit (d : Std.U8) (h1 : 0x31 ≤ d.val) (h2 : d.val ≤ 0x39) : Number [d] :=
  .inl ⟨[d], [], [], rfl, .inr ⟨d, [], rfl, h1, h2, fun _ h => by cases h⟩, .inl rfl, .inl rfl⟩

theorem ex_doc : read.Document exampleText exampleVal := by
  refine ⟨[], exampleText, [], by simp, ex_ws, ?_, ex_ws⟩
  have h := Den.object (DenMembers.more
    (DenMembers.one (ex_name 0x62#u8 (by decide) (by decide) (by decide)) ex_ws
      (Den.number (ex_digit 0x31#u8 (by decide) (by decide))) ex_ws)
    (ex_name 0x61#u8 (by decide) (by decide) (by decide)) ex_ws
      (Den.number (ex_digit 0x32#u8 (by decide) (by decide))) ex_ws)
  simpa [exampleText, exampleVal] using h

theorem ex_within : Within 127 exampleVal := .obj (.cons .num (.cons .num .nil))

/-- An unescaped octet stands for itself. -/
theorem ex_unesc {b : Std.U8} (hb : b.val ≠ 0x5C) {d : Text} (h : Unescapes [b] d) : d = [b] := by
  generalize hx : [b] = x at h
  cases h with
  | nil => cases hx
  | plain _ _ _ h' =>
    cases hx
    generalize hy : ([] : Text) = y at h'
    cases h' with
    | nil => rfl
    | plain => cases hy
    | escape => rename_i e t _ _ _; cases e <;> cases t <;> simp at hy
  | escape =>
    rename_i e c t d' _ _
    simp only [List.cons.injEq] at hx
    exact absurd (by rw [hx.1]; rfl) hb

theorem ex_num (d : Std.U8) (h1 : 0x31 ≤ d.val) (h2 : d.val ≤ 0x39) (u : Std.U64)
    (hu : u.val = d.val - 0x30) : NumAccepted [d] :=
  ⟨.U64 u, ⟨.PosInt u⟩, .inl ⟨rfl, .inr ⟨d, [], rfl, h1, h2, fun _ h => by cases h⟩,
    by rw [hu]; simp [scan.valueFrom, scan.shift]⟩, rfl⟩

theorem ex_decodable : Decodable exampleVal := by
  refine .obj ?_ ?_ ?_
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨"b", by rw [show utf8 "b" = [0x62#u8] by decide]; exact .plain (by decide) (by decide) (by decide) .nil⟩
    · exact ⟨"a", by rw [show utf8 "a" = [0x61#u8] by decide]; exact .plain (by decide) (by decide) (by decide) .nil⟩
  · rw [not_repeats_iff]
    refine List.pairwise_pair.mpr ?_
    intro d h1 h2
    have e1 := ex_unesc (by decide) h1
    have e2 := ex_unesc (by decide) h2
    rw [e1] at e2
    simp at e2
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact .num (ex_num 0x31#u8 (by decide) (by decide) 1#u64 (by decide))
    · exact .num (ex_num 0x32#u8 (by decide) (by decide) 2#u64 (by decide))

/-- **The decided example.** `from_slice::<Value>` reads `{"b":1,"a":2}` to `Ok x`, and `x` is the
value it denotes: an object whose members are `"b": 1` and `"a": 2`. -/
theorem example_from_slice :
    ∃ x, from_slice value.Value.Insts.JsonDeDecode exampleBytes = ok (.Ok x) ∧ Denotes exampleVal x :=
  value_from_slice_denotes example_fits example_valid (by rw [example_val]; exact ex_doc) ex_within ex_decodable

end json
