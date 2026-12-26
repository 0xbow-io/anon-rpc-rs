/-
What a `Value` decoder must answer, from RFC 8259. `Den` (`Json.Proofs.Denote`) gives each value of
the grammar its `JVal`; `Denotes j x` says the `Value` `x` is what `j` stands for:

* section 3, `false`, `null` and `true` are `Bool false`, `Null` and `Bool true`;
* section 6, a number is the value serde_json's `parse_number` gives its text (`NumberValue`): a
  `u64` for a non-negative integer within one, an `i64` for a negative one, otherwise a float;
* section 7, a string is the UTF-8 octets its characters stand for (`Unescapes`);
* section 5, an array is its elements in order;
* section 4, an object is its members, each name as the octets it stands for, in any order, as a
  `Map` holds them.

Two deliberate differences from the RFC, which leaves both to the implementation:

* section 4 says the names within an object SHOULD be unique and leaves a repeated name's meaning
  open; the decoder refuses an object that repeats a name, so `Denotes` relates an object only to
  a map whose keys differ;
* section 9 lets a parser bound the nesting depth; the decoder takes containers nested at most
  `stack::DEPTH_MAX` deep (`Within`).
-/
module
public import Json.Proofs.Number
public import Json.Proofs.Denote
@[expose] public section
open Aeneas Aeneas.Std

namespace json.rfc8259

/-- The entries of a map, in the order it holds them. -/
def mapEntries : map.Map String value.Value → List (String × value.Value)
  | ⟨.Small v⟩ => v.val
  | ⟨.Large b⟩ => b.entries

/-- The `Number` a decoded number is: serde_json's `u64`, `i64` or finite float. -/
def NumberOf : number.Num → number.Number → Prop
  | .U64 u, n => n = ⟨.PosInt u⟩
  | .I64 i, n => i.val < 0 ∧ n = ⟨.NegInt i⟩
  | .F64 f, n => f.isNaN = false ∧ f.isInf = false ∧ n = ⟨.Float f⟩

mutual
/-- `Denotes j x`: the `Value` `x` is what the JSON value `j` stands for. -/
inductive Denotes : JVal → value.Value → Prop
  | null : Denotes .null .Null
  | tru : Denotes .tru (.Bool true)
  | fls : Denotes .fls (.Bool false)
  /-- Section 6. -/
  | num {t m n} : read.NumberValue t m → NumberOf m n → Denotes (.num t) (.Number n)
  /-- Section 7. -/
  | str {cs s} : Unescapes cs (utf8 s) → Denotes (.str cs) (.String s)
  /-- Section 5. -/
  | arr {es v} : DenotesAll es v.val → Denotes (.arr es) (.Array v)
  /-- Section 4: the members in some order, with keys that differ. -/
  | obj {ms ms' m} : ms'.Perm ms → DenotesMembers ms' (mapEntries m) →
      ((mapEntries m).map Prod.fst).Nodup → Denotes (.obj ms) (.Object m)
/-- An array's elements, each to its value. -/
inductive DenotesAll : List JVal → List value.Value → Prop
  | nil : DenotesAll [] []
  | cons {j js x xs} : Denotes j x → DenotesAll js xs → DenotesAll (j :: js) (x :: xs)
/-- An object's members, each name to the octets of its key and each value to its value. -/
inductive DenotesMembers : List (Text × JVal) → List (String × value.Value) → Prop
  | nil : DenotesMembers [] []
  | cons {cs j ms k x es} : Unescapes cs (utf8 k) → Denotes j x → DenotesMembers ms es →
      DenotesMembers ((cs, j) :: ms) ((k, x) :: es)
end

mutual
/-- `Within n j`: `j` nests containers at most `n` deep. -/
inductive Within : Nat → JVal → Prop
  | null {n} : Within n .null
  | tru {n} : Within n .tru
  | fls {n} : Within n .fls
  | num {n t} : Within n (.num t)
  | str {n cs} : Within n (.str cs)
  | arr {n es} : WithinAll n es → Within (n + 1) (.arr es)
  | obj {n ms} : WithinAll n (ms.map Prod.snd) → Within (n + 1) (.obj ms)
inductive WithinAll : Nat → List JVal → Prop
  | nil {n} : WithinAll n []
  | cons {n j js} : Within n j → WithinAll n js → WithinAll n (j :: js)
end

/-- Two members of an object whose names stand for the same octets. -/
def RepeatsName (ms : List (Text × JVal)) : Prop :=
  ∃ i k, ∃ hi : i < ms.length, ∃ hk : k < ms.length, i ≠ k ∧
    ∃ d, Unescapes ms[i].1 d ∧ Unescapes ms[k].1 d

/-- Section 6: the numbers the decoder takes, those whose value is a `u64`, an `i64` or a finite
float. -/
def NumAccepted (t : Text) : Prop := ∃ m n, read.NumberValue t m ∧ NumberOf m n

/-- `Decodable j`: every string and name within `j` stands for UTF-8 text (section 8.2: no lone
surrogate), no object within it repeats a name, and the decoder takes every number in it. -/
inductive Decodable : JVal → Prop
  | null : Decodable .null
  | tru : Decodable .tru
  | fls : Decodable .fls
  | num {t} : NumAccepted t → Decodable (.num t)
  | str {cs} : (∃ s, Unescapes cs (utf8 s)) → Decodable (.str cs)
  | arr {es} : (∀ j ∈ es, Decodable j) → Decodable (.arr es)
  | obj {ms} : (∀ m ∈ ms, ∃ s, Unescapes m.1 (utf8 s)) → ¬ RepeatsName ms →
      (∀ m ∈ ms, Decodable m.2) → Decodable (.obj ms)


end json.rfc8259
