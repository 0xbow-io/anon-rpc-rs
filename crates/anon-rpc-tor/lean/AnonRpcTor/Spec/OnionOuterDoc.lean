/-
The outer document's items, rend-spec-v3 section 2.4, over the netdoc items of
`Spec.OnionNetdoc`. Each of the six keywords (`outerKeywords`) appears exactly once
(`outerCount`), the netdoc `[Exactly once]` rule; `hs-descriptor`, `descriptor-lifetime`,
`revision-counter` and `signature` take an argument and no object, and
`descriptor-signing-key-cert` and `superencrypted` an object (`outerItemOk`). An item with
another keyword is ignored unless its keyword is an `@` annotation. `outerItem` is the item with
a given keyword, which the fields are read from.
-/
import AnonRpcTor.Spec.OnionNetdoc

namespace AnonRpcTor.Spec.OnionNetdoc

open AnonRpcTor.Spec.Netdoc (ascii)

/-- The position of a keyword among the six. -/
def outerIndex (kw : List Nat) : Option Nat := outerKeywords.findIdx? (· == kw)

/-- The two items that carry an object: `descriptor-signing-key-cert` and `superencrypted`. -/
def outerHasObject (i : Nat) : Bool := i == 2 || i == 4

/-- An item meets its rule: an outer item has its argument and no object, or its object; any
other item is not an annotation. -/
def outerItemOk (text : List Nat) (it : Item) : Bool :=
  match outerIndex (it.kw text) with
  | some i => if outerHasObject i then it.object.isSome
    else (it.arg text 0).isSome && it.object.isNone
  | none => (it.kw text).head? != some 64

/-- The items with the keyword at `i`. -/
def outerCount (text : List Nat) (its : List Item) (i : Nat) : Nat :=
  (its.filter (fun it => outerIndex (it.kw text) == some i)).length

/-- The item with the keyword at `i`. -/
def outerItem (text : List Nat) (its : List Item) (i : Nat) : Option Item :=
  its.find? (fun it => outerIndex (it.kw text) == some i)

/-- The document's items meet section 2.4's rules: each meets its own, and each of the six
keywords appears exactly once. -/
def outerItemsOk (text : List Nat) (its : List Item) : Prop :=
  (∀ it ∈ its, outerItemOk text it = true) ∧ ∀ i < 6, outerCount text its i = 1

/-! A document with the six items and an unknown one. -/

def outerSample : List Nat :=
  ascii ("hs-descriptor 3\ndescriptor-lifetime 180\ndescriptor-signing-key-cert\n" ++
    "-----BEGIN ED25519 CERT-----\nAAAA\n-----END ED25519 CERT-----\nrevision-counter 7\n" ++
    "x y\nsuperencrypted\n-----BEGIN MESSAGE-----\nAAAA\n-----END MESSAGE-----\nsignature s\n")

#guard (items outerSample).toOption.map (·.length) = some 7
#guard (items outerSample).toOption.map (fun its => its.all (outerItemOk outerSample)) = some true
#guard (items outerSample).toOption.map (fun its => (List.range 6).map (outerCount outerSample its))
  = some [1, 1, 1, 1, 1, 1]
#guard (items outerSample).toOption.bind (fun its => (outerItem outerSample its 3).bind
  (fun it => (it.arg outerSample 0).bind parseUnsigned)) = some 7
#guard (items outerSample).toOption.bind (fun its => (outerItem outerSample its 2).bind
  (fun it => it.object.map (fun o => o.tag.of outerSample))) = some (ascii "ED25519 CERT")
#guard outerIndex (ascii "x") = none ∧ outerIndex (ascii "signature") = some 5
#guard !outerItemOk (ascii "@a\n") ⟨⟨0, 2⟩, ⟨2, 2⟩, none⟩
#guard !outerItemOk (ascii "signature\n") ⟨⟨0, 9⟩, ⟨9, 9⟩, none⟩

end AnonRpcTor.Spec.OnionNetdoc
