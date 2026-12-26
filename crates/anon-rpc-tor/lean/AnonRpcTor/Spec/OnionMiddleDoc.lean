/-
The first layer's plaintext, rend-spec-v3 section 2.5.1.2, over the netdoc items of
`Spec.OnionNetdoc`. Of its four keywords (`middleKeywords`) `desc-auth-type`,
`desc-auth-ephemeral-key` and `encrypted` appear exactly once and `auth-client` at least once
(`middleItemsOk`). `desc-auth-type` and `desc-auth-ephemeral-key` take an argument, `auth-client`
three, and none of them an object; `encrypted` takes an object (`middleItemOk`). An item with
another keyword is ignored unless its keyword is an `@` annotation. `middleItem` is the first item
with a given keyword, which the fields are read from.
-/
import AnonRpcTor.Spec.OnionNetdoc

namespace AnonRpcTor.Spec.OnionNetdoc

open AnonRpcTor.Spec.Netdoc (ascii)

/-- The first layer's four keywords. -/
def middleKeywords : List (List Nat) :=
  [ascii "desc-auth-type", ascii "desc-auth-ephemeral-key", ascii "auth-client", ascii "encrypted"]

/-- The position of a keyword among the four. -/
def middleIndex (kw : List Nat) : Option Nat := middleKeywords.findIdx? (· == kw)

/-- The arguments the item at `i` takes at least. -/
def middleArgs (i : Nat) : Nat := if i == 2 then 3 else if i == 3 then 0 else 1

/-- An item meets its rule: `encrypted` has its object; the others their arguments and no
object; any other item is not an annotation. -/
def middleItemOk (text : List Nat) (it : Item) : Bool :=
  match middleIndex (it.kw text) with
  | some i => if i == 3 then it.object.isSome
    else (it.arg text (middleArgs i - 1)).isSome && it.object.isNone
  | none => (it.kw text).head? != some 64

/-- The items with the keyword at `i`. -/
def middleCount (text : List Nat) (its : List Item) (i : Nat) : Nat :=
  (its.filter (fun it => middleIndex (it.kw text) == some i)).length

/-- The first item with the keyword at `i`. -/
def middleItem (text : List Nat) (its : List Item) (i : Nat) : Option Item :=
  its.find? (fun it => middleIndex (it.kw text) == some i)

/-- The plaintext's items meet section 2.5.1.2's rules: each meets its own; `auth-client`
appears at least once and the other three exactly once. -/
def middleItemsOk (text : List Nat) (its : List Item) : Prop :=
  (∀ it ∈ its, middleItemOk text it = true) ∧ ∀ i < 4,
    if i == 2 then 1 ≤ middleCount text its i else middleCount text its i = 1

/-! A plaintext with the four items, a second `auth-client` and an unknown item. -/

def middleSample : List Nat :=
  ascii ("desc-auth-type x25519\ndesc-auth-ephemeral-key AAAA\nauth-client a b c\n" ++
    "auth-client d e f\nx y\nencrypted\n-----BEGIN MESSAGE-----\nAAAA\n-----END MESSAGE-----\n")

#guard (items middleSample).toOption.map (·.length) = some 6
#guard (items middleSample).toOption.map (fun its => its.all (middleItemOk middleSample)) = some true
#guard (items middleSample).toOption.map (fun its => (List.range 4).map (middleCount middleSample its))
  = some [1, 1, 2, 1]
#guard (items middleSample).toOption.bind (fun its => (middleItem middleSample its 0).bind
  (fun it => it.arg middleSample 0)) = some (ascii "x25519")
#guard (items middleSample).toOption.bind (fun its => (middleItem middleSample its 2).bind
  (fun it => it.arg middleSample 2)) = some (ascii "c")
#guard (items middleSample).toOption.bind (fun its => (middleItem middleSample its 3).bind
  (fun it => it.object.map (fun o => o.tag.of middleSample))) = some (ascii "MESSAGE")
#guard middleIndex (ascii "x") = none ∧ middleIndex (ascii "encrypted") = some 3
#guard !middleItemOk (ascii "auth-client a b\n") ⟨⟨0, 11⟩, ⟨12, 15⟩, none⟩

end AnonRpcTor.Spec.OnionNetdoc
