/-
The Lean model of the tor1 relay cell crypto's layer loops, for the parity runner
(`Parity.lean`). `run` gives a vector's result line, its kind first, or the kind and `error` for
a line the kind cannot read.

The tor1 kinds (`parity/tor1.py` writes them and documents their fields) run the relay cell
crypto's specification (`AnonRpcTor.Spec.Tor1`), whose layer loops Aeneas cannot extract from
`ClientCrypt::encrypt` and `decrypt`, with the primitives tor-spec names ("Preliminaries",
`#ciphers` and `#hash`): AES-128 in counter mode with an all-zero IV, from FIPS 197 (`Aead.Spec.Aes`),
and SHA-1, from FIPS 180-4 (`Rsa.Vectors.Sha1`).

- `tor1-send`: `wrap` with each layer's forward state, for each body in turn; each result is the
  encrypted cell and the digest, `cell:digest`.
- `tor1-reply`: `wrap` with the relays' backward states, then `peel` with the client's; each result
  is the cell, the recognizing hop, the digest and the body, `cell:hop:digest:body`, or
  `cell:none:body` when no hop recognizes it.
- `tor1-recv`: `peel` with the client's backward states, for each cell in turn; each result is
  `hop:digest:body` or `none:body`.
- `tor1-through`: `through` with each layer's forward state, for each body in turn; each result
  is the encrypted cell. `ClientCrypt::encrypt_through` runs the same loop past every layer.
-/
import AnonRpcTor.Spec.Crypt
import Aead.Spec.Aes
import Rsa.Vectors.Sha1

open AnonRpcTor.Spec.Tor1

namespace Parity.Tor1

/-- The value of a hexadecimal digit. -/
def digit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- The octets of a hexadecimal string. -/
def ofHex (s : String) : Option (List Nat) :=
  let rec go : List Char → Option (List Nat)
    | [] => some []
    | [_] => none
    | a :: b :: rest => do
      let hi ← digit a
      let lo ← digit b
      let tail ← go rest
      some ((16 * hi + lo) :: tail)
  go s.toList

/-- Octets in lower-case hexadecimal. -/
def toHex (b : List Nat) : String :=
  let d (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'
  String.ofList (b.flatMap fun x => [d (x / 16 % 16), d (x % 16)])

/-- A comma-separated list of hexadecimal strings. -/
def ofHexList (s : String) : Option (List (List Nat)) :=
  (s.splitOn ",").mapM ofHex

/-- SHA-1 of octets. -/
def sha1 (m : List Nat) : List Nat :=
  (Rsa.Vectors.Sha1.sha1 ⟨(m.map Nat.toUInt8).toArray⟩).toList.map UInt8.toNat

/-- The first `n` octets of AES-128-CTR's keystream for `key` with an all-zero IV: block `i` is
the encryption of the counter `i` as 16 big-endian octets. -/
def keystream (key : List Nat) (n : Nat) : Array Nat :=
  let w := Aead.Spec.Aes.keyExpansion 4 10 ⟨(key.map Nat.toUInt8).toArray⟩
  (List.range ((n + 15) / 16)).foldl (fun acc i =>
    let counter : Aead.Spec.Aes.State := Vector.ofFn fun j => (i >>> (8 * (15 - j.val))).toUInt8
    acc ++ (Aead.Spec.Aes.cipher counter 10 w).toArray.map UInt8.toNat) #[]

/-- Keystream octet `i` of a precomputed keystream. -/
def lookup (ks : Array Nat) (i : Nat) : Nat := ks.getD i 0

/-- The layers of key materials, with keystreams long enough for `n` octets. Each layer's two
keystreams are computed once, before `layerOf` takes them. -/
def layers (materials : List (List Nat)) (n : Nat) : List Layer :=
  materials.map fun m =>
    let kf := (m.drop (2 * sha1Len)).take keyLen
    let kb := (m.drop (2 * sha1Len + keyLen)).take keyLen
    let tf := keystream kf n
    let tb := keystream kb n
    (layerOf sha1 (fun k => if k = kf then lookup tf else lookup tb) m).1

/-- The fields `key=value` after a vector's kind. -/
def field (fields : List String) (key : String) : Option String :=
  fields.findSome? fun f =>
    match f.splitOn "=" with
    | [k, v] => if k = key then some v else none
    | _ => none

def send (fields : List String) : Option String := do
  let hop ← (← field fields "hop").toNat?
  let materials ← ofHexList (← field fields "layers")
  let bodies ← ofHexList (← field fields "bodies")
  let hops := (layers materials (bodies.length * 509)).map (·.forward)
  let (_, out) ← bodies.foldlM (fun (hops, out) b => do
    let (tag, cell, hops') ← wrap hops hop b
    pure (hops', out ++ [toHex cell ++ ":" ++ toHex tag])) (hops, [])
  pure (",".intercalate out)

/-- One `peel` result. -/
def received : Option (Nat × List Nat) × List Nat → String
  | (some (i, t), b) => toString i ++ ":" ++ toHex t ++ ":" ++ toHex b
  | (none, b) => "none:" ++ toHex b

def reply (fields : List String) : Option String := do
  let hop ← (← field fields "hop").toNat?
  let relayMaterials ← ofHexList (← field fields "relays")
  let clientMaterials ← ofHexList (← field fields "client")
  let bodies ← ofHexList (← field fields "bodies")
  let n := bodies.length * 509
  let relays := (layers relayMaterials n).map (·.backward)
  let client := (layers clientMaterials n).map (·.backward)
  let (_, _, out) ← bodies.foldlM (fun (relays, client, out) b => do
    let (_, cell, relays') ← wrap relays hop b
    let (res, body, client') := peel client cell
    pure (relays', client', out ++ [toHex cell ++ ":" ++ received (res, body)]))
    (relays, client, [])
  pure (",".intercalate out)

def recv (fields : List String) : Option String := do
  let materials ← ofHexList (← field fields "layers")
  let cells ← ofHexList (← field fields "cells")
  let client := (layers materials (cells.length * 509)).map (·.backward)
  let (_, out) := cells.foldl (fun (client, out) c =>
    let (res, body, client') := peel client c
    (client', out ++ [received (res, body)])) (client, [])
  pure (",".intercalate out)

def through (fields : List String) : Option String := do
  let materials ← ofHexList (← field fields "layers")
  let bodies ← ofHexList (← field fields "bodies")
  let hops := (layers materials (bodies.length * 509)).map (·.forward)
  let (_, out) := bodies.foldl (fun (hops, out) b =>
    let (cell, hops') := AnonRpcTor.Spec.Tor1.through hops b
    (hops', out ++ [toHex cell])) (hops, [])
  pure (",".intercalate out)

/-- One vector's result line: its kind, then the kind's result, or `error` for a line the kind
cannot read. -/
def run (line : String) : String :=
  match line.splitOn " " with
  | kind :: fields =>
    let result := match kind with
      | "tor1-send" => send fields
      | "tor1-reply" => reply fields
      | "tor1-recv" => recv fields
      | "tor1-through" => through fields
      | _ => none
    kind ++ " " ++ result.getD "error"
  | [] => "error"

end Parity.Tor1
