/-
The client's persistent state files, written from `src/path/README.md` ("Persistent state").
Guard state is the header `anon-rpc-tor-guards 1`, then one `g` line per sampled guard, in sample
order, then one `c` line per confirmed guard, in confirmation order:

    g <ed25519> <rsa> <added_s> <confirmed_s|-> <unlisted_s|-> <a.b.c.d:port> <ipv6:port|->
    c <ed25519> <rsa>

with the Ed25519 key, the RSA identity digest and the IPv6 address in hex.

Timeout state is the header `anon-rpc-tor-cbt 1`, then one `t <ms>` line per history entry, oldest
first. Both are canonical: lowercase hex, decimals without leading zeros, single spaces, a final
newline and nothing else.

The README's bounds: a file holds at most `STATE_BYTES_MAX` octets; a guard file at most two lines
per sampled guard past its header and at most `SAMPLE_MAX` sampled guards; a timeout file at most
`TIME_HISTORY_LEN` entries. A decimal is below `2 ^ 64`, a timeout entry below `2 ^ 32`, an IPv4
octet below 256 and a port below 65536. No two sampled guards share an Ed25519 or an RSA identity,
and a confirmed guard is a sampled guard, confirmed once.

A refusal names the first rule the file breaks, reading from the top: its length, its final
newline, its header, its line count, then each line in order, its number counted from 1 at the
header; the identity overlap last.
-/
import Mathlib.Data.List.Basic

namespace AnonRpcTor.Spec.State

/-- `STATE_BYTES_MAX`. -/
def stateBytesMax : Nat := 131072

/-- `SAMPLE_MAX`. -/
def sampleMax : Nat := 256

/-- `TIME_HISTORY_LEN`. -/
def timeHistoryLen : Nat := 1000

/-- Why a state file is refused. -/
inductive Error where
  | tooLong
  | missingNewline
  | badHeader
  | tooManyLines
  | badLine (line : Nat)
  | unknownConfirmed (line : Nat)
  | duplicateConfirmed (line : Nat)
  | tooManyGuards
  | overlappingIds
  deriving DecidableEq, Repr

/-- The ASCII codes of a string. -/
def ascii (s : String) : List Nat := s.toList.map Char.toNat

/-- A decimal field: one or more digits, no leading zero but `0` itself, below `2 ^ 64`. -/
def decimal (f : List Nat) : Option Nat :=
  if f ≠ [] ∧ f.all (fun c => 48 ≤ c ∧ c ≤ 57) ∧ (f.length = 1 ∨ f.head? ≠ some 48) then
    let v := f.foldl (fun a c => 10 * a + (c - 48)) 0
    if v < 2 ^ 64 then some v else none
  else none

/-- The value of a lowercase hexadecimal digit. -/
def hexDigit (c : Nat) : Option Nat :=
  if 48 ≤ c ∧ c ≤ 57 then some (c - 48)
  else if 97 ≤ c ∧ c ≤ 102 then some (c - 87)
  else none

/-- The octets lowercase hexadecimal spells. -/
def unhex : List Nat → Option (List Nat)
  | [] => some []
  | a :: b :: rest => do
    let hi ← hexDigit a
    let lo ← hexDigit b
    let tail ← unhex rest
    some ((16 * hi + lo) :: tail)
  | [_] => none

/-- `n` octets in lowercase hexadecimal. -/
def hexOctets (n : Nat) (f : List Nat) : Option (List Nat) :=
  if f.length = 2 * n then unhex f else none

/-- A port: a decimal below 65536. -/
def port (f : List Nat) : Option Nat := do
  let v ← decimal f
  if v < 65536 then some v else none

/-- `a.b.c.d:port`, each octet a decimal below 256. -/
def ipv4 (f : List Nat) : Option (List Nat × Nat) :=
  let host := f.takeWhile (· ≠ 58)
  match f.drop host.length with
  | 58 :: rest => do
    let parts := host.splitOn 46
    if parts.length = 4 then
      let octets ← parts.mapM fun p => do
        let v ← decimal p
        if v < 256 then some v else none
      let p ← port rest
      some (octets, p)
    else none
  | _ => none

/-- `-` for none, or 16 octets in hex, `:` and a port. -/
def ipv6 (f : List Nat) : Option (Option (List Nat × Nat)) :=
  if f = ascii "-" then some none
  else match f.drop 32 with
    | 58 :: rest => do
      let ip ← hexOctets 16 (f.take 32)
      let p ← port rest
      some (some (ip, p))
    | _ => none

/-- `-` for none, or a decimal. -/
def optional (f : List Nat) : Option (Option Nat) :=
  if f = ascii "-" then some none else (decimal f).map some

/-- A guard's identities: its Ed25519 key, then its RSA identity digest. -/
abbrev Ids := List Nat × List Nat

/-- The Ed25519 key in 64 hex digits and the RSA digest in 40. -/
def ids (ed rsa : List Nat) : Option Ids := do
  let e ← hexOctets 32 ed
  let r ← hexOctets 20 rsa
  some (e, r)

/-- A sampled guard as its `g` line records it. -/
structure Guard where
  ids : Ids
  added : Nat
  confirmed : Option Nat
  unlisted : Option Nat
  ipv4 : List Nat × Nat
  ipv6 : Option (List Nat × Nat)
  deriving DecidableEq, Repr

/-- The fields of a `g` line after its `g`. -/
def guardLine : List (List Nat) → Option Guard
  | [_, ed, rsa, added, confirmed, unlisted, v4, v6] => do
    let i ← ids ed rsa
    let a ← decimal added
    let c ← optional confirmed
    let u ← optional unlisted
    let four ← ipv4 v4
    let six ← ipv6 v6
    some ⟨i, a, c, u, four, six⟩
  | _ => none

/-- The lines after the header, each with its number, or the refusal of the file as a whole. -/
def lines (input header : List Nat) (linesMax : Nat) : Except Error (List (List Nat × Nat)) :=
  if input.length > stateBytesMax then .error .tooLong
  else if input.getLast? ≠ some 10 then .error .missingNewline
  else match input.dropLast.splitOn 10 with
    | first :: rest =>
      if first ≠ header then .error .badHeader
      else if rest.length > linesMax then .error .tooManyLines
      else .ok (rest.zipIdx 2)
    | [] => .error .badHeader

/-- One line of a guard file, read into the guards and confirmations before it. -/
def guardStep (state : List Guard × List Ids) (entry : List Nat × Nat) :
    Except Error (List Guard × List Ids) :=
  let (sample, confirmed) := state
  let (line, n) := entry
  let f := line.splitOn 32
  if f.head? = some (ascii "g") ∧ f.length = 8 ∧ confirmed = [] then
    match guardLine f with
    | some g =>
      if sample.length + 1 > sampleMax then .error .tooManyGuards
      else .ok (sample ++ [g], confirmed)
    | none => .error (.badLine n)
  else match f with
    | [c, ed, rsa] =>
      if c ≠ ascii "c" then .error (.badLine n)
      else match ids ed rsa with
        | none => .error (.badLine n)
        | some i =>
          if ¬ sample.any (·.ids = i) then .error (.unknownConfirmed n)
          else if i ∈ confirmed then .error (.duplicateConfirmed n)
          else .ok (sample, confirmed ++ [i])
    | _ => .error (.badLine n)

/-- Two guards share an identity. -/
def overlaps (a b : Guard) : Bool := a.ids.1 = b.ids.1 ∨ a.ids.2 = b.ids.2

/-- A guard file's sampled guards and confirmed identities, or why it is refused. -/
def decodeGuards (input : List Nat) : Except Error (List Guard × List Ids) := do
  let ls ← lines input (ascii "anon-rpc-tor-guards 1") (2 * sampleMax)
  let (sample, confirmed) ← ls.foldlM guardStep ([], [])
  if sample.Pairwise (fun a b => overlaps a b = false) then .ok (sample, confirmed)
  else .error .overlappingIds

/-- One line of a timeout file, read into the entries before it. -/
def cbtStep (times : List Nat) (entry : List Nat × Nat) : Except Error (List Nat) :=
  let (line, n) := entry
  match line with
  | 116 :: 32 :: d =>
    match decimal d with
    | some v =>
      if v < 2 ^ 32 then
        if times.length + 1 > timeHistoryLen then .error .tooManyLines else .ok (times ++ [v])
      else .error (.badLine n)
    | none => .error (.badLine n)
  | _ => .error (.badLine n)

/-- A timeout file's history, oldest first, or why it is refused. -/
def decodeCbt (input : List Nat) : Except Error (List Nat) := do
  let ls ← lines input (ascii "anon-rpc-tor-cbt 1") timeHistoryLen
  ls.foldlM cbtStep []

end AnonRpcTor.Spec.State
