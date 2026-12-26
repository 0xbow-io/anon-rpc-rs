/-
What the client writes: a request head (RFC 9112 3 and 5) and a chunked request body
(RFC 9112 7.1), as octets over naturals.

RFC 9112 2.1 writes a request head as a request line, field lines each ended by CRLF, and an
empty line. The request line (3) is `method SP request-target SP HTTP-version CRLF`, with the
method a token (RFC 9110 9.1, 5.6.2). A field line (5) is `field-name ":" OWS field-value OWS`,
with the name a token (RFC 9110 5.1) and the value field-vchar, SP and HTAB, where field-vchar is
visible ASCII or obs-text, an octet from 0x80 (RFC 9110 5.5). The client writes one SP after the
colon and none after the value, so a value with SP or HTAB at either end reads back without them,
as RFC 9112 5 strips OWS: those octets are OWS, not part of the value.

RFC 9112 7.1 writes a chunk as its size in hex, CRLF, that many data octets and CRLF, and the
last chunk as size zero, an empty trailer section and CRLF. The client writes the size in
uppercase hex without leading zeros and no extensions, and writes no chunk for empty data, since
a chunk of size zero ends the body.

The crate's differences from these rules are named definitions below, with the row of
`libs/http1/README.md` they come from.
-/
import Http1.Spec.Chunked

namespace Http1.Request

open Http1.Chunked

/-! ## The request head (RFC 9112 3, 5; RFC 9110 5.1, 5.5, 5.6.2) -/

/-- **Difference** (README "Differences from httparse and hyper", "Request target with `"`, `<`,
...": hyper's `http::Uri` refuses it; http1 writes it): an octet of a request target is any
visible ASCII octet, 0x21 to 0x7E, where RFC 9112 3.2 allows only the octets of its four forms.
The check refuses exactly the octets that could break the request line: controls, SP and octets
from 0x80. -/
def targetByte (b : Nat) : Bool := 33 ≤ b && b ≤ 126

/-- The most field lines the client writes (README "Limits", `REQUEST_HEADERS_MAX`). -/
def headersMax : Nat := 100

/-- Why the client writes no head. -/
inductive Refusal where
  | method
  | target
  | headerName
  | headerValue
  | tooManyHeaders
  deriving DecidableEq, Repr

/-- The refusal for a field line, if any: a name that is empty or no token, or a value with an
octet that is no field-vchar, SP or HTAB. -/
def fieldRefusal (f : List Nat × List Nat) : Option Refusal :=
  if f.1 = [] || !f.1.all isTchar then some .headerName
  else if !f.2.all isFieldByte then some .headerValue
  else none

/-- A field line: `name ": " value CRLF`. -/
def fieldLine (f : List Nat × List Nat) : List Nat := f.1 ++ [58, 32] ++ f.2 ++ [13, 10]

/-- The head's octets: the request line in HTTP/1.1, the field lines in order, the empty line. -/
def headBytes (method target : List Nat) (fields : List (List Nat × List Nat)) : List Nat :=
  method ++ [32] ++ target ++ ascii " HTTP/1.1\r\n" ++ (fields.map fieldLine).flatten ++ [13, 10]

/-- The head the client writes for a method, a target and field lines, or why it writes none:
the first of an empty or non-token method, an empty target or one with an octet that is no
`targetByte`, more than `headersMax` field lines, and the first field line's refusal. -/
def requestHead (method target : List Nat) (fields : List (List Nat × List Nat)) :
    Except Refusal (List Nat) :=
  if method = [] || !method.all isTchar then .error .method
  else if target = [] || !target.all targetByte then .error .target
  else if headersMax < fields.length then .error .tooManyHeaders
  else match fields.findSome? fieldRefusal with
    | some r => .error r
    | none => .ok (headBytes method target fields)

/-- No octet of a token, a target or a field value is CR, LF or NUL, so a written head has CRLF
only where `headBytes` puts it: the head holds exactly the given request line and fields. -/
theorem clean_tchar (b : Nat) (h : isTchar b = true) : b ≠ 0 ∧ b ≠ 10 ∧ b ≠ 13 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> revert h <;> decide

theorem clean_target (b : Nat) (h : targetByte b = true) : b ≠ 0 ∧ b ≠ 10 ∧ b ≠ 13 := by
  simp only [targetByte, Bool.and_eq_true, decide_eq_true_eq] at h; omega

theorem clean_value (b : Nat) (h : isFieldByte b = true) : b ≠ 0 ∧ b ≠ 10 ∧ b ≠ 13 := by
  simp only [isFieldByte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; omega

/-- A head written has an accepted method, target and fields. -/
theorem requestHead_ok {method target : List Nat} {fields : List (List Nat × List Nat)}
    {o : List Nat} (h : requestHead method target fields = .ok o) :
    o = headBytes method target fields ∧ method ≠ [] ∧ (∀ b ∈ method, isTchar b = true) ∧
      target ≠ [] ∧ (∀ b ∈ target, targetByte b = true) ∧ fields.length ≤ headersMax ∧
      ∀ f ∈ fields, f.1 ≠ [] ∧ (∀ b ∈ f.1, isTchar b = true) ∧
        ∀ b ∈ f.2, isFieldByte b = true := by
  unfold requestHead at h
  split_ifs at h with h1 h2 h3
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_false,
    not_or, not_exists, not_and, Bool.not_eq_false, Bool.not_eq_true] at h1 h2
  split at h
  · cases h
  · rename_i hn
    cases h
    refine ⟨rfl, h1.1, fun b hb => ?_, h2.1, fun b hb => ?_, by omega, fun f hf => ?_⟩
    · by_contra hc; exact absurd (h1.2 b hb) (by simpa using hc)
    · by_contra hc; exact absurd (h2.2 b hb) (by simpa using hc)
    · have := List.findSome?_eq_none_iff.mp hn f hf
      unfold fieldRefusal at this
      split_ifs at this with ha hb
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_false,
        not_or, not_exists, not_and, Bool.not_eq_false, Bool.not_eq_true] at ha hb
      refine ⟨ha.1, fun b hb' => ?_, fun b hb' => ?_⟩
      · by_contra hc; exact absurd (ha.2 b hb') (by simpa using hc)
      · by_contra hc; exact absurd (hb b hb') (by simpa using hc)

/-! ## The chunked request body (RFC 9112 7.1) -/

/-- An uppercase hex digit's octet. -/
def hexChar (d : Nat) : Nat := if d < 10 then 48 + d else 55 + d

/-- `hexVals` with `k` turns to spend. -/
def hexAux : Nat → Nat → List Nat
  | 0, n => [n]
  | k + 1, n => if n < 16 then [n] else hexAux k (n / 16) ++ [n % 16]

/-- The hex digits of a size, most significant first, without leading zeros. -/
def hexVals (n : Nat) : List Nat := hexAux n n

theorem hexAux_stable (k₁ k₂ n : Nat) (h₁ : n ≤ k₁) (h₂ : n ≤ k₂) :
    hexAux k₁ n = hexAux k₂ n := by
  induction k₁ generalizing k₂ n with
  | zero =>
    have : n = 0 := by omega
    subst this; cases k₂ <;> simp [hexAux]
  | succ j ih =>
    cases k₂ with
    | zero => have : n = 0 := by omega
              subst this; simp [hexAux]
    | succ i =>
      simp only [hexAux]
      split_ifs with h
      · rfl
      · rw [ih i (n / 16) (by omega) (by omega)]

/-- The digits of a size: the size itself below 16, else the digits of its sixteenths and its
last digit. -/
theorem hexVals_eq (n : Nat) :
    hexVals n = if n < 16 then [n] else hexVals (n / 16) ++ [n % 16] := by
  unfold hexVals
  cases n with
  | zero => simp [hexAux]
  | succ m =>
    simp only [hexAux]
    split_ifs with h
    · rfl
    · rw [hexAux_stable m ((m + 1) / 16) ((m + 1) / 16) (by omega) (le_refl _)]

/-- The chunk for data: its size in uppercase hex, CRLF, the data and CRLF; nothing for no data,
since a chunk of size zero is the last chunk. -/
def chunk (data : List Nat) : List Nat :=
  if data = [] then [] else (hexVals data.length).map hexChar ++ [13, 10] ++ data ++ [13, 10]

/-- The last chunk and an empty trailer section: `0\r\n\r\n`. -/
def lastChunk : List Nat := ascii "0\r\n\r\n"

/-- A chunked body: a chunk for each piece of data, then the last chunk. -/
def chunkedBody (pieces : List (List Nat)) : List Nat := (pieces.map chunk).flatten ++ lastChunk

/-- Where the decoder is between chunks. -/
def between (e f : Nat) : St := ⟨.size 0 0 .digits, 0, 0, e, f⟩

example : chunk (ascii "Wiki") = ascii "4\r\nWiki\r\n" := by decide
example : (hexVals 4096).map hexChar = ascii "1000" := by decide
example : (hexVals 255).map hexChar = ascii "FF" := by decide
example : chunkedBody [ascii "Wiki", [], ascii "pedia"] =
    ascii "4\r\nWiki\r\n5\r\npedia\r\n0\r\n\r\n" := by decide
example : feed init (chunkedBody [ascii "Wiki", ascii "pedia"]) =
    some (⟨.done, 0, 2, 0, 0⟩, ascii "Wikipedia", 24) := by decide

end Http1.Request
