/-
The grammar of RFC 8259, sections 2 to 7, on the octets of a text. Each definition follows the ABNF
production of its name. The RFC writes its string characters as code points; here an octet from
0x80 up is one octet of such a character, because the text is a Rust `str` and so valid UTF-8.
-/
module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std

namespace json.rfc8259

/-- A text, as its octets. -/
abbrev Text := List Std.U8

/-- Section 2: `ws = *( %x20 / %x09 / %x0A / %x0D )`. -/
def isWs (b : Std.U8) : Prop := b.val = 0x20 ∨ b.val = 0x09 ∨ b.val = 0x0A ∨ b.val = 0x0D
instance (b : Std.U8) : Decidable (isWs b) := by unfold isWs; infer_instance
def Ws (t : Text) : Prop := ∀ b ∈ t, isWs b

/-- RFC 5234: `DIGIT = %x30-39`. -/
def isDigit (b : Std.U8) : Prop := 0x30 ≤ b.val ∧ b.val ≤ 0x39
instance (b : Std.U8) : Decidable (isDigit b) := by unfold isDigit; infer_instance
def Digits (t : Text) : Prop := ∀ b ∈ t, isDigit b

/-- Section 6: `int = zero / ( digit1-9 *DIGIT )`. -/
def Int (t : Text) : Prop :=
  t = [0x30#u8] ∨ ∃ d ds, t = d :: ds ∧ 0x31 ≤ d.val ∧ d.val ≤ 0x39 ∧ Digits ds

/-- Section 6: `frac = decimal-point 1*DIGIT`. -/
def Frac (t : Text) : Prop := ∃ d ds, t = 0x2E#u8 :: d :: ds ∧ isDigit d ∧ Digits ds

/-- Section 6: `exp = e [ minus / plus ] 1*DIGIT`. -/
def Exp (t : Text) : Prop :=
  ∃ e sign d ds, t = e :: (sign ++ d :: ds) ∧ (e = 0x65#u8 ∨ e = 0x45#u8) ∧
    (sign = [] ∨ sign = [0x2D#u8] ∨ sign = [0x2B#u8]) ∧ isDigit d ∧ Digits ds

/-- A number past its minus sign: `int [ frac ] [ exp ]`. -/
def Unsigned (t : Text) : Prop :=
  ∃ i f e, t = i ++ (f ++ e) ∧ Int i ∧ (f = [] ∨ Frac f) ∧ (e = [] ∨ Exp e)

/-- Section 6: `number = [ minus ] int [ frac ] [ exp ]`. -/
def Number (t : Text) : Prop := Unsigned t ∨ ∃ u, t = 0x2D#u8 :: u ∧ Unsigned u

/-- RFC 5234's `HEXDIG` in either case, with its value. -/
def hexValue (b : Std.U8) : Option Nat :=
  if 0x30 ≤ b.val ∧ b.val ≤ 0x39 then some (b.val - 0x30)
  else if 0x61 ≤ b.val ∧ b.val ≤ 0x66 then some (b.val - 0x61 + 10)
  else if 0x41 ≤ b.val ∧ b.val ≤ 0x46 then some (b.val - 0x41 + 10)
  else none

/-- `4HEXDIG` with its value. -/
def Hex4 (t : Text) (n : Nat) : Prop :=
  ∃ a b c d x y z w, t = [a, b, c, d] ∧ hexValue a = some x ∧ hexValue b = some y ∧
    hexValue c = some z ∧ hexValue d = some w ∧ n = x * 0x1000 + y * 0x100 + z * 0x10 + w

/-- Section 7's two-character escapes, past the backslash, with the code point each stands for. -/
def simpleEscape (b : Std.U8) : Option Nat :=
  if b.val = 0x22 ∨ b.val = 0x5C ∨ b.val = 0x2F then some b.val
  else if b.val = 0x62 then some 0x08
  else if b.val = 0x66 then some 0x0C
  else if b.val = 0x6E then some 0x0A
  else if b.val = 0x72 then some 0x0D
  else if b.val = 0x74 then some 0x09
  else none

/-- Section 7: what follows the backslash of an escape. -/
def Escape (t : Text) : Prop :=
  (∃ b c, t = [b] ∧ simpleEscape b = some c) ∨ ∃ h n, t = 0x75#u8 :: h ∧ Hex4 h n

/-- Section 7: `*char`. -/
inductive Chars : Text → Prop
  | nil : Chars []
  | unescaped {b t} : 0x20 ≤ b.val → b.val ≠ 0x22 → b.val ≠ 0x5C → Chars t → Chars (b :: t)
  | escape {e t} : Escape e → Chars t → Chars (0x5C#u8 :: (e ++ t))

/-- Section 7: `string = quotation-mark *char quotation-mark`. -/
def Str (t : Text) : Prop := ∃ cs, t = 0x22#u8 :: (cs ++ [0x22#u8]) ∧ Chars cs

/-- The character an escape stands for (section 7): a surrogate pair is one character past the
Basic Multilingual Plane, and a surrogate outside a pair is none. -/
inductive Decodes : Text → Nat → Prop
  | simple {b c} : simpleEscape b = some c → Decodes [b] c
  | basic {h n} : Hex4 h n → ¬ (0xD800 ≤ n ∧ n ≤ 0xDFFF) → Decodes (0x75#u8 :: h) n
  | pair {h l n m} : Hex4 h n → Hex4 l m → 0xD800 ≤ n → n ≤ 0xDBFF → 0xDC00 ≤ m → m ≤ 0xDFFF →
      Decodes (0x75#u8 :: (h ++ 0x5C#u8 :: 0x75#u8 :: l))
        (0x10000 + (n - 0xD800) * 0x400 + (m - 0xDC00))

def Literal (t : Text) : Prop :=
  t = [0x6E#u8, 0x75#u8, 0x6C#u8, 0x6C#u8] ∨ t = [0x74#u8, 0x72#u8, 0x75#u8, 0x65#u8] ∨
    t = [0x66#u8, 0x61#u8, 0x6C#u8, 0x73#u8, 0x65#u8]

/-- A member's name and `name-separator` with the space around them. -/
def Name (t : Text) : Prop := ∃ w s u, t = w ++ (s ++ (u ++ [0x3A#u8])) ∧ Ws w ∧ Str s ∧ Ws u

mutual
/-- Section 3: `value = false / null / true / object / array / number / string`. -/
inductive Value : Text → Prop
  | literal {t} : Literal t → Value t
  | number {t} : Number t → Value t
  | string {t} : Str t → Value t
  /-- Section 5: `array = begin-array [ value *( value-separator value ) ] end-array`. -/
  | noElements {w} : Ws w → Value (0x5B#u8 :: (w ++ [0x5D#u8]))
  | array {t} : Elements t → Value (0x5B#u8 :: (t ++ [0x5D#u8]))
  /-- Section 4: `object = begin-object [ member *( value-separator member ) ] end-object`. -/
  | noMembers {w} : Ws w → Value (0x7B#u8 :: (w ++ [0x7D#u8]))
  | object {t} : Members t → Value (0x7B#u8 :: (t ++ [0x7D#u8]))
/-- `value *( value-separator value )` with the space around each value. -/
inductive Elements : Text → Prop
  | one {w v u} : Ws w → Value v → Ws u → Elements (w ++ (v ++ u))
  | more {t w v u} : Elements t → Ws w → Value v → Ws u →
      Elements (t ++ 0x2C#u8 :: (w ++ (v ++ u)))
/-- `member *( value-separator member )` with the space around each name and value. -/
inductive Members : Text → Prop
  | one {n w v u} : Name n → Ws w → Value v → Ws u → Members (n ++ (w ++ (v ++ u)))
  | more {t n w v u} : Members t → Name n → Ws w → Value v → Ws u →
      Members (t ++ 0x2C#u8 :: (n ++ (w ++ (v ++ u))))
end

/-- Section 2: `JSON-text = ws value ws`. -/
def JsonText (t : Text) : Prop := ∃ w v u, t = w ++ (v ++ u) ∧ Ws w ∧ Value v ∧ Ws u

end json.rfc8259
