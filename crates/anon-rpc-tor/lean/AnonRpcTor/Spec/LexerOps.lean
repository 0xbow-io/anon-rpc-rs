/-
What the lexer's octet positions rely on in the text. RFC 3629 section 3: in UTF-8 an octet below
0x80 is a whole character, so the octet after it starts a character and is never a continuation
octet (0x80..=0xBF). `asciiBounded` states that of a text, which every UTF-8 text meets
(`str::from_utf8`'s `Ok`).
-/
namespace AnonRpcTor.Spec.Netdoc

/-- No continuation octet follows an octet below 0x80. -/
def asciiBounded (t : List Nat) : Prop :=
  ∀ i, i + 1 < t.length → t[i]! < 0x80 → ¬ (0x80 ≤ t[i + 1]! ∧ t[i + 1]! < 0xC0)

/-- The text "a\nb\n" meets it; an LF followed by 0x80 does not. -/
example : asciiBounded [97, 10, 98, 10] := by
  intro i hi ha; simp only [List.length_cons, List.length_nil] at hi
  match i, hi with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide

example : ¬ asciiBounded [10, 0x80] := fun h => h 0 (by decide) (by decide) (by decide)

end AnonRpcTor.Spec.Netdoc
