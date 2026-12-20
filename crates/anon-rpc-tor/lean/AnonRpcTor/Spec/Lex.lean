/-
The directory documents' meta-format, written from dir-spec "netdoc syntax" (`netdoc.md`,
`#netdoc-syntax`):

    Document ::= (Item | NL)+
    Item ::= KeywordLine Object?
    KeywordLine ::= (Opt WS)? ItemKeyword (WS Arguments)? NL
    Keyword = KeywordStart KeywordChar*
    KeywordStart ::= 'A' ... 'Z' | 'a' ... 'z' | '0' ... '9'
    KeywordChar ::= KeywordStart | '-'
    WS = (SP | TAB)+
    Arguments ::= Argument (WS Argument)*, Argument ::= ArgumentChar+, where an ArgumentChar
      is any UTF-8 character but NL, NUL, TAB and SP
    Object ::= BeginLine Base64-encoded-data EndLine
    BeginLine ::= "-----BEGIN " Keyword (" " Keyword)* "-----" NL
    EndLine ::= "-----END " Keyword (" " Keyword)* "-----" NL

with NL the octet LF, and the BeginLine and EndLine of an Object using the same keyword.

It states `isKeyword` (the grammar's Keyword) and `keywordOf`, the keyword the lexer takes from a
line, with `keywordOf_keywordLine`: the lexer takes a grammar Keyword of at most 255 octets from
every KeywordLine it starts. `lex` is an executable model of `dir::lex::Lexer` (`src/dir/lex.rs`)
that the module `Parity` checks against the crate on vectors. The lexer is more lenient than the
grammar, and the model follows it:
- an empty line is refused as a line with no keyword, where `Document ::= (Item | NL)+` allows
  it between items;
- a keyword is any run of octets other than SP, HTAB and NUL, so `-----BEGIN`, a keyword that
  starts with `-`, or one with `_` or non-ASCII characters is accepted;
- a keyword longer than 255 octets is refused, where the grammar sets no limit;
- the last line may end without NL, and a CR before NL stays in the line;
- `opt` is an ordinary keyword, where the grammar makes it a prefix that implementations SHOULD
  accept and forbids it as an ItemKeyword;
- the text is a Rust `str`, so it is UTF-8 as the format requires, but only a NUL right after
  the keyword is refused: one in the arguments or an object is kept, where dir-spec says
  implementations SHOULD reject a document that holds NUL;
- an object's data is every line up to the first one that starts with `-`, with no Base64 check
  (the parsers decode it), and its labels may be any octets, not only Keywords.
-/
namespace AnonRpcTor.Spec.Netdoc

/-- The octets of an ASCII string. -/
def ascii (s : String) : List Nat := s.toList.map Char.toNat

/-- KeywordStart: an ASCII letter or digit. -/
def keywordStart (b : Nat) : Bool :=
  (0x41 ≤ b && b ≤ 0x5a) || (0x61 ≤ b && b ≤ 0x7a) || (0x30 ≤ b && b ≤ 0x39)

/-- KeywordChar: KeywordStart or `-`. -/
def keywordChar (b : Nat) : Bool := keywordStart b || b == 0x2d

/-- `Keyword = KeywordStart KeywordChar*`. -/
def isKeyword : List Nat → Bool
  | [] => false
  | b :: rest => keywordStart b && rest.all keywordChar

/-- WS's octets: SP and HTAB. -/
def isWs (b : Nat) : Bool := b == 32 || b == 9

/-- The lexer's limit on a keyword's length. -/
def keywordLenMax : Nat := 255

/-- The octets that end the lexer's keyword: SP, HTAB, and NUL, which it then refuses. -/
def keywordStop (b : Nat) : Bool := b == 32 || b == 9 || b == 0

/-- The keyword the lexer takes from a line: the octets before the first SP, HTAB or NUL, which
must be at least one and at most 255, and not followed by NUL. -/
def keywordOf (line : List Nat) : Option (List Nat) :=
  let k := line.takeWhile (fun b => !keywordStop b)
  if k = [] ∨ keywordLenMax < k.length ∨ (line.drop k.length).head? = some 0 then none else some k

/-- From a KeywordLine whose keyword has at most 255 octets, the lexer takes that keyword: the
rest of the line after a Keyword is empty or starts with WS. -/
theorem keywordOf_keywordLine (kw rest : List Nat) (hk : isKeyword kw = true)
    (hlen : kw.length ≤ keywordLenMax) (hrest : rest = [] ∨ ∃ b r, rest = b :: r ∧ isWs b = true) :
    keywordOf (kw ++ rest) = some kw := by
  have hall : ∀ b ∈ kw, keywordStop b = false := by
    intro b hb
    match kw, hk with
    | c :: tail, hk =>
      simp only [isKeyword, Bool.and_eq_true, List.all_eq_true] at hk
      simp only [keywordStop, keywordStart, keywordChar] at *
      rcases List.mem_cons.mp hb with rfl | hb
      · have := hk.1; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
      · have := hk.2 b hb; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq] at this
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
  have hne : kw ≠ [] := by intro h; subst h; simp [isKeyword] at hk
  have htake : (kw ++ rest).takeWhile (fun b => !keywordStop b) = kw := by
    rw [List.takeWhile_append_of_pos (by simpa using hall)]
    rcases hrest with rfl | ⟨b, r, rfl, hb⟩
    · simp
    · simp only [isWs] at hb
      have : keywordStop b = true := by simp only [keywordStop]; simp_all
      simp [this]
  unfold keywordOf
  simp only [htake, List.drop_left]
  rcases hrest with rfl | ⟨b, r, rfl, hb⟩
  · simp [hne]; omega
  · simp only [isWs] at hb
    have : b ≠ 0 := by intro h; subst h; simp at hb
    simp [hne, this]; omega

/-- An object: its label and its data, the lines between its delimiters. -/
structure Object where
  label : List Nat
  data : List Nat
  deriving DecidableEq, Repr

/-- An item: its keyword, its keyword line, the line after the keyword and its stop octet, and
its object. -/
structure Item where
  keyword : List Nat
  line : List Nat
  args : List Nat
  object : Option Object
  deriving DecidableEq, Repr

/-- Why the lexer refuses an item. -/
inductive LexError where
  | keyword | objectDelimiters | objectLabels | objectMissingFooter
  deriving DecidableEq, Repr

/-- The line at the front of `rest`, up to its NL, and the octets it takes with the NL; the last
line may lack the NL. -/
def peekLine (rest : List Nat) : Option (List Nat × Nat) :=
  if rest = [] then none
  else
    match rest.findIdx? (· == 10) with
    | some e => some (rest.take e, e + 1)
    | none => some (rest, rest.length)

/-- The label of a delimiter line `<start><label>-----`. -/
def delimiter (line start : List Nat) : Option (List Nat) :=
  if start.isPrefixOf line then
    let r := line.drop start.length
    if (ascii "-----").isSuffixOf r then some (r.take (r.length - 5)) else none
  else none

/-- The octets of an object's data lines: from the start of a line (`true`) or inside one
(`false`), up to the first line that starts with `-`, or `none` when the text ends first. -/
def dataLen : Bool → List Nat → Option Nat
  | _, [] => none
  | true, b :: rest => if b = 0x2d then some 0 else (dataLen (b == 10) rest).map (· + 1)
  | false, b :: rest => (dataLen (b == 10) rest).map (· + 1)

/-- The object whose BeginLine starts at `pos`, and the position after its EndLine. -/
def objectAt (text : List Nat) (pos : Nat) : Except LexError (Object × Nat) :=
  match peekLine (text.drop pos) with
  | none => .error .objectMissingFooter
  | some (begin, n) =>
    match delimiter begin (ascii "-----BEGIN ") with
    | none => .error .objectDelimiters
    | some label =>
      let start := pos + n
      match dataLen true (text.drop start) with
      | none => .error .objectMissingFooter
      | some m =>
        match peekLine (text.drop (start + m)) with
        | none => .error .objectMissingFooter
        | some (endLine, k) =>
          match delimiter endLine (ascii "-----END ") with
          | none => .error .objectDelimiters
          | some endLabel =>
            if endLabel = label then .ok (⟨label, (text.drop start).take m⟩, start + m + k)
            else .error .objectLabels

/-- The item at `pos`, and the lexer's position after it: unchanged after a refused keyword, the
end of the text after a refused object. -/
def nextItem (text : List Nat) (pos : Nat) : Except LexError (Option Item) × Nat :=
  match peekLine (text.drop pos) with
  | none => (.ok none, pos)
  | some (line, n) =>
    match keywordOf line with
    | none => (.error .keyword, pos)
    | some kw =>
      let pos := pos + n
      let args := line.drop (kw.length + 1)
      if (text.drop pos).head? = some 0x2d then
        match objectAt text pos with
        | .error e => (.error e, text.length)
        | .ok (obj, pos) => (.ok (some ⟨kw, line, args, some obj⟩), pos)
      else (.ok (some ⟨kw, line, args, none⟩), pos)

/-- The items of `text` from `pos`, each with the position after it, and how the lexer stopped:
`none` at the end, or the error. -/
def lexFrom (text : List Nat) : Nat → Nat → List (Item × Nat) × Option (LexError × Nat)
  | 0, _ => ([], none)
  | fuel + 1, pos =>
    match nextItem text pos with
    | (.ok none, _) => ([], none)
    | (.error e, pos) => ([], some (e, pos))
    | (.ok (some item), next) =>
      let (items, stop) := lexFrom text fuel next
      ((item, next) :: items, stop)

/-- The lexer over a whole text. Each item takes at least one octet, so `text.length + 1` calls
reach the end. -/
def lex (text : List Nat) : List (Item × Nat) × Option (LexError × Nat) :=
  lexFrom text (text.length + 1) 0

end AnonRpcTor.Spec.Netdoc
