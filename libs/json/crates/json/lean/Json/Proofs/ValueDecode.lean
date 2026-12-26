/-
The `Value` decoder against RFC 8259. `LoopInv` holds the frames the build loop keeps, as the
text read since the decoder began: each frame's container so far (`Lay`), the values and entries
it holds on the pools (`Pile`), and what the frame below waits for (`Waits`). One pass keeps it or
answers (`body_step`), so every answer of the loop is a value of the text it read
(`loop_sound`). Hence `Value::decode` is sound (`value_decode_sound`): the value it answers is
one that RFC 8259 §2–§7 give the text, an object's members held once each in key order. It leaves
the pools as it found them (`value_decode_pools`), and `from_slice::<Value>` answers the value of
the one value its bytes denote (`value_from_slice_sound`).
-/
module
public import Json.Proofs.ValueRead
public import Json.Proofs.Unique
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-! ## The build loop's invariant -/

/-- A container the loop builds, as the proofs read it: the space before its opening bracket, its
text past the bracket, what that text stands for, and the values read so far. -/
inductive Lay where
  | arr (pre T : Text) (es : List JVal) (xs : List value.Value)
  | obj (pre T : Text) (ms : List (Text × JVal)) (C : List Entry)

def Lay.opener : Lay → Std.U8
  | .arr .. => 0x5B#u8
  | .obj .. => 0x7B#u8

def Lay.pre : Lay → Text
  | .arr w _ _ _ => w
  | .obj w _ _ _ => w

def Lay.text : Lay → Text
  | .arr _ T _ _ => T
  | .obj _ T _ _ => T

abbrev FL := value.decode.Building × Lay

/-- The values a frame holds on the pools. -/
def vals : FL → List value.Value
  | (_, .arr _ _ _ xs) => xs
  | _ => []

/-- The entries a frame holds on the pools: an object's, until they move to a map. -/
def ents : FL → List Entry
  | (.Object _ _ _ _ _ _ none, .obj _ _ _ C) => C
  | _ => []

/-- What every frame keeps, with `vs` values and `es` entries on the pools below it. -/
def Core (vs es : Nat) : FL → Prop
  | (.Array _ start, .arr pre _ js xs) => Ws pre ∧ start.val = vs ∧ DenotesAll js xs
  | (.Object _ skips _ _ _ start large, .obj pre _ ms C) =>
      Ws pre ∧ start.val = es ∧ skips = false ∧ Sorted C ∧ Fit C ∧
      (∃ ms', ms'.Perm ms ∧ DenotesMembers ms' C) ∧ (∀ m, large = some m → mapEntries m = C)
  | _ => False

/-- The innermost frame, ready for its next element or member. -/
def TopOK : FL → Prop
  | (.Array first _, .arr _ T js _) => ElemAcc first T js
  | (.Object first _ _ key _ _ _, .obj _ T ms _) => key = none ∧ MemAcc first T ms
  | _ => False

/-- A frame below the innermost, waiting for the value the innermost one builds. -/
def Waits : FL → Prop
  | (.Array first _, .arr _ T js _) => first = false ∧
      ∀ w v j, Ws w → Den v j → ElemAcc false (T ++ (w ++ v)) (js ++ [j])
  | (.Object first _ _ key slot _ large, .obj _ T ms C) => first = false ∧ ∃ k cs, key = some k ∧
      Unescapes cs (utf8 k) ∧ (utf8 k).length ≤ Usize.max ∧
      (large = none → Absent (utf8 k) C ∧ slot.val = (C.takeWhile (ltB (utf8 k))).length) ∧
      ∀ w v j, Ws w → Den v j → MemAcc false (T ++ (w ++ v)) (ms ++ [(cs, j)])
  | _ => False

/-- The frames, innermost first, hold the values `V` and entries `E` atop `V0` and `E0`. -/
def Pile (V0 : List value.Value) (E0 : List Entry) : List FL → List value.Value → List Entry → Prop
  | [], V, E => V = V0 ∧ E = E0
  | fl :: rest, V, E => ∃ V' E', Pile V0 E0 rest V' E' ∧ Core V'.length E'.length fl ∧
      V = V' ++ vals fl ∧ E = E' ++ ents fl ∧ ∀ g ∈ rest.head?, Waits g

/-- The text the frames read, outermost first: each one's bracket and what it read past it. -/
def textOf : List FL → Text
  | [] => []
  | fl :: rest => (fl.2.pre ++ fl.2.opener :: fl.2.text) ++ textOf rest

theorem textOf_append : ∀ a b : List FL, textOf (a ++ b) = textOf a ++ textOf b
  | [], _ => rfl
  | fl :: a, b => by simp [textOf, textOf_append a b]

/-- What the loop keeps from a parser `p0`, where the outermost container's space began, with the
innermost frame in the state `top` says. -/
theorem WithinAll.snoc : ∀ {n js j}, WithinAll n js → Within n j → WithinAll n (js ++ [j])
  | _, [], _, _, hj => .cons hj .nil
  | _, _ :: _, _, .cons h hs, hj => .cons h (WithinAll.snoc hs hj)

/-- The values a frame holds so far, as JSON values. -/
def Lay.jv : Lay → List JVal
  | .arr _ _ es _ => es
  | .obj _ _ ms _ => ms.map Prod.snd

/-- The frames, innermost first, nest their values within `DEPTH_MAX`: a frame `k` deep holds values
nested at most `127 - k` deep. -/
def Deep : List FL → Prop
  | [] => True
  | fl :: rest => WithinAll (126 - rest.length) fl.2.jv ∧ Deep rest

/-- The members a frame has read; an array's are none. -/
def Lay.ms : Lay → List (Text × JVal)
  | .arr .. => []
  | .obj _ _ ms _ => ms

def firstOf : value.decode.Building → Bool
  | .Array f _ => f
  | .Object f _ _ _ _ _ _ => f

def keyOf : value.decode.Building → Option String
  | .Array _ _ => none
  | .Object _ _ _ k _ _ _ => k

/-- At `i` stand the separator before a name and a name that stands for `k`. -/
def NameAt (src : Slice Std.U8) (i : Std.Usize) (first : Bool) (k : String) : Prop :=
  ∃ sep cs r, KeySep first sep ∧ Chars cs ∧ Unescapes cs (utf8 k) ∧
    scan.rest src i = (sep ++ quoted cs) ++ r

/-- How one pass of the build loop, from `i`, changes the frames: the innermost takes a scalar
(`put`), opens a container (`opn`), or closes and its value goes to the frame below (`cls`). -/
inductive Next (src : Slice Std.U8) (i : Std.Usize) : List FL → List FL → Prop
  | put {fl fl' : FL} {rest} : fl'.2.opener = fl.2.opener → firstOf fl'.1 = false →
      keyOf fl'.1 = none →
      (fl.2.opener = 0x7B#u8 → ∃ cs j k, fl'.2.ms = fl.2.ms ++ [(cs, j)] ∧ Unescapes cs (utf8 k) ∧
        NameAt src i (firstOf fl.1) k) →
      Next src i (fl :: rest) (fl' :: rest)
  | opn {fl fl' nf : FL} {rest} : fl'.2.opener = fl.2.opener → fl'.2.ms = fl.2.ms →
      firstOf fl'.1 = false →
      (fl.2.opener = 0x7B#u8 → ∃ k, keyOf fl'.1 = some k ∧ NameAt src i (firstOf fl.1) k) →
      firstOf nf.1 = true → nf.2.ms = [] → keyOf nf.1 = none →
      Next src i (fl :: rest) (nf :: fl' :: rest)
  | cls {g fl fl' : FL} {rest} : fl'.2.opener = fl.2.opener → firstOf fl'.1 = false →
      keyOf fl'.1 = none →
      (fl.2.opener = 0x7B#u8 → ∃ cs j k, keyOf fl.1 = some k ∧ fl'.2.ms = fl.2.ms ++ [(cs, j)] ∧
        Unescapes cs (utf8 k)) →
      Next src i (g :: fl :: rest) (fl' :: rest)

def LoopInv (top : FL → Prop) (p0 : Parser) (V0 : List value.Value) (E0 : List Entry) (p : Parser)
    (frames : Frames) (ls : List FL) : Prop :=
  Ready p ∧ p.src = p0.src ∧
  (∃ sc P, p.store = .Text sc P ∧ Pile V0 E0 ls P.values.val P.entries.val) ∧
  stack.Inv frames ∧ stack.toList frames = (ls.map Prod.fst).reverse ∧
  (∃ fl rest, ls = fl :: rest ∧ top fl) ∧
  Span p0.src p0.pos (textOf ls.reverse) p.pos ∧ Deep ls

theorem DenotesAll.snoc : ∀ {js xs j x}, DenotesAll js xs → Denotes j x → DenotesAll (js ++ [j]) (xs ++ [x])
  | _, _, _, _, .nil, h => .cons h .nil
  | _, _, _, _, .cons a b, h => .cons a (DenotesAll.snoc b h)

theorem DenotesMembers.append : ∀ {ms es ms2 es2}, DenotesMembers ms es → DenotesMembers ms2 es2 →
    DenotesMembers (ms ++ ms2) (es ++ es2)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons a b c, h => .cons a b (DenotesMembers.append c h)

theorem DenotesMembers.split : ∀ {ms : List (Text × JVal)} {A B : List Entry},
    DenotesMembers ms (A ++ B) → ∃ MA MB, ms = MA ++ MB ∧ DenotesMembers MA A ∧ DenotesMembers MB B
  | ms, [], B, h => ⟨[], ms, rfl, .nil, h⟩
  | _, a :: A, B, .cons hk hj hr => by
    obtain ⟨MA, MB, rfl, h1, h2⟩ := DenotesMembers.split (A := A) hr
    exact ⟨_ :: MA, MB, rfl, .cons hk hj h1, h2⟩

/-- An entry put in at its place keeps the members' denotation, in some order. -/
theorem members_ins {ms : List (Text × JVal)} {C C' : List Entry} {key : String} {x : value.Value}
    {cs : Text} {j : JVal} (hm : ∃ ms', ms'.Perm ms ∧ DenotesMembers ms' C) (hi : Ins (utf8 key) C (key, x) C')
    (hk : Unescapes cs (utf8 key)) (hx : Denotes j x) :
    ∃ ms', ms'.Perm (ms ++ [(cs, j)]) ∧ DenotesMembers ms' C' := by
  obtain ⟨ms', hp, hd⟩ := hm
  obtain ⟨A, B, rfl, -, -, rfl⟩ := hi
  obtain ⟨MA, MB, rfl, h1, h2⟩ := DenotesMembers.split hd
  refine ⟨MA ++ (cs, j) :: MB, ?_, DenotesMembers.append h1 (.cons hk hx h2)⟩
  have : (MA ++ (cs, j) :: MB).Perm (MA ++ MB ++ [(cs, j)]) := by
    simpa using (List.perm_middle (a := (cs, j)) (l₁ := MA) (l₂ := MB)).trans
      (List.perm_append_comm (l₁ := [(cs, j)]) (l₂ := MA ++ MB))
  exact this.trans (List.Perm.append_right _ hp)

theorem ins_sorted {key : String} {C C' : List Entry} {x : value.Value} (hs : Sorted C)
    (hi : Ins (utf8 key) C (key, x) C') : Sorted C' := by
  obtain ⟨A, B, rfl, hA, hB, rfl⟩ := hi
  exact sorted_insert hs hA hB

theorem ins_fit {key : String} {C C' : List Entry} {x : value.Value} (hf : Fit C)
    (hk : (utf8 key).length ≤ Usize.max) (hi : Ins (utf8 key) C (key, x) C') : Fit C' := by
  obtain ⟨A, B, rfl, -, -, rfl⟩ := hi
  intro e he
  simp only [List.mem_append, List.mem_cons] at he
  rcases he with he | rfl | he
  · exact hf e (by simp [he])
  · exact hk
  · exact hf e (by simp [he])

/-- One more element after the separator `sep`, the space `w` and the value `v`. -/
theorem elem_acc_step {first T es sep w v j} (hacc : ElemAcc first T es) (hsep : KeySep first sep)
    (hw : Ws w) (hv : Den v j) : ElemAcc false (T ++ (sep ++ (w ++ v))) (es ++ [j]) := by
  simp only [ElemAcc, Bool.false_eq_true, ite_false]
  intro u hu
  rcases hsep with ⟨rfl, hs⟩ | ⟨rfl, w0, w2, rfl, hw0, hw2⟩
  · have hT : T = [] ∧ es = [] := by simpa [ElemAcc] using hacc
    obtain ⟨rfl, rfl⟩ := hT
    have := DenElements.one (Ws.append hs hw) hv hu
    simpa using this
  · have hacc' : ∀ u, Ws u → DenElements (T ++ u) es := by simpa [ElemAcc] using hacc
    have := DenElements.more (hacc' w0 hw0) (Ws.append hw2 hw) hv hu
    simpa using this

theorem toList_cons {frames : Frames} {fl : FL} {rest : List FL}
    (hl : stack.toList frames = ((fl :: rest).map Prod.fst).reverse) :
    stack.toList frames = (rest.map Prod.fst).reverse ++ [fl.1] := by
  rw [hl]; simp

/-- Attaching a value `v`, after space `w`, to the frame that waits for it: the frame takes it and
is ready again. -/
theorem attach_step {frames frames' : Frames} {p q : Parser} {item : value.Value} {u : Unit}
    {V0 : List value.Value} {E0 : List Entry} {F : value.decode.Building} {L : Lay} {rest : List FL}
    {sc P} {w v : Text} {j : JVal}
    (hinv : stack.Inv frames) (hl : stack.toList frames = (((F, L) :: rest).map Prod.fst).reverse)
    (hst : p.store = .Text sc P) (hpile : Pile V0 E0 ((F, L) :: rest) P.values.val P.entries.val)
    (hwt : Waits (F, L)) (hwv : Ws w) (hv : Den v j) (hx : Denotes j item)
    (h : value.decode.attach frames p item = ok (.Ok u, frames', q)) :
    ∃ F' L' P', q = { p with store := .Text sc P' } ∧ stack.Inv frames' ∧
      stack.toList frames' = (((F', L') :: rest).map Prod.fst).reverse ∧ frames'.depth = frames.depth ∧
      Pile V0 E0 ((F', L') :: rest) P'.values.val P'.entries.val ∧ TopOK (F', L') ∧
      L'.pre = L.pre ∧ L'.opener = L.opener ∧ L'.text = L.text ++ (w ++ v) ∧
      L'.jv = L.jv ++ [j] ∧ firstOf F' = false ∧ keyOf F' = none ∧
      (L.opener = 0x7B#u8 → ∃ cs j' k, keyOf F = some k ∧ L'.ms = L.ms ++ [(cs, j')] ∧
        Unescapes cs (utf8 k)) := by
  obtain ⟨P', ha, rfl⟩ := attach_eq hst h
  obtain ⟨i1, i2, i3⟩ := attach_to_sound hinv (toList_cons hl) ha
  obtain ⟨V', E', hrest, hcore, hV, hE, hhead⟩ := hpile
  cases F with
  | Array f st =>
    cases L with
    | obj => exact absurd hcore id
    | arr pre T js xs =>
      obtain ⟨hpre, hstart, hall⟩ := hcore
      obtain ⟨rfl, hcont⟩ := hwt
      obtain ⟨hl', hvals, hents⟩ := i3
      refine ⟨.Array false st, .arr pre (T ++ (w ++ v)) (js ++ [j]) (xs ++ [item]), P', rfl, i1,
        by rw [hl']; simp, i2, ⟨V', E', hrest, ⟨hpre, hstart, DenotesAll.snoc hall hx⟩, ?_, ?_, hhead⟩,
        hcont w v j hwv hv, rfl, rfl, rfl, rfl, rfl, rfl, fun h => by simp [Lay.opener] at h⟩
      · rw [hvals, hV]; simp [vals]
      · rw [hents, hE]; rfl
  | Object b1 b2 b3 key slot st large =>
    cases L with
    | arr => exact absurd hcore id
    | obj pre T ms C =>
      obtain ⟨hpre, hstart, hskips, hs, hf, hms, hlarge⟩ := hcore
      obtain ⟨rfl, k, cs, rfl, hk, hkl, hsmall, hcont⟩ := hwt
      obtain ⟨k', large1, hk', hins, hl'⟩ := i3
      cases hk'
      have hacc := hcont w v j hwv hv
      cases large with
      | none =>
        obtain ⟨habs, hslot⟩ := hsmall rfl
        have he : P.entries.val = E' ++ C := by rw [hE]; rfl
        obtain ⟨hvals, hcase⟩ := pools_insert_small he hstart hs hf habs hslot hkl hins
        rcases hcase with ⟨rfl, C', hE', hi⟩ | ⟨m, rfl, hE', hi⟩
        · refine ⟨.Object false b2 b3 none slot st none, .obj pre (T ++ (w ++ v)) (ms ++ [(cs, j)]) C',
            P', rfl, i1, by rw [hl']; simp, i2,
            ⟨V', E', hrest, ⟨hpre, hstart, hskips, ins_sorted hs hi, ins_fit hf hkl hi,
              members_ins hms hi hk hx, fun _ h => by cases h⟩, ?_, ?_, hhead⟩,
            ⟨rfl, hacc⟩, rfl, rfl, rfl, by simp [Lay.jv], rfl, rfl,
            fun _ => ⟨cs, j, k, rfl, by simp [Lay.ms], hk⟩⟩
          · rw [hvals, hV]; rfl
          · rw [hE']; rfl
        · refine ⟨.Object false b2 b3 none slot st (some m),
            .obj pre (T ++ (w ++ v)) (ms ++ [(cs, j)]) (mapEntries m),
            P', rfl, i1, by rw [hl']; simp, i2,
            ⟨V', E', hrest, ⟨hpre, hstart, hskips, ins_sorted hs hi, ins_fit hf hkl hi,
              members_ins hms hi hk hx, fun _ h => by cases h; rfl⟩, ?_, ?_, hhead⟩,
            ⟨rfl, hacc⟩, rfl, rfl, rfl, by simp [Lay.jv], rfl, rfl,
            fun _ => ⟨cs, j, k, rfl, by simp [Lay.ms], hk⟩⟩
          · rw [hvals, hV]; rfl
          · rw [hE']; simp [ents]
      | some m0 =>
        have hm0 := hlarge m0 rfl
        obtain ⟨hPP, m', rfl, hi⟩ := pools_insert_large (by rw [hm0]; exact hs) (by rw [hm0]; exact hf)
          hkl hins
        subst hPP
        rw [hm0] at hi
        refine ⟨.Object false b2 b3 none slot st (some m'),
          .obj pre (T ++ (w ++ v)) (ms ++ [(cs, j)]) (mapEntries m'),
          _, rfl, i1, by rw [hl']; simp, i2,
          ⟨V', E', hrest, ⟨hpre, hstart, hskips, ins_sorted hs hi, ins_fit hf hkl hi,
            members_ins hms hi hk hx, fun _ h => by cases h; rfl⟩, ?_, ?_, hhead⟩,
          ⟨rfl, hacc⟩, rfl, rfl, rfl, by simp [Lay.jv], rfl, rfl,
          fun _ => ⟨cs, j, k, rfl, by simp [Lay.ms], hk⟩⟩
        · rw [hV]; rfl
        · rw [hE]; rfl

/-! ## One pass of the loop -/

abbrev LoopSt := Str × Std.Usize × Std.U16 × Bool × read.SkipKey × Bool × read.Store ×
  Option read.Ignored × Frames × Slice (Std.Usize × F64)
abbrev LoopOut := (core.result.Result value.Value error.Error) × read.Parser × Frames ×
  Slice (Std.Usize × F64)

/-- What the loop answers: a value of the text from `p0`, with the pools back as they were. -/
def Final (p0 : Parser) (V0 : List value.Value) (E0 : List Entry) (q : Parser) (x : value.Value) : Prop :=
  q.src = p0.src ∧ q.Plain ∧ (∃ sc P, q.store = .Text sc P ∧ P.values.val = V0 ∧ P.entries.val = E0) ∧
    ∃ w v j, Span p0.src p0.pos (w ++ v) q.pos ∧ Ws w ∧ Den v j ∧ Denotes j x ∧
      Within 127 j

/-- A pass either reads text and keeps the invariant, or answers what `Final` says. -/
def StepOK (p0 : Parser) (V0 : List value.Value) (E0 : List Entry) (before : Std.Usize)
    (floats : Slice (Std.Usize × F64)) (N : List FL → Prop) : ControlFlow LoopSt LoopOut → Prop
  | cont (s, i, rd, c, sk, st, sto, ig, frames, fl) => before.val < i.val ∧ fl = floats ∧
      ∃ ls, LoopInv TopOK p0 V0 E0
        { src := s, pos := i, remaining_depth := rd, content := c, skip_key := sk, strict := st,
          store := sto, ignored := ig } frames ls ∧ N ls
  | done (res, q, _, _) => ∀ x, res = .Ok x → Final p0 V0 E0 q x

theorem store_of_pools {p : Parser} {P} (h : p.poolsOf = some P) : ∃ sc, p.store = .Text sc P := by
  unfold Parser.poolsOf at h
  split at h
  · rename_i sc P' hs; cases h; exact ⟨sc, hs⟩
  · cases h

theorem ready_of {q q' : Parser} {t} (hp : Ready q) (hsrc : q'.src = q.src) (hpl : q'.Plain)
    (hsp : Span q.src q.pos t q'.pos) : Ready q' := by
  obtain ⟨fits, hv, hi, -⟩ := hp
  exact ⟨hsrc ▸ fits, hsrc ▸ hv, by rw [hsrc]; exact hsp.le hi, hpl⟩

theorem textOf_top (fl : FL) (rest : List FL) :
    textOf (fl :: rest).reverse = textOf rest.reverse ++ (fl.2.pre ++ fl.2.opener :: fl.2.text) := by
  simp [textOf_append, textOf]

theorem err_step {p0 V0 E0 before floats N} {e : error.Error} {q : Parser} {fr : Frames} {fl} :
    StepOK p0 V0 E0 before floats N (done (.Err e, q, fr, fl)) := by
  intro x hx; cases hx

/-- The value after a separator or a member's colon: a scalar goes to the frame waiting for it, and
a container's bracket opens a frame of its own. -/
theorem start_block {p0 : Parser} {V0 E0} {q : Parser} {back : Option value.decode.Building → Frames}
    {F : value.decode.Building} {L : Lay} {rest : List FL} {floats : Slice (Std.Usize × F64)}
    (hfl : floats.val = []) {before : Std.Usize} {base : Std.U16} {r : ControlFlow LoopSt LoopOut}
    (hI : LoopInv Waits p0 V0 E0 q (back (some F)) ((F, L) :: rest)) {N : List FL → Prop}
    (hN1 : ∀ F' L', L'.opener = L.opener → firstOf F' = false → keyOf F' = none →
      (L.opener = 0x7B#u8 → ∃ cs j k, keyOf F = some k ∧ L'.ms = L.ms ++ [(cs, j)] ∧
        Unescapes cs (utf8 k)) → N ((F', L') :: rest))
    (hN2 : ∀ nf : FL, firstOf nf.1 = true → nf.2.ms = [] → keyOf nf.1 = none →
      N (nf :: (F, L) :: rest))
    (h : (do
      let (r1, parser1, floats1) ← value.decode.start q floats
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        match val1 with
        | value.decode.Start.Scalar item =>
          let frames1 := back (some F)
          let (r2, frames2, parser2) ← value.decode.attach frames1 parser1 item
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let i4 ← read.Parser.position parser2
            massert (i4 > before)
            let i5 ← stack.Stack.impl.depth frames2
            let left_val ← base + i5
            let right_val ← read.Parser.open_depth parser2
            massert (left_val = right_val)
            ok (cont (parser2.src, parser2.pos, parser2.remaining_depth,
              parser2.content, parser2.skip_key, parser2.strict,
              parser2.store, parser2.ignored, frames2, floats1))
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                value.Value (core.convert.FromSame error.Error) residual
            ok (done (r3, parser2, frames2, floats1))
        | value.decode.Start.Open frame =>
          let frames1 := back (some F)
          let frames2 ← stack.Stack.push frames1 frame
          let i4 ← read.Parser.position parser1
          massert (i4 > before)
          let i5 ← stack.Stack.impl.depth frames2
          let left_val ← base + i5
          let right_val ← read.Parser.open_depth parser1
          massert (left_val = right_val)
          ok (cont (parser1.src, parser1.pos, parser1.remaining_depth,
            parser1.content, parser1.skip_key, parser1.strict,
            parser1.store, parser1.ignored, frames2, floats1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            value.Value (core.convert.FromSame error.Error) residual
        let frames1 := back (some F)
        ok (done (r2, parser1, frames1, floats1))) = ok r) :
    StepOK p0 V0 E0 before floats N r := by
  obtain ⟨hr, hsrc, ⟨sc, P, hst, hpile⟩, hinv, hl, ⟨fl', rest', hls, hwt⟩, hspan, hdeep⟩ := hI
  cases hls
  obtain ⟨⟨r1, p1, fl1⟩, hs, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases r1 with
  | Err e =>
    rw [branch_err, bind_ok] at h
    simp only [residual_error, bind_ok] at h
    have h := ok_inj h
    subst h
    exact err_step
  | Ok st =>
    rw [branch_ok, bind_ok] at h
    obtain ⟨hsrc1, hpl1, hpools1, rfl, hout⟩ := start_sound hr hfl hs
    have hpools1' : p1.poolsOf = some P := by rw [hpools1]; simp [Parser.poolsOf, hst]
    obtain ⟨sc1, hst1⟩ := store_of_pools hpools1'
    cases st with
    | Scalar item =>
      obtain ⟨w, v, j, hsp, hw, hv, hx, hW⟩ := hout
      simp only at h
      obtain ⟨⟨r2, f2, p2⟩, ha, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases r2 with
      | Err e =>
        rw [branch_err, bind_ok] at h
        simp only [residual_error, bind_ok] at h
        have h := ok_inj h
        subst h
        exact err_step
      | Ok u =>
        rw [branch_ok, bind_ok] at h
        obtain ⟨F', L', P', rfl, i1, i2, -, hpile', htop, hpre, hop, htext, hjv, hf', hk', hms'⟩ :=
          attach_step hinv hl hst1 hpile hwt hw hv hx ha
        simp only [read.Parser.position, bind_ok] at h
        obtain ⟨_, hm, h⟩ := bind_eq_ok h
        have hgt := massert_ok hm
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        have h := ok_inj h
        subst h
        refine ⟨hgt, rfl, (F', L') :: rest, ⟨?_, hN1 F' L' hop hf' hk' hms'⟩⟩
        refine ⟨ready_of hr hsrc1 ⟨⟨sc1, P', rfl⟩, hpl1.2⟩ hsp, hsrc1.trans hsrc, ⟨sc1, P', rfl, hpile'⟩,
          i1, i2, ⟨_, _, rfl, htop⟩, ?_, ⟨?_, hdeep.2⟩⟩
        · rw [textOf_top, hpre, hop, htext]
          have := hspan.trans (hsrc ▸ hsp)
          rw [textOf_top] at this
          simpa using this
        · rw [hjv]; exact WithinAll.snoc hdeep.1 (hW _)
    | Open frame =>
      obtain ⟨w, b, hsp, hw, sc', P', hst', hcase⟩ := hout
      rw [hst] at hst'
      cases hst'
      simp only at h
      obtain ⟨f2, hpush, h⟩ := bind_eq_ok h
      have hd : (back (some F)).depth.val < 127 := by
        by_contra hn
        rw [stack.push_full _ _ (by omega)] at hpush
        simp at hpush
      obtain ⟨f2', hpush', i1, i2, -⟩ := stack.spec_exists (stack.push_spec _ frame hinv hd)
      rw [hpush] at hpush'
      have hpush' := ok_inj hpush'
      subst hpush'
      simp only [read.Parser.position, bind_ok] at h
      obtain ⟨_, hm, h⟩ := bind_eq_ok h
      have hgt := massert_ok hm
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      have h := ok_inj h
      subst h
      refine ⟨hgt, rfl, ?_⟩
      have hr1 : Ready p1 := ready_of hr hsrc1 hpl1 hsp
      have hspan1 : ∀ lay : Lay, lay.pre = w → lay.opener = b → lay.text = [] →
          Span p0.src p0.pos (textOf ((frame, lay) :: (F, L) :: rest).reverse) p1.pos := by
        intro lay h1 h2 h3
        rw [textOf_top, h1, h2, h3]
        have := hspan.trans (hsrc ▸ hsp)
        simpa using this
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨(.Array true (alloc.vec.Vec.len P.values), .arr w [] [] []) :: (F, L) :: rest,
          ⟨hr1, hsrc1.trans hsrc, ⟨sc1, P, hst1, P.values.val, P.entries.val, hpile,
            ⟨hw, by rw [len_val], .nil⟩, by simp [vals], by simp [ents], fun g hg => ?_⟩,
          i1, by rw [i2, hl]; simp, ⟨_, _, rfl, by simp [TopOK, ElemAcc]⟩, hspan1 _ rfl rfl rfl, ⟨.nil, hdeep⟩⟩,
          hN2 _ rfl rfl rfl⟩
        cases hg; exact hwt
      · have hc : Core P.values.val.length P.entries.val.length
            (.Object true false false none 0#usize (alloc.vec.Vec.len P.entries) none, .obj w [] [] []) :=
          by
            refine ⟨hw, by rw [len_val], rfl, List.Pairwise.nil, ?_, ⟨[], List.Perm.nil, .nil⟩, ?_⟩
            · intro e he; cases he
            · intro m hm; cases hm
        refine ⟨(.Object true false false none 0#usize (alloc.vec.Vec.len P.entries) none,
            .obj w [] [] []) :: (F, L) :: rest,
          ⟨hr1, hsrc1.trans hsrc, ⟨sc1, P, hst1, P.values.val, P.entries.val, hpile,
            hc, by simp [vals], by simp [ents], fun g hg => ?_⟩,
          i1, by rw [i2, hl]; simp, ⟨_, _, rfl, ⟨rfl, by simp [MemAcc]⟩⟩, hspan1 _ rfl rfl rfl, ⟨.nil, hdeep⟩⟩,
          hN2 _ rfl rfl rfl⟩
        cases hg; exact hwt

/-- After a container closes with the value `val1` of its text `v`: the outermost one answers it,
and an inner one's goes to the frame waiting for it. -/
theorem tail_block {p0 : Parser} {V0 E0} {q : Parser} {frames2 : Frames} {rest : List FL}
    {floats : Slice (Std.Usize × F64)} {before : Std.Usize} {base : Std.U16}
    {r : ControlFlow LoopSt LoopOut} {sc P} {pre v : Text} {j : JVal} {val1 : value.Value}
    (hr : Ready q) (hsrc : q.src = p0.src) (hst : q.store = .Text sc P)
    (hpile : Pile V0 E0 rest P.values.val P.entries.val) (hhead : ∀ g ∈ rest.head?, Waits g)
    (hinv : stack.Inv frames2) (hl : stack.toList frames2 = (rest.map Prod.fst).reverse)
    (hspan : Span p0.src p0.pos (textOf rest.reverse ++ (pre ++ v)) q.pos) (hpre : Ws pre)
    (hv : Den v j) (hx : Denotes j val1) (hW : Within (127 - rest.length) j) (hdeep : Deep rest)
    {N : List FL → Prop}
    (hN : ∀ F L rest2, rest = (F, L) :: rest2 → ∀ F' L', L'.opener = L.opener → firstOf F' = false →
      keyOf F' = none → (L.opener = 0x7B#u8 → ∃ cs j k, keyOf F = some k ∧ L'.ms = L.ms ++ [(cs, j)] ∧
        Unescapes cs (utf8 k)) → N ((F', L') :: rest2))
    (h : (if frames2.depth = 0#u16
      then do
        let right_val ← read.Parser.open_depth q
        massert (base = right_val)
        ok (done (core.result.Result.Ok val1, q, frames2, floats))
      else do
        let (r3, frames3, parser3) ← value.decode.attach frames2 q val1
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i5 ← read.Parser.position parser3
          massert (i5 > before)
          let i6 ← stack.Stack.impl.depth frames3
          let left_val ← base + i6
          let right_val ← read.Parser.open_depth parser3
          massert (left_val = right_val)
          ok (cont (parser3.src, parser3.pos,
            parser3.remaining_depth, parser3.content,
            parser3.skip_key, parser3.strict, parser3.store,
            parser3.ignored, frames3, floats))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              value.Value (core.convert.FromSame error.Error) residual
          ok (done (r4, parser3, frames3, floats))) = ok r) :
    StepOK p0 V0 E0 before floats N r := by
  have hlen := stack.depth_spec frames2 hinv
  rw [hl, List.length_reverse, List.length_map] at hlen
  split at h
  · rename_i h0
    have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, h0]; rfl)
    subst hrest
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    have h := ok_inj h
    subst h
    intro x hx
    cases hx
    obtain ⟨rfl, rfl⟩ := hpile
    exact ⟨hsrc, hr.2.2.2, ⟨sc, P, hst, rfl, rfl⟩, pre, v, j, by simpa [textOf] using hspan, hpre, hv, hx, hW⟩
  · rename_i h0
    cases rest with
    | nil => exact absurd (by simpa using hlen) (fun e : frames2.depth.val = 0 => h0 (UScalar.eq_of_val_eq (by simpa using e)))
    | cons fl rest2 =>
      obtain ⟨F, L⟩ := fl
      obtain ⟨⟨r3, f3, p3⟩, ha, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases r3 with
      | Err e =>
        rw [branch_err, bind_ok] at h
        simp only [residual_error, bind_ok] at h
        have h := ok_inj h
        subst h
        exact err_step
      | Ok u =>
        rw [branch_ok, bind_ok] at h
        have hwt : Waits (F, L) := hhead (F, L) rfl
        obtain ⟨F', L', P', rfl, i1, i2, -, hpile', htop, hpre', hop, htext, hjv, hf', hk', hms'⟩ :=
          attach_step hinv hl hst hpile hwt hpre hv hx ha
        simp only [read.Parser.position, bind_ok] at h
        obtain ⟨_, hm, h⟩ := bind_eq_ok h
        have hgt := massert_ok hm
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        have h := ok_inj h
        subst h
        refine ⟨hgt, rfl, (F', L') :: rest2, ⟨?_, hN F L rest2 rfl F' L' hop hf' hk' hms'⟩⟩
        obtain ⟨fits, hvd, hi, hpl⟩ := hr
        refine ⟨⟨fits, hvd, hi, ⟨⟨sc, P', rfl⟩, hpl.2⟩⟩, hsrc, ⟨sc, P', rfl, hpile'⟩,
          i1, i2, ⟨_, _, rfl, htop⟩, ?_, ⟨?_, hdeep.2⟩⟩
        · rw [textOf_top, hpre', hop, htext]
          rw [textOf_top] at hspan
          simpa using hspan
        · rw [hjv]
          refine WithinAll.snoc hdeep.1 ?_
          simpa using hW

/-- The innermost frame past its last element or member and the space after it. -/
def Out : FL → Prop
  | (.Array _ _, .arr _ T js _) => ElemOut T js
  | (.Object _ _ _ _ _ _ _, .obj _ T ms _) => MemOut T ms
  | _ => False

theorem pile_cons {V0 E0} {fl : FL} {rest : List FL} {V E}
    (h : Pile V0 E0 (fl :: rest) V E) : ∃ V' E', Pile V0 E0 rest V' E' ∧ Core V'.length E'.length fl ∧
      V = V' ++ vals fl ∧ E = E' ++ ents fl ∧ ∀ g ∈ rest.head?, Waits g := h

/-- Closing the innermost container: its closing bracket, its value, and what follows it. -/
theorem close_block {p0 : Parser} {V0 E0} {q : Parser} {back : Option value.decode.Building → Frames}
    {G : value.decode.Building} {L : Lay} {rest : List FL} {floats : Slice (Std.Usize × F64)}
    {before : Std.Usize} {base : Std.U16} {r : ControlFlow LoopSt LoopOut}
    (hI : LoopInv Out p0 V0 E0 q (back (some G)) ((G, L) :: rest)) {N : List FL → Prop}
    (hN : ∀ F L rest2, rest = (F, L) :: rest2 → ∀ F' L', L'.opener = L.opener → firstOf F' = false →
      keyOf F' = none → (L.opener = 0x7B#u8 → ∃ cs j k, keyOf F = some k ∧ L'.ms = L.ms ++ [(cs, j)] ∧
        Unescapes cs (utf8 k)) → N ((F', L') :: rest2))
    (h : (do
      let (frame, frames2) ← stack.Stack.pop (back (some G))
      let i4 ← stack.Stack.impl.depth frames2
      match frame with
      | none =>
        let e ←
          error.Error.custom (Shared0T.Insts.CoreFmtDisplay
            Str.Insts.CoreFmtDisplay) (toStr
            "a value walk ran out of frames")
        ok (done (core.result.Result.Err e, q, frames2, floats))
      | some b3 =>
        match b3 with
        | value.decode.Building.Array _ start =>
          let (r1, parser1) ← read.Parser.text_end_array q
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (r2, parser2) ←
              value.decode.close_array parser1 start (i4 = 0#u16)
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              if i4 = 0#u16
              then
                let right_val ← read.Parser.open_depth parser2
                massert (base = right_val)
                ok (done (core.result.Result.Ok val1, parser2, frames2,
                  floats))
              else
                let (r3, frames3, parser3) ←
                  value.decode.attach frames2 parser2 val1
                let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                match cf3 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let i5 ← read.Parser.position parser3
                  massert (i5 > before)
                  let i6 ← stack.Stack.impl.depth frames3
                  let left_val ← base + i6
                  let right_val ← read.Parser.open_depth parser3
                  massert (left_val = right_val)
                  ok (cont (parser3.src, parser3.pos,
                    parser3.remaining_depth, parser3.content,
                    parser3.skip_key, parser3.strict, parser3.store,
                    parser3.ignored, frames3, floats))
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r4 ←
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      value.Value (core.convert.FromSame error.Error)
                      residual
                  ok (done (r4, parser3, frames3, floats))
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  value.Value (core.convert.FromSame error.Error) residual
              ok (done (r3, parser2, frames2, floats))
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                value.Value (core.convert.FromSame error.Error) residual
            ok (done (r2, parser1, frames2, floats))
        | value.decode.Building.Object _ _ _ _ _ start large =>
          let (r1, parser1) ← read.Parser.text_end_object q
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (r2, parser2) ←
              value.decode.close_object parser1 start large (i4 = 0#u16)
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              if i4 = 0#u16
              then
                let right_val ← read.Parser.open_depth parser2
                massert (base = right_val)
                ok (done (core.result.Result.Ok val1, parser2, frames2,
                  floats))
              else
                let (r3, frames3, parser3) ←
                  value.decode.attach frames2 parser2 val1
                let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                match cf3 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let i5 ← read.Parser.position parser3
                  massert (i5 > before)
                  let i6 ← stack.Stack.impl.depth frames3
                  let left_val ← base + i6
                  let right_val ← read.Parser.open_depth parser3
                  massert (left_val = right_val)
                  ok (cont (parser3.src, parser3.pos,
                    parser3.remaining_depth, parser3.content,
                    parser3.skip_key, parser3.strict, parser3.store,
                    parser3.ignored, frames3, floats))
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r4 ←
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      value.Value (core.convert.FromSame error.Error)
                      residual
                  ok (done (r4, parser3, frames3, floats))
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  value.Value (core.convert.FromSame error.Error) residual
              ok (done (r3, parser2, frames2, floats))
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                value.Value (core.convert.FromSame error.Error) residual
            ok (done (r2, parser1, frames2, floats))) = ok r) :
    StepOK p0 V0 E0 before floats N r := by
  obtain ⟨hr, hsrc, ⟨sc, P, hst, hpile⟩, hinv, hl, ⟨fl', rest', hls, hout⟩, hspan, hdeep⟩ := hI
  cases hls
  obtain ⟨⟨fr, f2⟩, hpop, i1, hfr, hl2, -⟩ := stack.spec_exists (stack.pop_spec _ hinv)
  rw [hpop, bind_ok] at h
  simp only [uncurry_apply_pair] at h
  rw [stack.depth_getter, bind_ok] at h
  rw [hl] at hfr hl2
  simp only [List.map_cons, List.reverse_cons, List.getLast?_append, List.getLast?_singleton,
    Option.some_or, List.dropLast_concat] at hfr hl2
  subst hfr
  obtain ⟨V', E', hrest, hcore, hV, hE, hhead⟩ := pile_cons hpile
  obtain ⟨fits, hvd, hi, hp⟩ := hr
  rw [textOf_top] at hspan
  have hdl : rest.length ≤ 126 := by
    have := stack.depth_spec _ hinv
    have h127 := hinv.1
    rw [hl] at this
    simp at this
    omega
  have hWk : ∀ {n}, n = 126 - rest.length → 127 - rest.length = n + 1 := by intro n hn; omega
  cases G with
  | Array f start =>
    cases L with
    | obj => exact absurd hcore id
    | arr pre T js xs =>
      obtain ⟨hpre, hstart, hall⟩ := hcore
      simp only at h
      obtain ⟨⟨r1, p1⟩, hea, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases r1 with
      | Err e =>
        rw [branch_err, bind_ok] at h; simp only [residual_error, bind_ok] at h
        have h := ok_inj h; subst h; exact err_step
      | Ok u =>
        rw [branch_ok, bind_ok] at h
        obtain ⟨hpl1, hsrc1, w', hw', hsp1⟩ := text_end_array_ok fits hp hea
        have hst1 : p1.store = .Text sc P := (end_array_store fits hea).trans hst
        obtain ⟨⟨r2, p2⟩, hca, h⟩ := bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        cases r2 with
        | Err e =>
          rw [branch_err, bind_ok] at h; simp only [residual_error, bind_ok] at h
          have h := ok_inj h; subst h; exact err_step
        | Ok val1 =>
          rw [branch_ok, bind_ok] at h
          obtain ⟨P', hcin, rfl⟩ := close_array_eq hst1 hca
          obtain ⟨hpe, hpv, v, rfl, hvv⟩ := close_array_sound hV hstart hcin
          simp only at h
          refine tail_block (q := { p1 with store := .Text sc P' }) (pre := pre) (v := 0x5B#u8 :: ((T ++ w') ++ [0x5D#u8])) (j := .arr js)
            ⟨hsrc1 ▸ fits, hsrc1 ▸ hvd, by rw [hsrc1]; exact hsp1.le hi, ⟨⟨sc, P', rfl⟩, hpl1.2⟩⟩
            (hsrc1.trans hsrc) rfl (by rw [hpv, hpe, hE]; simpa [ents] using hrest) hhead i1 hl2
            ?_ hpre ((ElemOut.space hout hw').den) (.arr (by rw [hvv]; exact hall))
            (by rw [hWk rfl]; exact .arr hdeep.1) hdeep.2 hN h
          have := hspan.trans (hsrc ▸ hsp1)
          simpa [Lay.pre, Lay.opener, Lay.text] using this
  | Object b1 b2 b3 key slot start large =>
    cases L with
    | arr => exact absurd hcore id
    | obj pre T ms C =>
      obtain ⟨hpre, hstart, hskips, hs, hf, ⟨ms', hperm, hdm⟩, hlarge⟩ := hcore
      simp only at h
      obtain ⟨⟨r1, p1⟩, hea, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases r1 with
      | Err e =>
        rw [branch_err, bind_ok] at h; simp only [residual_error, bind_ok] at h
        have h := ok_inj h; subst h; exact err_step
      | Ok u =>
        rw [branch_ok, bind_ok] at h
        obtain ⟨hpl1, hsrc1, w', hw', hsp1⟩ := text_end_object_ok fits hp hea
        have hst1 : p1.store = .Text sc P := (end_object_store fits hea).trans hst
        obtain ⟨⟨r2, p2⟩, hca, h⟩ := bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        cases r2 with
        | Err e =>
          rw [branch_err, bind_ok] at h; simp only [residual_error, bind_ok] at h
          have h := ok_inj h; subst h; exact err_step
        | Ok val1 =>
          rw [branch_ok, bind_ok] at h
          obtain ⟨P', hcin, rfl⟩ := close_object_eq hst1 hca
          have hspan' : Span p0.src p0.pos
              (textOf rest.reverse ++ (pre ++ (0x7B#u8 :: ((T ++ w') ++ [0x7D#u8])))) p1.pos := by
            have := hspan.trans (hsrc ▸ hsp1)
            simpa [Lay.pre, Lay.opener, Lay.text] using this
          have hr1 : Ready { p1 with store := .Text sc P' } :=
            ⟨hsrc1 ▸ fits, hsrc1 ▸ hvd, by rw [hsrc1]; exact hsp1.le hi, ⟨⟨sc, P', rfl⟩, hpl1.2⟩⟩
          have hden := (MemOut.space hout hw').den
          cases large with
          | none =>
            have he : P.entries.val = E' ++ C := by rw [hE]; rfl
            obtain ⟨hpv, hpe, m, rfl, -, hme⟩ := close_object_small he hstart hf hcin
            simp only at h
            have hx : Denotes (.obj ms) (.Object m) :=
              .obj hperm (by rw [hme]; exact hdm) (by rw [hme]; exact sorted_nodup hs)
            exact tail_block hr1 (hsrc1.trans hsrc) rfl
              (by rw [hpv, hpe, hV]; simpa [vals] using hrest) hhead i1 hl2 hspan' hpre hden hx
              (by rw [hWk rfl]; exact .obj hdeep.1) hdeep.2 hN h
          | some m0 =>
            obtain ⟨rfl, rfl⟩ := close_object_large hcin
            simp only at h
            have hme := hlarge m0 rfl
            have hx : Denotes (.obj ms) (.Object m0) :=
              .obj hperm (by rw [hme]; exact hdm) (by rw [hme]; exact sorted_nodup hs)
            exact tail_block hr1 (hsrc1.trans hsrc) rfl
              (by rw [hV, hE]; simpa [vals, ents] using hrest) hhead i1 hl2 hspan' hpre hden hx
              (by rw [hWk rfl]; exact .obj hdeep.1) hdeep.2 hN h

/-- The innermost frame, replaced: the pile keeps it when it keeps what the pile reads of it. -/
theorem pile_top {V0 E0} {fl fl' : FL} {rest : List FL} {V E}
    (h : Pile V0 E0 (fl :: rest) V E)
    (hc : ∀ vs es, Core vs es fl → Core vs es fl') (hv : vals fl' = vals fl) (he : ents fl' = ents fl) :
    Pile V0 E0 (fl' :: rest) V E := by
  obtain ⟨V', E', h1, h2, h3, h4, h5⟩ := h
  exact ⟨V', E', h1, hc _ _ h2, by rw [hv]; exact h3, by rw [he]; exact h4, h5⟩

theorem struct_eta (p : Parser) : read.Parser.mk p.src p.pos p.remaining_depth p.content p.skip_key
    p.strict p.store p.ignored = p := rfl

/-- One pass of the build loop keeps its invariant or answers the value. -/
theorem body_step {p0 : Parser} {V0 E0} {p : Parser} {frames : Frames} {ls : List FL}
    {floats : Slice (Std.Usize × F64)} (hfl : floats.val = []) {base : Std.U16} {skip : read.SkipKey}
    {r : ControlFlow LoopSt LoopOut} (hI : LoopInv TopOK p0 V0 E0 p frames ls)
    (h : value.decode.build_loop.body base skip p.src p.pos p.remaining_depth p.content p.skip_key
      p.strict p.store p.ignored frames floats = ok r) :
    StepOK p0 V0 E0 p.pos floats (Next p.src p.pos ls) r := by
  have hI' := hI
  obtain ⟨hr, hsrc, ⟨sc, P, hst, hpile⟩, hinv, hl, ⟨fl, rest, rfl, htop⟩, hspan, hdeep⟩ := hI'
  unfold value.decode.build_loop.body at h
  rw [struct_eta] at h
  obtain ⟨before, hbef, h⟩ := bind_eq_ok h
  have hbef : before = p.pos := (ok_inj hbef).symm
  subst hbef
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨o, back⟩, hlm, hspec⟩ := stack.spec_exists (stack.last_mut_spec frames hinv)
  obtain ⟨ho, hback⟩ := hspec
  rw [toList_cons hl, List.getLast?_append_of_ne_nil _ (by simp)] at ho
  simp only [List.getLast?_singleton] at ho
  subst ho
  rw [hlm, bind_ok] at h
  simp only [uncurry_apply_pair] at h
  have hdrop : (stack.toList frames).dropLast = (rest.map Prod.fst).reverse := by
    rw [toList_cons hl]; simp
  have hback' : ∀ y, stack.Inv (back (some y)) ∧
      stack.toList (back (some y)) = (((y, fl.2) :: rest).map Prod.fst).reverse := by
    intro y
    obtain ⟨i1, i2, -⟩ := hback y
    refine ⟨i1, ?_⟩
    rw [i2, hdrop]; simp
  obtain ⟨fits, hvd, hi, hp⟩ := hr
  obtain ⟨F, L⟩ := fl
  cases F with
  | Array f st =>
    cases L with
    | obj => exact absurd htop id
    | arr pre T js xs =>
      simp only at h
      obtain ⟨⟨r0, q, f1⟩, hne, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases r0 with
      | Err e =>
        rw [branch_err, bind_ok] at h; simp only [residual_error, bind_ok] at h
        have h := ok_inj h; subst h; exact err_step
      | Ok more =>
        rw [branch_ok, bind_ok] at h
        obtain ⟨hq, w, hw, hcase⟩ := text_next_element_ok fits hne
        have hq' : q.src = p.src ∧ q.Plain ∧ q.store = p.store := by rw [hq]; exact ⟨rfl, hp, rfl⟩
        -- The state after the space and separator `sep`, with the frame `F'` written back.
        have hnext : ∀ (sep : Text) (f' : Bool), Span p.src p.pos sep q.pos →
            (∀ fl', fl' = (value.decode.Building.Array f' st, Lay.arr pre (T ++ sep) js xs) →
              ∀ top : FL → Prop, top fl' →
              LoopInv top p0 V0 E0 q (back (some (.Array f' st))) (fl' :: rest)) := by
          intro sep f' hs fl' hfl' top htop'
          subst hfl'
          obtain ⟨i1, i2⟩ := hback' (.Array f' st)
          refine ⟨⟨hq'.1 ▸ fits, hq'.1 ▸ hvd, by rw [hq'.1]; exact hs.le hi, hq'.2.1⟩, hq'.1.trans hsrc,
            ⟨sc, P, hq'.2.2.trans hst, pile_top hpile (fun _ _ h => h) rfl rfl⟩, i1, i2,
            ⟨_, _, rfl, htop'⟩, ?_, hdeep⟩
          rw [textOf_top]
          rw [textOf_top] at hspan
          have := hspan.trans (hsrc ▸ hs)
          simpa [Lay.pre, Lay.opener, Lay.text] using this
        simp only at h
        revert h
        rcases hcase with ⟨rfl, rfl, hs, -⟩ | ⟨rfl, rfl, rfl, hs, -⟩ | ⟨rfl, rfl, rfl, u, hu, hs, -⟩ <;> intro h
        · -- The array closes.
          rw [if_neg Bool.false_ne_true] at h
          exact close_block (hnext w _ hs _ rfl Out ((ElemAcc.out htop).space hw))
            (fun F L rest2 hr F' L' ho hf hk hm => by subst hr; exact Next.cls ho hf hk hm) h
        · rw [if_pos rfl] at h
          refine start_block hfl
            (hnext w false hs _ rfl Waits ⟨rfl, fun w' v j hw' hv => ?_⟩)
            (fun F' L' ho hf hk _ => Next.put ho hf hk (fun h => by simp [Lay.opener] at h))
            (fun nf h1 h2 h3 => Next.opn rfl rfl rfl (fun h => by simp [Lay.opener] at h) h1 h2 h3) h
          have := elem_acc_step htop (.inl ⟨rfl, hw⟩) hw' hv
          simpa using this
        · rw [if_pos rfl] at h
          refine start_block hfl
            (hnext _ false hs _ rfl Waits ⟨rfl, fun w' v j hw' hv => ?_⟩)
            (fun F' L' ho hf hk _ => Next.put ho hf hk (fun h => by simp [Lay.opener] at h))
            (fun nf h1 h2 h3 => Next.opn rfl rfl rfl (fun h => by simp [Lay.opener] at h) h1 h2 h3) h
          have := elem_acc_step htop (.inr ⟨rfl, w, u, rfl, hw, hu⟩) hw' hv
          simpa using this
  | Object f skips skd key slot st large =>
    cases L with
    | arr => exact absurd htop id
    | obj pre T ms C =>
      obtain ⟨hkey, hacc⟩ := htop
      subst hkey
      obtain ⟨V', E', hrest, hcore, hV, hE, hhead⟩ := pile_cons hpile
      have hskips : skips = false := hcore.2.2.1
      subst hskips
      simp only at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      rw [if_neg Bool.false_ne_true, bind_ok] at h
      obtain ⟨⟨r0, q, f1, sk1⟩, hnm, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases r0 with
      | Err e =>
        rw [branch_err, bind_ok] at h; simp only [residual_error, bind_ok] at h
        have h := ok_inj h; subst h; exact err_step
      | Ok o =>
        rw [branch_ok, bind_ok] at h
        simp only at h
        obtain ⟨hsrc1, hpl1, hpools1, hcase⟩ := next_member_sound fits hvd hp hnm
        have hpools1' : q.poolsOf = some P := by rw [hpools1]; simp [Parser.poolsOf, hst]
        obtain ⟨sc1, hst1⟩ := store_of_pools hpools1'
        -- The state after `sep`, with the frame `F'` written back.
        have hnext : ∀ (sep : Text) (f' sk' : Bool) key' slot', Span p.src p.pos sep q.pos →
            ∀ top : FL → Prop, top (.Object f' false sk' key' slot' st large, .obj pre (T ++ sep) ms C) →
              LoopInv top p0 V0 E0 q (back (some (.Object f' false sk' key' slot' st large)))
                ((.Object f' false sk' key' slot' st large, .obj pre (T ++ sep) ms C) :: rest) := by
          intro sep f' sk' key' slot' hs top htop'
          obtain ⟨i1, i2⟩ := hback' (.Object f' false sk' key' slot' st large)
          refine ⟨⟨hsrc1 ▸ fits, hsrc1 ▸ hvd, by rw [hsrc1]; exact hs.le hi, hpl1⟩, hsrc1.trans hsrc,
            ⟨sc1, P, hst1, pile_top hpile (fun _ _ h => h) rfl (by cases large <;> rfl)⟩, i1, i2,
            ⟨_, _, rfl, htop'⟩, ?_, hdeep⟩
          rw [textOf_top]
          rw [textOf_top] at hspan
          have := hspan.trans (hsrc ▸ hs)
          simpa [Lay.pre, Lay.opener, Lay.text] using this
        revert h
        rcases hcase with ⟨rfl, rfl, w, hw, hs⟩ | ⟨rfl, k, sep, cs, d, u, rfl, hsep, hd, hk, hu, hs, hkv⟩ <;>
          intro h
        · -- The object closes.
          simp only at h
          rw [show core.option.Option.is_some (none : Option String) = false from rfl,
            if_neg Bool.false_ne_true] at h
          exact close_block (hnext w _ _ _ _ hs Out ((MemAcc.out hacc).space hw))
            (fun F L rest2 hr F' L' ho hf hk hm => by subst hr; exact Next.cls ho hf hk hm) h
        · simp only at h
          have hle1 : q.pos.val ≤ p.src.val.length := hs.le hi
          have hdl : d.length ≤ Usize.max := by
            have h1 := hd.length_le
            have h2 := hs.2
            simp only [List.length_append, List.length_cons] at h2
            unfold Fits at fits
            omega
          obtain ⟨s2, hs2, hs2v⟩ := key_deref hk hdl
          obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
          rw [hs2, bind_ok] at h
          obtain ⟨⟨r1, q1⟩, hso, h⟩ := bind_eq_ok h
          simp only [uncurry_apply_pair] at h
          cases r1 with
          | Err e =>
            rw [branch_err, bind_ok] at h; simp only [residual_error, bind_ok] at h
            have h := ok_inj h; subst h; exact err_step
          | Ok o1 =>
            rw [branch_ok, bind_ok] at h
            obtain ⟨hslot, rfl⟩ := slot_of_eq hst1 hso
            try simp only at h
            cases o1 with
            | none =>
              obtain ⟨_, -, h⟩ := bind_eq_ok h
              have h := ok_inj h; subst h; exact err_step
            | some place =>
              simp only at h
              obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
              have hu3 := into_owned_eq hkv hs3
              rw [show core.option.Option.is_some (some s3) = true from rfl, if_pos rfl] at h
              have hk3 : utf8 s3 = d := hu3.trans hk
              have hna : NameAt p.src p.pos f s3 :=
                ⟨sep, cs, _, hsep, hd.chars, by rw [hk3]; exact hd,
                  hs.1.trans (List.append_assoc _ _ _)⟩
              refine start_block hfl
                (hnext _ false _ (some s3) place hs Waits ⟨rfl, s3, cs, rfl, by rw [hk3]; exact hd,
                  by rw [hk3]; exact hdl, fun hl0 => ?_, fun w' v j hw' hv => ?_⟩)
                (fun F' L' ho hf hk hm => Next.put ho hf hk (fun _ => by
                  obtain ⟨cs', j', k', hkF, hms, hu'⟩ := hm rfl
                  cases hkF
                  exact ⟨cs', j', s3, hms, hu', hna⟩))
                (fun nf h1 h2 h3 => Next.opn rfl rfl rfl (fun _ => ⟨s3, rfl, hna⟩) h1 h2 h3) h
              · subst hl0
                have ho2' : o2 = none := (ok_inj ho2).symm
                subst ho2'
                have he : P.entries.val = E' ++ C := by rw [hE]; rfl
                obtain ⟨habs, hpl⟩ := slot_small he hcore.2.1 hcore.2.2.2.1 hcore.2.2.2.2.1 hslot place rfl
                rw [hk3, ← hs2v]
                exact ⟨habs, hpl⟩
              · have := member_acc hacc hsep hd.chars hu hw' hv
                simpa using this

/-- Every answer of the build loop is a value of the text read since `p0`. -/
theorem loop_sound {p0 : Parser} {V0 E0} {floats : Slice (Std.Usize × F64)} (hfl : floats.val = [])
    {base : Std.U16} {skip : read.SkipKey} :
    ∀ n (p : Parser) frames ls, p0.src.val.length - p.pos.val ≤ n →
      LoopInv TopOK p0 V0 E0 p frames ls → ∀ {res q f fl},
      value.decode.build_loop p.src p.pos p.remaining_depth p.content p.skip_key p.strict p.store
        p.ignored frames floats base skip = ok (res, q, f, fl) →
      ∀ x, res = .Ok x → Final p0 V0 E0 q x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p frames ls hn hI res q f fl h
    unfold value.decode.build_loop at h
    rw [loop_unfold] at h
    obtain ⟨r, hb, h2⟩ := bind_eq_ok h
    have hstep := body_step hfl hI hb
    cases r with
    | done y =>
      have h3 := ok_inj h2
      subst h3
      exact hstep
    | cont y =>
      obtain ⟨s', i', rd', c', sk', st', sto', ig', fr', fl'⟩ := y
      obtain ⟨hlt, rfl, ls', hI', -⟩ := hstep
      have hi' := hI'.1.2.2.1
      have hs' := hI'.2.1
      have hsrc := hI.2.1
      simp only at hi' hs'
      rw [hs'] at hi'
      have hi := hI.1.2.2.1
      rw [hsrc] at hi
      exact ih (p0.src.val.length - i'.val) (by omega) _ fr' ls' le_rfl hI'
        (by unfold value.decode.build_loop; exact h2)

/-! ## The decoder -/

theorem pools_ext {P P' : value.decode.Pools} (he : P'.entries.val = P.entries.val)
    (hv : P'.values.val = P.values.val) : P' = P := by
  obtain ⟨e', v'⟩ := P'
  obtain ⟨e, v⟩ := P
  simp only at he hv
  rw [alloc.vec.Vec.ext _ _ he, alloc.vec.Vec.ext _ _ hv]

/-- Restoring the pools to the lengths they already have leaves the parser as it is. -/
theorem restore_same {q : Parser} {sc P} (hst : q.store = .Text sc P) {u q'}
    (h : value.decode.restore q (alloc.vec.Vec.len P.entries, alloc.vec.Vec.len P.values) true =
      ok (.Ok u, q')) : q' = q := by
  unfold value.decode.restore at h
  rw [pools_eq hst, bind_ok] at h
  simp only [uncurry_apply_pair] at h
  unfold value.decode.Pools.restore at h
  simp only [uncurry_apply_pair, ite_true, Pair.Insts.CoreCmpPartialEqPair.eq, bind_ok] at h
  simp only [core.cmp.PartialEqUsize, liftFun2, core.cmp.impls.PartialEqUsize.eq, decide_true,
    ite_true, bind_ok, alloc.vec.Vec.truncate] at h
  have h := ok_inj h
  simp only [Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  simp only [len_val, List.take_length, alloc.vec.Vec.val_from]
  exact with_store_self hst

/-- `decode_floats` with no floats to replay reads one value, and leaves the pools as they were. -/
theorem decode_floats_sound {p q : Parser} {fl0 fl : Slice (Std.Usize × F64)} {x : value.Value}
    (hr : Ready p) (hfl : fl0.val = [])
    (h : value.decode.decode_floats p fl0 = ok (.Ok x, q, fl)) :
    ReadValue p q (fun j => Denotes j x ∧ Within 127 j) ∧ q.poolsOf = p.poolsOf := by
  obtain ⟨sc, P, hst⟩ := hr.2.2.2.1
  unfold value.decode.decode_floats at h
  rw [tree_text ⟨sc, P, hst⟩, bind_ok] at h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨r, p1, fl1⟩, hs, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases r with
  | Err e =>
    rw [branch_err, bind_ok] at h; simp only [residual_error, bind_ok] at h
    have h := ok_inj h; simp at h
  | Ok st =>
    rw [branch_ok, bind_ok] at h
    obtain ⟨hsrc1, hpl1, hpools1, rfl, hout⟩ := start_sound hr hfl hs
    have hpools1' : p1.poolsOf = some P := by rw [hpools1]; simp [Parser.poolsOf, hst]
    obtain ⟨sc1, hst1⟩ := store_of_pools hpools1'
    cases st with
    | Scalar item =>
      simp only at h
      have h := ok_inj h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      obtain ⟨w, v, j, hsp, hw, hv, hx, hW⟩ := hout
      exact ⟨⟨hsrc1, hpl1, w, v, j, hsp, hw, hv, hx, hW _⟩, hpools1⟩
    | Open frame =>
      obtain ⟨w, b, hsp, hw, sc', P', hst', hcase⟩ := hout
      rw [hst] at hst'
      cases hst'
      simp only at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      rw [pool_lens_spec hst1, bind_ok] at h
      simp only [uncurry_apply_pair] at h
      rw [branch_ok, bind_ok] at h
      simp only at h
      obtain ⟨f0, hf0, h⟩ := bind_eq_ok h
      obtain ⟨f0', hf0', i0, l0, d0⟩ := stack.spec_exists (stack.default_spec (T := value.decode.Building)
        (INLINE := 16#usize))
      rw [hf0'] at hf0
      have hf0 := ok_inj hf0
      subst hf0
      obtain ⟨f1, hpush, h⟩ := bind_eq_ok h
      obtain ⟨f1', hpush', i1, l1, -⟩ := stack.spec_exists (stack.push_spec _ frame i0 (by omega))
      rw [hpush'] at hpush
      have hpush := ok_inj hpush
      subst hpush
      obtain ⟨⟨built, p4, f2, fl2⟩, hb, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      unfold value.decode.build at hb
      simp only [uncurry_apply_pair] at hb
      have hr1 : Ready p1 := ready_of hr hsrc1 hpl1 hsp
      have hspan1 : ∀ lay : Lay, lay.pre = w → lay.opener = b → lay.text = [] →
          Span p.src p.pos (textOf [(frame, lay)].reverse) p1.pos := by
        intro lay h1 h2 h3
        simpa [textOf, h1, h2, h3] using hsp
      have hl1 : stack.toList f1' = ([(frame, (Lay.arr w [] [] []))].map Prod.fst).reverse := by
        rw [l1, l0]; rfl
      have hfin : ∀ y, built = .Ok y → Final p P.values.val P.entries.val p4 y := by
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine loop_sound hfl _ p1 f1' [(.Array true (alloc.vec.Vec.len P.values), .arr w [] [] [])] le_rfl ⟨hr1, hsrc1, ⟨sc1, P, hst1,
            P.values.val, P.entries.val, ⟨rfl, rfl⟩, ⟨hw, by rw [len_val], .nil⟩, by simp [vals],
            by simp [ents], fun g hg => by cases hg⟩, i1, hl1, ⟨_, _, rfl, by simp [TopOK, ElemAcc]⟩,
            hspan1 _ rfl rfl rfl, ⟨.nil, trivial⟩⟩ hb
        · have hc : Core P.values.val.length P.entries.val.length
              (.Object true false false none 0#usize (alloc.vec.Vec.len P.entries) none, .obj w [] [] []) := by
            refine ⟨hw, by rw [len_val], rfl, List.Pairwise.nil, ?_, ⟨[], List.Perm.nil, .nil⟩, ?_⟩
            · intro e he; cases he
            · intro m hm; cases hm
          refine loop_sound hfl _ p1 f1' [(_, .obj w [] [] [])] le_rfl ⟨hr1, hsrc1, ⟨sc1, P, hst1,
            P.values.val, P.entries.val, ⟨rfl, rfl⟩, hc, by simp [vals],
            by simp [ents], fun g hg => by cases hg⟩, i1, by rw [l1, l0]; rfl,
            ⟨_, _, rfl, ⟨rfl, by simp [MemAcc]⟩⟩, hspan1 _ rfl rfl rfl, ⟨.nil, trivial⟩⟩ hb
      cases built with
      | Err e =>
        simp only [core.result.Result.is_ok, bind_ok] at h
        obtain ⟨⟨r2, p5⟩, -, h⟩ := bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        cases r2 with
        | Err e2 =>
          rw [branch_err, bind_ok] at h; simp only [residual_error, bind_ok] at h
          have h := ok_inj h; simp at h
        | Ok u =>
          rw [branch_ok, bind_ok] at h
          simp only at h
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          have h := ok_inj h; simp at h
      | Ok y =>
        obtain ⟨hsrc4, hpl4, ⟨sc4, P4, hst4, hv4, he4⟩, w4, v4, j4, hsp4, hw4, hv4', hx4, hW4⟩ := hfin y rfl
        have hP : P4 = P := pools_ext he4 hv4
        rw [hP] at hst4
        simp only [core.result.Result.is_ok, bind_ok] at h
        obtain ⟨⟨r2, p5⟩, hres, h⟩ := bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        cases r2 with
        | Err e2 =>
          rw [branch_err, bind_ok] at h; simp only [residual_error, bind_ok] at h
          have h := ok_inj h; simp at h
        | Ok u =>
          rw [branch_ok, bind_ok] at h
          have hp5 := restore_same hst4 hres
          rw [hp5] at h
          simp only at h
          have h := ok_inj h
          simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h
          obtain ⟨rfl, rfl, -⟩ := h
          refine ⟨⟨hsrc4, hpl4, w4, v4, j4, hsp4, hw4, hv4', hx4, hW4⟩, ?_⟩
          simp [Parser.poolsOf, hst4, hst]

theorem decode_value_eq {p q : Parser} {x : value.Value}
    (h : value.Value.Insts.JsonDeDecode.decode p = ok (.Ok x, q)) :
    ∃ fl, value.decode.decode_floats p (Array.to_slice (Std.Array.empty (Std.Usize × F64))) =
      ok (.Ok x, q, fl) := by
  unfold value.Value.Insts.JsonDeDecode.decode value.decode.decode_value at h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨r, q1, fl⟩, hd, h⟩ := bind_eq_ok h
  have h := ok_inj h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨fl, hd⟩

/-- RFC 8259 §2–§7: every value `Value::decode` answers is a value of the text it read. -/
theorem value_decode_sound :
    DecodeSound value.Value.Insts.JsonDeDecode.decode (fun j x => Denotes j x ∧ Within 127 j) := by
  intro p x q hr h
  obtain ⟨fl, hd⟩ := decode_value_eq h
  exact (decode_floats_sound hr (by simp [Array.to_slice, Std.Array.empty]) hd).1

/-- `Value::decode` leaves the pools as it found them. -/
theorem value_decode_pools {p q : Parser} {x : value.Value} (hr : Ready p)
    (h : value.Value.Insts.JsonDeDecode.decode p = ok (.Ok x, q)) : q.poolsOf = p.poolsOf := by
  obtain ⟨fl, hd⟩ := decode_value_eq h
  exact (decode_floats_sound hr (by simp [Array.to_slice, Std.Array.empty]) hd).2

/-- RFC 8259 §2: where `from_slice::<Value>` answers `Ok x`, the bytes are a JSON text, and `x` is
a value of the one value it denotes. -/
theorem value_from_slice_sound {bytes : Slice Std.U8} {x : value.Value} (fits : Fits bytes)
    (h : from_slice value.Value.Insts.JsonDeDecode bytes = ok (.Ok x)) :
    (∃ j, Document bytes.val j) ∧ ∀ j, Document bytes.val j → Denotes j x ∧ Within 127 j :=
  from_slice_sound_unique _ value_decode_sound (fun _ => rfl) fits h

end json.read
