import X509Verify.Proofs.Universal

/-!
# The generic walk (X.690 §8.1, §10, §11.6)

`generic::decode_with` of `src/generic.rs`, proven on the extracted code for every input and
every visitor whose callbacks are functions: its stack of frames accepts exactly what the
recursive `Der.decode` decodes and refuses the rest with its error, and the reports it makes to
the visitor are the decoded value's, in encoding order.
-/

open Aeneas Aeneas.Std Result ControlFlow
open x509_verify X509.Spec.Der

namespace X509Verify

/-! ## The specification's decoder, one encoding at a time -/

/-- Tags the walk opens or refuses instead of decoding as a primitive. -/
def declined (t : Tag) : Bool :=
  t.constructed || (t.cls == .universal && (t.number == 0 || t.number == 16 || t.number == 17))

/-- The value of a primitive encoding the walk doesn't decline. -/
def primSpec (t : Tag) (c : Bytes) : Except X509.Spec.Der.Error Value :=
  if t.cls = .universal then decodeUniversal t c else pure (.primitive t c)

/-- `decodeValue`'s checks on a declined tag before it decodes the components. -/
def openCheck (t : Tag) : Except X509.Spec.Der.Error Unit :=
  if t.cls = .universal then
    if t.number = 0 then throw .unexpectedTag
    else if t.number = 16 ∨ t.number = 17 then
      (if t.constructed then pure () else throw .primitiveForm)
    else if primitiveOnly t.number then throw .constructedForm
    else pure ()
  else pure ()

def isSet (t : Tag) : Bool := t.cls == .universal && t.number == 17

def mkValue (t : Tag) (items : List Value) : Value :=
  if t.cls = .universal ∧ t.number = 16 then .sequence items
  else if t.cls = .universal ∧ t.number = 17 then .set items
  else .constructed t items

/-- One step of `decodeValue`, split the way the walk splits it. -/
def valueStep (d : Nat) (input : Bytes) : Except X509.Spec.Der.Error (Value × Bytes) := do
  let (tlv, after) ← readTlv input
  if declined tlv.tag then
    openCheck tlv.tag
    let (items, encs) ← decodeComponents d maxElements tlv.contents
    if isSet tlv.tag ∧ !sortedSetOf encs then throw .setOfUnsorted
    pure (mkValue tlv.tag items, after)
  else
    let v ← primSpec tlv.tag tlv.contents
    pure (v, after)

theorem decodeValue_split (d : Nat) (input : Bytes) :
    decodeValue (d + 1) input = valueStep d input := by
  rw [decodeValue.eq_2, valueStep]
  rcases readTlv input with e | ⟨⟨⟨cls, k, n⟩, contents, enc⟩, after⟩
  · rfl
  simp only [except_ok_bind]
  cases cls <;> cases k <;>
    rcases decodeComponents d maxElements contents with e | ⟨items, encs⟩ <;>
    by_cases h0 : n = 0 <;> by_cases h16 : n = 16 <;> by_cases h17 : n = 17 <;>
    simp_all [declined, openCheck, isSet, mkValue, primSpec, except_throw, except_pure,
      except_error_bind, except_ok_bind] <;>
    (split <;> rfl)

/-! ## Reports to the visitor -/

/-- A visitor whose callbacks are functions: each returns, and only its state changes. -/
structure Total {V : Type} (VI : generic.Visitor V) where
  fp : V → der.Tag → generic.Primitive → V
  fo : V → der.Tag → V
  fc : V → V
  hp : ∀ v t p, VI.primitive v t p = ok (fp v t p)
  ho : ∀ v t, VI.open v t = ok (fo v t)
  hc : ∀ v, VI.close v = ok (fc v)

/-- One report a walk makes to its visitor. -/
inductive Ev where
  | prim (t : der.Tag) (p : generic.Primitive)
  | opn (t : der.Tag)
  | cls

/-- The visitor's state after the reports `evs`. -/
def replay {V : Type} {VI : generic.Visitor V} (T : Total VI) : V → List Ev → V
  | v, [] => v
  | v, .prim t p :: evs => replay T (T.fp v t p) evs
  | v, .opn t :: evs => replay T (T.fo v t) evs
  | v, .cls :: evs => replay T (T.fc v) evs

theorem replay_append {V : Type} {VI : generic.Visitor V} (T : Total VI) (v : V)
    (a b : List Ev) : replay T v (a ++ b) = replay T (replay T v a) b := by
  induction a generalizing v with
  | nil => rfl
  | cons e a ih => cases e <;> exact ih _

mutual
/-- The reports for one value, in encoding order: a primitive's tag and value, or a constructed
encoding's tag, its components' reports and its end. -/
inductive ValEv : Value → List Ev → Prop
  | prim {t : der.Tag} {c : Slice Std.U8} {p : generic.Primitive} {v : Value} :
      primRel t c p v → ValEv v [.prim t p]
  | cons {t : der.Tag} {items : List Value} {evs : List Ev} :
      t.constructed = true → ItemsEv items evs →
      ValEv (mkValue (tag t) items) (.opn t :: evs ++ [.cls])

/-- The reports for a list of components. -/
inductive ItemsEv : List Value → List Ev → Prop
  | nil : ItemsEv [] []
  | cons {v : Value} {vs : List Value} {e es : List Ev} :
      ValEv v e → ItemsEv vs es → ItemsEv (v :: vs) (e ++ es)
end

/-! ## The walk's pieces -/

theorem class_eq_universal (c : der.Class) :
    der.Class.Insts.CoreCmpPartialEqClass.eq c .Universal = ok (decide (cls c = .universal)) := by
  unfold der.Class.Insts.CoreCmpPartialEqClass.eq
  dsimp only
  congr 1
  cases c <;> simp [cls, read_discriminant, der.Class.read_discriminant]

theorem class_ne_universal (c : der.Class) :
    core.cmp.PartialEq.ne.trait_default der.Class.Insts.CoreCmpPartialEqClass c .Universal =
      ok (!decide (cls c = .universal)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, class_eq_universal]

/-- `primitive` declines exactly the tags `declined` names, and otherwise reports the value
`primSpec` decodes, or refuses with its error. -/
theorem primitive_spec {V : Type} {VI : generic.Visitor V} (T : Total VI) (t : der.Tag)
    (c : Slice Std.U8) (v : V) :
    generic.primitive VI t c v ⦃ r v' =>
      if declined (tag t) then r = .Ok false ∧ v' = v
      else match r with
        | .Ok b => b = true ∧ ∃ p val, primSpec (tag t) (bytes c.val) = .ok val ∧
            primRel t c p val ∧ v' = T.fp v t p
        | .Err e => primSpec (tag t) (bytes c.val) = .error (err e) ⦄ := by
  unfold generic.primitive
  rw [class_eq_universal, bind_ok]
  have htag : tag t = ⟨cls t.class, t.constructed, t.number.val⟩ := rfl
  cases hk : t.constructed
  · simp only [Bool.false_eq_true, ite_false]
    cases hc : t.class
    · simp only [cls, decide_true, ite_true]
      have hnum : ∀ k : Std.U32, (t.number = k → False) → t.number.val ≠ k.val := fun k h e =>
        h (UScalar.eq_of_val_eq e)
      split
      all_goals try
        (rename_i h
         simp only [declined, htag, hk, hc, cls, h, WP.spec_ok]
         simp only [show (0#32#uscalar : Std.U32).val = 0 from rfl,
           show (16#32#uscalar : Std.U32).val = 16 from rfl,
           show (17#32#uscalar : Std.U32).val = 17 from rfl]
         simp)
      · rename_i h0 h16 h17
        have a0 := hnum _ h0
        have a16 := hnum _ h16
        have a17 := hnum _ h17
        simp only [bind_ok, Bool.false_eq_true, ite_false, ite_true]
        have hd : declined (tag t) = false := by
          simp only [declined, htag, hk, hc, cls]
          simp only [show (0#32#uscalar : Std.U32).val = 0 from rfl,
            show (16#32#uscalar : Std.U32).val = 16 from rfl,
            show (17#32#uscalar : Std.U32).val = 17 from rfl] at a0 a16 a17
          simp [a0, a16, a17]
        rw [hd]
        simp only [Bool.false_eq_true, ite_false]
        have hps : primSpec (tag t) (bytes c.val) = decodeUniversal (tag t) (bytes c.val) := by
          simp [primSpec, htag, hc, cls]
        rw [hps]
        step with decode_universal_spec t c as ⟨r, hr⟩
        cases r with
        | Ok p =>
          obtain ⟨val, hs, hrel⟩ := agrees_ok_inv hr
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, T.hp, WP.spec_ok]
          exact ⟨rfl, p, val, hs, hrel, rfl⟩
        | Err e =>
          rw [agrees_err_inv hr]
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, core.convert.FromSame]
    all_goals
      have hd : declined (tag t) = false := by simp [declined, htag, hk, hc, cls]
      have hps : primSpec (tag t) (bytes c.val) = .ok (.primitive (tag t) (bytes c.val)) := by
        simp [primSpec, htag, hc, cls]
      simp only [cls, reduceCtorEq, decide_false, Bool.false_eq_true, ite_false, T.hp,
        bind_ok, WP.spec_ok, hd, hps]
      simp only [WP.uncurry'_pair]
      exact ⟨by trivial, generic.Primitive.Other c, _, rfl, by simp [primRel], rfl⟩
  · simp [declined, htag, hk]

/-- `check_open` is `openCheck`. -/
theorem check_open_spec (t : der.Tag) :
    generic.check_open t ⦃ r => Agrees (fun _ _ => True) r (openCheck (tag t)) ⦄ := by
  unfold generic.check_open
  rw [class_ne_universal, bind_ok]
  have htag : tag t = ⟨cls t.class, t.constructed, t.number.val⟩ := rfl
  cases hc : t.class
  case Universal =>
    simp only [cls, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
    simp only [openCheck, htag, hc, cls, ite_true]
    by_cases h0 : t.number = 0#u32
    · simp [h0]
    by_cases h16 : t.number = 16#u32
    · have : t.number.val = 16 := by rw [h16]; rfl
      cases hk : t.constructed <;> simp [h0, h16, this, hk] <;> rfl
    by_cases h17 : t.number = 17#u32
    · have : t.number.val = 17 := by rw [h17]; rfl
      cases hk : t.constructed <;> simp [h0, h16, h17, this, hk] <;> rfl
    have a0 : t.number.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e)
    have a16 : t.number.val ≠ 16 := fun e => h16 (UScalar.eq_of_val_eq e)
    have a17 : t.number.val ≠ 17 := fun e => h17 (UScalar.eq_of_val_eq e)
    simp only [h0, h16, h17, ite_false, a0, a16, a17, or_self]
    step with primitive_only_spec t.number as ⟨b, hb⟩
    rw [hb]
    split <;> simp only [WP.spec_ok] <;> first | rfl | trivial
  all_goals simp [cls, openCheck, htag, hc]

/-! ## Offsets into the input -/

/-- The input's octets from offset `a` to offset `b`. -/
abbrev seg (input : Slice Std.U8) (a b : Nat) : Bytes := (suffix input a).take (b - a)

theorem seg_length (input : Slice Std.U8) (a b : Nat) (h : b ≤ input.length) :
    (seg input a b).length = b - a := by
  simp only [seg, suffix, List.length_take, List.length_drop, bytes_length]
  have : input.val.length = input.length := rfl
  omega

theorem seg_take (input : Slice Std.U8) (a b c : Nat) (hbc : b ≤ c) :
    (seg input a c).take (b - a) = seg input a b := by
  simp only [seg, List.take_take]
  congr 1
  omega

theorem seg_drop (input : Slice Std.U8) (a b c : Nat) (hab : a ≤ b) :
    (seg input a c).drop (b - a) = seg input b c := by
  simp only [seg, suffix, List.drop_take, List.drop_drop]
  rw [show a + (b - a) = b by omega, show c - a - (b - a) = c - b by omega]

theorem seg_self (input : Slice Std.U8) (a : Nat) : seg input a a = [] := by simp [seg]

theorem bytes_slice (input : Slice Std.U8) (a b : Nat) :
    bytes (input.val.slice a b) = seg input a b := by
  simp [List.slice, seg, suffix, bytes, List.map_take, List.map_drop]

theorem suffix_prefix (input s : Slice Std.U8) (e x : Nat) (hs : s.val = input.val.slice 0 e)
    (hx : x ≤ e) : suffix s x = seg input x e := by
  simp only [suffix, hs, List.slice, List.drop_zero, Nat.sub_zero, seg, bytes, List.map_take,
    List.drop_take]

/-! ## The stack -/

/-- A frame's previous component as offsets, and as the specification's octets. -/
def prevRel (input : Slice Std.U8) : Option (Std.Usize × Std.Usize) → Option Bytes → Prop
  | none, none => True
  | some (a, b), some q => a.val ≤ b.val ∧ b.val ≤ input.length ∧ seg input a.val b.val = q
  | _, _ => False

/-- Whether a set's order has broken after a component `e` follows `prev`. -/
def stepUnsorted (set : Bool) (prev : Option Bytes) (u : Bool) (e : Bytes) : Bool :=
  u || (set && match prev with | some q => !paddedLe q e | none => false)

/-- The previous component and the order flag after the components `encs`. -/
def chain (set : Bool) : Option Bytes → Bool → List Bytes → Option Bytes × Bool
  | p, u, [] => (p, u)
  | p, u, e :: es => chain set (some e) (stepUnsorted set p u e) es

theorem chain_sorted (set : Bool) (p : Option Bytes) (u : Bool) (encs : List Bytes) :
    (chain set p u encs).2 = (u || (set && !sortedSetOf (p.toList ++ encs))) := by
  induction encs generalizing p u with
  | nil => cases p <;> simp [chain, sortedSetOf]
  | cons e es ih =>
    simp only [chain, ih, stepUnsorted]
    cases p with
    | none => cases es <;> simp [sortedSetOf]
    | some q =>
      cases set <;> cases u <;> cases es <;> simp [sortedSetOf]

theorem claim_frame (st : generic.Stack) (top : Std.Usize) (k : Nat) (F : generic.Frame)
    (hk : st.len.val = k + 1) (hF : st.frames.val[k]? = some F) :
    generic.Stack.claim st top ⦃ r st' =>
      if F.remaining.val = 0 then r = .Err .TooManyElements
      else ∃ rem : Std.Usize, rem.val + 1 = F.remaining.val ∧ r = .Ok F.end ∧ st'.len = st.len ∧
        st'.frames.val = st.frames.val.set k { F with remaining := rem } ⦄ := by
  unfold generic.Stack.claim
  have hlen := st.frames.property
  have hkl : k < st.frames.val.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hF; cases hF
  have hFv : st.frames.val[k] = F := by rw [List.getElem?_eq_getElem hkl] at hF; cases hF; rfl
  rw [if_neg (by intro h; have := congrArg UScalar.val h; simp at this; omega)]
  step as ⟨i, hi⟩
  step as ⟨frame, back, hframe, hback⟩
  have hi' : i.val = k := by omega
  have hfr : frame = F := by rw [hframe, ← hFv]; simp [hi']
  subst hfr
  split
  · rename_i h
    have : frame.remaining.val = 0 := by rw [h]; rfl
    simp [this]
  · rename_i h
    have h0 : frame.remaining.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by simpa using e))
    step as ⟨rem, hrem⟩
    simp only [h0, if_false]
    refine ⟨rem, by omega, ?_⟩
    rw [hback]; simp [hi']

/-- A frame after a component `[start, stop)` finishes, with the order flag `u`. -/
def recorded (F : generic.Frame) (start stop : Std.Usize) (u : Bool) : generic.Frame :=
  { F with previous := some (start, stop), unsorted := u }

theorem finished_frame (st : generic.Stack) (input : Slice Std.U8) (start stop : Std.Usize)
    (k : Nat) (F : generic.Frame) (prevB : Option Bytes)
    (hk : st.len.val = k + 1) (hF : st.frames.val[k]? = some F)
    (hp : prevRel input F.previous prevB) (hse : start.val ≤ stop.val) (he : stop.val ≤ input.length) :
    generic.Stack.finished st input start stop ⦃ st' => st'.len = st.len ∧
      st'.frames.val = st.frames.val.set k
        (recorded F start stop (stepUnsorted F.set prevB F.unsorted (seg input start.val stop.val)))
      ⦄ := by
  unfold generic.Stack.finished
  have hlen := st.frames.property
  have hkl : k < st.frames.val.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hF; cases hF
  have hFv : st.frames.val[k] = F := by rw [List.getElem?_eq_getElem hkl] at hF; cases hF; rfl
  rw [if_neg (by intro h; have := congrArg UScalar.val h; simp at this; omega)]
  step as ⟨i, hi⟩
  step as ⟨frame, back, hframe, hback⟩
  have hi' : i.val = k := by omega
  have hfr : frame = F := by rw [hframe, ← hFv]; simp [hi']
  subst hfr
  rw [hback]
  cases hs : frame.set
  · simp [hi', stepUnsorted, recorded, hs]
  · simp only [if_true]
    cases hpv : frame.previous with
    | none =>
      rw [hpv] at hp
      cases prevB with
      | none => simp [hi', stepUnsorted, recorded, hs]
      | some _ => exact absurd hp id
    | some pr =>
      obtain ⟨p0, p1⟩ := pr
      rw [hpv] at hp
      cases prevB with
      | none => exact absurd hp id
      | some q =>
        obtain ⟨h01, h1, hq⟩ := hp
        simp only [uncurry_apply_pair]
        step as ⟨s0, hs0, _⟩
        step as ⟨s1, hs1, _⟩
        step with padded_le_spec s0 s1 as ⟨b, hb⟩
        have hb' : b = paddedLe q (seg input start.val stop.val) := by
          rw [hb, hs0, hs1, bytes_slice, bytes_slice, hq]
        split
        · rename_i hbt
          simp [hi', stepUnsorted, recorded, hs, ← hb', hbt]
        · rename_i hbf
          simp [hi', stepUnsorted, recorded, hs, ← hb', hbf]

/-! ## One pass of the walk's loop -/

theorem walk_unfold {V : Type} (VI : generic.Visitor V) (input : Slice Std.U8) (v : V)
    (st : generic.Stack) (p : Std.Usize) (b : Bool) :
    generic.decode_with_loop VI input v st p b = (do
      let r ← generic.decode_with_loop.body VI input v st p b
      match r with
      | .cont (v', st', p', b') => generic.decode_with_loop VI input v' st' p' b'
      | .done y => ok y) := by
  conv_lhs => unfold generic.decode_with_loop; rw [loop.eq_1]
  dsimp only
  congr 1
  funext r
  rcases r with ⟨v', st', p', b'⟩ | y <;> rfl

/-- A pass at the end of the innermost frame closes it, or refuses a set out of order. -/
theorem walk_close {V : Type} {VI : generic.Visitor V} (T : Total VI) (input : Slice Std.U8)
    (v : V) (st : generic.Stack) (p : Std.Usize) (b : Bool) (k : Nat) (F : generic.Frame)
    (Q : (core.result.Result Unit der.DerError × V) → Prop)
    (hk : st.len.val = k + 1) (hF : st.frames.val[k]? = some F) (hpe : p = F.end)
    (hQ : if F.unsorted then Q (.Err .SetOfUnsorted, v)
      else ∀ len : Std.Usize, len.val = k →
        generic.decode_with_loop VI input (T.fc v) { frames := st.frames, len := len } p b ⦃ Q ⦄) :
    generic.decode_with_loop VI input v st p b ⦃ Q ⦄ := by
  rw [walk_unfold]
  unfold generic.decode_with_loop.body
  have hlen := st.frames.property
  have hkl : k < st.frames.val.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hF; cases hF
  have hFv : st.frames.val[k] = F := by rw [List.getElem?_eq_getElem hkl] at hF; cases hF; rfl
  rw [if_pos (by scalar_tac)]
  step as ⟨i, hi⟩
  step as ⟨frame, hframe⟩
  have hi' : i.val = k := by omega
  have hfr : frame = F := by rw [hframe, ← hFv]; simp [hi']
  subst hfr
  rw [if_pos hpe]
  split
  · rename_i hu
    rw [hu] at hQ
    simpa using hQ
  · rename_i hu
    rw [if_neg hu] at hQ
    simp only [T.hc, bind_ok]
    exact hQ i (by omega)

/-- A pass inside the innermost frame runs `step`. -/
theorem walk_step {V : Type} {VI : generic.Visitor V} (input : Slice Std.U8)
    (v : V) (st : generic.Stack) (p : Std.Usize) (b : Bool) (k : Nat) (F : generic.Frame)
    (Q : (core.result.Result Unit der.DerError × V) → Prop)
    (hk : st.len.val = k + 1) (hF : st.frames.val[k]? = some F) (hpe : p ≠ F.end)
    (hQ : generic.step VI input st p v ⦃ r st1 p1 v1 => match r with
      | .Ok () => generic.decode_with_loop VI input v1 st1 p1 true ⦃ Q ⦄
      | .Err e => Q (.Err e, v1) ⦄) :
    generic.decode_with_loop VI input v st p b ⦃ Q ⦄ := by
  rw [walk_unfold]
  unfold generic.decode_with_loop.body
  have hlen := st.frames.property
  have hkl : k < st.frames.val.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hF; cases hF
  have hFv : st.frames.val[k] = F := by rw [List.getElem?_eq_getElem hkl] at hF; cases hF; rfl
  rw [if_pos (by scalar_tac)]
  step as ⟨i, hi⟩
  step as ⟨frame, hframe⟩
  have hi' : i.val = k := by omega
  have hfr : frame = F := by rw [hframe, ← hFv]; simp [hi']
  subst hfr
  rw [if_neg hpe]
  step with hQ as ⟨x, h⟩
  obtain ⟨r, st1, p1, v1⟩ := x
  simp only [uncurry_apply_pair] at h ⊢
  cases r with
  | Ok u =>
    cases u
    simpa [core.result.Result.Insts.CoreOpsTry.branch] using h
  | Err e =>
    simpa [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, core.convert.FromSame] using h

/-! ## Each header takes octets -/

theorem highTagNumber_len : ∀ (f a : Nat) (i : Bytes) (n : Nat) (rest : Bytes),
    highTagNumber f a i = .ok (n, rest) → rest.length < i.length
  | 0, _, _, _, _, h => by simp [highTagNumber] at h <;> cases h
  | _ + 1, _, [], _, _, h => by simp [highTagNumber] at h <;> cases h
  | f + 1, a, b :: i, n, rest, h => by
    simp only [highTagNumber] at h
    split at h
    · have := highTagNumber_len f _ i n rest h
      simp only [List.length_cons]; omega
    · cases h; simp

theorem decodeTag_len (i : Bytes) (t : Tag) (rest : Bytes) (h : decodeTag i = .ok (t, rest)) :
    rest.length < i.length := by
  match i, h with
  | [], h => simp [decodeTag] at h <;> cases h
  | b :: r, h =>
    simp only [decodeTag] at h
    split at h
    · cases h; simp
    · match r, h with
      | [], h => simp at h <;> cases h
      | first :: r', h =>
        simp only at h
        split at h
        · cases h
        · cases hh : highTagNumber maxTagNumberOctets 0 (first :: r') with
          | error e => rw [hh] at h; cases h
          | ok res =>
            obtain ⟨n, rest'⟩ := res
            have := highTagNumber_len _ _ _ _ _ hh
            rw [hh] at h
            simp only [except_ok_bind] at h
            split at h
            · cases h
            · cases h; simp only [List.length_cons] at this ⊢; omega

theorem decodeLength_len (i : Bytes) (n : Nat) (rest : Bytes)
    (h : decodeLength i = .ok (n, rest)) : rest.length < i.length := by
  match i, h with
  | [], h => simp [decodeLength] at h
  | b :: r, h =>
    simp only [decodeLength] at h
    split at h
    · cases h; simp
    split at h
    · simp at h
    split at h
    · simp at h
    split at h
    · simp at h
    split at h
    · simp at h
    · simp only [except_pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      simp only [List.length_drop, List.length_cons]
      omega

/-- What follows an encoding is a proper suffix of the input. -/
theorem readTlv_len (i : Bytes) (tlv : X509.Spec.Der.Tlv) (after : Bytes)
    (h : readTlv i = .ok (tlv, after)) : after.length < i.length := by
  simp only [readTlv] at h
  cases h1 : decodeTag i with
  | error e => rw [h1] at h; cases h
  | ok r1 =>
    obtain ⟨t, rest⟩ := r1
    have l1 := decodeTag_len _ _ _ h1
    rw [h1] at h
    simp only [except_ok_bind] at h
    cases h2 : decodeLength rest with
    | error e => rw [h2] at h; cases h
    | ok r2 =>
      obtain ⟨len, rest2⟩ := r2
      have l2 := decodeLength_len _ _ _ h2
      rw [h2] at h
      simp only [except_ok_bind] at h
      split at h
      · cases h
      · cases h; simp only [List.length_drop]; omega

/-- The frame `step` opens for a constructed encoding whose octets end at `stop`. -/
def opened (stop : Std.Usize) (set : Bool) : generic.Frame :=
  { «end» := stop, remaining := der.MAX_ELEMENTS, set := set, previous := none, unsorted := false }

theorem declined_open (t : Tag) (u : Unit) (hd : declined t = true) (ho : openCheck t = .ok u) :
    t.constructed = true := by
  obtain ⟨c, k, n⟩ := t
  cases k
  · cases c <;> simp only [declined, openCheck] at hd ho <;> simp at hd
    by_cases h0 : n = 0 <;> by_cases h16 : n = 16 <;> simp_all
  · rfl

/-! ## A frame's components -/

/-- What must follow once a frame's components decode as `res` does: on a refusal, the
refusal; otherwise the loop from the frame's end, with the components' reports made and the
frame's order record as `chain` leaves it. -/
def FrameGoal {V : Type} {VI : generic.Visitor V} (T : Total VI) (input : Slice Std.U8) (k : Nat)
    (v : V) (st : generic.Stack) (F : generic.Frame) (prevB : Option Bytes)
    (Q : (core.result.Result Unit der.DerError × V) → Prop) :
    Except X509.Spec.Der.Error (List Value × List Bytes) → Prop
  | .error e => ∀ re v', err re = e → Q (.Err re, v')
  | .ok (items, encs) => ∀ (fr : Std.Array generic.Frame 32#usize) (evs : List Ev)
      (F' : generic.Frame),
      ItemsEv items evs → (∀ i, i < k → fr.val[i]? = st.frames.val[i]?) →
      fr.val[k]? = some F' → F'.end = F.end → F'.set = F.set →
      prevRel input F'.previous (chain F.set prevB F.unsorted encs).1 →
      F'.unsorted = (chain F.set prevB F.unsorted encs).2 →
      generic.decode_with_loop VI input (replay T v evs) { frames := fr, len := st.len } F.end true
        ⦃ Q ⦄

theorem walk_frame_end {V : Type} {VI : generic.Visitor V} (T : Total VI) (input : Slice Std.U8)
    (D r k : Nat) (v : V) (st : generic.Stack) (p : Std.Usize) (F : generic.Frame)
    (prevB : Option Bytes) (Q : (core.result.Result Unit der.DerError × V) → Prop)
    (hF : st.frames.val[k]? = some F) (hpe : p.val = F.end.val)
    (hprev : prevRel input F.previous prevB)
    (hQ : FrameGoal T input k v st F prevB Q (decodeComponents D r (seg input p.val F.end.val))) :
    generic.decode_with_loop VI input v st p true ⦃ Q ⦄ := by
  rw [hpe, seg_self, decodeComponents.eq_1] at hQ
  have hp : p = F.end := UScalar.eq_of_val_eq hpe
  subst hp
  exact hQ st.frames [] F ItemsEv.nil (fun _ _ => rfl) hF rfl rfl hprev rfl

theorem seg_cons (input : Slice Std.U8) (a b : Nat) (hab : a < b) (hb : b ≤ input.length) :
    ∃ x rest, seg input a b = x :: rest := by
  have := seg_length input a b hb
  cases h : seg input a b with
  | nil => rw [h] at this; simp at this; omega
  | cons x rest => exact ⟨x, rest, rfl⟩

theorem walk_frame {V : Type} {VI : generic.Visitor V} (T : Total VI) (input : Slice Std.U8) :
    ∀ (D r k : Nat) (v : V) (st : generic.Stack) (p : Std.Usize) (F : generic.Frame)
      (prevB : Option Bytes) (Q : (core.result.Result Unit der.DerError × V) → Prop),
    D + k + 1 = 32 → F.remaining.val = r → st.len.val = k + 1 → st.frames.val[k]? = some F →
    p.val ≤ F.end.val → F.end.val ≤ input.length → prevRel input F.previous prevB →
    FrameGoal T input k v st F prevB Q (decodeComponents D r (seg input p.val F.end.val)) →
    generic.decode_with_loop VI input v st p true ⦃ Q ⦄ := by
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ihD =>
  intro r
  induction r with
  | zero =>
    intro k v st p F prevB Q hD hr hk hF hp he hprev hQ
    by_cases hpe : p.val = F.end.val
    · exact walk_frame_end T input D 0 k v st p F prevB Q hF hpe hprev hQ
    obtain ⟨x, rest, hseg⟩ := seg_cons input p.val F.end.val (by omega) he
    rw [hseg, decodeComponents.eq_2] at hQ
    apply walk_step input v st p true k F Q hk hF (fun h => hpe (by rw [h]))
    unfold generic.step
    step with claim_frame st (Slice.len input) k F hk hF as ⟨r1, st1, hcl⟩
    rw [if_pos hr] at hcl
    subst hcl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rust_try_err
    exact hQ .TooManyElements _ rfl
  | succ r' ihr =>
    intro k v st p F prevB Q hD hr hk hF hp he hprev hQ
    by_cases hpe : p.val = F.end.val
    · exact walk_frame_end T input D (r' + 1) k v st p F prevB Q hF hpe hprev hQ
    obtain ⟨x, rest, hseg⟩ := seg_cons input p.val F.end.val (by omega) he
    rw [hseg, decodeComponents.eq_3] at hQ
    apply walk_step input v st p true k F Q hk hF (fun h => hpe (by rw [h]))
    unfold generic.step
    step with claim_frame st (Slice.len input) k F hk hF as ⟨r1, st1, hcl⟩
    rw [if_neg (by omega)] at hcl
    obtain ⟨rem, hrem, hr1, hlen1, hfr1⟩ := hcl
    subst hr1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rcases D with _ | D'
    · -- No depth is left for a component.
      have hmax : st1.len = der.MAX_DEPTH := by
        apply UScalar.eq_of_val_eq; rw [hlen1, hk]; simp [der.MAX_DEPTH]; omega
      rw [if_pos hmax]
      rw [decodeValue.eq_1] at hQ
      simp only [WP.spec_ok, WP.uncurry'_pair]
      exact hQ .DepthExceeded _ rfl
    have hmax : st1.len ≠ der.MAX_DEPTH := by
      intro h
      have := congrArg UScalar.val h
      rw [hlen1, hk] at this
      simp [der.MAX_DEPTH] at this
      omega
    rw [if_neg hmax]
    rw [decodeValue_split, valueStep] at hQ
    step as ⟨s0, hs0, hs0l⟩
    step with read_tlv_spec s0 p as ⟨r1, hr1⟩
    have hsuf : suffix s0 p.val = seg input p.val F.end.val :=
      suffix_prefix input s0 F.end.val p.val hs0 hp
    rw [hsuf, hseg] at hr1
    cases r1 with
    | Err e =>
      rw [agrees_err_inv hr1] at hQ
      rust_try_err
      exact hQ e _ rfl
    | Ok tlv =>
    obtain ⟨⟨stlv, after⟩, hs, hrel⟩ := agrees_ok_inv hr1
    obtain ⟨htag, hstart, hce, hes, hcont, henc, hafter⟩ := hrel
    simp only at htag hcont henc hafter
    have hs0len : s0.length = F.end.val := by rw [hs0l]
    have hcF : tlv.contents.val ≤ F.end.val := by omega
    have heF : tlv.end.val ≤ F.end.val := by omega
    rw [suffix_prefix input s0 F.end.val _ hs0 hcF, seg_take input _ _ _ heF] at hcont
    rw [suffix_prefix input s0 F.end.val _ hs0 heF] at hafter
    have hpend : p.val < tlv.end.val := by
      have h1 := readTlv_len _ _ _ hs
      rw [hafter, ← hseg, seg_length input _ _ he, seg_length input _ _ he] at h1
      omega
    rw [suffix_prefix input s0 F.end.val _ hs0 (by omega), seg_take input _ _ _ heF] at henc
    rw [hs, except_ok_bind] at hQ
    simp only at hQ
    rust_try_ok
    step as ⟨s1, hs1, hs1l⟩
    have hbs1 : bytes s1.val = stlv.contents := by rw [hs1, bytes_slice, hcont]
    step with primitive_spec T tlv.tag s1 v as ⟨r2, v1, hprim⟩
    rw [← htag, ← hbs1] at hQ
    have hflen := st.frames.property
    have hkl : k < st.frames.val.length := by
      by_contra h; rw [List.getElem?_eq_none (by omega)] at hF; cases hF
    have henc' : List.take ((x :: rest).length - (seg input tlv.end.val F.end.val).length)
        (x :: rest) = seg input tlv.start.val tlv.end.val := by
      rw [← hseg, seg_length input _ _ he, seg_length input _ _ he, hstart,
        show F.end.val - p.val - (F.end.val - tlv.end.val) = tlv.end.val - p.val by omega,
        seg_take input _ _ _ heF]
    have hk1 : st1.len.val = k + 1 := by rw [hlen1, hk]
    have hF1 : st1.frames.val[k]? = some { F with remaining := rem } := by
      rw [hfr1, List.getElem?_set_self hkl]
    have hpres1 : ∀ i, i < k → st1.frames.val[i]? = st.frames.val[i]? := by
      intro i hi; rw [hfr1, List.getElem?_set_ne (by omega)]
    rw [hafter] at hQ
    by_cases hd : declined (tag tlv.tag)
    · rw [if_pos hd] at hQ
      simp only [hd, if_true] at hprim
      obtain ⟨hr2, hv1⟩ := hprim
      subst hr2 hv1
      rust_try_ok
      simp only [Bool.false_eq_true, if_false]
      step with check_open_spec tlv.tag as ⟨r3, hr3⟩
      cases r3 with
      | Err e =>
        rw [agrees_err_inv hr3] at hQ
        simp only [except_error_bind] at hQ
        rust_try_err
        exact hQ e _ rfl
      | Ok u =>
      obtain ⟨u', hoc, -⟩ := agrees_ok_inv hr3
      have hcons : tlv.tag.constructed = true := declined_open _ u' hd hoc
      rw [hoc, except_ok_bind, hbs1, hcont] at hQ
      rust_try_ok
      step with finished_frame st1 input tlv.start tlv.end k { F with remaining := rem } prevB hk1 hF1
        hprev (by omega) (by omega) as ⟨st2, hlen2, hfr2⟩
      have hb : (if tlv.tag.number = 17#u32 then
          der.Class.Insts.CoreCmpPartialEqClass.eq tlv.tag.class der.Class.Universal
          else ok false) = ok (isSet (tag tlv.tag)) := by
        split
        · rename_i h
          have : tlv.tag.number.val = 17 := by rw [h]; rfl
          rw [class_eq_universal]
          simp [isSet, tag, this] <;> cases tlv.tag.class <;> rfl
        · rename_i h
          have : tlv.tag.number.val ≠ 17 := fun e => h (UScalar.eq_of_val_eq (by rw [e]; rfl))
          simp [isSet, tag, this]
      rw [hb, bind_ok]
      have hl2 : st2.len.val = k + 1 := by rw [hlen2]; exact hk1
      have hf2 := st2.frames.property
      step with Array.update_spec st2.frames st2.len _ (by simp at hf2 ⊢; omega) as ⟨a, ha⟩
      step as ⟨i1, hi1⟩
      rw [T.ho, bind_ok]
      simp only [WP.spec_ok, WP.uncurry'_pair]
      have hav : a.val = st2.frames.val.set (k + 1) (opened tlv.end (isSet (tag tlv.tag))) := by
        rw [ha, Array.set_val_eq, hl2]; rfl
      have hNew : a.val[k + 1]? = some (opened tlv.end (isSet (tag tlv.tag))) := by
        rw [hav, List.getElem?_set_self (by simp at hf2 ⊢; omega)]
      apply ihD D' (by omega) maxElements (k + 1) _ { frames := a, len := i1 } tlv.contents _ none Q
        (by omega) (by simp [opened, der.MAX_ELEMENTS, maxElements]) (by simp only; omega) hNew
        (by simp only [opened]; omega) (by simp only [opened]; omega) trivial
      rw [show (opened tlv.end (isSet (tag tlv.tag))).end = tlv.end from rfl]
      cases hdc : decodeComponents D' maxElements (seg input tlv.contents.val tlv.end.val) with
      | error e =>
        rw [hdc] at hQ
        simp only [except_error_bind, FrameGoal] at hQ ⊢
        exact hQ
      | ok res =>
      obtain ⟨items, encs⟩ := res
      rw [hdc] at hQ
      simp only [except_ok_bind] at hQ
      simp only [FrameGoal]
      intro fr evs Fi hit hpres hFi hend hset hprv hun
      apply walk_close T input _ _ _ true (k + 1) Fi Q (by simp only; omega) hFi
        (by rw [hend]; try rfl)
      rw [hun, chain_sorted]
      simp only [Option.toList, List.nil_append, Bool.false_or, opened]
      split
      · rename_i hu
        rw [if_pos (by simpa using hu)] at hQ
        simp only [except_throw, except_error_bind, FrameGoal] at hQ
        exact hQ .SetOfUnsorted _ rfl
      rename_i hu
      rw [if_neg (by simpa using hu)] at hQ
      simp only [except_pure, except_ok_bind] at hQ
      rw [henc'] at hQ
      intro len hlen
      have hF3 : fr.val[k]? = some (recorded { F with remaining := rem } tlv.start tlv.end
          (stepUnsorted F.set prevB F.unsorted (seg input tlv.start.val tlv.end.val))) := by
        rw [hpres k (by omega), hav, List.getElem?_set_ne (by omega), hfr2,
          List.getElem?_set_self (by rw [hfr1]; simpa using hkl)]
      apply ihr k _ { frames := fr, len := len } tlv.end _ (some (seg input tlv.start.val tlv.end.val))
        Q hD (by simp [recorded]; omega) (by simp only; omega) hF3 (by simp [recorded]; omega) he
        ⟨by omega, by omega, rfl⟩
      rw [show ∀ u, (recorded { F with remaining := rem } tlv.start tlv.end u).end = F.end
        from fun _ => rfl]
      cases hdc2 : decodeComponents (D' + 1) r' (seg input tlv.end.val F.end.val) with
      | error e =>
        rw [hdc2] at hQ
        simp only [except_error_bind, FrameGoal] at hQ ⊢
        exact hQ
      | ok res2 =>
      obtain ⟨vs, es⟩ := res2
      rw [hdc2] at hQ
      simp only [except_ok_bind, FrameGoal] at hQ ⊢
      intro fr2 evs2 F' hit2 hpres2 hF' hend' hset' hprv' hun'
      have h := hQ fr2 ((Ev.opn tlv.tag :: evs ++ [Ev.cls]) ++ evs2) F'
        (ItemsEv.cons (ValEv.cons hcons hit) hit2)
        (by
          intro i hi
          rw [hpres2 i hi, hpres i (by omega), hav, List.getElem?_set_ne (by omega), hfr2,
            List.getElem?_set_ne (by omega), hpres1 i hi])
        hF' hend' hset' hprv' hun'
      have hrep : replay T v1 ((Ev.opn tlv.tag :: evs ++ [Ev.cls]) ++ evs2) =
          replay T (T.fc (replay T (T.fo v1 tlv.tag) evs)) evs2 := by
        rw [replay_append]
        show replay T (replay T (T.fo v1 tlv.tag) (evs ++ [Ev.cls])) evs2 = _
        rw [replay_append]
        rfl
      have hlen' : len = st.len := UScalar.eq_of_val_eq (by rw [hlen, hk])
      rw [hrep] at h
      rw [hlen']
      exact h
    rw [if_neg (by simpa using hd)] at hQ
    simp only [hd, Bool.false_eq_true, if_false] at hprim
    cases r2 with
    | Err e =>
      rw [hprim] at hQ
      simp only [except_error_bind] at hQ
      rust_try_err
      exact hQ e _ rfl
    | Ok bb =>
      obtain ⟨hbb, pp, val, hps, hpr, hv1⟩ := hprim
      subst hbb hv1
      rw [hps] at hQ
      simp only [except_ok_bind, except_pure] at hQ
      rw [henc'] at hQ
      rust_try_ok
      simp only [if_true]
      step with finished_frame st1 input tlv.start tlv.end k { F with remaining := rem } prevB hk1 hF1
        hprev (by omega) (by omega) as ⟨st2, hlen2, hfr2⟩
      have hF2 : st2.frames.val[k]? = some (recorded { F with remaining := rem } tlv.start tlv.end
          (stepUnsorted F.set prevB F.unsorted (seg input tlv.start.val tlv.end.val))) := by
        rw [hfr2, List.getElem?_set_self (by rw [hfr1]; simpa using hkl)]
      apply ihr k _ st2 tlv.end _ (some (seg input tlv.start.val tlv.end.val)) Q hD
        (by simp [recorded]; omega) (by rw [hlen2]; exact hk1) hF2 (by simp [recorded]; omega) he
        ⟨by omega, by omega, rfl⟩
      rw [show ∀ u, (recorded { F with remaining := rem } tlv.start tlv.end u).end = F.end
        from fun _ => rfl]
      cases hdc : decodeComponents (D' + 1) r' (seg input tlv.end.val F.end.val) with
      | error e =>
        rw [hdc] at hQ
        simp only [except_error_bind, FrameGoal] at hQ ⊢
        exact hQ
      | ok res =>
        obtain ⟨vs, es⟩ := res
        rw [hdc] at hQ
        simp only [except_ok_bind, FrameGoal] at hQ ⊢
        intro fr evs F' hit hpres hF' hend hset hprv hun
        have h := hQ fr ([Ev.prim tlv.tag pp] ++ evs) F' (ItemsEv.cons (ValEv.prim hpr) hit)
          (by
            intro i hi
            rw [hpres i hi, hfr2, List.getElem?_set_ne (by omega), hpres1 i hi])
          hF' hend hset hprv hun
        rw [hlen2, hlen1]
        exact h

/-! ## The walk from the top -/

/-- A walk's result and visitor against the specification's decoding `s`: the value's reports
made in order, or the same refusal. -/
def TopPost {V : Type} {VI : generic.Visitor V} (T : Total VI) (v : V)
    (s : Except X509.Spec.Der.Error Value) : (core.result.Result Unit der.DerError × V) → Prop
  | (.Ok (), v') => ∃ val evs, s = .ok val ∧ ValEv val evs ∧ v' = replay T v evs
  | (.Err e, _) => s = .error (err e)

theorem claim_top (st : generic.Stack) (top : Std.Usize) (hk : st.len.val = 0) :
    generic.Stack.claim st top = ok (.Ok top, st) := by
  unfold generic.Stack.claim
  rw [if_pos (UScalar.eq_of_val_eq (by rw [hk]; rfl))]

theorem finished_top (st : generic.Stack) (input : Slice Std.U8) (start stop : Std.Usize)
    (hk : st.len.val = 0) : generic.Stack.finished st input start stop = ok st := by
  unfold generic.Stack.finished
  rw [if_pos (UScalar.eq_of_val_eq (by rw [hk]; rfl))]

/-- The last pass, outside every frame: what follows the encoding is refused. -/
theorem walk_done {V : Type} {VI : generic.Visitor V} (input : Slice Std.U8) (v : V)
    (st : generic.Stack) (p : Std.Usize) (Q : (core.result.Result Unit der.DerError × V) → Prop)
    (hk : st.len.val = 0)
    (hQ : if p.val = input.length then Q (.Ok (), v) else Q (.Err .TrailingData, v)) :
    generic.decode_with_loop VI input v st p true ⦃ Q ⦄ := by
  rw [walk_unfold]
  unfold generic.decode_with_loop.body
  rw [if_neg (by scalar_tac)]
  simp only [if_true]
  split
  · rename_i h
    have : p.val ≠ input.length := by
      intro e
      have : p = Slice.len input := UScalar.eq_of_val_eq (by rw [e, Slice.len_val])
      simp [this] at h
    rw [if_neg this] at hQ
    simpa using hQ
  · rename_i h
    have : p.val = input.length := by
      simp only [bne_iff_ne, ne_eq, not_not] at h
      rw [h, Slice.len_val]
    rw [if_pos this] at hQ
    simpa using hQ

/-- The first pass, before any frame opens, runs `step`. -/
theorem walk_first {V : Type} {VI : generic.Visitor V} (input : Slice Std.U8) (v : V)
    (st : generic.Stack) (p : Std.Usize) (Q : (core.result.Result Unit der.DerError × V) → Prop)
    (hk : st.len.val = 0)
    (hQ : generic.step VI input st p v ⦃ r st1 p1 v1 => match r with
      | .Ok () => generic.decode_with_loop VI input v1 st1 p1 true ⦃ Q ⦄
      | .Err e => Q (.Err e, v1) ⦄) :
    generic.decode_with_loop VI input v st p false ⦃ Q ⦄ := by
  rw [walk_unfold]
  unfold generic.decode_with_loop.body
  rw [if_neg (by scalar_tac)]
  simp only [Bool.false_eq_true, if_false]
  step with hQ as ⟨x, h⟩
  obtain ⟨r, st1, p1, v1⟩ := x
  simp only [uncurry_apply_pair] at h ⊢
  cases r with
  | Ok u =>
    cases u
    simpa [core.result.Result.Insts.CoreOpsTry.branch] using h
  | Err e =>
    simpa [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, core.convert.FromSame] using h

theorem decode_eq (input : Bytes) : decode input = (do
    let (val, after) ← valueStep 31 input
    if !after.isEmpty then throw .trailingData
    pure val) := by
  rw [decode, show maxDepth = 31 + 1 from rfl, decodeValue_split]

theorem seg_all (input : Slice Std.U8) : seg input 0 input.length = bytes input.val := by
  simp only [seg, suffix, List.drop_zero, Nat.sub_zero]
  apply List.take_of_length_le
  rw [bytes_length]

/-- The walk from the empty stack is `Der.decode`. -/
theorem walk_top {V : Type} {VI : generic.Visitor V} (T : Total VI) (input : Slice Std.U8) (v : V)
    (fr : Std.Array generic.Frame 32#usize) :
    generic.decode_with_loop VI input v { frames := fr, len := 0#usize } 0#usize false
      ⦃ TopPost T v (decode (bytes input.val)) ⦄ := by
  apply walk_first input v _ 0#usize _ (by simp)
  unfold generic.step
  have hc : ∀ top, generic.Stack.claim { frames := fr, len := 0#usize } top =
      ok (.Ok top, { frames := fr, len := 0#usize }) := fun top => claim_top _ top (by simp)
  simp only [hc, bind_ok, uncurry_apply_pair]
  rust_try_ok
  rw [if_neg (by intro h; have := congrArg UScalar.val h; simp [der.MAX_DEPTH] at this)]
  step as ⟨s0, hs0, hs0l⟩
  step with read_tlv_spec s0 0#usize as ⟨r1, hr1⟩
  have hlen : (Slice.len input).val = input.length := Slice.len_val input
  have hsuf : ∀ x, x ≤ input.length → suffix s0 x = seg input x input.length := by
    intro x hx; rw [hlen] at hs0; exact suffix_prefix input s0 _ x hs0 hx
  rw [hsuf 0 (by omega), seg_all] at hr1
  rw [decode_eq, valueStep]
  cases r1 with
  | Err e =>
    rw [agrees_err_inv hr1]
    rust_try_err
    rfl
  | Ok tlv =>
  obtain ⟨⟨stlv, after⟩, hs, hrel⟩ := agrees_ok_inv hr1
  obtain ⟨htag, hstart, hce, hes, hcont, henc, hafter⟩ := hrel
  simp only at htag hcont henc hafter
  have hs0len : s0.length = input.length := by rw [hs0l, hlen]
  rw [hsuf _ (by omega), seg_take input _ _ _ (by omega)] at hcont
  rw [hsuf _ (by omega)] at hafter
  rw [hs, except_ok_bind]
  simp only
  rust_try_ok
  step as ⟨s1, hs1, hs1l⟩
  have hbs1 : bytes s1.val = stlv.contents := by rw [hs1, bytes_slice, hcont]
  step with primitive_spec T tlv.tag s1 v as ⟨r2, v1, hprim⟩
  rw [← htag, ← hbs1, hafter]
  have hfl := fr.property
  by_cases hd : declined (tag tlv.tag)
  · rw [if_pos hd]
    simp only [hd, if_true] at hprim
    obtain ⟨hr2, hv1⟩ := hprim
    subst hr2 hv1
    rust_try_ok
    simp only [Bool.false_eq_true, if_false]
    step with check_open_spec tlv.tag as ⟨r3, hr3⟩
    cases r3 with
    | Err e =>
      rw [agrees_err_inv hr3]
      rust_try_err
      rfl
    | Ok u =>
    obtain ⟨u', hoc, -⟩ := agrees_ok_inv hr3
    have hcons : tlv.tag.constructed = true := declined_open _ u' hd hoc
    rw [hoc, except_ok_bind, hbs1, hcont]
    rust_try_ok
    rw [finished_top _ _ _ _ (by simp), bind_ok]
    have hb : (if tlv.tag.number = 17#u32 then
        der.Class.Insts.CoreCmpPartialEqClass.eq tlv.tag.class der.Class.Universal
        else ok false) = ok (isSet (tag tlv.tag)) := by
      split
      · rename_i h
        have : tlv.tag.number.val = 17 := by rw [h]; rfl
        rw [class_eq_universal]
        simp [isSet, tag, this] <;> cases tlv.tag.class <;> rfl
      · rename_i h
        have : tlv.tag.number.val ≠ 17 := fun e => h (UScalar.eq_of_val_eq (by rw [e]; rfl))
        simp [isSet, tag, this]
    rw [hb, bind_ok]
    step with Array.update_spec fr 0#usize _ (by simp at hfl ⊢) as ⟨a, ha⟩
    step as ⟨i1, hi1⟩
    rw [T.ho, bind_ok]
    simp only [WP.spec_ok, WP.uncurry'_pair]
    have hNew : a.val[0]? = some (opened tlv.end (isSet (tag tlv.tag))) := by
      rw [ha, Array.set_val_eq, show (0#usize : Std.Usize).val = 0 by simp,
        List.getElem?_set_self (by simp at hfl ⊢)]
      rfl
    apply walk_frame T input 31 maxElements 0 _ { frames := a, len := i1 } tlv.contents _ none _
      rfl (by simp [opened, der.MAX_ELEMENTS, maxElements]) (by simp only; omega) hNew
      (by simp only [opened]; omega) (by simp only [opened]; omega) trivial
    rw [show (opened tlv.end (isSet (tag tlv.tag))).end = tlv.end from rfl]
    cases hdc : decodeComponents 31 maxElements (seg input tlv.contents.val tlv.end.val) with
    | error e =>
      simp only [FrameGoal]
      intro re v' h
      simp only [TopPost, except_error_bind]
      rw [h]
    | ok res =>
    obtain ⟨items, encs⟩ := res
    simp only [FrameGoal]
    intro fr' evs Fi hit hpres hFi hend hset hprv hun
    apply walk_close T input _ _ _ true 0 Fi _ (by simp only; omega) hFi (by rw [hend]; try rfl)
    rw [hun, chain_sorted]
    simp only [Option.toList, List.nil_append, Bool.false_or, opened]
    have hil : input.val.length = input.length := rfl
    split
    · rename_i hu
      have hu' : isSet (tag tlv.tag) = true ∧ (!sortedSetOf encs) = true := by simpa using hu
      simp only [TopPost, except_ok_bind]
      rw [if_pos hu']
      rfl
    rename_i hu
    have hu' : ¬ (isSet (tag tlv.tag) = true ∧ (!sortedSetOf encs) = true) := by simpa using hu
    intro len hlen
    apply walk_done input _ _ _ _ (by simp only; omega)
    simp only [TopPost, except_ok_bind]
    rw [if_neg hu']
    simp only [except_pure', except_ok_bind]
    have hrep : replay T v1 (Ev.opn tlv.tag :: evs ++ [Ev.cls]) =
        T.fc (replay T (T.fo v1 tlv.tag) evs) := by
      show replay T (T.fo v1 tlv.tag) (evs ++ [Ev.cls]) = _
      rw [replay_append]
      rfl
    have hlen0 := seg_length input tlv.end.val input.length le_rfl
    split
    · rename_i heq
      have hnil : seg input tlv.end.val input.length = [] :=
        List.eq_nil_of_length_eq_zero (by rw [hlen0]; omega)
      rw [hnil]
      exact ⟨_, _, rfl, ValEv.cons hcons hit, hrep.symm⟩
    · rename_i heq
      cases hsg : seg input tlv.end.val input.length with
      | nil => rw [hsg] at hlen0; simp at hlen0; omega
      | cons y ys => rfl
  · have hd' : ¬ (declined (tag tlv.tag) = true) := hd
    have hil : input.val.length = input.length := rfl
    rw [if_neg hd']
    simp only [hd, Bool.false_eq_true, if_false] at hprim
    cases r2 with
    | Err e =>
      rw [hprim]
      rust_try_err
      rfl
    | Ok bb =>
      obtain ⟨hbb, pp, val, hps, hpr, hv1⟩ := hprim
      subst hbb hv1
      rw [hps]
      simp only [except_ok_bind, except_pure]
      rust_try_ok
      simp only [if_true]
      rw [finished_top _ _ _ _ (by simp), bind_ok]
      simp only [WP.spec_ok, WP.uncurry'_pair]
      apply walk_done input _ _ _ _ (by simp)
      have hlen0 := seg_length input tlv.end.val input.length le_rfl
      simp only [TopPost]
      split
      · rename_i heq
        have hnil : seg input tlv.end.val input.length = [] :=
          List.eq_nil_of_length_eq_zero (by rw [hlen0]; omega)
        rw [hnil]
        exact ⟨_, [Ev.prim tlv.tag pp], rfl, ValEv.prim hpr, rfl⟩
      · rename_i heq
        cases hsg : seg input tlv.end.val input.length with
        | nil => rw [hsg] at hlen0; simp at hlen0; omega
        | cons y ys => rfl

/-- `lone_primitive` decodes a lone primitive encoding as `Der.decode` does, refuses what
`Der.decode` refuses on the first read, and otherwise declines with the visitor untouched. -/
theorem lone_primitive_spec {V : Type} {VI : generic.Visitor V} (T : Total VI)
    (input : Slice Std.U8) (v : V) :
    generic.lone_primitive VI input v ⦃ r v' => match r with
      | .Ok false => v' = v
      | .Ok true => TopPost T v (decode (bytes input.val)) (.Ok (), v')
      | .Err e => TopPost T v (decode (bytes input.val)) (.Err e, v') ⦄ := by
  unfold generic.lone_primitive
  step with read_tlv_spec input 0#usize as ⟨r1, hr1⟩
  have hil : input.val.length = input.length := rfl
  have hsuf : ∀ x, x ≤ input.length → suffix input x = seg input x input.length := by
    intro x hx
    simp only [seg, suffix]
    symm; apply List.take_of_length_le
    simp [bytes_length]
  rw [hsuf 0 (by omega), seg_all] at hr1
  cases r1 with
  | Err e =>
    rw [decode_eq, valueStep, agrees_err_inv hr1]
    rust_try_err
    rfl
  | Ok tlv =>
  obtain ⟨⟨stlv, after⟩, hs, hrel⟩ := agrees_ok_inv hr1
  obtain ⟨htag, hstart, hce, hes, hcont, henc, hafter⟩ := hrel
  simp only at htag hcont henc hafter
  rust_try_ok
  split
  · simp
  rename_i hne
  have heq : tlv.end.val = input.length := by
    simp only [bne_iff_ne, ne_eq, not_not] at hne
    rw [hne, Slice.len_val]
  rw [hsuf _ (by omega), seg_take input _ _ _ (by omega)] at hcont
  step as ⟨s1, hs1, hs1l⟩
  have hbs1 : bytes s1.val = stlv.contents := by rw [hs1, bytes_slice, hcont]
  have hspec := primitive_spec T tlv.tag s1 v
  apply WP.spec_mono hspec
  rintro ⟨r2, v1⟩ hprim
  simp only [WP.uncurry'_pair] at hprim ⊢
  rw [decode_eq, valueStep, hs, except_ok_bind]
  dsimp only
  rw [← htag, ← hbs1, hafter, hsuf _ (by omega), heq,
    show seg input input.length input.length = [] from seg_self _ _]
  by_cases hd : declined (tag tlv.tag)
  · rw [if_pos hd] at hprim
    obtain ⟨rfl, rfl⟩ := hprim
    rfl
  have hd' : ¬ (declined (tag tlv.tag) = true) := hd
  rw [if_neg hd'] at hprim ⊢
  cases r2 with
  | Err e =>
    rw [hprim]
    rfl
  | Ok bb =>
    obtain ⟨hbb, pp, val, hps, hpr, hv1⟩ := hprim
    subst hbb hv1
    rw [hps]
    exact ⟨_, [Ev.prim tlv.tag pp], rfl, ValEv.prim hpr, rfl⟩

/-- `decode_with` is `Der.decode`: it accepts exactly what the specification decodes, refuses
the rest with its error, and reports the decoded value to the visitor in encoding order. -/
theorem decode_with_spec {V : Type} {VI : generic.Visitor V} (T : Total VI)
    (input : Slice Std.U8) (v : V) :
    generic.decode_with VI input v ⦃ r v' => TopPost T v (decode (bytes input.val)) (r, v') ⦄ := by
  unfold generic.decode_with
  step with lone_primitive_spec T input v as ⟨r1, v1, h1⟩
  cases r1 with
  | Err e =>
    rust_try_err
    exact h1
  | Ok b =>
    rust_try_ok
    cases b with
    | true =>
      simp only [if_true, WP.spec_ok]
      exact h1
    | false =>
      subst h1
      simp only [Bool.false_eq_true, if_false]
      exact walk_top T input v1 _

/-- `Check` reports nowhere. -/
def checkTotal : Total generic.Check.Insts.X509_verifyGenericVisitor where
  fp := fun v _ _ => v
  fo := fun v _ => v
  fc := fun v => v
  hp := fun _ _ _ => rfl
  ho := fun _ _ => rfl
  hc := fun _ => rfl

/-- `generic::decode` accepts exactly what `Der.decode` decodes and refuses the rest with its
error. -/
theorem decode_spec (input : Slice Std.U8) :
    generic.decode input ⦃ r => Agrees (fun _ _ => True) r (decode (bytes input.val)) ⦄ := by
  unfold generic.decode
  apply WP.spec_bind (decode_with_spec checkTotal input ())
  rintro ⟨r, v'⟩ h
  simp only [WP.uncurry'_pair] at h
  cases r with
  | Ok u =>
    cases u
    obtain ⟨val, evs, hs, -, -⟩ := h
    rw [hs]
    simp only [uncurry_apply_pair]
    simp only [WP.spec_ok]
    trivial
  | Err e =>
    simp only [TopPost] at h
    rw [h]
    simp only [uncurry_apply_pair]
    simp only [WP.spec_ok]
    rfl

/-- `decode_element` of an element a reader read, one encoding with tag `e.tag` and contents
`e.contents` and nothing after it, is `Der.decode` of its encoding. -/
theorem decode_element_spec (e : reader.Element) (enc : Bytes)
    (h : readTlv (bytes e.encoding.val) = .ok (⟨tag e.tag, bytes e.contents.val, enc⟩, [])) :
    generic.decode_element e ⦃ r => Agrees (fun _ _ => True) r (decode (bytes e.encoding.val)) ⦄ := by
  unfold generic.decode_element
  apply WP.spec_bind (primitive_spec checkTotal e.tag e.contents ())
  rintro ⟨r, v'⟩ hp
  simp only [WP.uncurry'_pair] at hp
  have hdec : decode (bytes e.encoding.val) = (if declined (tag e.tag) then (do
      openCheck (tag e.tag)
      let (items, encs) ← decodeComponents 31 maxElements (bytes e.contents.val)
      if isSet (tag e.tag) ∧ !sortedSetOf encs then throw .setOfUnsorted
      pure (mkValue (tag e.tag) items, ([] : Bytes))) >>= fun x =>
        (if !x.2.isEmpty then throw .trailingData else pure x.1)
    else primSpec (tag e.tag) (bytes e.contents.val)) := by
    rw [decode_eq, valueStep, h, except_ok_bind]
    simp only [uncurry_apply_pair]
    split
    · rfl
    · cases primSpec (tag e.tag) (bytes e.contents.val) <;> rfl
  by_cases hd : declined (tag e.tag)
  · rw [if_pos hd] at hp
    obtain ⟨rfl, -⟩ := hp
    simp only [uncurry_apply_pair]
    rust_try_ok
    exact decode_spec e.encoding
  have hd' : ¬ (declined (tag e.tag) = true) := hd
  rw [if_neg hd'] at hp
  rw [hdec, if_neg hd']
  cases r with
  | Err err' =>
    rw [hp]
    simp only [uncurry_apply_pair]
    rust_try_err
  | Ok bb =>
    obtain ⟨hbb, pp, val, hps, -, -⟩ := hp
    subst hbb
    rw [hps]
    simp only [uncurry_apply_pair]
    rust_try_ok
    simp only [ite_true, WP.spec_ok]
    trivial

end X509Verify
