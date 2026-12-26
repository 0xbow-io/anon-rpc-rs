/-
Totality of the `Value` decoder's pools: the slot search, a value attached to the frame waiting
for it, and a closed container's value, on any frames the build loop keeps.
-/
module
public import Json.Proofs.TotalRead
import all Aeneas.Data.List.List
import all Init.Data.List.Control
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

theorem pos_total {T P : Type} (p : core.ops.function.FnMut P T Bool) (g : P) (f : T → Bool) :
    ∀ (l : List T), (∀ x ∈ l, p.call_mut g x = ok (f x, g)) → ∀ n, ∃ o,
      positionFrom p l g n = ok (o, g) ∧ (o = none → ∀ x ∈ l, f x = false) ∧
      ∀ k, o = some k → k < n + l.length
  | [], _, n => ⟨none, rfl, (fun _ x hx => by cases hx), (fun k hk => by cases hk)⟩
  | x :: l, h, n => by
    simp only [positionFrom, h x (List.mem_cons_self ..), bind_ok, uncurry_apply_pair]
    cases hfx : f x with
    | true =>
      refine ⟨some n, rfl, (fun h => by cases h), fun k hk => ?_⟩
      cases hk; simp
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      obtain ⟨o, ho, hn, hk⟩ := pos_total p g f l (fun y hy => h y (List.mem_cons_of_mem _ hy)) (n + 1)
      refine ⟨o, ho, fun h0 y hy => ?_, fun k hk' => ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hfx
        · exact hn h0 y hy
      · have := hk k hk'; simp only [List.length_cons]; omega

theorem str_eq_iff {t key : Str} : t = key ↔ t.val = key.val := Slice.eq_iff t key

theorem find_total (s : Slice Entry) (key : Str) (hs : Sorted s.val) (hf : Fit s.val) :
    ∃ o, map.find alloc.string.String.Insts.CoreBorrowBorrowStr Str.Insts.CoreCmpOrd s key = ok o ∧
      (o = none → Absent key.val s.val) := by
  unfold map.find
  dsimp only
  split
  · simp only [core.slice.Slice.iter, bind_ok]
    unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
    have hcall : ∀ x ∈ s.val.drop 0,
        (map.find.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairStringValueBool
          alloc.string.String.Insts.CoreBorrowBorrowStr Str.Insts.CoreCmpOrd).call_mut key x =
          ok (decide (utf8 x.1 = key.val), key) := by
      intro ⟨probe, w⟩ hx
      simp only [List.drop_zero] at hx
      obtain ⟨t, ht, htv⟩ := deref_fit (k := probe) (hf _ hx)
      show map.find.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairStringValueBool.call_mut
        alloc.string.String.Insts.CoreBorrowBorrowStr Str.Insts.CoreCmpOrd key (probe, w) = _
      unfold map.find.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairStringValueBool.call_mut
      have hd : decide (t = key) = decide (utf8 probe = key.val) := by
        rw [← htv]; exact decide_eq_decide.mpr str_eq_iff
      simp only [alloc.string.String.Insts.CoreBorrowBorrowStr,
        alloc.string.String.Insts.CoreBorrowBorrowStr.borrow, ht, bind_ok,
        core.cmp.impls.PartialEqShared.eq, Str.Insts.CoreCmpOrd, Str.Insts.CoreCmpEq,
        Str.Insts.CoreCmpPartialEqStr, Str.Insts.CoreCmpPartialEqStr.eq]
      show (do let t ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref probe
               ok (decide (t = key), key)) = _
      rw [ht, po_mbind_ok, hd]
    obtain ⟨o, ho, hn, hk⟩ := pos_total _ key (fun x : Entry => decide (utf8 x.1 = key.val)) _ hcall 0
    rw [ho]
    simp only [bind_ok, uncurry_apply_pair]
    cases o with
    | none =>
      simp only [po_mbind_ok, bind_ok]
      refine ⟨none, rfl, fun _ e he => ?_⟩
      have := hn rfl e (by simpa using he)
      simpa using this
    | some n =>
      have hn' : n < 2 ^ UScalarTy.Usize.numBits := by
        have h1 := hk n rfl
        have h2 := s.property
        have h3 : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
          rw [Usize.max_def, Usize.numBits_def]
          exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
        have h4 : s.val.length ≤ Usize.max := h2
        simp only [List.drop_zero, Nat.zero_add] at h1
        omega
      simp only [hn', _root_.dite_true, po_mbind_ok, bind_ok]
      exact ⟨_, rfl, fun h => by cases h⟩
  · obtain ⟨r, hr, hrs⟩ := search_spec (s := s) (key := key) hs hf
    rw [hr, bind_ok]
    cases r with
    | Ok i => exact ⟨_, rfl, fun h => by simp [core.result.Result.ok] at h⟩
    | Err i => exact ⟨_, rfl, fun _ => hrs.1⟩

theorem anyM_total {α : Type} (f : α → Result Bool) (g : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, f x = ok (g x)) → ∃ b, l.anyM f = ok b ∧ (b = false → ∀ x ∈ l, g x = false)
  | [], _ => ⟨false, rfl, fun _ x hx => by cases hx⟩
  | x :: l, h => by
    simp only [List.anyM, h x (List.mem_cons_self ..), po_mbind_ok]
    cases hgx : g x with
    | true => exact ⟨true, rfl, fun h => by cases h⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      obtain ⟨b, hb, hb'⟩ := anyM_total f g l (fun y hy => h y (List.mem_cons_of_mem _ hy))
      refine ⟨b, hb, fun h0 y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hgx
      · exact hb' h0 y hy

theorem anyM_post {α : Type} (f : α → Result Bool) (g : α → Bool) (l : List α) {Q : Bool → Prop}
    (h : ∀ x ∈ l, f x = ok (g x)) (hq : ∀ b, (b = false → ∀ x ∈ l, g x = false) → Q b) :
    ∃ b, l.anyM f = ok b ∧ Q b := by
  obtain ⟨b, hb, hb'⟩ := anyM_total f g l h
  exact ⟨b, hb, hq b hb'⟩

theorem contains_total (m : map.Map String value.Value) (key : Str) (hs : Sorted (mapEntries m))
    (hf : Fit (mapEntries m)) :
    ∃ b, map.MapStringValue.contains_key alloc.string.String.Insts.CoreBorrowBorrowStr
      Str.Insts.CoreCmpOrd m key = ok b ∧ (b = false → Absent key.val (mapEntries m)) := by
  obtain ⟨repr⟩ := m
  cases repr with
  | Small entries =>
    change Sorted entries.val at hs
    change Fit entries.val at hf
    change ∃ b, _ ∧ (b = false → Absent key.val entries.val)
    have hdv : (alloc.vec.Vec.deref entries).val = entries.val := by simp [alloc.vec.Vec.deref]
    unfold map.MapStringValue.contains_key
    try simp only []
    obtain ⟨o, ho, hn⟩ := find_total (alloc.vec.Vec.deref entries) key (by rw [hdv]; exact hs)
      (by rw [hdv]; exact hf)
    rw [ho, bind_ok]
    refine ⟨_, rfl, fun h => ?_⟩
    rw [← hdv]
    cases o with
    | none => exact hn rfl
    | some _ => simp [core.option.Option.is_some] at h
  | Large b =>
    change Fit b.entries at hf
    change ∃ x, _ ∧ (x = false → Absent key.val b.entries)
    unfold map.MapStringValue.contains_key
    try simp only []
    unfold alloc.collections.btree.map.BTreeMap.contains_key
    refine anyM_post _ (fun x : String × value.Value => bytesCmp (utf8 x.1) key.val == .eq)
      b.entries ?_ ?_
    · intro ⟨k, w⟩ hx
      obtain ⟨t, ht, htv⟩ := deref_fit (k := k) (hf _ hx)
      simp only [alloc.string.String.Insts.CoreBorrowBorrowStr,
        alloc.string.String.Insts.CoreBorrowBorrowStr.borrow, ht, bind_ok, Str.Insts.CoreCmpOrd,
        Str.Insts.CoreCmpOrd.cmp, htv]
    · intro r hr' h0 e he heq
      have := hr' h0 e he
      try simp only at this
      rw [heq, show bytesCmp key.val key.val = .eq from bytesCmp_eq_iff.mpr rfl] at this
      cases this

/-- What a slot search found, where it found one: the name is new to the object. -/
def SlotNew (P : value.decode.Pools) (start : Std.Usize) (large : Option (map.Map String value.Value))
    (key : List Std.U8) (i : Std.Usize) : Prop :=
  (large = none → Absent key (P.entries.val.drop start.val) ∧
    i.val = ((P.entries.val.drop start.val).takeWhile (ltB key)).length) ∧
  (∀ m, large = some m → Absent key (mapEntries m))

theorem slot_total (P : value.decode.Pools) (start : Std.Usize)
    (large : Option (map.Map String value.Value)) (key : Str)
    (hn : large = none → start.val ≤ P.entries.val.length ∧ Sorted (P.entries.val.drop start.val) ∧
      Fit (P.entries.val.drop start.val))
    (hm : ∀ m, large = some m → Sorted (mapEntries m) ∧ Fit (mapEntries m)) :
    ∃ o, value.decode.Pools.slot P start large key = ok o ∧
      ∀ i, o = some i → SlotNew P start large key.val i := by
  cases large with
  | none =>
    obtain ⟨hle, hs, hf⟩ := hn rfl
    unfold value.decode.Pools.slot
    try simp only []
    obtain ⟨sl, hsl, hslv⟩ := region_get P.entries start hle
    rw [hsl, bind_ok]
    simp only [core.option.Option.unwrap_or_default, bind_ok]
    obtain ⟨r, hr, hrs⟩ := search_key_spec (s := sl) (key := key) (by rw [hslv]; exact hs)
      (by rw [hslv]; exact hf)
    rw [hr, bind_ok]
    cases r with
    | Ok _ => exact ⟨_, rfl, fun i hi => by simp [core.result.Result.err] at hi⟩
    | Err i' =>
      refine ⟨_, rfl, fun i hi => ?_⟩
      simp only [core.result.Result.err, Option.some.injEq] at hi
      subst hi
      rw [hslv] at hrs
      exact ⟨fun _ => hrs, fun m hm' => by cases hm'⟩
  | some m =>
    obtain ⟨hs, hf⟩ := hm _ rfl
    unfold value.decode.Pools.slot
    try simp only []
    obtain ⟨b, hb, hb'⟩ := contains_total m key hs hf
    rw [hb, bind_ok]
    cases b with
    | false =>
      refine ⟨_, rfl, fun i _ => ⟨(fun h => by cases h), fun m' hm' => ?_⟩⟩
      cases hm'; exact hb' rfl
    | true => exact ⟨_, rfl, fun i hi => by simp [core.bool.Bool.then_some] at hi⟩

theorem slot_of_total {p : Parser} {sc P} (hst : p.store = .Text sc P) (start : Std.Usize)
    (large : Option (map.Map String value.Value)) (key : Str) {o}
    (hs : value.decode.Pools.slot P start large key = ok o) :
    value.decode.slot_of p start large key = ok (.Ok o, p) := by
  unfold value.decode.slot_of
  rw [pools_eq hst, bind_ok]
  simp only [uncurry_apply_pair]
  rw [hs, bind_ok]
  simp only [with_store_self hst]

end json.read

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-! ## What the build loop keeps on any text -/

/-- A frame's own values `Vf` and entries `Ef`, with `vs` values and `es` entries below it. -/
def TCore (vs es : Nat) : value.decode.Building → List value.Value → List Entry → Prop
  | .Array _ start, _, Ef => start.val = vs ∧ Ef = []
  | .Object _ skips _ key slot start large, Vf, Ef => start.val = es ∧ skips = false ∧ Vf = [] ∧
      Sorted Ef ∧ Fit Ef ∧ (∀ m, large = some m → Ef = [] ∧ Sorted (mapEntries m) ∧ Fit (mapEntries m)) ∧
      ∀ k, key = some k → (utf8 k).length ≤ Usize.max ∧
        (large = none → Absent (utf8 k) Ef ∧ slot.val = (Ef.takeWhile (ltB (utf8 k))).length) ∧
        (∀ m, large = some m → Absent (utf8 k) (mapEntries m))

/-- A frame below the innermost waits for a value: an object frame holds the name it is for. -/
def TWait : value.decode.Building → Prop
  | .Array .. => True
  | .Object _ _ _ key _ _ _ => key ≠ none

/-- The frames, innermost first, hold the values `V` and entries `E` atop `V0` and `E0`. -/
def TPile (V0 : List value.Value) (E0 : List Entry) :
    List value.decode.Building → List value.Value → List Entry → Prop
  | [], V, E => V = V0 ∧ E = E0
  | F :: rest, V, E => ∃ V' E' Vf Ef, TPile V0 E0 rest V' E' ∧ V = V' ++ Vf ∧ E = E' ++ Ef ∧
      TCore V'.length E'.length F Vf Ef ∧ ∀ g ∈ rest.head?, TWait g

theorem toList_rev {fr : Frames} {F : value.decode.Building} {rest : List value.decode.Building}
    (h : stack.toList fr = (F :: rest).reverse) : stack.toList fr = rest.reverse ++ [F] := by
  rw [h]; simp

theorem ins_length {key : List Std.U8} {C C' : List Entry} {e : Entry} (h : Ins key C e C') :
    C'.length = C.length + 1 := by
  obtain ⟨A, B, rfl, -, -, rfl⟩ := h
  simp; omega

/-- A value goes to the innermost frame, which waits for it. -/
theorem attach_step_total {p : Parser} {sc P} (hst : p.store = .Text sc P) {frames : Frames}
    (hinv : stack.Inv frames) {F : value.decode.Building} {rest : List value.decode.Building}
    (hl : stack.toList frames = (F :: rest).reverse) {V0 E0}
    (hpile : TPile V0 E0 (F :: rest) P.values.val P.entries.val)
    (hcap : P.values.val.length + P.entries.val.length + 1 ≤ Usize.max) (hw : TWait F)
    (item : value.Value) :
    ∃ frames' P' F', value.decode.attach frames p item = ok (.Ok (), frames', { p with store := .Text sc P' }) ∧
      stack.Inv frames' ∧ frames'.depth = frames.depth ∧ stack.toList frames' = (F' :: rest).reverse ∧
      keyOf F' = none ∧ TPile V0 E0 (F' :: rest) P'.values.val P'.entries.val ∧
      P'.values.val.length + P'.entries.val.length ≤ P.values.val.length + P.entries.val.length + 1 := by
  obtain ⟨V', E', Vf, Ef, hrest, hV, hE, hcore, hwait⟩ := hpile
  have hl' := toList_rev hl
  have hlast : (stack.toList frames).getLast? = some F := by rw [hl']; simp
  have hok : AttachOK P F := by
    cases F with
    | Array f st => show P.values.val.length + 1 ≤ Usize.max; omega
    | Object b1 skips b3 key slot st large =>
      obtain ⟨hst', -, -, hs, hf, hlg, hkey⟩ := hcore
      have hk : key ≠ none := hw
      obtain ⟨k, rfl⟩ := Option.ne_none_iff_exists'.mp hk
      obtain ⟨hk1, hk2, hk3⟩ := hkey k rfl
      have hdrop : P.entries.val.drop st.val = Ef := by rw [hE, hst']; simp
      refine ⟨k, rfl, hk1, by rw [hE, hst']; simp, by omega, fun hn => ?_, fun m hm => ?_⟩
      · rw [hdrop]; exact ⟨hs, hf, (hk2 hn).1, (hk2 hn).2⟩
      · exact ⟨hk3 m hm, (hlg m hm).2.2⟩
  obtain ⟨frames', P', ha, hinv', hdep⟩ := fb_attach hst hinv hlast item hok
  obtain ⟨P'', hto, hq⟩ := attach_eq hst ha
  have hPP : P'' = P' := by
    have h1 : (read.Store.Text sc P' : read.Store) = .Text sc P'' := congrArg Parser.store hq
    cases h1; rfl
  subst hPP
  obtain ⟨-, -, hm⟩ := attach_to_sound hinv hl' hto
  cases F with
  | Array f st =>
    obtain ⟨hl2, hv2, he2⟩ := hm
    refine ⟨frames', P'', .Array f st, ha, hinv', hdep, by rw [hl2]; simp, rfl, ?_, ?_⟩
    · refine ⟨V', E', Vf ++ [item], Ef, hrest, by rw [hv2, hV]; simp, by rw [he2, hE], hcore, hwait⟩
    · rw [hv2, he2]; simp; omega
  | Object b1 skips b3 key slot st large =>
    obtain ⟨k, large1, hkey, hins, hl2⟩ := hm
    subst hkey
    obtain ⟨hst', hsk, hvf, hs, hf, hlg, hkc⟩ := hcore
    obtain ⟨hk1, hk2, hk3⟩ := hkc k rfl
    refine ⟨frames', P'', .Object b1 skips b3 none slot st large1, ha, hinv', hdep, by rw [hl2]; simp,
      rfl, ?_⟩
    cases large with
    | none =>
      obtain ⟨hab, hsl⟩ := hk2 rfl
      obtain ⟨hvals, hcase⟩ := pools_insert_small (E0 := E') (R := Ef) hE hst' hs hf hab hsl hk1 hins
      rcases hcase with ⟨rfl, R', he', hi⟩ | ⟨m, rfl, he', hi⟩
      · refine ⟨⟨V', E', Vf, R', hrest, by rw [hvals, hV], he',
          ⟨hst', hsk, hvf, ins_sorted hs hi, ins_fit hf hk1 hi, (fun m hm => by cases hm),
            fun k' hk' => by cases hk'⟩, hwait⟩, ?_⟩
        rw [hvals, he', hV, hE]; simp; have := ins_length hi; omega
      · refine ⟨⟨V', E', Vf, [], hrest, by rw [hvals, hV], by rw [he']; simp,
          ⟨hst', hsk, hvf, List.Pairwise.nil, (fun _ h => by cases h),
            (fun m' hm' => by cases hm'; exact ⟨rfl, ins_sorted hs hi, ins_fit hf hk1 hi⟩),
            fun k' hk' => by cases hk'⟩, hwait⟩, ?_⟩
        rw [hvals, he', hV, hE]; simp; omega
    | some m =>
      obtain ⟨hEf, hms, hmf⟩ := hlg m rfl
      obtain ⟨hp', m', rfl, hi⟩ := pools_insert_large hms hmf hk1 hins
      subst hp'
      refine ⟨⟨V', E', Vf, Ef, hrest, hV, hE,
        ⟨hst', hsk, hvf, hs, hf, (fun m2 hm2 => by cases hm2; exact ⟨hEf, ins_sorted hms hi,
          ins_fit hmf hk1 hi⟩), fun k' hk' => by cases hk'⟩, hwait⟩, by omega⟩

/-- The innermost frame, an array, closes: its values leave the pools. -/
theorem close_arr_total {p : Parser} {sc P} (hst : p.store = .Text sc P) {f : Bool} {st : Std.Usize}
    {rest : List value.decode.Building} {V0 E0}
    (hpile : TPile V0 E0 (.Array f st :: rest) P.values.val P.entries.val) (outer : Bool) :
    ∃ v P', value.decode.close_array p st outer = ok (.Ok v, { p with store := .Text sc P' }) ∧
      TPile V0 E0 rest P'.values.val P'.entries.val ∧
      P'.values.val.length + P'.entries.val.length ≤ P.values.val.length + P.entries.val.length := by
  obtain ⟨V', E', Vf, Ef, hrest, hV, hE, ⟨hst', hEf⟩, -⟩ := hpile
  obtain ⟨v, P', hc⟩ := close_array_complete (outer := outer) hst (start := st)
    (by rw [hV, hst']; simp)
  obtain ⟨P'', hin, hq⟩ := close_array_eq hst hc
  have hPP : P'' = P' := by
    have h1 : (read.Store.Text sc P' : read.Store) = .Text sc P'' := congrArg Parser.store hq
    cases h1; rfl
  subst hPP
  obtain ⟨he2, hv2, -⟩ := close_array_sound (V0 := V') (xs := Vf) hV hst' hin
  refine ⟨v, P'', hc, ?_, ?_⟩
  · rw [hv2, he2, hE, hEf]; simpa using hrest
  · rw [hv2, he2, hV]; simp

/-- The innermost frame, an object, closes: its entries leave the pools. -/
theorem close_obj_total {p : Parser} {sc P} (hst : p.store = .Text sc P) {b1 skips b3 : Bool}
    {key : Option String} {slot st : Std.Usize} {large : Option (map.Map String value.Value)}
    {rest : List value.decode.Building} {V0 E0}
    (hpile : TPile V0 E0 (.Object b1 skips b3 key slot st large :: rest) P.values.val P.entries.val)
    (outer : Bool) :
    ∃ v P', value.decode.close_object p st large outer = ok (.Ok v, { p with store := .Text sc P' }) ∧
      TPile V0 E0 rest P'.values.val P'.entries.val ∧
      P'.values.val.length + P'.entries.val.length ≤ P.values.val.length + P.entries.val.length := by
  obtain ⟨V', E', Vf, Ef, hrest, hV, hE, ⟨hst', -, hvf, hs, hf, hlg, -⟩, -⟩ := hpile
  have hdrop : P.entries.val.drop st.val = Ef := by rw [hE, hst']; simp
  obtain ⟨v, P', hc⟩ := close_object_complete (outer := outer) hst (start := st) (large := large)
    (fun _ => ⟨by rw [hE, hst']; simp, by rw [hdrop]; exact hs, by rw [hdrop]; exact hf⟩)
  obtain ⟨P'', hin, hq⟩ := close_object_eq hst hc
  have hPP : P'' = P' := by
    have h1 : (read.Store.Text sc P' : read.Store) = .Text sc P'' := congrArg Parser.store hq
    cases h1; rfl
  subst hPP
  refine ⟨v, P'', hc, ?_⟩
  cases large with
  | none =>
    obtain ⟨hv2, he2, -⟩ := close_object_small (E0 := E') (C := Ef) hE hst' hf hin
    refine ⟨?_, ?_⟩
    · rw [hv2, he2, hV, hvf]; simpa using hrest
    · rw [hv2, he2, hE]; simp
  | some m =>
    obtain ⟨hp2, -⟩ := close_object_large hin
    subst hp2
    obtain ⟨hEf, -⟩ := hlg m rfl
    refine ⟨?_, le_refl _⟩
    rw [hV, hE, hvf, hEf]; simpa using hrest

end json.read
