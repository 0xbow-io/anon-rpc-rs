/-
The steps of the `Value` decoder, one at a time: `start` reads a scalar or a container's
opening bracket (`start_sound`), `next_member` the next name and its colon
(`next_member_sound`), `attach_to` puts a value in the frame waiting for it
(`attach_to_sound`), and `close_array_in` and `close_object_in` build a container from the
pools (`close_array_sound`, `close_object_small`, `close_object_large`). A small object's slot
is the name's place among its sorted entries, and the name is absent from them (`slot_small`).
-/
module
public import Json.Proofs.MapOrder
public import Json.Proofs.Stack
public import Json.Proofs.Struct
public import Json.Proofs.Elements
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

theorem ident_word {p q : Parser} {s : Slice Std.U8} {word : Text} (fits : Fits p.src)
    (hs : s.val = word) (h : Parser.text_ident p s = ok (.Ok (), q)) :
    q = { p with pos := q.pos } ∧ Span p.src p.pos word q.pos := by
  unfold Parser.text_ident at h
  obtain ⟨res, hres, hsound⟩ := literal_sound (src := p.src) (i := p.pos) s fits hs
  rw [as_bytes_bind, hres, bind_ok] at h
  unfold Parser.scanned at h
  cases res with
  | Ok k =>
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    obtain ⟨t, hst, rfl⟩ := hsound k rfl
    exact ⟨rfl, hst⟩
  | Err e =>
    simp only at h
    obtain ⟨⟨e', p'⟩, -, h⟩ := bind_eq_ok h
    simp [Result.ok.injEq] at h

theorem number_value_sound {m : number.Num} {n : number.Number} {t : Text} (ht : NumberValue t m)
    (h : value.number_value m = ok n) : NumberOf m n := by
  unfold value.number_value at h
  cases m with
  | U64 u =>
    simp only [bind_ok, number.Number.Insts.CoreConvertFromNum.from, Result.ok.injEq] at h
    exact h.symm
  | I64 i =>
    simp only [bind_ok, number.Number.Insts.CoreConvertFromNum.from, Result.ok.injEq] at h
    have hi : i.val < 0 := by
      rcases ht with ⟨hp, -⟩ | ⟨u, -, hp, -, h0, -, hv⟩
      · cases hp
      · rw [hv]; omega
    refine ⟨hi, ?_⟩
    rw [← h]; simp only [show ¬ (0 ≤ i.val) from by omega, ite_false]
  | F64 f =>
    simp only [core.f64.F64.is_finite, bind_ok] at h
    obtain ⟨w, hm, h⟩ := bind_eq_ok h
    obtain ⟨_, hm, hw⟩ := bind_eq_ok hm
    have hfin : (!f.isNaN && !f.isInf) = true := by
      by_contra hn; simp [massert, hn] at hm
    have hw := ok_inj hw
    subst hw
    simp only [number.Number.Insts.CoreConvertFromNum.from, hfin, ite_true, Result.ok.injEq] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfin
    exact ⟨hfin.1, hfin.2, h.symm⟩

/-- What `start` read: a whole scalar and its value, or the space and bracket that open a container,
with the frame that builds it starting at the top of the pools. -/
def StartOut (p q : Parser) : value.decode.Start → Prop
  | .Scalar x => ∃ w v j, Span p.src p.pos (w ++ v) q.pos ∧ Ws w ∧ Den v j ∧ Denotes j x ∧
      ∀ n, Within n j
  | .Open fr => ∃ w b, Span p.src p.pos (w ++ [b]) q.pos ∧ Ws w ∧ ∃ sc P, p.store = .Text sc P ∧
      ((b = 0x5B#u8 ∧ fr = .Array true (alloc.vec.Vec.len P.values)) ∨
       (b = 0x7B#u8 ∧ fr = .Object true false false none 0#usize (alloc.vec.Vec.len P.entries) none))

theorem lit_step {p q : Parser} {w b r} {j : Std.Usize} {sl : Slice Std.U8} {word : Text} {x : value.Value}
    {jv : JVal} (fits : Fits p.src) (hp : p.Plain) (hs : Span p.src p.pos w j) (hw : Ws w)
    (hr : scan.rest p.src j = b :: r) (hsl : sl.val = word) (hd : Den (b :: word) jv) (hx : Denotes jv x)
    (hW : ∀ n, Within n jv)
    {fl0 fl : Slice (Std.Usize × F64)} {st}
    (h : (do
      let parser2 ← Parser.text_eat { p with pos := j }
      let s ← lift sl
      let (r, parser3) ← parser2.text_ident s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok (value.decode.Start.Scalar x), parser3, fl0)
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          value.decode.Start (core.convert.FromSame error.Error) residual
        ok (r1, parser3, fl0)) = ok (.Ok st, q, fl)) :
    q.src = p.src ∧ q.Plain ∧ q.poolsOf = p.poolsOf ∧ fl = fl0 ∧ StartOut p q st := by
  obtain ⟨k, hk, hs2, -⟩ := advance_one fits hr
  unfold Parser.text_eat at h
  rw [hk, bind_ok] at h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨r0, p3⟩, hid, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases r0 with
  | Err e => rw [branch_err, bind_ok] at h; simp [residual_error] at h
  | Ok u =>
    rw [branch_ok, bind_ok] at h
    have h := ok_inj h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨hq3, hsp3⟩ := ident_word (p := { p with pos := k }) fits hsl hid
    rw [hq3]
    refine ⟨rfl, hp, rfl, rfl, w, b :: word, jv, ?_, hw, hd, hx, hW⟩
    have := hs.trans (hs2.trans hsp3)
    simpa using this

theorem with_store_self {p : Parser} {sc P} (h : p.store = .Text sc P) :
    ({ p with store := .Text sc P } : Parser) = p := by
  cases p; simp only at h; subst h; rfl

theorem pool_lens_spec {p : Parser} {sc P} (h : p.store = .Text sc P) :
    value.decode.pool_lens p =
      ok (.Ok (alloc.vec.Vec.len P.entries, alloc.vec.Vec.len P.values), p) := by
  unfold value.decode.pool_lens read.Parser.pools
  simp only [h, bind_ok, uncurry_apply_pair]
  rw [with_store_self h]

theorem num_step {p q : Parser} {w} {j : Std.Usize} (fits : Fits p.src) (hp : p.Plain)
    (hs : Span p.src p.pos w j) (hw : Ws w) {fl0 fl : Slice (Std.Usize × F64)} {st} (hfl : fl0.val = [])
    (h : (do
      let «at» ← read.Parser.position { p with pos := j }
      let (r, parser2) ← read.Parser.text_number { p with pos := j }
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let o1 ← core.slice.Slice.first fl0
        let (parser3, floats1, read) ←
          match o1 with
          | none => ok (parser2, fl0, val)
          | some pr =>
            let (written, float) := pr
            if written = «at»
            then
              do
              let b ←
                match val with
                | number.Num.U64 _ => ok false
                | number.Num.I64 _ => ok false
                | number.Num.F64 _ => ok true
              massert b
              let o2 ←
                core.slice.Slice.get
                  (core.slice.index.SliceIndexRangeFromUsizeSlice (Std.Usize ×
                  F64)) fl0 { start := 1#usize }
              let floats2 ←
                core.option.Option.unwrap_or_default
                  (Shared0Slice.Insts.CoreDefaultDefault (Std.Usize × F64)) o2
              ok (parser2, floats2, number.Num.F64 float)
            else ok (parser2, fl0, val)
        let n ← value.number_value read
        ok (core.result.Result.Ok (value.decode.Start.Scalar
          (value.Value.Number n)), parser3, floats1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            value.decode.Start (core.convert.FromSame error.Error) residual
        ok (r1, parser2, fl0)) = ok (.Ok st, q, fl)) :
    q.src = p.src ∧ q.Plain ∧ q.poolsOf = p.poolsOf ∧ fl = fl0 ∧ StartOut p q st := by
  simp only [read.Parser.position, bind_ok] at h
  obtain ⟨⟨r0, p2⟩, hn, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases r0 with
  | Err e => rw [branch_err, bind_ok] at h; simp [residual_error] at h
  | Ok m =>
    rw [branch_ok, bind_ok] at h
    simp only [core.slice.Slice.first, hfl, List.head?_nil, bind_ok] at h
    obtain ⟨n, hnv, h⟩ := bind_eq_ok h
    have h := ok_inj h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨hq2, t, hsp, hnum⟩ := text_number_sound (p := { p with pos := j }) fits hn
    rw [hq2]
    refine ⟨rfl, hp, rfl, rfl, w, t, .num t, ?_, hw, .number hnum.number,
      .num hnum (number_value_sound hnum hnv), fun _ => .num⟩
    exact hs.trans hsp

theorem start_sound {p q : Parser} {fl0 fl : Slice (Std.Usize × F64)} {st} (hr : Ready p)
    (hfl : fl0.val = []) (h : value.decode.start p fl0 = ok (.Ok st, q, fl)) :
    q.src = p.src ∧ q.Plain ∧ q.poolsOf = p.poolsOf ∧ fl = fl0 ∧ StartOut p q st := by
  obtain ⟨fits, hv, hi, hp⟩ := hr
  obtain ⟨w, j, hpk, hs, hw, -⟩ := text_peek_spec (p := p) fits
  unfold value.decode.start at h
  simp only [hpk, bind_ok, uncurry_apply_pair] at h
  cases hr : scan.rest p.src j with
  | nil => rw [hr] at h; simp only [List.head?_nil] at h; obtain ⟨e, -, h⟩ := bind_eq_ok h; simp at h
  | cons b r =>
    rw [hr] at h
    simp only [List.head?_cons] at h
    split at h
    · exact lit_step (word := [117#u8, 108#u8, 108#u8]) fits hp hs hw hr rfl .null .null (fun _ => .null) h
    · exact lit_step (word := [114#u8, 117#u8, 101#u8]) fits hp hs hw hr rfl .tru .tru (fun _ => .tru) h
    · exact lit_step (word := [97#u8, 108#u8, 115#u8, 101#u8]) fits hp hs hw hr rfl .fls .fls (fun _ => .fls) h
    · exact num_step fits hp hs hw hfl h
    · -- A string.
      obtain ⟨⟨r0, p2⟩, hts, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases r0 with
      | Err e => rw [branch_err, bind_ok] at h; simp [residual_error] at h
      | Ok cow =>
        rw [branch_ok, bind_ok] at h
        obtain ⟨h1, h2, cs, d, hsp, hd, hcow, hval, hpools⟩ :=
          text_string_sound (p := { p with pos := j }) fits hv hp hr hts
        obtain ⟨s', hs', h⟩ := bind_eq_ok h
        have hx : utf8 s' = d := (into_owned_eq hval hs').trans hcow
        have h := ok_inj h
        simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨h1, h2, hpools, rfl, w, _, _, hs.trans hsp, hw, .string hd.chars, .str (hx ▸ hd), fun _ => .str⟩
    · -- An array opens.
      obtain ⟨⟨r0, p2⟩, hte, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases r0 with
      | Err e => rw [branch_err, bind_ok] at h; simp [residual_error] at h
      | Ok u =>
        rw [branch_ok, bind_ok] at h
        obtain ⟨hsp, -, hq2⟩ := text_enter_ok (p := { p with pos := j }) fits hr hte
        have hp' := hp
        obtain ⟨⟨sc, P, hst⟩, -⟩ := hp'
        have hst2 : p2.store = .Text sc P := by rw [hq2]; exact hst
        simp only at h
        rw [pool_lens_spec hst2, bind_ok] at h
        simp only [uncurry_apply_pair] at h
        rw [branch_ok, bind_ok] at h
        simp only at h
        have h := ok_inj h
        simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hq2]
        exact ⟨rfl, hp, rfl, rfl, w, _, hs.trans hsp, hw, sc, P, hst, .inl ⟨rfl, rfl⟩⟩
    · -- An object opens.
      obtain ⟨⟨r0, p2⟩, hte, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases r0 with
      | Err e => rw [branch_err, bind_ok] at h; simp [residual_error] at h
      | Ok u =>
        rw [branch_ok, bind_ok] at h
        obtain ⟨hsp, -, hq2⟩ := text_enter_ok (p := { p with pos := j }) fits hr hte
        have hp' := hp
        obtain ⟨⟨sc, P, hst⟩, hc, hstr, hsk⟩ := hp'
        simp only [read.Parser.take_skip, core.mem.replace, bind_ok] at h
        have hsk2 : p2.skip_key = .None := by rw [hq2]; exact hsk
        rw [hsk2] at h
        simp only [uncurry_apply_pair, bind_ok, read.SkipKey.is_none] at h
        have hq3 : ({ p2 with skip_key := read.SkipKey.None } : Parser) = p2 := by
          rw [← hsk2]
        rw [hq3] at h
        have hst2 : p2.store = .Text sc P := by rw [hq2]; exact hst
        try simp only at h
        rw [pool_lens_spec hst2, bind_ok] at h
        simp only [uncurry_apply_pair] at h
        rw [branch_ok, bind_ok] at h
        simp only at h
        have h := ok_inj h
        simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hq2]
        exact ⟨rfl, hp, rfl, rfl, w, _, hs.trans hsp, hw, sc, P, hst, .inr ⟨rfl, rfl⟩⟩
    · split at h
      · split at h
        · exact num_step fits hp hs hw hfl h
        · obtain ⟨e, -, h⟩ := bind_eq_ok h; simp at h
      · obtain ⟨e, -, h⟩ := bind_eq_ok h; simp at h

/-! ## The pools -/

/-- `C'` is `C` with the entry `e` at the place of the key `key`, which `C` lacks. -/
def Ins (key : List Std.U8) (C : List Entry) (e : Entry) (C' : List Entry) : Prop :=
  ∃ A B, C = A ++ B ∧ Below key A ∧ Above key B ∧ C' = A ++ e :: B

theorem region_get {T : Type} (v : alloc.vec.Vec T) (start : Std.Usize) (h : start.val ≤ v.val.length) :
    ∃ sl : Slice T, core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice T)
      (alloc.vec.Vec.deref v) { start } = ok (some sl) ∧ sl.val = v.val.drop start.val := by
  refine ⟨Slice.drop (alloc.vec.Vec.deref v) start, ?_, ?_⟩
  · simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice,
      core.slice.index.SliceIndexRangeFromUsizeSlice.get]
    rw [if_pos (by simpa [alloc.vec.Vec.deref, Slice.length] using h)]
  · simp [Slice.drop, alloc.vec.Vec.deref]

theorem massert_ok {p : Prop} [Decidable p] {u : Unit} (h : massert p = ok u) : p := by
  by_contra hn; simp [massert, hn] at h

theorem len_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.len v).val = v.val.length := by
  simp [alloc.vec.Vec.len]

theorem sub_ok_val {ty} {x y z : UScalar ty} (h : x - y = ok z) : z.val = x.val - y.val := by
  have e := UScalar.sub_equiv x y
  rw [h] at e
  have := e.2.1
  omega

theorem uadd_ok_val {ty} {x y z : UScalar ty} (h : x + y = ok z) : z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  rw [h] at e
  exact e.2.1

theorem split_off_val {T : Type} {v a b : alloc.vec.Vec T} {at_ : Std.Usize}
    (h : alloc.vec.Vec.split_off core.clone.CloneGlobal v at_ = ok (a, b)) :
    a.val = v.val.drop at_.val ∧ b.val = v.val.take at_.val := by
  unfold alloc.vec.Vec.split_off at h
  split at h
  · have h := ok_inj h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp, by simp⟩
  · simp at h

theorem ins_of_split {key : List Std.U8} {C : List Entry} {e : Entry} (hs : Sorted C) (ha : Absent key C) :
    Ins key C e (C.takeWhile (ltB key) ++ e :: C.dropWhile (ltB key)) := by
  obtain ⟨hA, hB⟩ := split_sorted hs ha
  exact ⟨_, _, takeWhile_append_drop C, hA, hB, rfl⟩

/-- `Pools.insert` into an object still on the pools: the entry goes in at its place, on the pools,
or, at `SMALL_MAX` entries, in the map the entries move to. -/
theorem pools_insert_small {pools pools' : value.decode.Pools} {start slot : Std.Usize}
    {large' : Option (map.Map String value.Value)} {key : String} {item : value.Value}
    {E0 R : List Entry} (he : pools.entries.val = E0 ++ R) (hst : start.val = E0.length)
    (hs : Sorted R) (hf : Fit R) (habs : Absent (utf8 key) R)
    (hslot : slot.val = (R.takeWhile (ltB (utf8 key))).length) (hk : (utf8 key).length ≤ Usize.max)
    (h : value.decode.Pools.insert pools (start, slot) none key item = ok (pools', large')) :
    pools'.values = pools.values ∧
      ((large' = none ∧ ∃ R', pools'.entries.val = E0 ++ R' ∧ Ins (utf8 key) R (key, item) R') ∨
       (∃ m, large' = some m ∧ pools'.entries.val = E0 ∧ Ins (utf8 key) R (key, item) (rfc8259.mapEntries m))) := by
  unfold value.decode.Pools.insert at h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  rw [if_pos (show core.option.Option.is_none (none : Option (map.Map String value.Value)) = true from rfl)] at h
  obtain ⟨⟨v, large1⟩, hb, h⟩ := bind_eq_ok h
  obtain ⟨i2, hi2, hb⟩ := bind_eq_ok hb
  have hi2v : i2.val = R.length := by
    rw [sub_ok_val hi2, len_val, he, hst]; simp
  split at hb
  · -- The object reaches `SMALL_MAX` entries: they move to a map, which takes the new one.
    obtain ⟨⟨v1, v2⟩, hso, hb⟩ := bind_eq_ok hb
    obtain ⟨hv1, hv2⟩ := split_off_val hso
    rw [he, hst] at hv1 hv2
    simp only [List.drop_left, List.take_left] at hv1 hv2
    obtain ⟨m, hm, hb⟩ := bind_eq_ok hb
    obtain ⟨-, hme⟩ := from_sorted_sound (by rw [hv1]; exact hf) hm
    rw [hv1] at hme
    have hb := ok_inj hb
    simp only [Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨rep, obj1⟩, hins, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    obtain ⟨_, hm2, h⟩ := bind_eq_ok h
    have hrep : rep = none := by
      have := massert_ok hm2; cases rep <;> simp_all [core.option.Option.is_none]
    subst hrep
    (obtain ⟨_, -, h⟩ := bind_eq_ok h)
    obtain ⟨A, B, hAB, hA, hB, hm'⟩ := map_insert_sound (by rw [hme]; exact hs) (by rw [hme]; exact hf) hk hins
    have h := ok_inj h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, .inr ⟨obj1, rfl, hv2, A, B, by rw [← hme, hAB], hA, hB, hm'⟩⟩
  · have hb := ok_inj hb
    simp only [Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only [uncurry_apply_pair] at h
    obtain ⟨sl, hsl, hslv⟩ := region_get pools.entries start (by rw [he, hst]; simp)
    rw [hsl, bind_ok] at h
    simp only [core.option.Option.unwrap_or_default, bind_ok] at h
    obtain ⟨_, hm2, h⟩ := bind_eq_ok h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    obtain ⟨v1, hia, h⟩ := bind_eq_ok h
    have h := ok_inj h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hval, -⟩ := insert_at_val hia
    refine ⟨rfl, .inl ⟨rfl, _, ?_, ins_of_split hs habs⟩⟩
    show v1.val = _
    rw [hval, uadd_ok_val hi3, he, hst, hslot, insertIdx_append_right]
    congr 1
    have := insertIdx_append_len (R.takeWhile (ltB (utf8 key))) (R.dropWhile (ltB (utf8 key))) (key, item)
    rw [← takeWhile_append_drop] at this
    exact this

/-- `Pools.insert` into an object already in a map: the map takes the entry at its place. -/
theorem pools_insert_large {pools pools' : value.decode.Pools} {start slot : Std.Usize}
    {m : map.Map String value.Value} {large' : Option (map.Map String value.Value)} {key : String}
    {item : value.Value} (hs : Sorted (rfc8259.mapEntries m)) (hf : Fit (rfc8259.mapEntries m))
    (hk : (utf8 key).length ≤ Usize.max)
    (h : value.decode.Pools.insert pools (start, slot) (some m) key item = ok (pools', large')) :
    pools' = pools ∧ ∃ m', large' = some m' ∧
      Ins (utf8 key) (rfc8259.mapEntries m) (key, item) (rfc8259.mapEntries m') := by
  unfold value.decode.Pools.insert at h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  have e : core.option.Option.is_none (some m) = false := rfl
  rw [e, if_neg Bool.false_ne_true, bind_ok] at h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨rep, obj1⟩, hins, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, hm2, h⟩ := bind_eq_ok h
  have hrep : rep = none := by
    have := massert_ok hm2; cases rep <;> simp_all [core.option.Option.is_none]
  subst hrep
  (obtain ⟨_, -, h⟩ := bind_eq_ok h)
  obtain ⟨A, B, hAB, hA, hB, hm'⟩ := map_insert_sound hs hf hk hins
  have h := ok_inj h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, obj1, rfl, A, B, hAB, hA, hB, hm'⟩

theorem takes_stack_start {o : Bool} {s l c : Std.Usize}
    (h : value.decode.takes_stack o s l c = ok true) : s = 0#usize := by
  unfold value.decode.takes_stack at h
  split at h
  · split at h
    · assumption
    · simp at h
  · simp at h

theorem vec_default_val {T : Type} {v : alloc.vec.Vec T}
    (h : (alloc.vec.Vec.Insts.CoreDefaultDefault T).default = ok v) : v.val = [] := by
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault, alloc.vec.Vec.Insts.CoreDefaultDefault.default] at h
  have h := ok_inj h
  subst h; simp

/-- Closing an array takes its elements off the top of the pools. -/
theorem close_array_sound {pools pools' : value.decode.Pools} {start : Std.Usize} {outermost : Bool}
    {x : value.Value} {V0 xs : List value.Value} (hv : pools.values.val = V0 ++ xs)
    (hst : start.val = V0.length)
    (h : value.decode.close_array_in pools start outermost = ok (x, pools')) :
    pools'.entries = pools.entries ∧ pools'.values.val = V0 ∧ ∃ v, x = .Array v ∧ v.val = xs := by
  unfold value.decode.close_array_in at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨len, -, h⟩ := bind_eq_ok h
  obtain ⟨cap, -, h⟩ := bind_eq_ok h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    have h0 := takes_stack_start hb
    subst h0
    have hV0 : V0 = [] := List.eq_nil_of_length_eq_zero (by rw [← hst]; simp)
    subst hV0
    rw [if_pos rfl] at h
    simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok, uncurry_apply_pair] at h
    have h := ok_inj h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, by simp, _, rfl, by simpa using hv⟩
  | false =>
    rw [if_neg Bool.false_ne_true] at h
    obtain ⟨⟨a, c⟩, hso, h⟩ := bind_eq_ok h
    obtain ⟨ha, hc⟩ := split_off_val hso
    rw [hv, hst] at ha hc
    simp only [List.drop_left, List.take_left] at ha hc
    simp only [uncurry_apply_pair] at h
    have h := ok_inj h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, hc, _, rfl, ha⟩

/-- Closing an object still on the pools makes the map of its entries, in their order. -/
theorem close_object_small {pools pools' : value.decode.Pools} {start : Std.Usize} {outermost : Bool}
    {x : value.Value} {E0 C : List Entry} (he : pools.entries.val = E0 ++ C)
    (hst : start.val = E0.length) (hf : Fit C)
    (h : value.decode.close_object_in pools start none outermost = ok (x, pools')) :
    pools'.values = pools.values ∧ pools'.entries.val = E0 ∧
      ∃ m, x = .Object m ∧ Sorted C ∧ rfc8259.mapEntries m = C := by
  unfold value.decode.close_object_in at h
  try simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨len, -, h⟩ := bind_eq_ok h
  obtain ⟨cap, -, h⟩ := bind_eq_ok h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    have h0 := takes_stack_start hb
    subst h0
    have hE0 : E0 = [] := List.eq_nil_of_length_eq_zero (by rw [← hst]; simp)
    subst hE0
    rw [if_pos rfl] at h
    simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok, uncurry_apply_pair] at h
    obtain ⟨m, hm, h⟩ := bind_eq_ok h
    have h := ok_inj h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hC : pools.entries.val = C := by simpa using he
    obtain ⟨hs, hme⟩ := from_sorted_sound (by rw [hC]; exact hf) hm
    rw [hC] at hs hme
    exact ⟨rfl, by simp, m, rfl, hs, hme⟩
  | false =>
    rw [if_neg Bool.false_ne_true] at h
    obtain ⟨⟨a, c⟩, hso, h⟩ := bind_eq_ok h
    obtain ⟨ha, hc⟩ := split_off_val hso
    rw [he, hst] at ha hc
    simp only [List.drop_left, List.take_left] at ha hc
    try simp only [uncurry_apply_pair] at h
    obtain ⟨m, hm, h⟩ := bind_eq_ok h
    have h := ok_inj h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hs, hme⟩ := from_sorted_sound (by rw [ha]; exact hf) hm
    rw [ha] at hs hme
    exact ⟨rfl, hc, m, rfl, hs, hme⟩

theorem close_object_large {pools pools' : value.decode.Pools} {start : Std.Usize} {outermost : Bool}
    {x : value.Value} {m : map.Map String value.Value}
    (h : value.decode.close_object_in pools start (some m) outermost = ok (x, pools')) :
    pools' = pools ∧ x = .Object m := by
  unfold value.decode.close_object_in at h
  have h := ok_inj h
  simp only [Prod.mk.injEq] at h
  exact ⟨h.2.symm, h.1.symm⟩

/-- An object still on the pools gives a key absent from its entries the key's place. -/
theorem slot_small {pools : value.decode.Pools} {start : Std.Usize} {key : Str} {o : Option Std.Usize}
    {E0 C : List Entry} (he : pools.entries.val = E0 ++ C) (hst : start.val = E0.length)
    (hs : Sorted C) (hf : Fit C)
    (h : value.decode.Pools.slot pools start none key = ok o) :
    ∀ i, o = some i → Absent key.val C ∧ i.val = (C.takeWhile (ltB key.val)).length := by
  unfold value.decode.Pools.slot at h
  try simp only at h
  obtain ⟨sl, hsl, hslv⟩ := region_get pools.entries start (by rw [he, hst]; simp)
  rw [hsl, bind_ok] at h
  simp only [core.option.Option.unwrap_or_default, bind_ok] at h
  rw [he, hst] at hslv
  simp only [List.drop_left] at hslv
  obtain ⟨r, hr, hrs⟩ := search_key_spec (s := sl) (key := key) (by rw [hslv]; exact hs)
    (by rw [hslv]; exact hf)
  rw [hr, bind_ok] at h
  intro i hi
  subst hi
  cases r with
  | Ok _ => simp [core.result.Result.err] at h
  | Err i' =>
    simp only [core.result.Result.err] at h
    have h := ok_inj h
    simp only [Option.some.injEq] at h
    subst h
    rw [hslv] at hrs
    exact hrs

theorem push_val {T : Type} {v w : alloc.vec.Vec T} {x : T} (h : alloc.vec.Vec.push v x = ok w) :
    w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · have h := ok_inj h; subst h; simp
  · simp at h

abbrev Frames := stack.Stack value.decode.Building 16#usize

/-- Attaching a value read inside the innermost container: an array's goes on the pools, and an
object's goes in at its key's place. -/
theorem attach_to_sound {frames frames' : Frames} {pools pools' : value.decode.Pools} {item : value.Value}
    {fs : List value.decode.Building} {top : value.decode.Building} (hinv : stack.Inv frames)
    (hl : stack.toList frames = fs ++ [top])
    (h : value.decode.attach_to frames pools item = ok (frames', pools')) :
    stack.Inv frames' ∧ frames'.depth = frames.depth ∧
    (match top with
     | .Array f st => stack.toList frames' = fs ++ [.Array f st] ∧
         pools'.values.val = pools.values.val ++ [item] ∧ pools'.entries = pools.entries
     | .Object b1 b2 b3 key slot st large => ∃ k large1, key = some k ∧
         value.decode.Pools.insert pools (st, slot) large k item = ok (pools', large1) ∧
         stack.toList frames' = fs ++ [.Object b1 b2 b3 none slot st large1]) := by
  obtain ⟨⟨o, back⟩, hlm, hspec⟩ := stack.spec_exists (stack.last_mut_spec frames hinv)
  obtain ⟨ho, hback⟩ := hspec
  rw [hl, List.getLast?_append_of_ne_nil _ (by simp)] at ho
  simp only [List.getLast?_singleton] at ho
  subst ho
  unfold value.decode.attach_to at h
  rw [hlm, bind_ok] at h
  try simp only [uncurry_apply_pair] at h
  have hdrop : (stack.toList frames).dropLast = fs := by rw [hl]; simp
  cases top with
  | Array f st =>
    try simp only at h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    have h := ok_inj h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨i1, i2, i3⟩ := hback (.Array f st)
    refine ⟨i1, i3, ?_, push_val hv, rfl⟩
    rw [i2, hdrop]; rfl
  | Object b1 b2 b3 key slot st large =>
    try simp only [core.option.Option.take, uncurry_apply_pair] at h
    obtain ⟨_, hm, h⟩ := bind_eq_ok h
    cases key with
    | none => simp [core.option.Option.is_some, massert] at hm
    | some k =>
      try simp only at h
      obtain ⟨⟨pools1, large1⟩, hins, h⟩ := bind_eq_ok h
      have h := ok_inj h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨i1, i2, i3⟩ := hback (.Object b1 b2 b3 none slot st large1)
      refine ⟨i1, i3, k, large1, rfl, hins, ?_⟩
      rw [i2, hdrop]; rfl

theorem end_array_store {p q : Parser} (fits : Fits p.src)
    (h : Parser.text_end_array p = ok (.Ok (), q)) : q.store = p.store := by
  unfold Parser.text_end_array at h
  obtain ⟨p1, hl, h⟩ := bind_eq_ok h
  obtain ⟨hsrc, -, hst, -⟩ := leave_eq hl
  obtain ⟨w, j, hpk, hs, hw, -⟩ := text_peek_spec (p := p1) (hsrc ▸ fits)
  simp only [hpk, bind_ok, uncurry_apply_pair] at h
  cases hr : scan.rest p1.src j with
  | nil => rw [hr] at h; exact absurd h err_ne
  | cons b r =>
    rw [hr] at h
    simp only [List.head?_cons] at h
    split at h
    · obtain ⟨k, hk, hs2, -⟩ := advance_one (hsrc ▸ fits) hr
      rw [hk, bind_ok, Result.ok.injEq] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact hst
    · obtain ⟨k, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨o1, p3⟩, -, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      rcases o1 with _ | c
      · exact absurd h err_ne
      · simp only at h
        split at h <;> exact absurd h err_ne
    · exact absurd h err_ne

theorem end_object_store {p q : Parser} (fits : Fits p.src)
    (h : Parser.text_end_object p = ok (.Ok (), q)) : q.store = p.store := by
  unfold Parser.text_end_object at h
  obtain ⟨p1, hl, h⟩ := bind_eq_ok h
  obtain ⟨hsrc, -, hst, -⟩ := leave_eq hl
  obtain ⟨w, j, hpk, hs, hw, -⟩ := text_peek_spec (p := p1) (hsrc ▸ fits)
  simp only [hpk, bind_ok, uncurry_apply_pair] at h
  cases hr : scan.rest p1.src j with
  | nil => rw [hr] at h; exact absurd h err_ne
  | cons b r =>
    rw [hr] at h
    simp only [List.head?_cons] at h
    split at h
    · obtain ⟨k, hk, hs2, -⟩ := advance_one (hsrc ▸ fits) hr
      rw [hk, bind_ok, Result.ok.injEq] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact hst
    · exact absurd h err_ne
    · exact absurd h err_ne

theorem pools_eq {p : Parser} {sc P} (h : p.store = .Text sc P) :
    read.Parser.pools p = ok (.Ok P, fun r => { p with store := .Text sc (match r with
      | .Ok p1 => p1
      | _ => P) }) := by
  unfold read.Parser.pools
  simp only [h]
  rfl

theorem attach_eq {frames frames' : Frames} {p q : Parser} {item : value.Value} {sc P} {u}
    (hst : p.store = .Text sc P) (h : value.decode.attach frames p item = ok (.Ok u, frames', q)) :
    ∃ P', value.decode.attach_to frames P item = ok (frames', P') ∧ q = { p with store := .Text sc P' } := by
  unfold value.decode.attach at h
  rw [pools_eq hst, bind_ok] at h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨f1, P1⟩, ha, h⟩ := bind_eq_ok h
  have h := ok_inj h
  simp only [Prod.mk.injEq] at h
  obtain ⟨-, rfl, rfl⟩ := h
  exact ⟨P1, ha, rfl⟩

theorem close_array_eq {p q : Parser} {start : Std.Usize} {o : Bool} {x : value.Value} {sc P}
    (hst : p.store = .Text sc P) (h : value.decode.close_array p start o = ok (.Ok x, q)) :
    ∃ P', value.decode.close_array_in P start o = ok (x, P') ∧ q = { p with store := .Text sc P' } := by
  unfold value.decode.close_array at h
  rw [pools_eq hst, bind_ok] at h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨v, P1⟩, ha, h⟩ := bind_eq_ok h
  have h := ok_inj h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨P1, ha, rfl⟩

theorem close_object_eq {p q : Parser} {start : Std.Usize} {large} {o : Bool} {x : value.Value} {sc P}
    (hst : p.store = .Text sc P) (h : value.decode.close_object p start large o = ok (.Ok x, q)) :
    ∃ P', value.decode.close_object_in P start large o = ok (x, P') ∧
      q = { p with store := .Text sc P' } := by
  unfold value.decode.close_object at h
  rw [pools_eq hst, bind_ok] at h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨v, P1⟩, ha, h⟩ := bind_eq_ok h
  have h := ok_inj h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨P1, ha, rfl⟩

theorem slot_of_eq {p q : Parser} {start : Std.Usize} {large} {key : Str} {o} {sc P}
    (hst : p.store = .Text sc P) (h : value.decode.slot_of p start large key = ok (.Ok o, q)) :
    value.decode.Pools.slot P start large key = ok o ∧ q = p := by
  unfold value.decode.slot_of at h
  rw [pools_eq hst, bind_ok] at h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨o1, ha, h⟩ := bind_eq_ok h
  have h := ok_inj h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨ha, with_store_self hst⟩

/-- With no key to pass over, `next_member` reads the space before the closing brace, or the next
name and its colon. -/
theorem next_member_sound {p q : Parser} {first first' skipped skipped' : Bool} {o}
    (fits : Fits p.src) (hv : utf8.Valid p.src.val) (hp : p.Plain)
    (h : value.decode.next_member p first .None skipped = ok (.Ok o, q, first', skipped')) :
    q.src = p.src ∧ q.Plain ∧ q.poolsOf = p.poolsOf ∧
      ((o = none ∧ first' = first ∧ ∃ w, Ws w ∧ Span p.src p.pos w q.pos) ∨
       (first' = false ∧ ∃ k sep cs d u, o = some k ∧ KeySep first sep ∧ Unescapes cs d ∧
          cowText k = d ∧ Ws u ∧ Span p.src p.pos ((sep ++ quoted cs) ++ (u ++ [0x3A#u8])) q.pos ∧
          ∀ t, k = .Borrowed t → utf8.Valid t.val)) := by
  unfold value.decode.next_member value.decode.next_member_loop at h
  rw [loop_unfold] at h
  obtain ⟨r, hb, h⟩ := bind_eq_ok h
  unfold value.decode.next_member_loop.body at hb
  obtain ⟨⟨r0, p1, f1⟩, hk, hb⟩ := bind_eq_ok hb
  try simp only [uncurry_apply_pair] at hb
  cases r0 with
  | Err e => rw [branch_err, bind_ok] at hb; simp [residual_error] at hb; subst hb; simp at h
  | Ok key =>
    rw [branch_ok, bind_ok] at hb
    obtain ⟨hsrc1, hpl1, hcase, hpools1, hval1⟩ := text_next_key_ok fits hv hp hk
    cases key with
    | none =>
      have hb := ok_inj hb
      subst hb
      simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rcases hcase with ⟨-, hf, hw⟩ | ⟨-, k, sep, cs, d, hk', -⟩
      · exact ⟨hsrc1, hpl1, hpools1, .inl ⟨rfl, hf, hw⟩⟩
      · cases hk'
    | some k =>
      simp only [read.SkipKey.is_none, bind_ok, ite_true] at hb
      obtain ⟨⟨r1, p2⟩, hc, hb⟩ := bind_eq_ok hb
      try simp only [uncurry_apply_pair] at hb
      cases r1 with
      | Err e => rw [branch_err, bind_ok] at hb; simp [residual_error] at hb; subst hb; simp at h
      | Ok u =>
        rw [branch_ok, bind_ok] at hb
        have hb := ok_inj hb
        subst hb
        obtain ⟨w, hsp, hw, hq2⟩ := text_colon_ok (hsrc1 ▸ fits) hc
        rw [hq2] at h
        simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        rcases hcase with ⟨hk', -⟩ | ⟨hf, k', sep, cs, d, hk', hsep, hd, hcow, hs⟩
        · cases hk'
        · have e : k' = k := (Option.some.inj hk').symm
          subst e
          refine ⟨hsrc1, hpl1, hpools1,
            .inr ⟨hf, k', sep, cs, d, w, rfl, hsep, hd, hcow, hw, ?_, fun t ht => hval1 k' t rfl ht⟩⟩
          rw [hsrc1] at hsp
          exact hs.trans hsp

end json.read
