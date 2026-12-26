/-
The field lines: `Cursor::headers` reads them as `Spec.Head.fieldLines` does, and keeps each as a
`Field` whose offsets mark its name and value in the buffer, in order.
-/
import Http1.Proofs.Head.Field
open Aeneas Aeneas.Std Result
open Http1.Head

namespace http1.HeadProof

/-! ## The fuel of `fieldLinesFuel` -/

theorem dropWhile_length (p : Nat → Bool) (l : List Nat) : (l.dropWhile p).length ≤ l.length := by
  have := List.dropWhile_suffix p (l := l)
  exact this.length_le

theorem fieldLine_length {l t : List Nat} {f : List Nat × List Nat}
    (h : fieldLine l = .ok (f, t)) : t.length < l.length := by
  unfold fieldLine at h
  have h1 := dropWhile_length isTchar l
  split at h
  · simp at h
  · rename_i b r hbr
    have h2 : (b :: r).length ≤ l.length := hbr ▸ h1
    split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i c s hcs
        have h3 := dropWhile_length isWs r
        rw [hcs] at h3
        simp at h2 h3
        split at h
        · split at h
          · rename_i t' heq
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            have := eol_length heq
            have h4 := dropWhile_length isValueByte (c :: s)
            simp at h4
            omega
          · simp at h
        · split at h
          · split at h
            · rename_i t' heq
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              have := eol_length heq
              simp at this
              omega
            · simp at h
          · simp at h

theorem fuel_eq (n : Nat) : ∀ (m : Nat) (acc : List (List Nat × List Nat)) (l : List Nat),
    l.length ≤ n → l.length ≤ m → fieldLinesFuel n acc l = fieldLinesFuel m acc l := by
  induction n with
  | zero =>
    intro m acc l hn _
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    cases m <;> rfl
  | succ n ih =>
    intro m acc l hn hm
    cases m with
    | zero =>
      have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; rfl
    | succ m =>
      cases l with
      | nil => rfl
      | cons b r =>
        simp only [fieldLinesFuel]
        split
        · rfl
        · split
          · rfl
          · split
            · split
              · rename_i f t heq
                have := fieldLine_length heq
                simp at this hn hm
                split
                · rfl
                · exact ih m _ t (by omega) (by omega)
              · rfl
            · rfl

/-! ## Fields -/

@[step] theorem head_bytes_max_spec : head.HEAD_BYTES_MAX ⦃ x => x.val = 65536 ⦄ := by
  unfold head.HEAD_BYTES_MAX
  step*

/-- `offset`: an offset within `HEAD_BYTES_MAX` as a `u32`. -/
@[step] theorem offset_spec (a : Std.Usize) (h : a.val ≤ 65536) :
    head.offset a ⦃ x => x.val = a.val ⦄ := by
  unfold head.offset
  step as ⟨m, hm⟩
  step
  step as ⟨r, h1, h2⟩
  have : a.val ≤ U32.max := by simp [U32.max, U32.numBits]; omega
  obtain ⟨x, rfl, hx⟩ := h1 this
  simp [core.result.Result.unwrap_or, hx, WP.spec_ok]

@[step] theorem field_new_spec (n v : core.ops.range.Range Std.Usize) (h : v.end.val ≤ 65536)
    (h1 : n.start.val ≤ n.end.val) (h2 : n.end.val ≤ v.start.val) (h3 : v.start.val ≤ v.end.val) :
    head.Field.new n v ⦃ f => f.name_start.val = n.start.val ∧ f.name_end.val = n.end.val ∧
      f.value_start.val = v.start.val ∧ f.value_end.val = v.end.val ⦄ := by
  unfold head.Field.new
  step*

/-- The name and the value a `Field` marks in `s`. -/
def fieldAt (s : Slice Std.U8) (f : head.Field) : List Nat × List Nat :=
  (seg s f.name_start.val f.name_end.val, seg s f.value_start.val f.value_end.val)

/-- Fields in order from `lo`: each name before its value, each field before the next, all
before `hi`. -/
def ChainTo : Nat → List head.Field → Nat → Prop
  | lo, [], hi => lo ≤ hi
  | lo, f :: fs, hi => lo ≤ f.name_start.val ∧ f.name_start.val ≤ f.name_end.val ∧
      f.name_end.val ≤ f.value_start.val ∧ f.value_start.val ≤ f.value_end.val ∧
      ChainTo f.value_end.val fs hi

theorem chainTo_snoc (lo : Nat) (fs : List head.Field) (hi : Nat) (f : head.Field) (hi' : Nat)
    (h : ChainTo lo fs hi) (h0 : hi ≤ f.name_start.val) (h1 : f.name_start.val ≤ f.name_end.val)
    (h2 : f.name_end.val ≤ f.value_start.val) (h3 : f.value_start.val ≤ f.value_end.val)
    (h4 : f.value_end.val ≤ hi') : ChainTo lo (fs ++ [f]) hi' := by
  induction fs generalizing lo with
  | nil => simp only [ChainTo] at h ⊢; exact ⟨by omega, h1, h2, h3, h4⟩
  | cons g gs ih =>
    simp only [ChainTo, List.cons_append] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ih _ h.2.2.2.2⟩

theorem chainTo_mono {lo : Nat} {fs : List head.Field} {hi hi' : Nat} (h : ChainTo lo fs hi)
    (hle : hi ≤ hi') : ChainTo lo fs hi' := by
  induction fs generalizing lo with
  | nil => simp only [ChainTo] at h ⊢; omega
  | cons g gs ih =>
    simp only [ChainTo] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ih h.2.2.2.2⟩

theorem take_set_succ {α : Type} (l : List α) (n : Nat) (x : α) (h : n < l.length) :
    (l.set n x).take (n + 1) = l.take n ++ [x] := by
  rw [List.take_add_one, List.take_set_of_le (le_refl _)]
  simp [List.getElem?_set_self h]

theorem set_opt_some {α : Type} (l : List α) (i : Nat) (x : α) :
    List.set_opt l i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp [List.set_opt]
  | cons h t ih =>
    cases i with
    | zero => simp [List.set_opt]
    | succ i => simp [List.set_opt, ih]

/-! ## The loop over the field lines -/

/-- The fields kept so far, as the specification's list. -/
def kept (s : Slice Std.U8) (fields : Array head.Field 100#usize) (count : Nat) :
    List (List Nat × List Nat) :=
  (fields.val.take count).map (fieldAt s)

/-- What `headers` gives, against the specification's field lines `F`. -/
def LinesOut (s : Slice Std.U8)
    (out : core.result.Result Std.Usize head.Stop × head.Cursor × Array head.Field 100#usize)
    (F : Read (List (List Nat × List Nat))) : Prop :=
  match out.1, F with
  | .Ok n, .ok (fs, t) => n.val ≤ 100 ∧ kept s out.2.2 n.val = fs ∧
      ChainTo 0 (out.2.2.val.take n.val) out.2.1.at.val ∧ out.2.1.bytes = s ∧
      out.2.1.at.val ≤ s.length ∧ rest out.2.1 = t
  | .Err st, .error st' => st = stopOf st'
  | _, _ => False

/-- What the loop keeps: the same buffer, the fields read so far in order, and the same field
lines left to read. -/
def LinesInv (s : Slice Std.U8) (G : Read (List (List Nat × List Nat)))
    (p : Slice Std.U8 × Std.Usize × Array head.Field 100#usize × Std.Usize) : Prop :=
  p.1 = s ∧ p.2.1.val ≤ s.length ∧ p.2.2.2.val ≤ 100 ∧
    ChainTo 0 (p.2.2.1.val.take p.2.2.2.val) p.2.1.val ∧
    G = fieldLinesFuel (vals (s.val.drop p.2.1.val)).length (kept s p.2.2.1 p.2.2.2.val)
      (vals (s.val.drop p.2.1.val))

theorem headers_max_eq : head.HEADERS_MAX = 100#usize := by unfold head.HEADERS_MAX; rfl

theorem headers_loop_spec (s : Slice Std.U8) (hs : s.length ≤ 65536) (i : Std.Usize)
    (fields : Array head.Field 100#usize) (count : Std.Usize)
    (G : Read (List (List Nat × List Nat))) (h : LinesInv s G (s, i, fields, count)) :
    head.Cursor.headers_loop s i fields count ⦃ out => LinesOut s out G ⦄ := by
  unfold head.Cursor.headers_loop
  apply loop.spec_decr_nat
    (fun (p : Slice Std.U8 × Std.Usize × Array head.Field 100#usize × Std.Usize) =>
      s.length - p.2.1.val) (LinesInv s G)
  · rintro ⟨s', i, fields, count⟩ ⟨rfl, hi, hc, hch, hG⟩
    simp only at hi hc hch hG
    unfold head.Cursor.headers_loop.body
    cases hb : s'.val[i.val]? with
    | none =>
      step with next_none ⟨s', i⟩ hb as ⟨r, d, hr, h1⟩
      subst hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual_eq, WP.spec_ok]
      rw [hG, drop_nil hb]
      simp [LinesOut, fieldLinesFuel, stopOf]
    | some b =>
      step with next_some ⟨s', i⟩ b hb as ⟨r, d, hr, h1, h2⟩
      subst hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      have hl := le_of_get (c := ⟨s', i⟩) hb
      simp only at hl
      have hd : Ok d := by show d.at.val ≤ d.bytes.length; rw [h1, h2]; simp [Slice.length]; omega
      have hrd : vals (s'.val.drop (i.val + 1)) = rest d := by simp [rest, h1, h2]
      rw [hG, drop_cons hb, hrd]
      simp only [List.length_cons, fieldLinesFuel]
      have hb256 : b.val < 256 := by scalar_tac
      split
      · simp only [u8_mk_val, BitVec.toNat_ofNat]
        simp only [show (13 % 2 ^ UScalarTy.U8.numBits = 13) from rfl, ↓reduceIte]
        step with expect_spec d 10#u8 head.HeadError.Header .header rfl as ⟨r1, d1, h3⟩
        cases r1 with
        | Ok u =>
          obtain ⟨hF, hb1, hd1⟩ := agrees_ok h3
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
          rw [hF]
          have hlt := expect_length hF
          rw [rest_length hd1, rest_length hd, hb1] at hlt
          have hd1' := ok_of hd1 (c := ⟨s', i⟩) (by rw [hb1, h1])
          simp only [Slice.length] at hlt hd1'
          simp only [LinesOut]
          exact ⟨hc, by trivial, chainTo_mono hch (by omega), by rw [hb1, h1],
            by simpa [Slice.length] using hd1', by trivial⟩
        | Err st =>
          obtain ⟨s'', hF, hs'⟩ := agrees_err h3
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual_eq, WP.spec_ok]
          rw [hF]
          simp [LinesOut, hs']
      · simp only [u8_mk_val, BitVec.toNat_ofNat]
        simp only [show (10 % 2 ^ UScalarTy.U8.numBits = 10) from rfl, ↓reduceIte]
        simp only [WP.spec_ok, LinesOut]
        have hd' := ok_of hd (c := ⟨s', i⟩) h1
        exact ⟨hc, by trivial, chainTo_mono hch (by omega), by rw [h1],
          by simpa [Slice.length] using hd', by trivial⟩
      · rename_i h13 h10
        have a13 := ne_val h13 (by omega)
        have a10 := ne_val h10 (by omega)
        simp only [a13, a10, ↓reduceIte]
        step with is_token_byte_spec as ⟨tb, htb⟩
        split
        · rename_i htt
          have ht : isTchar b.val = true := by rw [← htb]; exact htt
          simp only [ht, ↓reduceIte]
          step as ⟨i1, hi1⟩
          have hi1' : i1.val = i.val := by rw [hi1, h2]; simp
          have hb' : d.bytes.val[i1.val]? = some b := by rw [hi1', h1]; exact hb
          step with header_spec d i1 hd (by omega) b hb' ht as ⟨r1, d1, h3, h4⟩
          have hL : vals (d.bytes.val.drop i1.val) = b.val :: rest d := by
            rw [hi1', h1, drop_cons hb, hrd]
          rw [hL] at h3
          cases r1 with
          | Err st =>
            obtain ⟨s'', hF, hs'⟩ := agrees_err h3
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual_eq,
              WP.spec_ok]
            rw [hF]
            simp [LinesOut, hs']
          | Ok x =>
            obtain ⟨nm, vl⟩ := x
            obtain ⟨hF, hb1, hd1⟩ := agrees_ok h3
            simp only [Ranges] at h4
            obtain ⟨r0, r1, r2, r3, r4⟩ := h4
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
            rw [hF]
            simp only
            have hf100 : fields.val.length = 100 := fields.property
            have hlen : (fields.val.take count.val).length = count.val := by
              rw [List.length_take, hf100]; omega
            have hkl : (kept s' fields count.val).length = count.val := by
              simp only [kept, List.length_map, hlen]
            rw [headers_max_eq]
            have hmas : massert ((count = 100#usize) || (count < 100#usize)) = ok () := by
              apply (massert_ok _).mpr
              simp only [Bool.or_eq_true, decide_eq_true_eq]
              by_cases e : count = 100#usize
              · exact Or.inl e
              · right
                have : count.val ≠ 100 := fun h => e (UScalar.eq_of_val_eq (by simpa using h))
                rw [UScalar.lt_equiv]; simp; omega
            rw [hmas]
            simp only [bind_ok]
            have hlt := fieldLine_length hF
            have hlt0 := hlt
            rw [List.length_cons, rest_length hd1, rest_length hd, hb1] at hlt
            have hd1' := ok_of hd1 (c := ⟨s', i⟩) (by rw [hb1, h1])
            simp only [Slice.length] at hlt hd1'
            split
            · rename_i e
              have : count.val = 100 := by rw [e]; simp
              have hk100 : (kept s' fields count.val).length = headersMax := by rw [hkl, this]; rfl
              simp [hk100, WP.spec_ok, LinesOut, stopOf, errOf]
            · rename_i e
              have hc100 : count.val < 100 := by
                have : count.val ≠ 100 := fun h => e (UScalar.eq_of_val_eq (by simpa using h))
                omega
              have hkl' : ¬ (kept s' fields count.val).length = headersMax := by
                rw [hkl]; simp [headersMax]; omega
              simp only [hkl', ↓reduceIte]
              step with Array.to_slice_mut_spec as ⟨s1, back, hs1, hback⟩
              unfold core.slice.Slice.get_mut
              simp only [core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get_mut,
                bind_ok]
              have hget : s1[count]? = some (fields.val[count.val]'(by omega)) := by
                simp [hs1, List.getElem?_eq_getElem (show count.val < fields.val.length by omega)]
              rw [hget]
              have hs65 := hs; simp only [Slice.length] at hs65
              step with field_new_spec nm vl (by omega) r1 r2 r3 as ⟨slot, f1, f2, f3, f4⟩
              step as ⟨count1, hcount1⟩
              have hval : (back (s1.set_opt count (some slot))).val =
                  fields.val.set count.val slot := by
                rw [hback, Array.from_slice_val _ _ (by simp [Slice.set_opt_val_eq, hs1, hf100])]
                simp [Slice.set_opt_val_eq, hs1, set_opt_some]
              have htake : (back (s1.set_opt count (some slot))).val.take count1.val =
                  fields.val.take count.val ++ [slot] := by
                rw [hval, hcount1]; exact take_set_succ _ _ _ (by omega)
              have hgt : i.val < d1.at.val := by
                have := hlt; rw [h1, h2] at this; omega
              simp only [WP.spec_ok, LinesInv]
              refine ⟨⟨by rw [hb1, h1], by simpa [Slice.length] using hd1', by omega, ?_, ?_⟩,
                by simp only [Slice.length]; omega⟩
              · rw [htake]
                exact chainTo_snoc 0 _ i.val slot d1.at.val hch (by omega) (by omega) (by omega)
                  (by omega) (by omega)
              · have hslot : fieldAt s' slot = fieldSegs d.bytes (nm, vl) := by
                  simp [fieldAt, fieldSegs, f1, f2, f3, f4, h1]
                have hk : kept s' (back (s1.set_opt count (some slot))) count1.val =
                    kept s' fields count.val ++ [fieldSegs d.bytes (nm, vl)] := by
                  simp only [kept, htake, List.map_append, List.map_cons, List.map_nil, hslot]
                have hr1 : rest d1 = vals (s'.val.drop d1.at.val) := by simp [rest, hb1, h1]
                rw [hk, ← hr1]
                apply fuel_eq
                · simp only [List.length_cons] at hlt0; omega
                · exact le_refl _
        · rename_i htt
          have ht : isTchar b.val = false := by rw [← htb]; simpa using htt
          simp [ht, WP.spec_ok, LinesOut, stopOf, errOf]
  · exact h

end http1.HeadProof
