/-
A field line: `Cursor::header` reads one as `Spec.Head.fieldLine` does, and gives the name and the
value as ranges of the buffer whose octets are the specification's name and value.
-/
import Http1.Proofs.Head.Status
open Aeneas Aeneas.Std Result
open Http1.Head

namespace http1.HeadProof

/-- The octets of `s` from `a` to `b`, as `bytes.get(a..b)` reads them for a range in `s`. -/
def seg (s : Slice Std.U8) (a b : Nat) : List Nat := vals ((s.val.drop a).take (b - a))

theorem trimEnd_snoc_pos (l : List Nat) (x : Nat) (h : isWs x = false) :
    trimEnd (l ++ [x]) = l ++ [x] := by
  simp [trimEnd, List.dropWhile_cons_of_neg, h]

theorem trimEnd_snoc_ws (l : List Nat) (x : Nat) (h : isWs x = true) :
    trimEnd (l ++ [x]) = trimEnd l := by
  simp [trimEnd, List.dropWhile_cons_of_pos, h]

theorem seg_succ {s : Slice Std.U8} {a b : Nat} {x : Std.U8} (hab : a ≤ b)
    (h : s.val[b]? = some x) : seg s a (b + 1) = seg s a b ++ [x.val] := by
  unfold seg
  have hd : (s.val.drop a)[b - a]? = some x := by
    rw [List.getElem?_drop]; rwa [Nat.add_sub_cancel' hab]
  rw [show b + 1 - a = (b - a) + 1 by omega, List.take_add_one, hd]
  simp [vals]

theorem seg_split (s : Slice Std.U8) {a b : Nat} (hab : a ≤ b) :
    vals (s.val.drop a) = seg s a b ++ vals (s.val.drop b) := by
  unfold seg vals
  rw [← List.map_append]
  congr 1
  conv => lhs; rw [← List.take_append_drop (b - a) (s.val.drop a)]
  rw [List.drop_drop, Nat.add_sub_cancel' hab]

/-- A run of octets of class `p` and what follows it, when that does not start with one. -/
theorem run_split (p : Nat → Bool) (P R : List Nat) (hP : ∀ x ∈ P, p x = true)
    (hR : ∀ y t, R = y :: t → p y = false) :
    (P ++ R).takeWhile p = P ∧ (P ++ R).dropWhile p = R := by
  rw [List.takeWhile_append_of_pos hP, List.dropWhile_append_of_pos hP]
  cases R with
  | nil => simp
  | cons y t => simp [List.takeWhile_cons_of_neg, hR y t rfl]

theorem ne_of_bne {b n : Std.U8} (h : (b != n) = true) : b.val ≠ n.val := by
  intro e; have := UScalar.eq_of_val_eq e; simp [this] at h

theorem eq_of_not_bne {b n : Std.U8} (h : ¬ (b != n) = true) : b = n := by
  simp at h; exact UScalar.eq_of_val_eq h

/-- What the loop over a field value keeps: the octets from `k` to `pos` are value octets, and
`ve` ends them without the white space at their end. -/
def ValueInv (s : Slice Std.U8) (k : Nat) (p : Std.Usize × Std.Usize) : Prop :=
  k < p.2.val ∧ p.2.val ≤ p.1.val ∧ p.1.val ≤ s.length ∧
    (∀ x ∈ seg s k p.1.val, isValueByte x = true) ∧ seg s k p.2.val = trimEnd (seg s k p.1.val)

theorem header_loop_spec (s : Slice Std.U8) (k : Std.Usize) (x : Std.U8)
    (hx : s.val[k.val]? = some x) (hv : isValueByte x.val = true) (hw : isWs x.val = false)
    (k1 : Std.Usize) (hk1 : k1.val = k.val + 1) :
    head.Cursor.header_loop s k1 k1 ⦃ p => k.val < p.2.val ∧ p.2.val ≤ p.1.val ∧
      p.1.val ≤ s.length ∧
      seg s k.val p.1.val = (vals (s.val.drop k.val)).takeWhile isValueByte ∧
      vals (s.val.drop p.1.val) = (vals (s.val.drop k.val)).dropWhile isValueByte ∧
      seg s k.val p.2.val = trimEnd ((vals (s.val.drop k.val)).takeWhile isValueByte) ⦄ := by
  have hlt : k.val < s.length := lt_of_get (c := ⟨s, k⟩) hx
  unfold head.Cursor.header_loop
  apply loop.spec_decr_nat (fun (p : Std.Usize × Std.Usize) => s.length - p.1.val)
    (ValueInv s k.val)
  · rintro ⟨pos, ve⟩ ⟨h0, h1, h2, h3, h4⟩
    simp only at h0 h1 h2 h3 h4
    unfold head.Cursor.header_loop.body
    have hsplit := seg_split s (a := k.val) (b := pos.val) (by omega)
    have hexit : ∀ (R : List Nat), vals (s.val.drop pos.val) = R →
        (∀ y t, R = y :: t → isValueByte y = false) →
        seg s k.val pos.val = (vals (s.val.drop k.val)).takeWhile isValueByte ∧
        vals (s.val.drop pos.val) = (vals (s.val.drop k.val)).dropWhile isValueByte := by
      intro R hR hn
      rw [hsplit, hR]
      obtain ⟨a, b⟩ := run_split isValueByte _ R h3 hn
      exact ⟨a.symm, b.symm⟩
    step with peek_spec as ⟨o, ho⟩
    cases hb : s.val[pos.val]? with
    | none =>
      rw [ho]; simp only [hb, WP.spec_ok]
      obtain ⟨a, b⟩ := hexit [] (drop_nil hb) (by simp)
      exact ⟨h0, h1, h2, a, b, by rw [h4, a]⟩
    | some b =>
      rw [ho]; simp only [hb]
      have hpl : pos.val < s.length := lt_of_get (c := ⟨s, pos⟩) hb
      step with is_value_byte_spec as ⟨t, ht⟩
      have hseg := seg_succ (s := s) (a := k.val) (b := pos.val) (by omega) hb
      split
      · rename_i htt
        have hvb : isValueByte b.val = true := by rw [← ht]; exact htt
        step as ⟨p1, hp1⟩
        have hall : ∀ y ∈ seg s k.val p1.val, isValueByte y = true := by
          rw [hp1, hseg]; intro y hy; simp at hy; rcases hy with hy | hy
          · exact h3 y hy
          · rw [hy]; exact hvb
        have hb256 : b.val < 256 := by scalar_tac
        split
        · rename_i h32
          split
          · rename_i h9
            have a32 := ne_of_bne h32
            have a9 := ne_of_bne h9
            rw [show (32#u8 : Std.U8).val = 32 from rfl] at a32
            rw [show (9#u8 : Std.U8).val = 9 from rfl] at a9
            have hnw : isWs b.val = false := by simp [isWs]; omega
            simp only [WP.spec_ok, ValueInv]
            refine ⟨⟨by omega, le_refl _, by omega, hall, ?_⟩, by omega⟩
            rw [hp1, hseg, trimEnd_snoc_pos _ _ hnw]
          · rename_i h9
            have : b.val = 9 := by rw [eq_of_not_bne h9]; rfl
            have hws : isWs b.val = true := by simp [isWs, this]
            simp only [WP.spec_ok, ValueInv]
            refine ⟨⟨h0, by omega, by omega, hall, ?_⟩, by omega⟩
            rw [hp1, hseg, trimEnd_snoc_ws _ _ hws, h4]
        · rename_i h32
          have : b.val = 32 := by rw [eq_of_not_bne h32]; rfl
          have hws : isWs b.val = true := by simp [isWs, this]
          simp only [WP.spec_ok, ValueInv]
          refine ⟨⟨h0, by omega, by omega, hall, ?_⟩, by omega⟩
          rw [hp1, hseg, trimEnd_snoc_ws _ _ hws, h4]
      · rename_i htt
        have hvb : isValueByte b.val = false := by rw [← ht]; simpa using htt
        simp only [WP.spec_ok]
        obtain ⟨a, b'⟩ := hexit _ (drop_cons hb) (by intro y t' e; simp at e; rw [← e.1]; exact hvb)
        exact ⟨h0, h1, h2, a, b', by rw [h4, a]⟩
  · simp only [ValueInv]
    refine ⟨by omega, le_refl _, by omega, ?_, ?_⟩
    · rw [hk1, seg_succ (le_refl _) hx]; simp [seg, vals, hv]
    · rw [hk1, seg_succ (le_refl _) hx]; simp only [seg, Nat.sub_self, List.take_zero]
      exact (trimEnd_snoc_pos [] _ hw).symm

/-! ## The field line -/

theorem take_of_split {p : Nat → Bool} {L A B : List Nat} (h : L = A ++ B)
    (hB : B = L.dropWhile p) : A = L.takeWhile p := by
  have := List.takeWhile_append_dropWhile (p := p) (l := L)
  rw [← hB] at this
  conv at this => rhs; rw [h]
  exact (List.append_cancel_right this).symm

theorem head_dropWhile {p : Nat → Bool} {l : List Nat} {y : Nat} {t : List Nat}
    (h : l.dropWhile p = y :: t) : p y = false := by
  have := List.head_dropWhile_not p (l := l) (by simp [h])
  simpa [h] using this

theorem expect_length {w : Nat} {e : Http1.Head.Error} {l t : List Nat}
    (h : expect w e l = .ok ((), t)) :
    t.length < l.length := by
  cases l with
  | nil => simp [expect] at h
  | cons b r => simp only [expect] at h; split at h <;> simp_all

theorem eol_length {e : Http1.Head.Error} {l t : List Nat} (h : eol e l = .ok ((), t)) :
    t.length < l.length := by
  cases l with
  | nil => simp [eol] at h
  | cons b r =>
    simp only [eol] at h
    split at h
    · have := expect_length h; simp; omega
    · split at h <;> simp_all

/-- The ranges `header` gives: the name from `start`, then the value, both before the cursor. -/
def Ranges (start : Nat)
    (out : core.result.Result ((core.ops.range.Range Std.Usize) × (core.ops.range.Range Std.Usize))
      head.Stop × head.Cursor) : Prop :=
  match out.1 with
  | .Ok (n, v) => n.start.val = start ∧ n.start.val ≤ n.end.val ∧ n.end.val ≤ v.start.val ∧
      v.start.val ≤ v.end.val ∧ v.end.val ≤ out.2.at.val
  | .Err _ => True

/-- The name and the value a pair of ranges marks in `s`. -/
def fieldSegs (s : Slice Std.U8)
    (p : (core.ops.range.Range Std.Usize) × (core.ops.range.Range Std.Usize)) :
    List Nat × List Nat :=
  (seg s p.1.start.val p.1.end.val, seg s p.2.start.val p.2.end.val)

theorem agrees_seg_ok {c d : head.Cursor} {t : List Nat}
    (x : (core.ops.range.Range Std.Usize) × (core.ops.range.Range Std.Usize))
    (a : List Nat × List Nat) (hb : d.bytes = c.bytes) (ha : fieldSegs c.bytes x = a)
    (hd : Ok d) (ht : rest d = t) :
    Agrees c (fieldSegs c.bytes) (.Ok x, d) (.ok (a, t)) := by
  simp only [Agrees, ha, true_and]
  exact ⟨hb, ok_of hd hb, ht⟩

theorem span_eq (c : head.Cursor) (a b : Std.Usize) (h1 : a.val ≤ b.val) (h2 : b.val ≤ c.at.val) :
    c.span a b = ok { start := a, «end» := b } := by
  unfold head.Cursor.span
  rw [(massert_ok _).mpr (by scalar_tac), (massert_ok _).mpr (by scalar_tac)]
  simp

/-- The line end after a value, and `header`'s result from it. -/
theorem line_tail (c e : head.Cursor) (start : Nat) (he : e.bytes = c.bytes) (heo : Ok e)
    (x : (core.ops.range.Range Std.Usize) × (core.ops.range.Range Std.Usize))
    (a : List Nat × List Nat) (ha : fieldSegs c.bytes x = a)
    (hx : x.1.start.val = start ∧ x.1.start.val ≤ x.1.end.val ∧ x.1.end.val ≤ x.2.start.val ∧
      x.2.start.val ≤ x.2.end.val ∧ x.2.end.val ≤ e.at.val) :
    (do
      let (r2, self4) ← e.newline head.HeadError.Header
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok x, self4)
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          ((core.ops.range.Range Std.Usize) × (core.ops.range.Range Std.Usize))
          (core.convert.FromSame head.Stop) residual
        ok (r3, self4)) ⦃ out => Agrees c (fieldSegs c.bytes) out
          (match eol .header (rest e) with
            | .ok ((), t) => .ok (a, t)
            | .error e => .error e) ∧ Ranges start out ⦄ := by
  step with newline_spec e head.HeadError.Header .header rfl as ⟨r2, d4, h4⟩
  cases r2 with
  | Ok u =>
    obtain ⟨hF, hb4, hd4⟩ := agrees_ok h4
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
    rw [hF]
    have hl := eol_length hF
    rw [rest_length hd4, rest_length heo, hb4] at hl
    obtain ⟨h0, h1, h2, h3, h5⟩ := hx
    refine ⟨agrees_seg_ok x a (by rw [hb4, he]) ha hd4 rfl, ?_⟩
    simp only [Ranges]
    have := heo; simp only [Ok, Slice.length] at this
    simp only [Slice.length] at hl
    exact ⟨h0, h1, h2, h3, by omega⟩
  | Err s =>
    obtain ⟨s', hF, hs⟩ := agrees_err h4
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual_eq, WP.spec_ok]
    rw [hF]; simp [Agrees, hs, Ranges]

theorem header_spec (c : head.Cursor) (start : Std.Usize) (hc : Ok c)
    (hs : start.val + 1 = c.at.val) (b0 : Std.U8) (hb0 : c.bytes.val[start.val]? = some b0)
    (ht0 : isTchar b0.val = true) :
    c.header start ⦃ out => Agrees c (fieldSegs c.bytes) out
      (fieldLine (vals (c.bytes.val.drop start.val))) ∧ Ranges start.val out ⦄ := by
  have hL0 : vals (c.bytes.val.drop start.val) = b0.val :: rest c := by
    rw [drop_cons hb0, hs]; rfl
  rw [hL0]
  unfold head.Cursor.header head.Cursor.skip_token
  step with skip_token_loop_spec c.bytes c.at hc as ⟨j, hj0, hj1, hj⟩
  rw [span_eq _ start j (by omega) (le_refl _)]
  simp only [bind_ok]
  have hname : seg c.bytes start.val j.val = (b0.val :: rest c).takeWhile isTchar := by
    apply take_of_split (B := vals (c.bytes.val.drop j.val))
    · rw [← hL0]; exact seg_split _ (by omega)
    · rw [hj, List.dropWhile_cons_of_pos ht0]; rfl
  have hdrop : (b0.val :: rest c).dropWhile isTchar = vals (c.bytes.val.drop j.val) := by
    rw [hj, List.dropWhile_cons_of_pos ht0]; rfl
  simp only [fieldLine, hdrop]
  have hd1 : Ok ⟨c.bytes, j⟩ := hj1
  cases hb1 : c.bytes.val[j.val]? with
  | none =>
    step with next_none ⟨c.bytes, j⟩ hb1 as ⟨r, d2, hr, h2⟩
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual_eq, WP.spec_ok]
    rw [drop_nil hb1]
    simp [Agrees, stopOf, Ranges]
  | some b1 =>
    step with next_some ⟨c.bytes, j⟩ b1 hb1 as ⟨r, d2, hr, h2, h3⟩
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [drop_cons hb1]
    simp only
    have hb256 : b1.val < 256 := by scalar_tac
    split
    · rename_i h58
      have a58 := ne_of_bne h58
      rw [show (58#u8 : Std.U8).val = 58 from rfl] at a58
      simp [a58, WP.spec_ok, Agrees, stopOf, errOf, Ranges]
    · rename_i h58
      have a58 : b1.val = 58 := by rw [eq_of_not_bne h58]; rfl
      rw [a58]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      have hlj := le_of_get (c := ⟨c.bytes, j⟩) hb1
      have hd2 : Ok d2 := by
        show d2.at.val ≤ d2.bytes.length; rw [h2, h3]; simp [Slice.length] at hlj ⊢; omega
      unfold head.Cursor.skip_ows
      step with skip_ows_loop_spec d2.bytes d2.at hd2 as ⟨k, hk0, hk1, hk⟩
      have hr3 : (vals (c.bytes.val.drop (j.val + 1))).dropWhile isWs =
          vals (d2.bytes.val.drop k.val) := by rw [hk]; simp [h2, h3]
      rw [hr3]
      have hname' : (b0.val :: rest c).takeWhile isTchar = seg c.bytes start.val j.val := hname.symm
      rw [hname']
      step with peek_spec as ⟨o, ho⟩
      cases hb2 : d2.bytes.val[k.val]? with
      | none =>
        rw [ho, hb2, drop_nil hb2]
        simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, residual_eq,
          WP.spec_ok, Agrees, stopOf, Ranges]
      | some c1 =>
        rw [ho, hb2, drop_cons hb2]
        simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        have hws : isWs c1.val = false := by
          have : (vals (c.bytes.val.drop (j.val + 1))).dropWhile isWs =
              c1.val :: vals (d2.bytes.val.drop (k.val + 1)) := by
            rw [hr3, drop_cons hb2]
          exact head_dropWhile this
        have hlk := le_of_get (c := ⟨d2.bytes, k⟩) hb2
        simp only [Slice.length] at hlk
        step with is_value_byte_spec as ⟨vb, hvb⟩
        split
        · rename_i hv
          have hv' : isValueByte c1.val = true := by rw [← hvb]; exact hv
          rw [ite_eq_left hv']
          step as ⟨k1, hk1⟩
          step with header_loop_spec d2.bytes k c1 hb2 hv' hws k1 hk1 as
            ⟨i, ve, hp0, hp1, hp2, hp3, hp4, hp5⟩
          rw [← drop_cons hb2, ← hp4, ← hp5]
          rw [span_eq ⟨d2.bytes, i⟩ k ve (by omega) hp1]
          simp only [bind_ok]
          exact line_tail c ⟨d2.bytes, i⟩ start.val h2 hp2 _ _ (by simp [fieldSegs, h2])
            ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, hp1⟩
        · rename_i hv
          have hv' : isValueByte c1.val = false := by rw [← hvb]; simpa using hv
          simp only [hv', Bool.false_eq_true, ↓reduceIte]
          have hb256 : c1.val < 256 := by scalar_tac
          have hk2 : Ok ⟨d2.bytes, k⟩ := hk1
          rw [← drop_cons hb2, show vals (d2.bytes.val.drop k.val) = rest ⟨d2.bytes, k⟩ from rfl]
          split
          · rw [span_eq ⟨d2.bytes, k⟩ k k (le_refl _) (le_refl _)]
            simp only [bind_ok, u8_mk_val, BitVec.toNat_ofNat]
            simp only [show (13 % 2 ^ UScalarTy.U8.numBits = 13) from rfl, true_or, ↓reduceIte]
            exact line_tail c ⟨d2.bytes, k⟩ start.val h2 hk2 _ _
              (by simp [fieldSegs, h2, seg, vals])
              ⟨rfl, by dsimp only; omega, by dsimp only; omega, le_refl _, le_refl _⟩
          · rw [span_eq ⟨d2.bytes, k⟩ k k (le_refl _) (le_refl _)]
            simp only [bind_ok, u8_mk_val, BitVec.toNat_ofNat]
            simp only [show (10 % 2 ^ UScalarTy.U8.numBits = 10) from rfl, or_true, ↓reduceIte]
            exact line_tail c ⟨d2.bytes, k⟩ start.val h2 hk2 _ _
              (by simp [fieldSegs, h2, seg, vals])
              ⟨rfl, by dsimp only; omega, by dsimp only; omega, le_refl _, le_refl _⟩
          · rename_i h13 h10
            have a13 := ne_val h13 (by omega)
            have a10 := ne_val h10 (by omega)
            simp [WP.spec_ok, a13, a10, Agrees, stopOf, errOf, Ranges]

end http1.HeadProof
