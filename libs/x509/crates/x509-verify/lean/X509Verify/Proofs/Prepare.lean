import X509Verify.Proofs.Cert
import X509.Spec.Path
import Mathlib.Data.List.SplitBy

/-!
# String preparation (RFC 5280 §7.1, RFC 4518 §2)

`Prepared` gives the code points of `prepare` one at a time, without a buffer.
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

/-- The code points `l` that the rest `s` of a string of type `n` holds. -/
def Chars (n : Nat) (s : Bytes) (l : List Nat) : Prop :=
  (n = 12 ∧ ∃ F, decodeUtf8 F s = .ok l) ∨ (n = 19 ∧ l = s.map (·.toNat))

theorem chars_nil {n : Nat} {l : List Nat} (h : Chars n [] l) : l = [] := by
  rcases h with ⟨_, F, h⟩ | ⟨_, h⟩
  · cases F with
    | zero => cases h
    | succ F => rw [decodeUtf8] at h; cases h; rfl
  · simpa using h

theorem chars_step (n : Std.U32) (c : Slice Std.U8) (pos : Std.Usize) {l : List Nat}
    (hp : pos.val < c.length) (h : Chars n.val (suffix c pos.val) l) :
    der.code_point_at n c pos ⦃ r => ∃ cp k l', r = some (cp, k) ∧ 0 < k.val ∧
      pos.val + k.val ≤ c.length ∧ l = cp.val :: l' ∧
      Chars n.val (suffix c (pos.val + k.val)) l' ⦄ := by
  have hs := suffix_cons c pos.val hp
  rcases h with ⟨hn, F, h⟩ | ⟨hn, h⟩
  · have hn' : n = 12#u32 := UScalar.eq_of_val_eq hn
    subst hn'
    rw [code_point_at_12]
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := by
      cases F with
      | zero => cases h
      | succ F => exact ⟨F, rfl⟩
    by_cases hb : 128 ≤ (c.val[pos.val]!).val
    · refine WP.spec_mono (utf8_at_spec c pos hp hb) ?_
      intro r hr
      have hr := hr F
      cases r with
      | none => simp only [h] at hr; cases hr
      | some v =>
        obtain ⟨cp, k⟩ := v
        obtain ⟨hk2, hkl, _, init, minimum, hc, hcp⟩ := hr
        rw [hs] at h
        obtain ⟨l', h1, h2⟩ := decodeUtf8_lead_ok F _ _ (by rw [byte_toNat]; exact hb) h hc
        refine ⟨cp, k, l', rfl, by omega, hkl, by rw [h2, hcp], .inl ⟨rfl, F, ?_⟩⟩
        rw [← h1]; congr 1; simp [suffix, List.drop_drop]; congr 1; omega
    · unfold der.utf8_at
      rw [index_usize_spec c pos hp, bind_ok, ite_eq_left (by scalar_tac)]
      simp only [lift, bind_ok, WP.spec_ok]
      rw [hs, decodeUtf8] at h
      simp only [byte_toNat, show (c.val[pos.val]!).val < 0x80 by omega, ite_true] at h
      obtain ⟨l', h1, h2⟩ := der_bind_inv h
      cases h2
      refine ⟨_, _, l', rfl, by simp, by simpa using hp, ?_, .inl ⟨rfl, F, h1⟩⟩
      congr 1
  · rw [code_point_at_narrow n c pos (by omega) (by omega) (by omega) hp]
    simp only [WP.spec_ok]
    refine ⟨_, _, _, rfl, by simp, by simpa using hp, ?_, .inr ⟨hn, rfl⟩⟩
    rw [h, hs, List.map_cons, byte_toNat]
    congr 1

/-! ## Mapping -/

theorem map_ascii_spec (cp : Std.U32) :
    names.map_ascii cp ⦃ o => mapAscii cp.val = (o.map (·.val)).toList ⦄ := by
  have h127 : cp.val ≠ 127 → cp ≠ 127#u32 := fun h e => h (by rw [e]; rfl)
  have low : ∀ {m : Option Std.U32} {l : List Nat}, l = (m.map (·.val)).toList →
      (ok m : Result (Option Std.U32)) ⦃ o => l = (o.map (·.val)).toList ⦄ := fun h => by
    simpa only [WP.spec_ok] using h
  have up : 65 ≤ cp.val → cp.val ≤ 90 → (do
      let i ← cp + 32#u32
      ok (some i)) ⦃ o => [cp.val + 32] = (o.map (·.val)).toList ⦄ := fun h1 h2 => by
    step as ⟨i, hi⟩
    simp [hi]
  have le : ∀ k : Std.U32, (cp ≤ k) = (cp.val ≤ k.val) := fun k => rfl
  have ge : ∀ k : Std.U32, (k ≤ cp) = (k.val ≤ cp.val) := fun k => rfl
  have v : (0#u32).val = 0 ∧ (8#u32).val = 8 ∧ (9#u32).val = 9 ∧ (13#u32).val = 13 ∧
      (14#u32).val = 14 ∧ (31#u32).val = 31 ∧ (65#u32).val = 65 ∧ (90#u32).val = 90 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl
  obtain ⟨v0, v8, v9, v13, v14, v31, v65, v90⟩ := v
  by_cases h2 : cp.val = 127
  · have : cp = 127#u32 := UScalar.eq_of_val_eq h2
    subst this
    exact low rfl
  unfold names.map_ascii mapAscii
  simp only [le, ge, v0, v8, v9, v13, v14, v31, v65, v90, h2, h127 h2, imp_self, Nat.zero_le,
    ite_true, or_false]
  by_cases h8 : cp.val ≤ 8
  · simp only [h8, true_or, ite_true]; exact low rfl
  simp only [h8, ite_false, false_or]
  by_cases h14 : 14 ≤ cp.val
  · by_cases h31 : cp.val ≤ 31
    · simp only [h14, h31, and_self, ite_true]; exact low rfl
    · simp only [h14, h31, show 9 ≤ cp.val by omega, show ¬ cp.val ≤ 13 by omega, and_false,
        ite_true, ite_false]
      split
      · exact absurd rfl h2
      by_cases h65 : 65 ≤ cp.val
      · by_cases h90 : cp.val ≤ 90
        · simp only [h65, h90, and_self, ite_true]; exact up h65 h90
        · simp only [h65, h90, and_false, ite_true, ite_false]; exact low rfl
      · simp only [h65, false_and, ite_false]; exact low rfl
  · simp only [h14, show 9 ≤ cp.val by omega, show cp.val ≤ 13 by omega, false_and, and_self,
      ite_true, ite_false]
    split
    · exact absurd rfl h2
    · exact low rfl

theorem mapped_loop_spec (n : Std.U32) (c : Slice Std.U8) (pos : Std.Usize) {l : List Nat}
    (hp : pos.val ≤ c.length) (h : Chars n.val (suffix c pos.val) l) :
    names.Prepared.mapped_loop n c pos ⦃ x => x.2.val ≤ c.length ∧
      ∃ l', Chars n.val (suffix c x.2.val) l' ∧
        l.flatMap mapAscii = (x.1.map (·.val)).toList ++ l'.flatMap mapAscii ∧
        (x.1 = none → l' = []) ∧ (x.1 ≠ none → pos.val < x.2.val) ⦄ := by
  unfold names.Prepared.mapped_loop
  apply loop.spec_decr_nat (fun (j : Std.Usize) => c.length - j.val)
    (fun j => j.val ≤ c.length ∧ pos.val ≤ j.val ∧ ∃ l', Chars n.val (suffix c j.val) l' ∧
      l.flatMap mapAscii = l'.flatMap mapAscii)
  · rintro j ⟨hj, hpj, l1, h1, he⟩
    unfold names.Prepared.mapped_loop.body
    by_cases hlt : j.val < c.length
    · rw [ite_eq_left (by scalar_tac)]
      refine WP.spec_bind (chars_step n c j hlt h1) ?_
      rintro _ ⟨cp, k, l', rfl, hk, hkl, rfl, h2⟩
      simp only [core.option.Option.is_some, Option.isSome_some, massert, ite_true, bind_ok,
        core.option.Option.Insts.CoreOpsTry_traitTry.branch, uncurry_apply_pair]
      step as ⟨j1, hj1⟩
      refine WP.spec_bind (map_ascii_spec cp) ?_
      intro o ho
      rw [← hj1] at h2
      cases o with
      | none =>
        simp only [WP.spec_ok]
        refine ⟨by omega, by omega, ⟨l', h2, ?_⟩, by omega⟩
        rw [he, List.flatMap_cons, ho]; rfl
      | some m =>
        simp only [WP.spec_ok]
        refine ⟨by simp only [hj1]; exact hkl, l', h2, ?_, by simp, fun _ => by simp only [hj1]; omega⟩
        rw [he, List.flatMap_cons, ho]
    · rw [ite_eq_right (by scalar_tac)]
      simp only [WP.spec_ok]
      refine ⟨hj, l1, h1, by simpa using he, fun _ => ?_, fun h => absurd rfl h⟩
      rw [suffix_nil c _ (by omega)] at h1
      exact chars_nil h1
  · exact ⟨hp, le_refl _, l, h, rfl⟩

/-- The state `p` one step of `mapped` on leaves at `j`. -/
theorem mapped_spec (p : names.Prepared) {l : List Nat} (hp : p.pos.val ≤ p.contents.length)
    (h : Chars p.number.val (suffix p.contents p.pos.val) l) :
    names.Prepared.mapped p ⦃ x => ∃ j l', x.2 = { p with pos := j } ∧ j.val ≤ p.contents.length ∧
      Chars p.number.val (suffix p.contents j.val) l' ∧
      l.flatMap mapAscii = (x.1.map (·.val)).toList ++ l'.flatMap mapAscii ∧
      (x.1 = none → l' = []) ∧ (x.1 ≠ none → p.pos.val < j.val) ⦄ := by
  unfold names.Prepared.mapped
  refine WP.spec_bind (mapped_loop_spec p.number p.contents p.pos hp h) ?_
  rintro ⟨m, j⟩ ⟨hj, l', r⟩
  simp only [uncurry_apply_pair, WP.spec_ok]
  exact ⟨j, l', rfl, hj, r⟩

/-! ## Spaces -/

/-- What `next` gives for the mapped code points: `started` once one was given, `pending` while a
run of spaces after one is open. -/
def emit : Bool → Bool → List Nat → List Nat
  | _, _, [] => []
  | st, pd, c :: m => if c = 32 then emit st st m
      else (if pd then [32, c] else [c]) ++ emit true false m

/-- The code points that a state has still to give. -/
def Rest (p : names.Prepared) (out : List Nat) : Prop :=
  p.pos.val ≤ p.contents.length ∧ ∃ l, Chars p.number.val (suffix p.contents p.pos.val) l ∧
    out = (p.held.map (·.val)).toList ++ emit p.started p.space_pending (l.flatMap mapAscii)

/-- A bound on the steps a state has left. -/
def size (p : names.Prepared) : Nat :=
  2 * (p.contents.length - p.pos.val) + if p.held = none then 0 else 1

theorem next_spec (p : names.Prepared) {out : List Nat} (h : Rest p out) :
    names.Prepared.next p ⦃ x => x.1.map (·.val) = out.head? ∧ Rest x.2 out.tail ∧
      (x.1 ≠ none → size x.2 < size p) ⦄ := by
  obtain ⟨hp, l, hl, rfl⟩ := h
  unfold names.Prepared.next
  cases hh : p.held with
  | some cp =>
    simp only [hh, WP.spec_ok, Option.map_some, Option.toList_some, List.cons_append,
      List.nil_append, List.head?_cons, List.tail_cons, true_and]
    exact ⟨⟨hp, l, hl, by simp⟩, by simp [size, hh]⟩
  | none =>
    simp only [Option.map_none, Option.toList_none, List.nil_append]
    unfold names.Prepared.next_loop
    apply loop.spec_decr_nat (fun (x : Std.U32 × Slice Std.U8 × Std.Usize × Bool × Bool ×
        Option Std.U32) => p.contents.length - x.2.2.1.val)
      (fun x => x.1 = p.number ∧ x.2.1 = p.contents ∧ x.2.2.1.val ≤ p.contents.length ∧
        p.pos.val ≤ x.2.2.1.val ∧
        x.2.2.2.2.2 = none ∧ ∃ l', Chars p.number.val (suffix p.contents x.2.2.1.val) l' ∧
          emit p.started p.space_pending (l.flatMap mapAscii) =
            emit x.2.2.2.1 x.2.2.2.2.1 (l'.flatMap mapAscii))
    · rintro ⟨i, s, j, st, pd, o⟩ ⟨hi, hs, hj, hpj, ho, l1, h1, he⟩
      simp only at hi hs hj hpj ho h1 he
      subst hi hs ho
      rw [he]
      simp only [uncurry_apply_pair]
      unfold names.Prepared.next_loop.body
      refine WP.spec_bind (mapped_spec ⟨p.number, p.contents, j, st, pd, none⟩ hj h1) ?_
      rintro ⟨m, _⟩ ⟨j1, l2, rfl, hj1, h2, he2, hn, hlt⟩
      simp only at hj1 h2 he2 hn hlt
      rw [he2]
      cases m with
      | none =>
        obtain rfl := hn rfl
        simp only [uncurry_apply_pair, bind_ok, WP.spec_ok]
        exact ⟨by simp [emit], ⟨hj1, [], h2, by simp [emit]⟩, fun h => absurd rfl h⟩
      | some cp =>
        have hlt := hlt (by simp)
        simp only [uncurry_apply_pair, bind_ok, Option.map_some, Option.toList_some,
          List.cons_append, List.nil_append]
        by_cases hc : cp = 32#u32
        · subst hc
          simp only [ite_true, WP.spec_ok]
          exact ⟨⟨trivial, trivial, hj1, by omega, trivial, l2, h2, by simp [emit]⟩, by omega⟩
        · have hc' : cp.val ≠ 32 := fun h => hc (UScalar.eq_of_val_eq h)
          simp only [hc, ite_false]
          cases pd with
          | true =>
            simp only [ite_true, WP.spec_ok]
            exact ⟨by simp [emit, hc'], ⟨hj1, l2, h2, by simp [emit, hc']⟩,
              fun _ => by
                have : j.val < j1.val := hlt
                simp only [size, hh, ite_true, reduceCtorEq, ite_false]; omega⟩
          | false =>
            simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
            exact ⟨by simp [emit, hc'], ⟨hj1, l2, h2, by simp [emit, hc']⟩,
              fun _ => by
                have : j.val < j1.val := hlt
                simp only [size, hh, ite_true, reduceCtorEq, ite_false]; omega⟩
    · exact ⟨rfl, rfl, hp, le_refl _, rfl, l, hl, rfl⟩

theorem prepared_equal_spec (a b : names.Prepared) {oa ob : List Nat} (ha : Rest a oa)
    (hb : Rest b ob) : names.prepared_equal a b ⦃ x => x = decide (oa = ob) ⦄ := by
  unfold names.prepared_equal names.prepared_equal_loop
  apply loop.spec_decr_nat (fun (x : names.Prepared × names.Prepared) => size x.1)
    (fun x => ∃ oa' ob', Rest x.1 oa' ∧ Rest x.2 ob' ∧ (oa = ob ↔ oa' = ob'))
  · rintro ⟨a, b⟩ ⟨oa', ob', ha, hb, he⟩
    simp only [uncurry_apply_pair] at ha hb ⊢
    have hd0 : decide (oa = ob) = decide (oa' = ob') := decide_eq_decide.mpr he
    rw [hd0]
    unfold names.prepared_equal_loop.body
    refine WP.spec_bind (next_spec a ha) ?_
    rintro ⟨x, a1⟩ ⟨hx, ha1, hd⟩
    simp only [uncurry_apply_pair]
    refine WP.spec_bind (next_spec b hb) ?_
    rintro ⟨y, b1⟩ ⟨hy, hb1, hd'⟩
    simp only at hx hy ha1 hb1 hd
    cases oa' <;> cases ob' <;> cases x <;> cases y <;>
      simp only [List.head?_nil, List.head?_cons, Option.map_none, Option.map_some, reduceCtorEq,
        Option.some.injEq] at hx hy
    · simp
    · simp
    · simp
    · rename_i x y
      subst hx hy
      simp only [uncurry_apply_pair, List.cons.injEq]
      by_cases hxy : x = y
      · subst hxy
        simp only [ite_true, WP.spec_ok, true_and]
        exact ⟨⟨_, _, ha1, hb1, by rw [he]; simp⟩, hd (by simp)⟩
      · have : x.val ≠ y.val := fun h => hxy (UScalar.eq_of_val_eq h)
        simp [hxy, this]
  · exact ⟨oa, ob, ha, hb, Iff.rfl⟩

/-! ## Insignificant spaces -/

theorem emit_spaces (st pd : Bool) : ∀ (k : Nat) (m : List Nat),
    emit st pd (List.replicate (k + 1) 32 ++ m) = emit st st m
  | 0, m => by simp [emit]
  | k + 1, m => by
    rw [List.replicate_succ, List.cons_append, emit, ite_eq_left rfl]
    exact emit_spaces st st k m

theorem emit_word (st pd : Bool) {w : List Nat} (hw : w ≠ []) (h : ∀ c ∈ w, c ≠ 32) (m : List Nat) :
    emit st pd (w ++ m) = (if pd then [32] else []) ++ w ++ emit true false m := by
  induction w generalizing st pd with
  | nil => exact absurd rfl hw
  | cons c w ih =>
    have hc : c ≠ 32 := h c (by simp)
    rw [List.cons_append, emit, ite_eq_right hc]
    by_cases hw' : w = []
    · subst hw'; cases pd <;> simp
    · rw [ih true false hw' fun c hc => h c (by simp [hc])]
      cases pd <;> simp

/-- The words of a string: its runs of characters other than spaces. -/
def words (m : List Nat) : List (List Nat) :=
  (m.splitBy (fun a b => decide ((a = 32) = (b = 32)))).filter (fun w => w.head? ≠ some 32)

theorem run_chain {w : List Nat} {P : Prop} (h : ∀ c ∈ w, (c = 32) = P) :
    w.IsChain fun a b => decide ((a = 32) = (b = 32)) = true := by
  induction w with
  | nil => exact .nil
  | cons a w ih =>
    cases w with
    | nil => exact .singleton _
    | cons b w =>
      refine .cons_cons ?_ (ih fun c hc => h c (by simp [hc]))
      exact decide_eq_true (by rw [h a (by simp), h b (by simp)])

/-- A run `w` in front of `m`, whose first character isn't of the run's kind. -/
theorem words_run {w m : List Nat} {P : Prop} (hw : w ≠ []) (h : ∀ c ∈ w, (c = 32) = P)
    (hm : ∀ c ∈ m.head?, (c = 32) ≠ P) :
    words (w ++ m) = (if w.head? = some 32 then [] else [w]) ++ words m := by
  unfold words
  rw [List.splitBy_append, List.splitBy_of_isChain hw (run_chain h), List.filter_append]
  · congr 1
    by_cases hh : w.head? = some 32 <;> simp [hh]
  · intro x hx y hy
    simp only [h x (List.mem_of_mem_getLast? hx), decide_eq_false_iff_not]
    exact fun e => hm y hy e.symm

theorem emit_words (n : Nat) : ∀ m : List Nat, m.length ≤ n →
    emit false false m = ((words m).intersperse [32]).flatten ∧
    emit true true m = (if words m = [] then [] else 32 :: ((words m).intersperse [32]).flatten) ∧
    ((∀ c ∈ m.head?, c = 32) → emit true false m = emit true true m) := by
  induction n with
  | zero =>
    intro m hm
    obtain rfl : m = [] := by simpa using hm
    simp [emit, words]
  | succ n ih =>
    intro m hm
    cases m with
    | nil => simp [emit, words]
    | cons c m =>
    obtain ⟨w, r, hwr, hw, hP, hr⟩ : ∃ w r : List Nat, c :: m = w ++ r ∧ w ≠ [] ∧
        (∀ x ∈ w, (x = 32) = (c = 32)) ∧ ∀ x ∈ r.head?, (x = 32) ≠ (c = 32) := by
      refine ⟨(c :: m).takeWhile (fun x => decide ((x = 32) = (c = 32))),
        (c :: m).dropWhile (fun x => decide ((x = 32) = (c = 32))),
        List.takeWhile_append_dropWhile.symm, by simp, ?_, ?_⟩
      · intro x hx
        exact of_decide_eq_true (List.all_eq_true.mp (List.all_takeWhile (l := c :: m)) x hx)
      · intro x hx
        have := List.head?_dropWhile_not (fun x => decide ((x = 32) = (c = 32))) (c :: m)
        rw [Option.mem_def.mp hx] at this
        simpa using this
    have hrl : r.length ≤ n := by
      have := congrArg List.length hwr
      have := List.length_pos_iff.mpr hw
      simp at *; omega
    obtain ⟨i1, i2, i3⟩ := ih r hrl
    rw [hwr, words_run hw hP hr]
    by_cases hc : c = 32
    · obtain ⟨k, rfl⟩ : ∃ k, w = List.replicate (k + 1) 32 := by
        have := List.length_pos_iff.mpr hw
        refine ⟨w.length - 1, ?_⟩
        rw [Nat.sub_add_cancel this]
        exact List.eq_replicate_iff.mpr ⟨rfl, fun x hx => (hP x hx).mpr hc⟩
      have hh : (List.replicate (k + 1) 32).head? = some 32 := rfl
      simp only [emit_spaces, hh, ite_true, List.nil_append]
      exact ⟨i1, i2, fun _ => trivial⟩
    · have hns : ∀ x ∈ w, x ≠ 32 := fun x hx => by simpa [hc] using hP x hx
      have hh : w.head? ≠ some 32 := fun h => hns 32 (List.mem_of_mem_head? h) rfl
      have hr' : ∀ x ∈ r.head?, x = 32 := fun x hx => by
        have := hr x hx; simpa [hc] using this
      have hj : ∀ ws : List (List Nat), (([w] ++ ws).intersperse [32]).flatten =
          w ++ if ws = [] then [] else 32 :: (ws.intersperse [32]).flatten := by
        intro ws; cases ws <;> simp [List.intersperse]
      simp only [emit_word _ _ hw hns, hh, ite_false, hj, i3 hr', i2]
      refine ⟨by simp, by simp, ?_⟩
      intro h
      obtain ⟨x, w', rfl⟩ := List.exists_cons_of_ne_nil hw
      exact absurd (h x (by simp)) (hns x (by simp))

theorem emit_prepare (l : List Nat) : emit false false (l.flatMap mapAscii) = prepare l :=
  (emit_words _ _ (le_refl _)).1

/-- Two values compare equal once prepared when the specification's prepared strings are equal. -/
theorem prepared_spec (na nb : Std.U32) (ca cb : Slice Std.U8) {la lb : List Nat}
    (ha : Chars na.val (bytes ca.val) la) (hb : Chars nb.val (bytes cb.val) lb) : (do
      let p ← names.Prepared.new na ca
      let p1 ← names.Prepared.new nb cb
      names.prepared_equal p p1) ⦃ x => x = (prepare la == prepare lb) ⦄ := by
  unfold names.Prepared.new
  simp only [bind_ok]
  have : (prepare la == prepare lb) = decide (prepare la = prepare lb) :=
    beq_eq_decide ..
  rw [this]
  exact prepared_equal_spec _ _ ⟨by simp, la, by simpa [suffix] using ha, by simp [emit_prepare]⟩
    ⟨by simp, lb, by simpa [suffix] using hb, by simp [emit_prepare]⟩

end X509Verify
