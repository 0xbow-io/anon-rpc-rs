/-
The status line on the extracted code: `skip_empty_lines`, `version`, `code`, `reason` and
`status_line` read what the specification's `skipEmpty`, `version`, `statusCode`, `reason` and
`statusLine` read, and stop where they stop.
-/
import Http1.Proofs.Head.Cursor
open Aeneas Aeneas.Std Result

namespace http1.HeadProof

open Http1.Head

attribute [local simp] u8_mk_val

theorem skipEmpty_cons (b : Nat) (r : List Nat) :
    skipEmpty (b :: r) =
      if b = 13 then (match r with
        | [] => .error .more
        | c :: r => if c = 10 then skipEmpty r else .error (.invalid .header))
      else if b = 10 then skipEmpty r else .ok (b :: r) := by
  cases r <;> simp [skipEmpty]

/-- What the loop over empty lines keeps: the same bytes, and the same lines left to skip. -/
def EmptyInv (c0 c : head.Cursor) : Prop :=
  c.bytes = c0.bytes ∧ Ok c ∧ skipEmpty (rest c0) = skipEmpty (rest c)

theorem skip_empty_lines_spec (c : head.Cursor) (hc : Ok c) :
    c.skip_empty_lines ⦃ out =>
      Agrees c id out ((skipEmpty (rest c)).map fun r => ((), r)) ⦄ := by
  unfold head.Cursor.skip_empty_lines head.Cursor.skip_empty_lines_loop
  apply loop.spec_decr_nat (fun (k : head.Cursor) => k.bytes.length - k.at.val) (EmptyInv c)
  · intro k ⟨hb0, hk, hs⟩
    unfold head.Cursor.skip_empty_lines_loop.body
    step with peek_spec as ⟨o, ho⟩
    cases hb : k.bytes.val[k.at.val]? with
    | none =>
      rw [ho, hb]
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        residual_eq, WP.spec_ok]
      rw [hs, rest_nil hb]
      simp [skipEmpty, Except.map, Agrees, stopOf]
    | some b =>
      rw [ho, hb]
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      have hlt := le_of_get hb
      split
      · step as ⟨i, hi⟩
        have hk1 : Ok { k with «at» := i } := by simp [Ok, Slice.length]; omega
        step with expect_spec { k with «at» := i } 10#u8 head.HeadError.Header .header rfl
          as ⟨r1, k1, h1⟩
        have hr : rest k = 13 :: rest { k with «at» := i } := by
          rw [rest_cons hb]; simp [rest, hi]
        have h1' := agrees_expect h1
        cases r1 with
        | Ok u =>
          obtain ⟨t, ht, ht1, hb1, hl1⟩ := h1'
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
          have hk1' : Ok k1 := by
            show k1.at.val ≤ k1.bytes.length; rw [hb1]; exact hl1
          refine ⟨⟨by simp_all, hk1', ?_⟩, ?_⟩
          · rw [hs, hr, ht, ← ht1]; simp [skipEmpty_cons]
          · have e1 := rest_length hk; have e2 := rest_length hk1'
            rw [hr, ht, ← ht1] at e1
            simp only [List.length_cons] at e1
            rw [hb1]; simp only at hb1 ⊢; rw [hb1] at e2; omega
        | Err s =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual_eq,
            WP.spec_ok]
          rw [hs, hr]
          rcases h1' with ⟨he, hs1⟩ | ⟨x, t, ht, hx, hs1⟩
          · simp [he, skipEmpty_cons, Except.map, Agrees, stopOf, hs1]
          · simp [ht, skipEmpty_cons, Except.map, Agrees, stopOf, hs1, hx, errOf]
      · step as ⟨i, hi⟩
        refine ⟨⟨hb0, by simp [Ok, Slice.length]; omega, ?_⟩, by simp; omega⟩
        rw [hs, rest_cons hb]
        simp [skipEmpty_cons, rest, hi]
      · rename_i h13 h10
        have a : b.val ≠ 13 := ne_val h13 (by omega)
        have a' : b.val ≠ 10 := ne_val h10 (by omega)
        simp only [WP.spec_ok]
        rw [hs, rest_cons hb]
        have hl := le_of_get hb; rw [hb0] at hl
        simp [skipEmpty_cons, a, a', Except.map, Agrees, hb0, rest_cons hb]
        omega
  · exact ⟨rfl, hc, rfl⟩

/-! ## The version -/

theorem vals_inj {l l' : List Std.U8} : vals l = vals l' ↔ l = l' := by
  constructor
  · intro h
    unfold vals at h
    exact List.map_injective_iff.mpr (fun a b e => UScalar.eq_of_val_eq e) h
  · rintro rfl; rfl

theorem slice_eq_spec (s1 s2 : Slice Std.U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s1 s2 ⦃ b => b ↔ s1.val = s2.val ⦄ := by
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ s1 s2 (by
    intro x y; simp [WP.spec_ok]))
  intro b hb
  rw [hb]
  constructor
  · rintro rfl; rfl
  · exact Slice.ext s1 s2

theorem get_to_gen {T : Type} (s : Slice T) (e : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice T) s { «end» := e }
      ⦃ o => (e.val ≤ s.length → ∃ t : Slice T, o = some t ∧ t.val = s.val.take e.val) ∧
        (s.length < e.val → o = none) ⦄ := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get]
  split_ifs with h
  · simp [WP.spec_ok, h]
  · simp only [WP.spec_ok]; simp [Slice.length] at h ⊢; omega

theorem prefix_val : (Array.to_slice head.VERSION_PREFIX).val =
    [72#u8, 84#u8, 84#u8, 80#u8, 47#u8, 49#u8, 46#u8] := by
  simp [head.VERSION_PREFIX, Array.to_slice]

theorem vals_prefix : vals [72#u8, 84#u8, 84#u8, 80#u8, 47#u8, 49#u8, 46#u8] = versionPrefix := rfl

/-- What the loop over the version's prefix keeps: `k` octets of `HTTP/1.` matched. -/
def VersionInv (c : head.Cursor) (c' : head.Cursor) (k : Nat) : Prop :=
  k ≤ 7 ∧ c'.bytes = c.bytes ∧ c'.at.val = c.at.val + k ∧ k ≤ (rest c).length ∧
    (rest c).take k = versionPrefix.take k

theorem getElem?_of_drop {l : List Nat} {k b : Nat} {t : List Nat} (h : l.drop k = b :: t) :
    l[k]? = some b := by
  rw [← List.head?_drop, h]; rfl

theorem take_succ_of_drop {l : List Nat} {k b : Nat} {t : List Nat} (h : l.drop k = b :: t) :
    l.take (k + 1) = l.take k ++ [b] := by
  rw [List.take_add_one, getElem?_of_drop h]; rfl

theorem rest_drop {c d : head.Cursor} {j : Nat} (hb : d.bytes = c.bytes)
    (ha : d.at.val = c.at.val + j) : rest d = (rest c).drop j := by
  unfold rest vals
  rw [hb, ha, ← List.map_drop, List.drop_drop]

theorem version_loop_spec (c c' : head.Cursor) (k : Std.Usize) (hc : Ok c)
    (hl : (rest c).length < 8) (hi : VersionInv c c' k.val) :
    head.Cursor.version_loop c' k ⦃ out => Agrees c (fun x => x.val) out (version (rest c)) ⦄ := by
  unfold head.Cursor.version_loop
  have hver : version (rest c) = if rest c = versionPrefix.take (rest c).length then
      .error .more else .error (.invalid .version) := by
    simp [version, show ¬ 8 ≤ (rest c).length by omega]
  have hrl := rest_length hc
  apply loop.spec_decr_nat (fun (p : head.Cursor × Std.Usize) => 7 - p.2.val)
    (fun p => VersionInv c p.1 p.2.val)
  · intro p hp
    obtain ⟨d, j⟩ := p
    obtain ⟨hj, hb, ha, hjl, ht⟩ := hp
    simp only at hj hb ha hjl ht
    unfold head.Cursor.version_loop.body
    simp only [lift, bind_ok]
    step with get_at_spec as ⟨o, ho⟩
    rw [prefix_val] at ho
    have hrd := rest_drop hb ha
    have hdo : Ok d := by
      show d.at.val ≤ d.bytes.length
      rw [hb, ha]; omega
    cases o with
    | none =>
      have hj7 : j.val = 7 := by
        have := List.getElem?_eq_none_iff.mp ho.symm; simp at this; omega
      simp only [WP.spec_ok]
      have hlen : (rest c).length = 7 := by omega
      have e1 : (rest c).take 7 = rest c := List.take_of_length_le (by omega)
      rw [hj7] at ht
      have : rest c = versionPrefix.take (rest c).length := by
        calc rest c = (rest c).take 7 := e1.symm
          _ = versionPrefix.take 7 := ht
          _ = versionPrefix.take (rest c).length := by rw [hlen]
      rw [hver, ite_eq_left this]
      simp [Agrees, stopOf]
    | some w =>
      have hw : versionPrefix[j.val]? = some w.val := by
        rw [← vals_prefix]; unfold vals; rw [List.getElem?_map, ← ho]; rfl
      have hj7 : j.val < 7 := by
        have := (List.getElem?_eq_some_iff.mp hw).1; simpa [versionPrefix] using this
      step with expect_spec d w head.HeadError.Version .version rfl as ⟨r1, d1, h1⟩
      have h1' := agrees_expect h1
      cases r1 with
      | Ok u =>
        obtain ⟨t, htt', ht1, hb1, hl1⟩ := h1'
        simp only at htt' ht1 hb1 hl1
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step*
        have htt := htt'; rw [hrd] at htt
        have hd1 : Ok d1 := by show d1.at.val ≤ d1.bytes.length; rw [hb1]; exact hl1
        have e1 := rest_length hdo
        have e2 := rest_length hd1
        rw [htt', ← ht1] at e1
        simp only [List.length_cons] at e1
        rw [hb1] at e2
        have hdl : ((rest c).drop j.val).length ≥ 1 := by rw [htt]; simp
        simp only [List.length_drop] at hdl
        refine ⟨⟨by omega, by rw [hb1, hb], ?_, by omega, ?_⟩, by omega⟩
        · omega
        · rw [at1_post, take_succ_of_drop htt, ht, List.take_add_one, hw]; rfl
      | Err s =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual_eq, WP.spec_ok]
        rw [hrd] at h1'
        rcases h1' with ⟨he, hs1⟩ | ⟨x, t, htt, hx, hs1⟩
        · have hlen : (rest c).length = j.val := by
            have := congrArg List.length he; simp at this; omega
          have : rest c = versionPrefix.take (rest c).length := by
            calc rest c = (rest c).take j.val := (List.take_of_length_le (by omega)).symm
              _ = versionPrefix.take j.val := ht
              _ = versionPrefix.take (rest c).length := by rw [hlen]
          rw [hver, ite_eq_left this]
          simp [Agrees, stopOf, hs1]
        · have : rest c ≠ versionPrefix.take (rest c).length := by
            intro heq
            have h2 := getElem?_of_drop htt
            have hjl' : j.val < (rest c).length := by
              have := congrArg List.length htt; simp at this; omega
            rw [heq, List.getElem?_take, ite_eq_left hjl', hw] at h2
            exact hx (Option.some.inj h2).symm
          rw [hver, ite_eq_right this]
          simp [Agrees, stopOf, hs1, errOf]
  · exact hi

theorem rest_val (c : head.Cursor) (t : Slice Std.U8) (ht : t.val = c.bytes.val.drop c.at.val) :
    rest c = vals t.val := by rw [ht]; rfl

theorem take_vals (l : List Std.U8) (n : Nat) : (vals l).take n = vals (l.take n) := by
  simp [vals, List.map_take]

theorem version_spec (c : head.Cursor) (hc : Ok c) :
    c.version ⦃ out => Agrees c (fun x => x.val) out (version (rest c)) ⦄ := by
  unfold head.Cursor.version
  apply WP.spec_bind (get_from_spec _ _ hc)
  rintro o ⟨t, rfl, ht⟩
  simp only [core.option.Option.unwrap_or_default, bind_ok]
  have hrt := rest_val c t ht
  have hrl := rest_length hc
  have htl : t.val.length = (rest c).length := by rw [hrt]; simp [vals]
  apply WP.spec_bind (get_to_gen t 8#usize)
  rintro o1 ⟨h1, h2⟩
  by_cases h8 : 8 ≤ (rest c).length
  · obtain ⟨eight, rfl, he⟩ := h1 (by simp [Slice.length]; omega)
    simp only
    step as ⟨i, hi⟩
    simp only [lift, bind_ok]
    have hv0 : (rest c).take 8 = httpVersion 0 ↔
        eight.val = [72#u8, 84#u8, 84#u8, 80#u8, 47#u8, 49#u8, 46#u8, 48#u8] := by
      rw [he, hrt, take_vals, ← vals_inj]; rfl
    have hv1 : (rest c).take 8 = httpVersion 1 ↔
        eight.val = [72#u8, 84#u8, 84#u8, 80#u8, 47#u8, 49#u8, 46#u8, 49#u8] := by
      rw [he, hrt, take_vals, ← vals_inj]; rfl
    have hrest : rest { c with «at» := i } = (rest c).drop 8 := by
      simp [rest, hi, vals, List.drop_drop, List.map_drop]
    have hle : i.val ≤ c.bytes.length := by omega
    have hver : version (rest c) = if (rest c).take 8 = httpVersion 0 then .ok (0, (rest c).drop 8)
        else if (rest c).take 8 = httpVersion 1 then .ok (1, (rest c).drop 8)
        else .error (.invalid .version) := by simp [version, h8]
    rw [hver]
    apply WP.spec_bind (slice_eq_spec _ _)
    rintro b hb
    split
    · rename_i hb'
      rw [ite_eq_left (hv0.mpr (hb.mp hb'))]
      simp [WP.spec_ok, Agrees, hle, hrest]
    · rename_i hb'
      rw [ite_eq_right (fun h => hb' (hb.mpr (hv0.mp h)))]
      apply WP.spec_bind (slice_eq_spec _ _)
      rintro b1 hb1
      split
      · rename_i hb1'
        rw [ite_eq_left (hv1.mpr (hb1.mp hb1'))]
        simp [WP.spec_ok, Agrees, hle, hrest]
      · rename_i hb1'
        rw [ite_eq_right (fun h => hb1' (hb1.mpr (hv1.mp h)))]
        simp [WP.spec_ok, Agrees, stopOf, errOf]
  · have := h2 (by simp [Slice.length]; omega)
    subst this
    simp only
    exact version_loop_spec c c 0#usize hc (by omega) ⟨by simp, rfl, by simp, by simp, rfl⟩

/-! ## The status code -/

/-- `k` more digits after a value `v` so far. -/
def digitsRem : Nat → Nat → List Nat → Read Nat
  | 0, v, bs => .ok (v, bs)
  | k + 1, v, bs =>
    match digit bs with
    | .error e => .error e
    | .ok (x, r) => digitsRem k (10 * v + x) r

theorem statusCode_eq (bs : List Nat) : statusCode bs = digitsRem 3 0 bs := by
  unfold statusCode
  simp only [digitsRem]
  rcases digit bs with e | ⟨a, r⟩
  · rfl
  simp only
  rcases digit r with e | ⟨b, r⟩
  · rfl
  simp only
  rcases digit r with e | ⟨c, r⟩
  · rfl
  simp only [Except.ok.injEq, Prod.mk.injEq, and_true]
  ring

theorem digit_lt {bs : List Nat} {x : Nat} {r : List Nat} (h : digit bs = .ok (x, r)) : x < 10 := by
  cases bs with
  | nil => simp [digit] at h
  | cons b t =>
    simp only [digit] at h
    split at h
    · rename_i hd; simp only [Except.ok.injEq, Prod.mk.injEq] at h
      simp [isDigit] at hd; omega
    · simp at h

theorem wsub48 (b : Std.U8) : (core.num.U8.wrapping_sub b 48#u8).val = (b.val + 208) % 256 := by
  rw [core.num.U8.wrapping_sub_val_eq]
  have h1 : UScalar.size .U8 = 256 := by simp [U8.size, U8.numBits]
  have h2 : (48#u8 : Std.U8).val = 48 := rfl
  rw [h1, h2]

/-- What the loop over the code's digits keeps. -/
def CodeInv (c0 : head.Cursor) (p : head.Cursor × Std.U16 × Std.I32) : Prop :=
  0 ≤ p.2.2.val ∧ p.2.2.val ≤ 3 ∧ p.1.bytes = c0.bytes ∧ Ok p.1 ∧
    p.2.1.val < 10 ^ p.2.2.val.toNat ∧
    statusCode (rest c0) = digitsRem (3 - p.2.2.val.toNat) p.2.1.val (rest p.1)

theorem code_spec (c : head.Cursor) (hc : Ok c) :
    c.code ⦃ out => Agrees c (fun x => x.val) out (statusCode (rest c)) ⦄ := by
  unfold head.Cursor.code head.Cursor.code_loop
  apply loop.spec_decr_nat (fun (p : head.Cursor × Std.U16 × Std.I32) => (3 - p.2.2.val).toNat)
    (CodeInv c)
  · intro p hp
    obtain ⟨d, v, k⟩ := p
    obtain ⟨hk0, hk3, hb, hd, hv, hs⟩ := hp
    simp only at hk0 hk3 hb hd hv hs
    unfold head.Cursor.code_loop.body
    dsimp only
    split
    · rename_i hk
      have hk' : k.val < 3 := by simpa using hk
      have hrem : 3 - k.val.toNat = (2 - k.val.toNat) + 1 := by omega
      rw [hrem] at hs
      cases hbt : d.bytes.val[d.at.val]? with
      | none =>
        step with next_none d hbt as ⟨r, d1, hr, h1⟩
        subst hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual_eq, WP.spec_ok]
        rw [hs, rest_nil hbt]
        simp [digitsRem, digit, Agrees, stopOf]
      | some b =>
        step with next_some d b hbt as ⟨r, d1, hr, h1, h2⟩
        subst hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift]
        have hwd := wsub48 b
        have hb256 : b.val < 256 := by scalar_tac
        rw [hs, rest_succ hbt h1 h2]
        simp only [digitsRem, digit]
        have h9 : (9#u8 : Std.U8).val = 9 := rfl
        split
        · rename_i hgt
          rw [gt_iff_lt, UScalar.lt_equiv, wsub48, h9] at hgt
          have : ¬ isDigit b.val := by
            simp [isDigit]; omega
          simp [this, WP.spec_ok, Agrees, stopOf, errOf]
        · rename_i hgt
          rw [gt_iff_lt, UScalar.lt_equiv, wsub48, h9] at hgt
          have hdig : isDigit b.val := by
            simp [isDigit]; omega
          have hval : (core.num.U8.wrapping_sub b 48#u8).val = b.val - 48 := by
            rw [wsub48]; simp [isDigit] at hdig; omega
          simp only [hdig, ↓reduceIte]
          have hk2 : k.val.toNat ≤ 2 := by omega
          have hpow : 10 ^ k.val.toNat ≤ 100 := by
            calc 10 ^ k.val.toNat ≤ 10 ^ 2 := Nat.pow_le_pow_right (by omega) hk2
              _ = 100 := by norm_num
          have hv' : v.val ≤ 99 := by omega
          have hfrom := core.convert.num.FromU16U8.from_val_eq (core.num.U8.wrapping_sub b 48#u8)
          step as ⟨i, hi⟩
          step as ⟨code1, hc1⟩
          step as ⟨k1, hk1⟩
          have hkn : k1.val.toNat = k.val.toNat + 1 := by omega
          simp only [CodeInv]
          refine ⟨⟨by omega, by omega, by rw [h1, hb], ?_, ?_, ?_⟩, by omega⟩
          · show d1.at.val ≤ d1.bytes.length; rw [h1]; have := le_of_get hbt; simp at this ⊢; omega
          · rw [hkn, pow_succ]; rw [hc1, hfrom, hval, hi]
            have := digit_lt (bs := [b.val]) (x := b.val - 48) (r := []) (by simp [digit, hdig])
            omega
          · rw [hc1, hfrom, hval, hi, show 3 - k1.val.toNat = 2 - k.val.toNat by omega, hs,
              rest_succ hbt h1 h2]
            simp only [digitsRem, digit, hdig, ↓reduceIte]
            congr 1; ring
    · rename_i hk
      have hk3' : k.val = 3 := by simp at hk; omega
      rw [hs, show 3 - k.val.toNat = 0 by omega]
      simp [WP.spec_ok, digitsRem, Agrees, hb]
      have := hd; simp only [Ok] at this; rw [hb] at this; exact this
  · exact ⟨by simp, by simp, rfl, hc, by simp, by simpa using statusCode_eq (rest c)⟩

/-! ## The reason phrase and the status line -/

theorem reason_cons (b : Nat) (r : List Nat) :
    Http1.Head.reason (b :: r) = if b = 13 then expect 10 .status r else if b = 10 then .ok ((), r)
      else if isValueByte b then Http1.Head.reason r else .error (.invalid .status) := by
  simp [Http1.Head.reason]

/-- What the loop over a reason phrase keeps: the same bytes and the same phrase left. -/
def ReasonInv (c0 c : head.Cursor) : Prop :=
  c.bytes = c0.bytes ∧ Ok c ∧ Http1.Head.reason (rest c0) = Http1.Head.reason (rest c)

theorem agrees_expect_eq {c d : head.Cursor} {r : List Nat} {w : Nat} {e : Http1.Head.Error}
    {out : core.result.Result Unit head.Stop × head.Cursor} (hb : d.bytes = c.bytes)
    (h : Agrees d id out (expect w e r)) : Agrees c id out (expect w e r) := by
  obtain ⟨x, d'⟩ := out
  unfold Agrees at h ⊢
  split at h <;> simp_all

theorem reason_spec (c : head.Cursor) (hc : Ok c) :
    c.reason ⦃ out => Agrees c id out (Http1.Head.reason (rest c)) ⦄ := by
  unfold head.Cursor.reason head.Cursor.reason_loop
  apply loop.spec_decr_nat (fun (k : head.Cursor) => k.bytes.length - k.at.val) (ReasonInv c)
  · intro d ⟨hb0, hd, hs⟩
    unfold head.Cursor.reason_loop.body
    cases hbt : d.bytes.val[d.at.val]? with
    | none =>
      step with next_none d hbt as ⟨r, d1, hr, h1⟩
      subst hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual_eq, WP.spec_ok]
      rw [hs, rest_nil hbt]
      simp [Http1.Head.reason, Agrees, stopOf]
    | some b =>
      step with next_some d b hbt as ⟨r, d1, hr, h1, h2⟩
      subst hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      have hl := le_of_get hbt
      have hd1 : Ok d1 := by show d1.at.val ≤ d1.bytes.length; rw [h1]; simp; omega
      have hrs := rest_succ hbt h1 h2
      have hb256 : b.val < 256 := by scalar_tac
      split
      · step with expect_spec d1 10#u8 head.HeadError.Status .status rfl as ⟨r1, d2, hout⟩
        rw [hs, hrs]
        simp only [reason_cons, u8_mk_val, BitVec.toNat_ofNat, ↓reduceIte]
        exact agrees_expect_eq (by rw [h1, hb0]) hout
      · simp only [WP.spec_ok]
        rw [hs, hrs]
        simp [reason_cons, Agrees, h1, hb0]
        rw [hb0] at hl; omega
      · simp only [WP.spec_ok]
        refine ⟨⟨by rw [h1, hb0], hd1, ?_⟩, by rw [h1]; simp; omega⟩
        rw [hs, hrs]
        simp [reason_cons, isValueByte, isWs]
      · rename_i h13 h10 h9
        have a13 := ne_val h13 (by omega)
        have a10 := ne_val h10 (by omega)
        have a9 := ne_val h9 (by omega)
        have hv : isValueByte b.val = true ↔ ((32 ≤ b.val ∧ b.val ≤ 126) ∨ 128 ≤ b.val) := by
          simp [isValueByte, isWs, isFieldVchar, isVchar, isObsText]; omega
        have hcons : Http1.Head.reason (rest d) = if isValueByte b.val then
            Http1.Head.reason (rest d1) else .error (.invalid .status) := by
          rw [hrs, reason_cons]; simp [a13, a10]
        split_ifs with g1 g2 g3 g4 g5 g6 <;> simp only [UScalar.le_equiv] at * <;>
          simp only [WP.spec_ok]
        all_goals first
          | (refine ⟨⟨by rw [h1, hb0], hd1, ?_⟩, by rw [h1]; simp; omega⟩
             rw [hs, hcons, ite_eq_left (hv.mpr (by simp at *; omega))])
          | (rw [hs, hcons, ite_eq_right (fun h => by have := hv.mp h; simp at *; omega)]
             simp [Agrees, stopOf, errOf])
  · exact ⟨rfl, hc, rfl⟩

theorem statusEnd_cons (b : Nat) (r : List Nat) :
    statusEnd (b :: r) = if b = 32 then Http1.Head.reason r else if b = 13 then expect 10 .status r
      else if b = 10 then .ok ((), r) else .error (.invalid .status) := by
  simp [statusEnd]

theorem statusLine_eq (bs : List Nat) : statusLine bs =
    match skipEmpty bs with
    | .error e => .error e
    | .ok r =>
      match version r with
      | .error e => .error e
      | .ok (m, r) =>
        match expect 32 .version r with
        | .error e => .error e
        | .ok ((), r) =>
          match statusCode r with
          | .error e => .error e
          | .ok (c, r) =>
            match statusEnd r with
            | .error e => .error e
            | .ok ((), r) => .ok ((m, c), r) := rfl

theorem status_line_spec (c : head.Cursor) (hc : Ok c) :
    c.status_line ⦃ out => Agrees c (fun p => (p.1.val, p.2.val)) out (statusLine (rest c)) ⦄ := by
  unfold head.Cursor.status_line
  rw [statusLine_eq]
  step with skip_empty_lines_spec c hc as ⟨r, c1, h1⟩
  cases r with
  | Err s =>
    obtain ⟨s', hF, hs⟩ := agrees_err h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual_eq, WP.spec_ok]
    cases hsk : skipEmpty (rest c) with
    | error e => simp [hsk, Except.map] at hF; simp [Agrees, hF, hs]
    | ok r => simp [hsk, Except.map] at hF
  | Ok u =>
    obtain ⟨hF, hb1, hc1⟩ := agrees_ok h1
    have hsk : skipEmpty (rest c) = .ok (rest c1) := by
      cases h : skipEmpty (rest c) <;> simp_all [Except.map]
    rw [hsk]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with version_spec c1 hc1 as ⟨r, c2, h2⟩
    cases r with
    | Err s =>
      obtain ⟨s', hF, hs⟩ := agrees_err h2
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual_eq, WP.spec_ok]
      simp [Agrees, hF, hs]
    | Ok m =>
      obtain ⟨hF, hb2, hc2⟩ := agrees_ok h2
      rw [hF]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with expect_spec c2 32#u8 head.HeadError.Version .version rfl as ⟨r, c3, h3⟩
      cases r with
      | Err s =>
        obtain ⟨s', hF, hs⟩ := agrees_err h3
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual_eq, WP.spec_ok]
        simp [Agrees, hF, hs]
      | Ok u3 =>
        obtain ⟨hF, hb3, hc3⟩ := agrees_ok h3
        rw [hF]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step with code_spec c3 hc3 as ⟨r, c4, h4⟩
        cases r with
        | Err s =>
          obtain ⟨s', hF, hs⟩ := agrees_err h4
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual_eq,
            WP.spec_ok]
          simp [Agrees, hF, hs]
        | Ok v =>
          obtain ⟨hF, hb4, hc4⟩ := agrees_ok h4
          rw [hF]
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          have hb4' : c4.bytes = c.bytes := by rw [hb4, hb3, hb2, hb1]
          cases hbt : c4.bytes.val[c4.at.val]? with
          | none =>
            step with next_none c4 hbt as ⟨r, c5, hr, h5⟩
            subst hr
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual_eq,
              WP.spec_ok]
            rw [rest_nil hbt]
            simp [statusEnd, Agrees, stopOf]
          | some b =>
            step with next_some c4 b hbt as ⟨r, c5, hr, h5, h6⟩
            subst hr
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
            have hl := le_of_get hbt
            have hc5 : Ok c5 := by show c5.at.val ≤ c5.bytes.length; rw [h5]; simp; omega
            have hb5 : c5.bytes = c.bytes := by rw [h5, hb4']
            rw [rest_succ hbt h5 h6, statusEnd_cons]
            have hb256 : b.val < 256 := by scalar_tac
            split
            · step with reason_spec c5 hc5 as ⟨r, c6, h7⟩
              simp only [u8_mk_val, BitVec.toNat_ofNat, ↓reduceIte]
              cases r with
              | Err s =>
                obtain ⟨s', hF, hs⟩ := agrees_err h7
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual_eq,
                  WP.spec_ok]
                simp [Agrees, hF, hs]
              | Ok u7 =>
                obtain ⟨hF, hb7, hc7⟩ := agrees_ok h7
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
                simp [Agrees, hF, hb7, hb5]
                exact ok_of hc7 (by rw [hb7, hb5])
            · step with expect_spec c5 10#u8 head.HeadError.Status .status rfl as ⟨r, c6, h7⟩
              simp only [u8_mk_val, BitVec.toNat_ofNat, ↓reduceIte]
              cases r with
              | Err s =>
                obtain ⟨s', hF, hs⟩ := agrees_err h7
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual_eq,
                  WP.spec_ok]
                simp at hF
                simp [Agrees, hF, hs]
              | Ok u7 =>
                obtain ⟨hF, hb7, hc7⟩ := agrees_ok h7
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
                simp at hF
                simp [Agrees, hF, hb7, hb5]
                exact ok_of hc7 (by rw [hb7, hb5])
            · simp only [u8_mk_val, BitVec.toNat_ofNat, WP.spec_ok]
              simp [Agrees, hb5]
              exact ok_of hc5 hb5
            · rename_i h32 h13 h10
              have a32 := ne_val h32 (by omega)
              have a13 := ne_val h13 (by omega)
              have a10 := ne_val h10 (by omega)
              simp [WP.spec_ok, a32, a13, a10, Agrees, stopOf, errOf]

end http1.HeadProof
