/-
The head parser's cursor on the extracted code: `peek`, `next`, `expect` and `newline` read the
octets after the cursor as the reader of `Http1.Spec.Head` does, and the octet classes are the
specification's.
-/
import Http1.Funs
import Http1.Spec.Head
import Http1.Proofs.Chunked
open Aeneas Aeneas.Std Result

namespace http1.HeadProof

open Http1.Head

/-- The octets after the cursor. -/
def rest (c : head.Cursor) : List Nat := vals (c.bytes.val.drop c.at.val)

/-- The crate's error for each refusal of the specification. -/
def errOf : Http1.Head.Error → head.HeadError
  | .version => .Version
  | .status => .Status
  | .header => .Header
  | .tooLarge => .TooLarge

/-- The crate's stop for each stop of the specification. -/
def stopOf : Stop → head.Stop
  | .more => .Partial
  | .invalid e => .Invalid (errOf e)

/-- A cursor function's result agrees with a read of the specification: on a value, the value
(under `abs`) and the octets after the new cursor, over the same bytes; on a stop, the same
stop. -/
def Agrees {T α : Type} (c : head.Cursor) (abs : T → α)
    (out : core.result.Result T head.Stop × head.Cursor) (spec : Read α) : Prop :=
  match out.1, spec with
  | .Ok x, .ok (a, t) =>
    abs x = a ∧ out.2.bytes = c.bytes ∧ out.2.at.val ≤ c.bytes.length ∧ rest out.2 = t
  | .Err s, .error s' => s = stopOf s'
  | _, _ => False

theorem rest_cons {c : head.Cursor} {b : Std.U8} (h : c.bytes.val[c.at.val]? = some b) :
    rest c = b.val :: vals (c.bytes.val.drop (c.at.val + 1)) := by
  unfold rest vals
  rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp h).1]
  simp [(List.getElem?_eq_some_iff.mp h).2]

theorem rest_nil {c : head.Cursor} (h : c.bytes.val[c.at.val]? = none) : rest c = [] := by
  unfold rest vals
  simp [List.getElem?_eq_none_iff.mp h]

theorem len_le_max (c : head.Cursor) : c.bytes.length ≤ Usize.max := by scalar_tac

@[step] theorem peek_spec (c : head.Cursor) :
    c.peek ⦃ o => o = c.bytes.val[c.at.val]? ⦄ := by
  unfold head.Cursor.peek
  step*
  simp [core.option.OptionShared0T.copied, WP.spec_ok, *]

theorem lt_of_get {c : head.Cursor} {b : Std.U8} (h : c.bytes.val[c.at.val]? = some b) :
    c.at.val < c.bytes.length := by
  have := (List.getElem?_eq_some_iff.mp h).1; simpa [Slice.length] using this

theorem u8_mk_val (bv : BitVec 8) : (UScalar.mk bv : Std.U8).val = bv.toNat := rfl

attribute [local simp] u8_mk_val

theorem le_of_get {c : head.Cursor} {b : Std.U8} (h : c.bytes.val[c.at.val]? = some b) :
    c.at.val + 1 ≤ c.bytes.val.length := by
  have := lt_of_get h; simp only [Slice.length] at this; omega

/-- `next` at an octet: the octet and the cursor past it. -/
theorem next_some (c : head.Cursor) (b : Std.U8) (h : c.bytes.val[c.at.val]? = some b) :
    c.next ⦃ r c' => r = .Ok b ∧ c'.bytes = c.bytes ∧ c'.at.val = c.at.val + 1 ⦄ := by
  unfold head.Cursor.next
  have hlt := lt_of_get h
  step with peek_spec as ⟨o, ho⟩
  rw [ho, h]
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step*

/-- `next` at the end: `Partial`. -/
theorem next_none (c : head.Cursor) (h : c.bytes.val[c.at.val]? = none) :
    c.next ⦃ r c' => r = .Err .Partial ∧ c' = c ⦄ := by
  unfold head.Cursor.next
  step with peek_spec as ⟨o, ho⟩
  rw [ho, h]
  simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, residual_eq,
    WP.spec_ok]

theorem rest_succ {c c' : head.Cursor} {b : Std.U8} (h : c.bytes.val[c.at.val]? = some b)
    (h1 : c'.bytes = c.bytes) (h2 : c'.at.val = c.at.val + 1) :
    rest c = b.val :: rest c' := by
  rw [rest_cons h]; simp [rest, h1, h2]

theorem le_succ {c c' : head.Cursor} {b : Std.U8} (h : c.bytes.val[c.at.val]? = some b)
    (h1 : c'.bytes = c.bytes) (h2 : c'.at.val = c.at.val + 1) :
    c'.at.val ≤ c'.bytes.length := by
  have := lt_of_get h; rw [h1]; omega

/-- A cursor whose octets all lie after it: nothing is read past the end. -/
abbrev Ok (c : head.Cursor) : Prop := c.at.val ≤ c.bytes.length

theorem agrees_more {T α : Type} (c c' : head.Cursor) (abs : T → α) :
    Agrees c abs (.Err .Partial, c') (.error .more) := by simp [Agrees, stopOf]

theorem agrees_invalid {T α : Type} (c c' : head.Cursor) (abs : T → α) (e : Http1.Head.Error) :
    Agrees c abs (.Err (.Invalid (errOf e)), c') (.error (.invalid e)) := by simp [Agrees, stopOf]

/-- `expect`: the octet `wanted`, or the refusal `otherwise`. -/
theorem expect_spec (c : head.Cursor) (wanted : Std.U8) (otherwise : head.HeadError)
    (e : Http1.Head.Error) (he : otherwise = errOf e) :
    c.expect wanted otherwise ⦃ out => Agrees c id out (expect wanted.val e (rest c)) ⦄ := by
  unfold head.Cursor.expect
  cases hb : c.bytes.val[c.at.val]? with
  | none =>
    step with next_none c hb as ⟨r, c1, hr, h1⟩
    subst hr
    simp [rest_nil hb, Http1.Head.expect, core.result.Result.Insts.CoreOpsTry.branch, residual_eq,
      WP.spec_ok, agrees_more]
  | some b =>
    step with next_some c b hb as ⟨r, c1, hr, h1, h2⟩
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, rest_succ hb h1 h2,
      Http1.Head.expect]
    by_cases hw : b = wanted
    · subst hw
      simp [WP.spec_ok, Agrees, h1, h2, le_of_get hb]
    · have : b.val ≠ wanted.val := fun e => hw (UScalar.eq_of_val_eq e)
      simp [WP.spec_ok, hw, this, he, agrees_invalid]

/-- `newline`: a line end, CRLF or a bare LF, or the refusal `otherwise`. -/
theorem newline_spec (c : head.Cursor) (otherwise : head.HeadError) (e : Http1.Head.Error)
    (he : otherwise = errOf e) :
    c.newline otherwise ⦃ out => Agrees c id out (eol e (rest c)) ⦄ := by
  unfold head.Cursor.newline
  cases hb : c.bytes.val[c.at.val]? with
  | none =>
    step with next_none c hb as ⟨r, c1, hr, h1⟩
    subst hr
    simp [rest_nil hb, eol, core.result.Result.Insts.CoreOpsTry.branch, residual_eq,
      WP.spec_ok, agrees_more]
  | some b =>
    step with next_some c b hb as ⟨r, c1, hr, h1, h2⟩
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, rest_succ hb h1 h2, eol]
    split
    · refine WP.spec_mono (expect_spec c1 10#u8 otherwise e he) ?_
      rintro ⟨r2, c2⟩ h
      simp only [Agrees] at h ⊢
      simp only [u8_mk_val, BitVec.toNat_ofNat, ↓reduceIte]
      split at h <;> simp_all
    · simp [WP.spec_ok, Agrees, h1, h2, le_of_get hb]
    · rename_i h13 h10
      have a : b.val ≠ 13 := fun e => h13 (UScalar.eq_of_val_eq (by simpa using e))
      have a' : b.val ≠ 10 := fun e => h10 (UScalar.eq_of_val_eq (by simpa using e))
      simp [WP.spec_ok, a, a', he, agrees_invalid]

/-- What an agreement with `expect` says. -/
theorem agrees_expect {c : head.Cursor} {w : Nat} {e : Http1.Head.Error}
    {out : core.result.Result Unit head.Stop × head.Cursor}
    (h : Agrees c id out (expect w e (rest c))) :
    match out.1 with
    | .Ok _ => ∃ t, rest c = w :: t ∧ rest out.2 = t ∧ out.2.bytes = c.bytes ∧
        out.2.at.val ≤ c.bytes.length
    | .Err s => (rest c = [] ∧ s = .Partial) ∨
        (∃ b t, rest c = b :: t ∧ b ≠ w ∧ s = .Invalid (errOf e)) := by
  obtain ⟨r, c'⟩ := out
  generalize hr : rest c = l at h
  cases l with
  | nil =>
    cases r <;> simp_all [Agrees, Http1.Head.expect, stopOf]
  | cons b t =>
    by_cases hb : b = w
    · subst hb; cases r <;> simp_all [Agrees, Http1.Head.expect]
    · cases r <;> simp_all [Agrees, Http1.Head.expect, stopOf]

theorem agrees_ok {T α : Type} {c c' : head.Cursor} {abs : T → α} {x : T} {F : Read α}
    (h : Agrees c abs (.Ok x, c') F) : F = .ok (abs x, rest c') ∧ c'.bytes = c.bytes ∧ Ok c' := by
  cases F with
  | ok p =>
    obtain ⟨a, t⟩ := p
    simp only [Agrees] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨by rw [h1, h4], h2, ?_⟩
    show c'.at.val ≤ c'.bytes.length; rw [h2]; exact h3
  | error e => simp [Agrees] at h

theorem agrees_err {T α : Type} {c c' : head.Cursor} {abs : T → α} {s : head.Stop} {F : Read α}
    (h : Agrees c abs (.Err s, c') F) : ∃ s', F = .error s' ∧ s = stopOf s' := by
  cases F with
  | ok p => obtain ⟨a, t⟩ := p; simp [Agrees] at h
  | error e => exact ⟨e, rfl, by simpa [Agrees] using h⟩

theorem ok_of {c d : head.Cursor} (h : Ok d) (hb : d.bytes = c.bytes) :
    d.at.val ≤ c.bytes.val.length := by
  have := h; simp only [Ok, Slice.length] at this; rw [hb] at this; exact this

theorem agrees_rebase {T α : Type} {c c1 : head.Cursor} {abs : T → α}
    {out : core.result.Result T head.Stop × head.Cursor} {F : Read α} (hb : c1.bytes = c.bytes)
    (h : Agrees c1 abs out F) : Agrees c abs out F := by
  obtain ⟨x, d⟩ := out
  unfold Agrees at h ⊢
  split at h <;> simp_all

theorem rest_length {c : head.Cursor} (h : Ok c) : (rest c).length = c.bytes.length - c.at.val := by
  simp [rest, vals, Slice.length]

/-! ## Octet classes -/

theorem ne_val {b : Std.U8} {n : Nat} (h : ¬ b = (UScalar.mk (BitVec.ofNat _ n) : Std.U8))
    (hn : n < 256) :
    b.val ≠ n := by
  intro e; apply h; apply UScalar.eq_of_val_eq; simp [e]; omega

@[step] theorem is_token_byte_spec (b : Std.U8) :
    head.is_token_byte b ⦃ r => r = isTchar b.val ⦄ := by
  unfold head.is_token_byte core.num.U8.is_ascii_alphanumeric
  have hb : b.val < 256 := by scalar_tac
  by_cases ha : (48 ≤ b.val ∧ b.val ≤ 57) ∨ (65 ≤ b.val ∧ b.val ≤ 90) ∨ (97 ≤ b.val ∧ b.val ≤ 122)
  · simp only [ha, decide_true, bind_ok, ↓reduceIte, WP.spec_ok]
    simp [isTchar]; omega
  · simp only [ha, decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte]
    split <;> simp_all [WP.spec_ok, isTchar]

@[step] theorem is_value_byte_spec (b : Std.U8) :
    head.is_value_byte b ⦃ r => r = isValueByte b.val ⦄ := by
  unfold head.is_value_byte
  have hb : b.val < 256 := by scalar_tac
  split
  · simp [WP.spec_ok, isValueByte, isWs]
  · rename_i h9
    have := ne_val h9 (by omega)
    split_ifs <;> simp_all [WP.spec_ok, isValueByte, isWs, isFieldVchar, isVchar, isObsText,
      UScalar.le_equiv] <;> omega

/-! ## Runs of one class -/

theorem drop_cons {l : List Std.U8} {i : Nat} {b : Std.U8} (h : l[i]? = some b) :
    vals (l.drop i) = b.val :: vals (l.drop (i + 1)) := by
  unfold vals
  rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp h).1]
  simp [(List.getElem?_eq_some_iff.mp h).2]

theorem drop_nil {l : List Std.U8} {i : Nat} (h : l[i]? = none) : vals (l.drop i) = [] := by
  unfold vals; simp [List.getElem?_eq_none_iff.mp h]

/-- What a loop over a run of octets keeps: it is past `i0` and has skipped only octets of the
run. -/
def RunInv (p : Nat → Bool) (s : Slice Std.U8) (i0 i : Nat) : Prop :=
  i0 ≤ i ∧ i ≤ s.length ∧ (vals (s.val.drop i0)).dropWhile p = (vals (s.val.drop i)).dropWhile p

/-- `skip_token`'s loop: the cursor past the token octets. -/
theorem skip_token_loop_spec (s : Slice Std.U8) (i : Std.Usize) (hi : i.val ≤ s.length) :
    head.Cursor.skip_token_loop s i ⦃ j => i.val ≤ j.val ∧ j.val ≤ s.length ∧
      vals (s.val.drop j.val) = (vals (s.val.drop i.val)).dropWhile isTchar ⦄ := by
  unfold head.Cursor.skip_token_loop
  apply loop.spec_decr_nat (fun (k : Std.Usize) => s.length - k.val)
    (fun k => RunInv isTchar s i.val k.val)
  · intro k ⟨h0, h1, h2⟩
    unfold head.Cursor.skip_token_loop.body
    step with peek_spec as ⟨o, ho⟩
    cases hb : s.val[k.val]? with
    | none =>
      rw [ho, hb]
      simp only [WP.spec_ok]
      refine ⟨h0, h1, ?_⟩
      rw [h2, drop_nil hb]; rfl
    | some b =>
      rw [ho, hb]
      simp only
      have hlt : k.val < s.length := lt_of_get (c := ⟨s, k⟩) hb
      step with is_token_byte_spec as ⟨t, ht⟩
      split
      · rename_i htt
        step*
        refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
        rw [h2, drop_cons hb, List.dropWhile_cons_of_pos (by rw [← ht]; exact htt), i1_post]
      · rename_i htt
        simp only [WP.spec_ok]
        refine ⟨h0, h1, ?_⟩
        rw [h2, drop_cons hb, List.dropWhile_cons_of_neg (by rw [← ht]; simpa using htt)]
  · exact ⟨le_refl _, hi, rfl⟩

/-- `skip_ows`'s loop: the cursor past the SP and HTAB octets. -/
theorem skip_ows_loop_spec (s : Slice Std.U8) (i : Std.Usize) (hi : i.val ≤ s.length) :
    head.Cursor.skip_ows_loop s i ⦃ j => i.val ≤ j.val ∧ j.val ≤ s.length ∧
      vals (s.val.drop j.val) = (vals (s.val.drop i.val)).dropWhile isWs ⦄ := by
  unfold head.Cursor.skip_ows_loop
  apply loop.spec_decr_nat (fun (k : Std.Usize) => s.length - k.val)
    (fun k => RunInv isWs s i.val k.val)
  · intro k ⟨h0, h1, h2⟩
    unfold head.Cursor.skip_ows_loop.body
    step with peek_spec as ⟨o, ho⟩
    cases hb : s.val[k.val]? with
    | none =>
      rw [ho, hb]
      simp only [WP.spec_ok]
      refine ⟨h0, h1, ?_⟩
      rw [h2, drop_nil hb]; rfl
    | some b =>
      rw [ho, hb]
      simp only
      have hlt : k.val < s.length := lt_of_get (c := ⟨s, k⟩) hb
      have hws : isWs b.val = (b.val = 32 || b.val = 9) := rfl
      by_cases h32 : b = 32#u8
      · have : b.val = 32 := by simp [h32]
        simp only [h32, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        step*
        refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
        rw [h2, drop_cons hb, List.dropWhile_cons_of_pos (by simp [isWs, this]), i1_post]
      · have h32' : b.val ≠ 32 := fun e => h32 (UScalar.eq_of_val_eq (by simpa using e))
        simp only [bne_iff_ne, ne_eq, h32, not_false_eq_true, ↓reduceIte]
        by_cases h9 : b = 9#u8
        · have : b.val = 9 := by simp [h9]
          simp only [h9, not_true_eq_false, ↓reduceIte]
          step*
          refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
          rw [h2, drop_cons hb, List.dropWhile_cons_of_pos (by simp [isWs, this]), i1_post]
        · have h9' : b.val ≠ 9 := fun e => h9 (UScalar.eq_of_val_eq (by simpa using e))
          simp only [h9, not_false_eq_true, ↓reduceIte, WP.spec_ok]
          refine ⟨h0, h1, ?_⟩
          rw [h2, drop_cons hb, List.dropWhile_cons_of_neg (by simp [isWs, h32', h9'])]
  · exact ⟨le_refl _, hi, rfl⟩

end http1.HeadProof
