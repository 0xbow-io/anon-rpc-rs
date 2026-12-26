import X509Verify.Proofs.Scan
import X509Verify.Proofs.Walk
import X509.Spec.Path

/-!
# DNS identifiers and IP addresses (RFC 9525 §6.3, RFC 5280 §4.2.1.10)
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

/-! ## Comparison without case -/

theorem lower_spec (b : Std.U8) : names.lower b ⦃ x => byte x = lower (byte b) ⦄ := by
  unfold names.lower lower
  have h1 : (0x41 ≤ byte b ∧ byte b ≤ 0x5a) ↔ (65 ≤ b.val ∧ b.val ≤ 90) := by
    rw [UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le, byte_toNat]; rfl
  simp only [h1]
  by_cases h : 65 ≤ b.val
  · rw [ite_eq_left (by scalar_tac)]
    by_cases h2 : b.val ≤ 90
    · rw [ite_eq_left (by scalar_tac), ite_eq_left ⟨h, h2⟩]
      step as ⟨c, hc⟩
      rw [← UInt8.toNat_inj, UInt8.toNat_add, byte_toNat, byte_toNat, hc]
      simp; omega
    · rw [ite_eq_right (by scalar_tac), ite_eq_right (by omega)]; simp
  · rw [ite_eq_right (by scalar_tac), ite_eq_right (by omega)]; simp

theorem same_spec (a b : Slice Std.U8) : names.same a b ⦃ x =>
    x = true ↔ (bytes a.val).map lower = (bytes b.val).map lower ⦄ := by
  unfold names.same
  have hlen : (Slice.len a != Slice.len b) = decide (a.length ≠ b.length) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, ne_eq, UScalar.eq_equiv]; rfl
  simp only [hlen, decide_eq_true_eq]
  by_cases hl : a.length = b.length
  swap
  · rw [ite_eq_left hl]
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    intro h
    have := congrArg List.length h
    simp [bytes] at this
    exact hl this
  rw [ite_eq_right (by simpa using hl)]
  unfold names.same_loop
  apply loop.spec_decr_nat (fun (j : Std.Usize) => a.length - j.val)
    (fun j => j.val ≤ a.length ∧
      ((bytes a.val).map lower = (bytes b.val).map lower ↔
        (suffix a j.val).map lower = (suffix b j.val).map lower))
  · rintro j ⟨hj, he⟩
    rw [he]
    unfold names.same_loop.body
    by_cases hlt : j.val < a.length
    · rw [ite_eq_left (by scalar_tac), index_usize_spec a j hlt, bind_ok]
      refine WP.spec_bind (lower_spec _) ?_
      intro x hx
      rw [index_usize_spec b j (by omega), bind_ok]
      refine WP.spec_bind (lower_spec _) ?_
      intro y hy
      rw [suffix_cons a _ hlt, suffix_cons b _ (by omega), List.map_cons, List.map_cons, ← hx, ← hy,
        List.cons.injEq]
      by_cases hxy : x = y
      · subst hxy
        simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
        refine WP.spec_bind (usize_succ (n := Slice.len a) (by simpa using hlt)) ?_
        intro k hk
        simp only [WP.spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [true_and, hk]
      · have : byte x ≠ byte y := fun h => hxy (UScalar.eq_of_val_eq (by
          rw [← byte_toNat, ← byte_toNat, h]))
        simp [hxy, this]
    · rw [ite_eq_right (by scalar_tac)]
      simp only [WP.spec_ok]
      rw [suffix_nil a _ (by omega), suffix_nil b _ (by omega)]; simp
  · exact ⟨by simp, by simp [suffix]⟩

/-! ## Labels -/

theorem dot_from_spec (s : Slice Std.U8) (i : Std.Usize) (hi : i.val ≤ s.length) :
    names.dot_from s i ⦃ o => match o with
      | none => (0x2e : UInt8) ∉ suffix s i.val
      | some j => ∃ pre rest, suffix s i.val = pre ++ 0x2e :: rest ∧ (0x2e : UInt8) ∉ pre ∧
          j.val = i.val + pre.length ∧ j.val < s.length ∧ suffix s j.val = 0x2e :: rest ⦄ := by
  unfold names.dot_from names.dot_from_loop
  apply loop.spec_decr_nat (fun (j : Std.Usize) => s.length - j.val)
    (fun j => j.val ≤ s.length ∧ ∃ pre, suffix s i.val = pre ++ suffix s j.val ∧
      (0x2e : UInt8) ∉ pre ∧ j.val = i.val + pre.length)
  · rintro j ⟨hj, pre, he, hp, hl⟩
    unfold names.dot_from_loop.body
    by_cases hlt : j.val < s.length
    · have hs := suffix_cons s j.val hlt
      rw [ite_eq_left (by scalar_tac), index_usize_spec s j hlt, bind_ok]
      by_cases hd : s.val[j.val]! = 46#u8
      · simp only [hd, ite_true, WP.spec_ok]
        rw [hd] at hs
        have hb : byte 46#u8 = 0x2e := rfl
        rw [hb] at hs
        exact ⟨pre, _, by rw [he, hs], hp, hl, hlt, hs⟩
      · simp only [hd, ite_false]
        refine WP.spec_bind (usize_succ (n := Slice.len s) (by simpa using hlt)) ?_
        intro k hk
        simp only [WP.spec_ok]
        refine ⟨⟨by omega, pre ++ [byte (s.val[j.val]!)], ?_, ?_, by simp; omega⟩, by omega⟩
        · rw [he, hs, hk]; simp
        · simp only [List.mem_append, List.mem_singleton, not_or]
          refine ⟨hp, fun h => hd (UScalar.eq_of_val_eq ?_)⟩
          rw [← byte_toNat, ← h]; rfl
    · rw [ite_eq_right (by scalar_tac)]
      simp only [WP.spec_ok]
      rw [he, suffix_nil s _ (by omega)]; simpa using hp
  · exact ⟨hi, [], by simp, by simp, by simp⟩

/-- An octet `validLabel` allows. -/
def labelOctet (b : UInt8) : Bool := isAlpha b ∨ isDigit b ∨ b = 0x2d ∨ b = 0x5f

theorem mark_octet (b : Std.U8) : (match b with
    | 45#uscalar => ok true
    | 95#uscalar => ok true
    | _ => ok false) ⦃ x => x = decide (b.val = 45 ∨ b.val = 95) ⦄ := by
  split
  · simp only [WP.spec_ok]; rfl
  · simp only [WP.spec_ok]; rfl
  · rename_i h4 h5
    have h4' : b.val ≠ 45 := fun h => h4 (UScalar.eq_of_val_eq h)
    have h5' : b.val ≠ 95 := fun h => h5 (UScalar.eq_of_val_eq h)
    simp [h4', h5']

theorem label_octet_spec (b : Std.U8) :
    names.is_label_octet b ⦃ x => x = labelOctet (byte b) ⦄ := by
  have le : ∀ k : Std.U8, (b ≤ k) = (b.val ≤ k.val) := fun k => rfl
  have ge : ∀ k : Std.U8, (k ≤ b) = (k.val ≤ b.val) := fun k => rfl
  have v : (97#u8).val = 97 ∧ (122#u8).val = 122 ∧ (65#u8).val = 65 ∧ (90#u8).val = 90 ∧
      (48#u8).val = 48 ∧ (57#u8).val = 57 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := v
  have hs : labelOctet (byte b) = decide ((97 ≤ b.val ∧ b.val ≤ 122) ∨ (65 ≤ b.val ∧ b.val ≤ 90) ∨
      (48 ≤ b.val ∧ b.val ≤ 57) ∨ b.val = 45 ∨ b.val = 95) := by
    rw [Bool.eq_iff_iff]
    simp only [labelOctet, isAlpha, isDigit, decide_eq_true_eq, byte_eq_lit _ 0x2d,
      byte_eq_lit _ 0x5f, byte_le_lit, byte_le_lit']
    constructor
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ | h | h)
      · exact .inr (.inl ⟨h1, h2⟩)
      · exact .inl ⟨h1, h2⟩
      · exact .inr (.inr (.inl ⟨h1, h2⟩))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr h)))
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h)
      · exact .inl (.inr ⟨h1, h2⟩)
      · exact .inl (.inl ⟨h1, h2⟩)
      · exact .inr (.inl ⟨h1, h2⟩)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
  rw [hs]
  unfold names.is_label_octet
  simp only [le, ge, v0, v1, v2, v3, v4, v5]
  clear le ge hs v0 v1 v2 v3 v4 v5
  by_cases h1 : 97 ≤ b.val ∧ b.val ≤ 122
  · simp only [h1.1, h1.2, ite_true, WP.spec_ok]; simp
  by_cases h2 : 65 ≤ b.val ∧ b.val ≤ 90
  · simp only [h2.1, h2.2, show ¬ 97 ≤ b.val by omega, ite_true, ite_false, WP.spec_ok]; simp
  by_cases h3 : 48 ≤ b.val ∧ b.val ≤ 57
  · simp only [h3.1, h3.2, show ¬ 97 ≤ b.val by omega, show ¬ 65 ≤ b.val by omega, ite_true,
      ite_false, WP.spec_ok]; simp
  have leaf : (match b with
      | 45#uscalar => ok true
      | 95#uscalar => ok true
      | _ => ok false) ⦃ x => x = decide ((97 ≤ b.val ∧ b.val ≤ 122) ∨
        (65 ≤ b.val ∧ b.val ≤ 90) ∨ (48 ≤ b.val ∧ b.val ≤ 57) ∨ b.val = 45 ∨ b.val = 95) ⦄ := by
    refine WP.spec_mono (mark_octet b) ?_
    rintro x rfl
    simp only [h1, h2, h3, false_or]
  split_ifs <;> first | exact leaf | omega

theorem splitOn_nil : labels [] = [[]] := rfl

theorem splitOn_cons (b : UInt8) (s : Bytes) :
    labels (b :: s) = if b = 0x2e then [] :: labels s else (labels s).modifyHead (List.cons b) := by
  simp only [labels, List.splitOn, List.splitOnP_cons, beq_iff_eq]

theorem labels_ne (s : Bytes) : labels s ≠ [] := List.splitOnP_ne_nil _ _

/-- `validDnsName`'s labels, where the octets of the first label read so far are `cur`. -/
def labelsOk (cur rest : Bytes) : Bool :=
  let ls := (labels rest).modifyHead (cur ++ ·)
  ls.all validLabel ∧ !(ls.getLastD []).all isDigit

theorem labelsOk_nil (cur : Bytes) : labelsOk cur [] = (validLabel cur && !cur.all isDigit) := by
  rw [Bool.eq_iff_iff]; simp [labelsOk, splitOn_nil]

theorem labelsOk_dot (cur rest : Bytes) :
    labelsOk cur (0x2e :: rest) = (validLabel cur && labelsOk [] rest) := by
  obtain ⟨l, ls, h⟩ := List.exists_cons_of_ne_nil (labels_ne rest)
  simp [labelsOk, splitOn_cons, h, List.getLastD_cons, Bool.and_assoc]

theorem labelsOk_cons (cur rest : Bytes) {b : UInt8} (hb : b ≠ 0x2e) :
    labelsOk cur (b :: rest) = labelsOk (cur ++ [b]) rest := by
  obtain ⟨l, ls, h⟩ := List.exists_cons_of_ne_nil (labels_ne rest)
  simp [labelsOk, splitOn_cons, h, hb]

theorem labelsOk_bad (cur rest : Bytes) {b : UInt8} (hb : b ∈ cur) (hl : labelOctet b = false) :
    labelsOk cur rest = false := by
  obtain ⟨l, ls, h⟩ := List.exists_cons_of_ne_nil (labels_ne rest)
  have : validLabel (cur ++ l) = false := by
    rw [validLabel, decide_eq_false_iff_not]
    rintro ⟨_, _, _, _, h⟩
    rw [List.all_eq_true] at h
    have := h b (by simp [hb])
    rw [labelOctet] at hl
    rw [hl] at this; cases this
  simp [labelsOk, h, this]

theorem seg_snoc (s : Slice Std.U8) {a b : Nat} (hab : a ≤ b) (hb : b < s.length) :
    seg s a (b + 1) = seg s a b ++ [byte (s.val[b]!)] := by
  have h1 : b + 1 - a = (b - a) + 1 := by omega
  have h2 : (suffix s a).drop (b - a) = suffix s b := by
    simp [suffix, List.drop_drop]; congr 1; omega
  rw [seg, h1, List.take_add, h2, suffix_cons s b hb]; rfl

theorem is_label_spec (s : Slice Std.U8) (a b : Std.Usize) (hab : a.val ≤ b.val)
    (hb : b.val ≤ s.length) (hl : (seg s a.val b.val).all labelOctet) :
    names.is_label s a b ⦃ x => x = validLabel (seg s a.val b.val) ⦄ := by
  have hlen := seg_length s a.val b.val hb
  unfold names.is_label
  have hm : names.MAX_LABEL_OCTETS.val = 63 := by simp [names.MAX_LABEL_OCTETS]
  by_cases hlt : a.val < b.val
  · rw [ite_eq_left (by scalar_tac)]
    step as ⟨n, hn⟩
    by_cases h63 : n.val ≤ 63
    · rw [ite_eq_left (by scalar_tac), index_usize_spec s a (by omega), bind_ok]
      have hh : (seg s a.val b.val).head? = some (byte (s.val[a.val]!)) := by
        rw [seg, suffix_cons s a.val (by omega),
          show b.val - a.val = (b.val - a.val - 1) + 1 by omega, List.take_succ_cons]; rfl
      have hg : (seg s a.val b.val).getLast? = some (byte (s.val[b.val - 1]!)) := by
        have := seg_snoc s (a := a.val) (b := b.val - 1) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at this
        rw [this]; simp
      have hne : ∀ x : Std.U8, (byte x = 0x2d) = (x = 45#u8) := fun x => by
        rw [UScalar.eq_equiv, byte_eq_lit]; rfl
      have hall : (seg s a.val b.val).all
          (fun b => decide (isAlpha b ∨ isDigit b ∨ b = 0x2d ∨ b = 0x5f)) = true := hl
      have hv : validLabel (seg s a.val b.val) =
          (decide (s.val[a.val]! ≠ 45#u8) && decide (s.val[b.val - 1]! ≠ 45#u8)) := by
        rw [validLabel, hh, hg, hlen, hall, Bool.eq_iff_iff]
        simp only [ne_eq, Option.some.injEq, hne, decide_eq_true_eq, Bool.and_eq_true, and_true]
        constructor
        · rintro ⟨_, _, h⟩; exact h
        · intro h; exact ⟨by omega, by omega, h⟩
      rw [hv]
      by_cases h1 : s.val[a.val]! = 45#u8
      · simp [h1]
      · rw [ite_eq_left (by simpa using h1)]
        step as ⟨k, hk⟩
        rw [index_usize_spec s k (by omega), bind_ok, hk]
        simp only [WP.spec_ok, h1, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
        rw [Bool.eq_iff_iff]; simp
    · rw [ite_eq_right (by scalar_tac)]
      simp only [WP.spec_ok]
      symm
      rw [validLabel, decide_eq_false_iff_not, hlen]
      rintro ⟨_, h, _⟩; omega
  · rw [ite_eq_right (by scalar_tac)]
    simp only [WP.spec_ok]
    symm
    rw [validLabel, decide_eq_false_iff_not, hlen]
    rintro ⟨h, _⟩; omega

theorem valid_dns_name_spec (s : Slice Std.U8) :
    names.valid_dns_name s ⦃ x => x = validDnsName (bytes s.val) ⦄ := by
  unfold names.valid_dns_name
  have hm : names.MAX_DNS_NAME_OCTETS.val = 253 := by simp [names.MAX_DNS_NAME_OCTETS]
  have hl : (bytes s.val).length = s.length := by simp [bytes, Slice.length]
  have hv : validDnsName (bytes s.val) =
      (decide (s.length ≤ 253) && labelsOk [] (bytes s.val)) := by
    obtain ⟨l, ls, h⟩ := List.exists_cons_of_ne_nil (labels_ne (bytes s.val))
    rw [Bool.eq_iff_iff]
    simp [validDnsName, labelsOk, hl, h]
  rw [hv]
  by_cases h : s.length ≤ 253
  swap
  · rw [ite_eq_left (by scalar_tac)]; simp [h]
  rw [ite_eq_right (by scalar_tac)]
  simp only [h, decide_true, Bool.true_and]
  unfold names.valid_dns_name_loop
  apply loop.spec_decr_nat (fun (x : Std.Usize × Bool × Std.Usize) => s.length - x.2.2.val)
    (fun x => x.1.val ≤ x.2.2.val ∧ x.2.2.val ≤ s.length ∧
      (seg s x.1.val x.2.2.val).all labelOctet = true ∧
      x.2.1 = (seg s x.1.val x.2.2.val).all isDigit ∧
      labelsOk [] (bytes s.val) = labelsOk (seg s x.1.val x.2.2.val) (suffix s x.2.2.val))
  · rintro ⟨a, d, i⟩ ⟨hai, hi, hall, hd, he⟩
    simp only [uncurry_apply_pair] at hai hi hall hd he ⊢
    subst hd
    rw [he]
    unfold names.valid_dns_name_loop.body
    by_cases hlt : i.val < s.length
    · have hs := suffix_cons s i.val hlt
      rw [ite_eq_left (by scalar_tac), index_usize_spec s i hlt, bind_ok, hs]
      by_cases hdot : s.val[i.val]! = 46#u8
      · simp only [hdot, ite_true]
        have hb : byte 46#u8 = 0x2e := rfl
        rw [hb, labelsOk_dot]
        refine WP.spec_bind (is_label_spec s a i hai hi hall) ?_
        rintro _ rfl
        cases hvl : validLabel (seg s a.val i.val) with
        | false => simp
        | true =>
          simp only [ite_true, Bool.true_and]
          refine WP.spec_bind (usize_succ (n := Slice.len s) (by simpa using hlt)) ?_
          intro k hk
          simp only [WP.spec_ok]
          refine ⟨⟨le_refl _, by omega, ?_, ?_, ?_⟩, by omega⟩
          · rw [seg_self]; rfl
          · rw [seg_self]; rfl
          · rw [seg_self, hk]
      · simp only [hdot, ite_false]
        have hb : byte (s.val[i.val]!) ≠ 0x2e := fun h => hdot (UScalar.eq_of_val_eq (by
          rw [← byte_toNat, h]; rfl))
        rw [labelsOk_cons _ _ hb]
        refine WP.spec_bind (label_octet_spec _) ?_
        rintro _ rfl
        cases hlo : labelOctet (byte (s.val[i.val]!)) with
        | false =>
          rw [labelsOk_bad _ _ (List.mem_append_right _ (List.mem_singleton_self _)) hlo]; simp
        | true =>
          simp only [ite_true, core.num.U8.is_ascii_digit, bind_ok]
          refine WP.spec_bind (usize_succ (n := Slice.len s) (by simpa using hlt)) ?_
          intro k hk
          have hdig : decide (0x30 ≤ (s.val[i.val]!).val ∧ (s.val[i.val]!).val ≤ 0x39) =
              isDigit (byte (s.val[i.val]!)) := by
            rw [isDigit]; simp only [byte_le_lit, byte_le_lit']; rfl
          simp only [WP.spec_ok, hk, seg_snoc s hai hlt, List.all_append, hall, hdig]
          refine ⟨⟨by omega, by omega, ?_, by simp, trivial⟩, by omega⟩
          simp only [List.all_cons, hlo, List.all_nil, Bool.and_self]
    · have hie : i.val = s.length := by omega
      rw [ite_eq_right (by scalar_tac), suffix_nil s _ (by omega), labelsOk_nil]
      have hi' : i = Slice.len s := UScalar.eq_of_val_eq (by simpa using hie)
      subst hi'
      refine WP.spec_bind (is_label_spec s a _ hai (by simp) hall) ?_
      rintro _ rfl
      cases validLabel (seg s a.val (Slice.len s).val) <;>
        cases (seg s a.val (Slice.len s).val).all isDigit <;> simp only [Bool.false_eq_true,
          ite_true, ite_false, WP.spec_ok, Bool.false_and, Bool.true_and, Bool.not_true,
          Bool.not_false, not_true, not_false_eq_true, decide_true, decide_false]
  · exact ⟨le_refl _, by simp, by simp [seg], by simp [seg], by simp [seg, suffix]⟩

/-! ## Slices -/

/-- The octets from `i` on, as a slice. -/
theorem tail_slice (s : Slice Std.U8) (i : Std.Usize) (hi : i.val ≤ s.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s
      { start := i } ⦃ t => bytes t.val = suffix s i.val ⦄ := by
  refine WP.spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
    { start := i } s hi) ?_
  intro t ht
  rw [ht.1]; simp [bytes, suffix, List.map_drop]

theorem head_slice (s : Slice Std.U8) (i : Std.Usize) (hi : i.val ≤ s.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s
      { «end» := i } ⦃ t => bytes t.val = (bytes s.val).take i.val ⦄ := by
  refine WP.spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    { «end» := i } s hi) ?_
  intro t ht
  simp [bytes, ht]

/-- An octet is the specification's `byte c` exactly when it is `c`. -/
theorem byte_is (b c : Std.U8) : (byte b = byte c) = (b = c) :=
  propext ⟨fun h => UScalar.eq_of_val_eq (by rw [← byte_toNat, ← byte_toNat, h]), fun h => by rw [h]⟩

theorem is_wildcard_spec (s : Slice Std.U8) : names.is_wildcard s ⦃ x =>
    x = true ↔ 2 ≤ s.length ∧ bytes s.val = 0x2a :: 0x2e :: suffix s 2 ⦄ := by
  unfold names.is_wildcard
  by_cases h : 2 ≤ s.length
  · rw [ite_eq_left (by scalar_tac), index_usize_spec s _ (by scalar_tac), bind_ok]
    have h0 := suffix_cons s 0 (by omega)
    have h1 := suffix_cons s 1 (by omega)
    rw [h1] at h0
    have hs : bytes s.val = byte s.val[0]! :: byte s.val[1]! :: suffix s 2 := by
      rw [← h0]; simp [suffix]
    have e0 : (byte s.val[0]! = 0x2a) = (s.val[0]! = 42#u8) := byte_is _ 42#u8
    have e1 : (byte s.val[1]! = 0x2e) = (s.val[1]! = 46#u8) := byte_is _ 46#u8
    rw [hs, List.cons.injEq, List.cons.injEq, e0, e1, and_iff_left rfl, and_iff_right h,
      show (0#usize : Std.Usize).val = 0 from rfl]
    by_cases ha : s.val[0]! = 42#u8
    · rw [ite_eq_left ha, index_usize_spec s _ (by scalar_tac), bind_ok,
        show (1#usize : Std.Usize).val = 1 from rfl]
      simp only [WP.spec_ok, decide_eq_true_eq, ha, true_and]
    · rw [ite_eq_right ha]; simp only [WP.spec_ok, ha, false_and, Bool.false_eq_true]
  · rw [ite_eq_right (by scalar_tac)]; simp [h]

theorem labels_two (s : Bytes) : 2 ≤ (labels s).length ↔ (0x2e : UInt8) ∈ s := by
  induction s with
  | nil => simp [splitOn_nil]
  | cons b s ih =>
    rw [splitOn_cons]
    by_cases hb : b = 0x2e
    · have := List.length_pos_iff.mpr (labels_ne s)
      simp [hb]; omega
    · rw [ite_eq_right hb, List.length_modifyHead, ih]; simp [Ne.symm hb]

theorem wild_spec (r : Bytes) : validPresentedDns (0x2a :: 0x2e :: r) =
    (validDnsName r && decide ((0x2e : UInt8) ∈ r)) := by
  rw [Bool.eq_iff_iff]
  simp only [validPresentedDns, ge_iff_le, labels_two, Bool.and_eq_true, decide_eq_true_eq]

theorem not_wild_spec {s : Bytes} (h : ∀ r, s ≠ 0x2a :: 0x2e :: r) :
    validPresentedDns s = validDnsName s := by
  unfold validPresentedDns
  split
  · exact absurd rfl (h _)
  · rfl

theorem not_wild {s : Slice Std.U8} (h : ¬(2 ≤ s.length ∧ bytes s.val = 0x2a :: 0x2e :: suffix s 2)) :
    ∀ r, bytes s.val ≠ 0x2a :: 0x2e :: r := by
  intro r hr
  have hl := congrArg List.length hr
  simp only [bytes_length, List.length_cons] at hl
  have h2 : suffix s 2 = r := by simp [suffix, hr]
  exact h ⟨by simp only [Slice.length]; omega, by rw [h2, hr]⟩

theorem valid_presented_spec (s : Slice Std.U8) :
    names.valid_presented_dns s ⦃ x => x = validPresentedDns (bytes s.val) ⦄ := by
  unfold names.valid_presented_dns
  refine WP.spec_bind (is_wildcard_spec s) ?_
  intro w hw
  cases w with
  | true =>
    obtain ⟨h2, hs⟩ := hw.mp rfl
    simp only [ite_true]
    refine WP.spec_bind (tail_slice s 2#usize h2) ?_
    intro t ht
    refine WP.spec_bind (valid_dns_name_spec t) ?_
    rintro _ rfl
    rw [hs, wild_spec, ht, show (2#usize : Std.Usize).val = 2 from rfl]
    cases validDnsName (suffix s 2) with
    | false => simp
    | true =>
      simp only [ite_true, Bool.true_and]
      refine WP.spec_bind (dot_from_spec s 2#usize h2) ?_
      intro o ho
      rw [show (2#usize : Std.Usize).val = 2 from rfl] at ho
      cases o with
      | none => simp only at ho; simp [core.option.Option.is_some, ho]
      | some j =>
        obtain ⟨pre, rest, h, _⟩ := ho
        simp [core.option.Option.is_some, h]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [not_wild_spec (not_wild (fun h => by simpa using hw.mpr h))]
    exact valid_dns_name_spec s

theorem reference_spec (s : Slice Std.U8) :
    names.reference_dns_name s ⦃ x => x.map (fun t => bytes t.val) = referenceDnsName? (bytes s.val) ⦄ := by
  have hspec : referenceDnsName? (bytes s.val) =
      (let t := if (bytes s.val).getLast? = some 0x2e then (bytes s.val).take (s.length - 1)
        else (bytes s.val).take s.length
       if validDnsName t then some t else none) := by
    have hl : (bytes s.val).length = s.length := bytes_length _
    rw [referenceDnsName?, List.dropLast_eq_take, ← hl, List.take_length]
  unfold names.reference_dns_name
  rw [hspec, slice_is_empty, bind_ok]
  have tailE : ∀ e : Std.Usize, e.val ≤ s.length → (do
      let «name» ← core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s { «end» := e }
      let b1 ← names.valid_dns_name «name»
      if b1 then ok (some «name») else ok none) ⦃ x => x.map (fun t : Slice Std.U8 => bytes t.val) =
        if validDnsName ((bytes s.val).take e.val) then some ((bytes s.val).take e.val) else none ⦄ := by
    intro e he
    refine WP.spec_bind (head_slice s e he) ?_
    intro t ht
    refine WP.spec_bind (valid_dns_name_spec t) ?_
    rintro _ rfl
    rw [← ht]
    cases validDnsName (bytes t.val) <;> simp
  by_cases hn : s.val = []
  · simp only [hn, decide_true, ite_true, bind_ok]
    refine WP.spec_mono (tailE _ (le_refl _)) ?_
    intro x hx
    rw [hx]; simp [bytes, hn]
  · have hp : 0 < s.length := List.length_pos_iff.mpr hn
    simp only [hn, decide_false, Bool.false_eq_true, ite_false, bind_assoc]
    step as ⟨k, hk⟩
    rw [index_usize_spec s k (by scalar_tac), bind_ok]
    have hk' : k.val = s.length - 1 := by scalar_tac
    have hg : (bytes s.val).getLast? = some (byte (s.val[k.val]!)) := by
      rw [hk', List.getLast?_eq_getElem?, bytes_length]
      have : s.val.length - 1 < s.val.length := by simp only [Slice.length] at hp; omega
      simp [bytes, Slice.length, this]
    have hd : (byte (s.val[k.val]!) = 0x2e) = (s.val[k.val]! = 46#u8) := byte_is _ 46#u8
    rw [hg]
    simp only [Option.some.injEq, hd]
    by_cases hdot : s.val[k.val]! = 46#u8
    · simp only [hdot, ite_true]
      step as ⟨e, he⟩
      refine WP.spec_mono (tailE e (by scalar_tac)) ?_
      intro x hx
      rw [hx, show e.val = s.length - 1 by scalar_tac]
    · simp only [hdot, ite_false, bind_ok]
      exact tailE _ (le_refl _)

theorem labels_injective : ∀ {s t : Bytes}, labels s = labels t → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by
    obtain ⟨l, ls, hl⟩ := List.exists_cons_of_ne_nil (labels_ne t)
    rw [splitOn_nil, splitOn_cons, hl] at h
    split at h <;> simp at h
  | b :: s, [], h => by
    obtain ⟨l, ls, hl⟩ := List.exists_cons_of_ne_nil (labels_ne s)
    rw [splitOn_nil, splitOn_cons, hl] at h
    split at h <;> simp at h
  | b :: s, c :: t, h => by
    obtain ⟨l, ls, hl⟩ := List.exists_cons_of_ne_nil (labels_ne s)
    obtain ⟨l', ls', hl'⟩ := List.exists_cons_of_ne_nil (labels_ne t)
    rw [splitOn_cons, splitOn_cons] at h
    by_cases hb : b = 0x2e <;> by_cases hc : c = 0x2e <;>
      simp only [hb, hc, ite_true, ite_false, hl, hl', List.modifyHead_cons, List.cons.injEq,
        reduceCtorEq, false_and] at h
    · rw [hb, hc, labels_injective (hl.trans (by rw [hl', h.2.1, h.2.2]))]
    · rw [h.1.1, labels_injective (hl.trans (by rw [hl', h.1.2, h.2]))]

theorem lower_dot (b : UInt8) : lower b = 0x2e ↔ b = 0x2e := by
  revert b; decide +kernel

theorem labels_lower (s : Bytes) : labels (s.map lower) = (labels s).map (·.map lower) := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    obtain ⟨l, ls, hl⟩ := List.exists_cons_of_ne_nil (labels_ne s)
    rw [List.map_cons, splitOn_cons, splitOn_cons, ih, hl]
    by_cases hb : b = 0x2e
    · simp [hb, (lower_dot 0x2e).mpr rfl]
    · simp [hb, mt (lower_dot b).mp hb]

/-- The label match of `dnsMatches` on the labels after the first. -/
theorem zip_rest : ∀ (ps rs : List Bytes) (k : Nat), ps.length = rs.length →
    (((ps.zip rs).zipIdx (k + 1)).all fun ((p, r), i) => decide ((i = 0 ∧ p = [0x2a]) ∨ p = r)) =
      decide (ps = rs)
  | [], [], _, _ => rfl
  | p :: ps, r :: rs, k, h => by
    have := zip_rest ps rs (k + 1) (by simpa using h)
    rw [List.zip_cons_cons, List.zipIdx_cons, List.all_cons, this, Bool.eq_iff_iff]
    simp

theorem labels_match (p r : Bytes) (ps rs : List Bytes) :
    ((p :: ps).length == (r :: rs).length && ((p :: ps).zip (r :: rs)).zipIdx.all
      fun x => decide ((x.2 = 0 ∧ x.1.1 = [0x2a]) ∨ x.1.1 = x.1.2)) =
      decide ((p = [0x2a] ∨ p = r) ∧ ps = rs) := by
  by_cases h : ps.length = rs.length
  · rw [List.zip_cons_cons, List.zipIdx_cons, List.all_cons]
    refine (congrArg (fun z => _ && (_ && z)) (zip_rest ps rs 0 h)).trans ?_
    rw [Bool.eq_iff_iff]
    simp [h]
  · have : ps ≠ rs := fun e => h (by rw [e])
    rw [Bool.eq_iff_iff]
    simp [h, this]

theorem dns_matches_spec (p r : Slice Std.U8) :
    names.dns_matches p r ⦃ x => x = dnsMatches (bytes p.val) (bytes r.val) ⦄ := by
  unfold names.dns_matches
  refine WP.spec_bind (valid_presented_spec p) ?_
  rintro _ rfl
  unfold dnsMatches
  cases hv : validPresentedDns (bytes p.val) with
  | false => simp
  | true =>
  simp only [ite_true, Bool.true_and, labels_lower]
  obtain ⟨q, qs, hq⟩ := List.exists_cons_of_ne_nil (labels_ne (bytes r.val))
  refine WP.spec_bind (is_wildcard_spec p) ?_
  intro w hw
  cases w with
  | true =>
    obtain ⟨h2, hs⟩ := hw.mp rfl
    have hlp : labels (bytes p.val) = [0x2a] :: labels (suffix p 2) := by
      rw [hs, splitOn_cons, splitOn_cons]; rfl
    rw [hs, wild_spec, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [ite_true]
    rw [hlp, hq, List.map_cons (l := labels (suffix p 2)), List.map_cons (l := qs), labels_match]
    have hstar : List.map lower [0x2a] = [0x2a] := rfl
    rw [hstar]
    simp only [true_or, true_and]
    refine WP.spec_bind (dot_from_spec r 0#usize (by simp)) ?_
    intro o ho
    have hz : suffix r (0#usize : Std.Usize).val = bytes r.val := by simp [suffix]
    rw [hz] at ho
    cases o with
    | none =>
      simp only at ho
      simp only [WP.spec_ok]
      symm
      rw [decide_eq_false_iff_not]
      intro h
      have h1 := (labels_two (bytes r.val)).not.mpr ho
      have h3 := (labels_two (suffix p 2)).mpr hv.2
      have := congrArg List.length h
      rw [hq] at h1
      simp only [List.length_map, List.length_cons] at this h1; omega
    | some j =>
      obtain ⟨pre, rest, h, hp, hj0, hj, hjs⟩ := ho
      simp only
      refine WP.spec_bind (tail_slice p 1#usize (by scalar_tac)) ?_
      intro t ht
      refine WP.spec_bind (tail_slice r j (by omega)) ?_
      intro u hu
      refine WP.spec_mono (same_spec t u) ?_
      intro x hx
      have hpre : labels (pre ++ 0x2e :: rest) = pre :: labels rest := by
        clear h hjs hj0
        induction pre with
        | nil => simp [splitOn_cons]
        | cons b pre ih =>
          have hb : b ≠ 0x2e := fun e => hp (by simp [e])
          rw [List.cons_append, splitOn_cons, ite_eq_right hb, ih (fun e => hp (by simp [e]))]; rfl
      have hqs : qs = labels rest := by
        rw [h, hpre] at hq; exact (List.cons.inj hq).2.symm
      have h1 : suffix p 1 = 0x2e :: suffix p 2 := by
        have : suffix p 1 = (bytes p.val).drop 1 := rfl
        rw [this, hs]; rfl
      rw [ht, hu, hjs, show (1#usize : Std.Usize).val = 1 from rfl, h1, List.map_cons, List.map_cons,
        List.cons.injEq, and_iff_right rfl] at hx
      rw [Bool.eq_iff_iff, hx, decide_eq_true_eq, hqs, ← labels_lower, ← labels_lower]
      exact ⟨fun h => by rw [h], labels_injective⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have hnw := not_wild (fun h => by simpa using hw.mpr h)
    rw [not_wild_spec hnw] at hv
    obtain ⟨l, ls, hl⟩ := List.exists_cons_of_ne_nil (labels_ne (bytes p.val))
    rw [hl, hq, List.map_cons, List.map_cons, labels_match]
    have hstar : List.map lower l ≠ [0x2a] := by
      intro h
      have hl1 : validLabel l = true := by
        rw [validDnsName, decide_eq_true_eq, hl] at hv
        exact List.all_eq_true.mp hv.2.1 l (by simp)
      obtain ⟨c, rfl⟩ : ∃ c, l = [c] := List.length_eq_one_iff.mp (by
        have := congrArg List.length h; simpa using this)
      rw [validLabel, decide_eq_true_eq] at hl1
      have h1 := hl1.2.2.2.2
      simp only [List.all_cons, List.all_nil, Bool.and_true] at h1
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
      have : ∀ c : UInt8, lower c = 0x2a → labelOctet c = false := by decide +kernel
      have := this c h
      rw [labelOctet, h1] at this; cases this
    refine WP.spec_mono (same_spec p r) ?_
    intro x hx
    rw [Bool.eq_iff_iff, hx, decide_eq_true_eq]
    constructor
    · intro h
      have := congrArg labels h
      rw [labels_lower, labels_lower, hl, hq, List.map_cons, List.map_cons, List.cons.injEq] at this
      exact ⟨.inr this.1, this.2⟩
    · rintro ⟨h | h, h'⟩
      · exact absurd h hstar
      · apply labels_injective
        rw [labels_lower, labels_lower, hl, hq, List.map_cons, List.map_cons, h, h']

theorem valid_constraint_spec (b : Slice Std.U8) :
    names.valid_dns_constraint b ⦃ x => x = validDnsConstraint (bytes b.val) ⦄ := by
  unfold names.valid_dns_constraint validDnsConstraint
  rw [slice_is_empty, bind_ok]
  by_cases hn : b.val = []
  · simp [hn, bytes]
  have hp : 0 < b.length := List.length_pos_iff.mpr hn
  simp only [hn, decide_false, Bool.false_eq_true, ite_false]
  refine WP.spec_bind (valid_dns_name_spec b) ?_
  rintro _ rfl
  have hc := suffix_cons b 0 hp
  have h0 : suffix b 0 = bytes b.val := by simp [suffix]
  rw [h0] at hc
  have he : (bytes b.val).isEmpty = false := by rw [hc]; rfl
  cases hv : validDnsName (bytes b.val) with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ite_false, he, false_or]
    rw [index_usize_spec b _ (by simpa using hp), bind_ok, show (0#usize : Std.Usize).val = 0 from rfl]
    have hh : (bytes b.val).head? = some (byte b.val[0]!) := by rw [hc]; rfl
    have hd : (bytes b.val).drop 1 = suffix b 1 := rfl
    have e1 : (byte b.val[0]! = 0x2e) = (b.val[0]! = 46#u8) := byte_is _ 46#u8
    rw [hh, hd]
    simp only [Option.some.injEq, e1]
    by_cases h1 : b.val[0]! = 46#u8
    · simp only [h1, ite_true, true_and]
      refine WP.spec_bind (tail_slice b 1#usize (by scalar_tac)) ?_
      intro t ht
      refine WP.spec_mono (valid_dns_name_spec t) ?_
      rintro _ rfl
      rw [ht]; simp
    · simp only [h1, ite_false, false_and, decide_false, WP.spec_ok]

theorem ip_within_spec (a b : Slice Std.U8) (ha : 2 * a.length ≤ Usize.max) :
    names.ip_within a b ⦃ x => x = ipWithin (bytes a.val) (bytes b.val) ⦄ := by
  unfold names.ip_within
  have hla : (bytes a.val).length = a.length := bytes_length _
  have hlb : (bytes b.val).length = b.length := bytes_length _
  step as ⟨m, hm⟩
  have hm' : m.val = 2 * a.length := by scalar_tac
  unfold ipWithin
  simp only [hla, hlb]
  by_cases h : 2 * a.length = b.length
  swap
  · rw [ite_eq_left (by simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv]; scalar_tac)]
    simp [h]
  rw [ite_eq_right (by
    simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, not_not, hm', h, Slice.len_val])]
  simp only [h, beq_self_eq_true, Bool.true_and]
  set f : (UInt8 × UInt8) × UInt8 → Bool := fun x => x.1.1 &&& x.2 == x.1.2 &&& x.2 with hf
  have hz : (((bytes a.val).zip ((bytes b.val).take a.length)).zip ((bytes b.val).drop a.length)).all f =
      (((suffix a 0).zip ((suffix b 0).take (a.length - 0))).zip (suffix b (a.length + 0))).all f := by
    simp [suffix]
  rw [hz]
  unfold names.ip_within_loop
  apply loop.spec_decr_nat (fun (j : Std.Usize) => a.length - j.val)
    (fun j => j.val ≤ a.length ∧
      (((suffix a 0).zip ((suffix b 0).take (a.length - 0))).zip (suffix b (a.length + 0))).all f =
      (((suffix a j.val).zip ((suffix b j.val).take (a.length - j.val))).zip
        (suffix b (a.length + j.val))).all f)
  · rintro j ⟨hj, he⟩
    rw [he]
    unfold names.ip_within_loop.body
    by_cases hlt : j.val < a.length
    · rw [ite_eq_left (by scalar_tac)]
      step as ⟨k, hk⟩
      have hk' : k.val = a.length + j.val := by scalar_tac
      rw [index_usize_spec b k (by omega), bind_ok, index_usize_spec a j hlt, bind_ok,
        index_usize_spec b j (by omega)]
      simp only [lift, bind_ok]
      rw [suffix_cons a _ hlt, suffix_cons b j.val (by omega), suffix_cons b (a.length + j.val) (by omega),
        show a.length - j.val = (a.length - (j.val + 1)) + 1 by omega, List.take_succ_cons,
        List.zip_cons_cons, List.zip_cons_cons, List.all_cons, ← hk']
      have hand : ∀ x m : Std.U8, byte (x &&& m) = byte x &&& byte m := fun x m => by
        rw [← UInt8.toNat_inj, UInt8.toNat_and, byte_toNat, byte_toNat, byte_toNat, UScalar.val_and]
      have hhead : f ((byte a.val[j.val]!, byte b.val[j.val]!), byte b.val[k.val]!) =
          decide (a.val[j.val]! &&& b.val[k.val]! = b.val[j.val]! &&& b.val[k.val]!) := by
        rw [hf]; simp only [← hand]
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, byte_is]
      rw [hhead]
      by_cases heq : a.val[j.val]! &&& b.val[k.val]! = b.val[j.val]! &&& b.val[k.val]!
      · rw [ite_eq_right (by simp only [bne_iff_ne, ne_eq, not_not]; exact heq)]
        refine WP.spec_bind (usize_succ (n := Slice.len a) (by simpa using hlt)) ?_
        intro i hi
        simp only [WP.spec_ok]
        refine ⟨by omega, ?_, by omega⟩
        rw [decide_eq_true heq, Bool.true_and, hi, hk']; rfl
      · rw [ite_eq_left (by simp only [bne_iff_ne, ne_eq]; exact heq)]
        simp only [WP.spec_ok, decide_eq_false heq, Bool.false_and]
    · rw [ite_eq_right (by scalar_tac)]
      simp only [WP.spec_ok]
      rw [suffix_nil a _ (by omega)]; rfl
  · exact ⟨by simp, rfl⟩

theorem same_lower {a b : Slice Std.U8} {x : Bytes} {y : Bytes} (ha : bytes a.val = x)
    (hb : bytes b.val = y) :
    names.same a b ⦃ r => r = (x.map lower == y.map lower) ⦄ := by
  refine WP.spec_mono (same_spec a b) ?_
  intro r hr
  rw [Bool.eq_iff_iff, hr, beq_iff_eq, ha, hb]

theorem lower_star (b : UInt8) : lower b = 0x2a ↔ b = 0x2a := by
  revert b; decide +kernel

theorem dns_within_spec (role : Bool) (n b : Slice Std.U8) :
    names.dns_within role n b ⦃ x => x = dnsWithin role (bytes n.val) (bytes b.val) ⦄ := by
  unfold names.dns_within dnsWithin
  have hln : ((bytes n.val).map lower).length = n.length := by simp [bytes, Slice.length]
  have hlb : ((bytes b.val).map lower).length = b.length := by simp [bytes, Slice.length]
  simp only [hln, hlb]
  have z : (0#usize : Std.Usize).val = 0 := rfl
  have o : (1#usize : Std.Usize).val = 1 := rfl
  have hn0 : suffix n 0 = bytes n.val := by simp [suffix]
  have hb0 : suffix b 0 = bytes b.val := by simp [suffix]
  by_cases hgt : b.length < n.length
  · rw [ite_eq_left (by scalar_tac), ite_eq_left hgt, slice_is_empty, bind_ok]
    by_cases hbn : b.val = []
    · simp [hbn, bytes]
    have hp : 0 < b.length := List.length_pos_iff.mpr hbn
    have hbc := suffix_cons b 0 hp
    rw [hb0] at hbc
    have hie : ((bytes b.val).map lower).isEmpty = false := by rw [hbc]; rfl
    have hh : (((bytes b.val).map lower).head? = some 0x2e) = (b.val[0]! = 46#u8) := by
      rw [hbc, List.map_cons, List.head?_cons, Option.some.injEq, propext (lower_dot _)]
      exact byte_is _ 46#u8
    simp only [hbn, decide_false, Bool.false_eq_true, ite_false, hie, hh]
    rw [index_usize_spec b _ (by simpa using hp), bind_ok, z]
    by_cases hd : b.val[0]! = 46#u8
    · simp only [hd, ite_true]
      step as ⟨k, hk⟩
      have hk' : k.val = n.length - b.length := hk
      refine WP.spec_bind (tail_slice n k (by omega)) ?_
      intro t ht
      rw [← List.map_drop, ← hk']
      exact same_lower ht rfl
    · simp only [hd, ite_false]
      step as ⟨k, hk⟩
      step as ⟨i, hi⟩
      have hi' : i.val = n.length - b.length - 1 := by rw [hi, hk]; rfl
      rw [index_usize_spec n i (by omega), bind_ok, ← hi']
      have hg : (((bytes n.val).map lower).getD i.val 0 == 0x2e) = decide (n.val[i.val]! = 46#u8) := by
        have hin : i.val < n.val.length := by simp only [Slice.length] at *; omega
        have : ((bytes n.val).map lower).getD i.val 0 = lower (byte n.val[i.val]!) := by
          simp [bytes, List.getD, hin]
        rw [this, Bool.eq_iff_iff, beq_iff_eq, lower_dot, decide_eq_true_eq]
        exact Iff.of_eq (byte_is _ 46#u8)
      rw [hg]
      by_cases hdot : n.val[i.val]! = 46#u8
      · simp only [hdot, ite_true, decide_true, Bool.true_and]
        step as ⟨j, hj⟩
        refine WP.spec_bind (tail_slice n j (by omega)) ?_
        intro t ht
        rw [← List.map_drop, ← hj]
        exact same_lower ht rfl
      · simp only [hdot, ite_false, decide_false, Bool.false_and, WP.spec_ok]
  · rw [ite_eq_right (by scalar_tac), ite_eq_right hgt, slice_is_empty, bind_ok]
    by_cases hnn : n.val = []
    · simp only [hnn, decide_true, ite_true]
      refine WP.spec_mono (same_lower rfl rfl) ?_
      rintro _ rfl
      simp [hnn, bytes]
    have hp : 0 < n.length := List.length_pos_iff.mpr hnn
    have hnc := suffix_cons n 0 hp
    rw [hn0] at hnc
    simp only [hnn, decide_false, Bool.false_eq_true, ite_false]
    rw [index_usize_spec n _ (by simpa using hp), bind_ok, z]
    have hm : (bytes n.val).map lower = lower (byte n.val[0]!) :: (suffix n 1).map lower := by
      rw [hnc]; rfl
    by_cases hs : n.val[0]! = 42#u8
    · rw [ite_eq_right (by simp [hs])]
      have hl : lower (byte n.val[0]!) = 0x2a := by rw [hs]; rfl
      rw [hm, hl]
      simp only
      cases role with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and]
        have hpb : 0 < b.length := by omega
        have hbc := suffix_cons b 0 hpb
        rw [hb0] at hbc
        have hh : (((bytes b.val).map lower).head? = some 0x2e) ↔ b.val[0]! = 46#u8 := by
          rw [hbc, List.map_cons, List.head?_cons, Option.some.injEq, lower_dot]
          exact Iff.of_eq (byte_is _ 46#u8)
        rw [index_usize_spec b _ (by simpa using hpb), bind_ok, z]
        by_cases hd : b.val[0]! = 46#u8
        · rw [ite_eq_left hd]
          simp only [WP.spec_ok, hh.mpr hd, bne_self_eq_false, Bool.false_and]
        rw [ite_eq_right hd]
        have hne : (((bytes b.val).map lower).head? != some 0x2e) = true :=
          bne_iff_ne.mpr fun e => hd (hh.mp e)
        rw [hne, Bool.true_and]
        refine WP.spec_bind (dot_from_spec b 1#usize (by rw [o]; omega)) ?_
        intro q hq
        rw [o] at hq
        have hdl : ((bytes b.val).map lower).drop 1 = (suffix b 1).map lower := by
          rw [← List.map_drop]
        have hfd : ∀ s : Bytes, (s.map lower).findIdx? (fun x => decide (x = 0x2e)) =
            s.findIdx? (fun x => decide (x = 0x2e)) := by
          intro s
          rw [List.findIdx?_map]
          congr 1; funext x; simp [lower_dot]
        rw [hdl, hfd]
        cases q with
        | none =>
          simp only at hq
          have : (suffix b 1).findIdx? (fun x => decide (x = 0x2e)) = none := by
            rw [List.findIdx?_eq_none_iff]
            intro x hx
            exact decide_eq_false fun e => hq (by rw [← e]; exact hx)
          rw [this]; simp
        | some j =>
          obtain ⟨pre, rest, h, hpre, hj, hjl, hjs⟩ := hq
          have : (suffix b 1).findIdx? (fun x => decide (x = 0x2e)) = some pre.length := by
            rw [h, List.findIdx?_append, List.findIdx?_eq_none_iff.mpr fun x hx =>
              decide_eq_false fun e => hpre (by rw [← e]; exact hx)]
            simp [List.findIdx?_cons]
          rw [this]
          simp only
          refine WP.spec_bind (tail_slice n 1#usize (by rw [o]; omega)) ?_
          intro t ht
          refine WP.spec_bind (tail_slice b j (by omega)) ?_
          intro u hu
          rw [← List.map_drop, show pre.length + 1 = j.val by omega]
          exact same_lower ht hu
    · rw [ite_eq_left (by simpa using hs)]
      refine WP.spec_mono (same_lower rfl rfl) ?_
      rintro _ rfl
      split
      · rename_i heq
        rw [hm] at heq
        have := (lower_star _).mp (List.cons.inj heq).1
        rw [show (0x2a : UInt8) = byte 42#u8 from rfl, byte_is] at this
        exact absurd this hs
      · rfl

end X509Verify
