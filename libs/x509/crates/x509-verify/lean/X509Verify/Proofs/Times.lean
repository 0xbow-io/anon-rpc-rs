import X509Verify.Proofs.Values

/-!
# UTCTime and GeneralizedTime (RFC 5280 §4.1.2.5)

The time decoding of `src/der.rs`, proven on the extracted code for every input: the decoded
date and time is the specification's, the refusals carry its errors, and `DateTime::seconds`
counts the specification's seconds.
-/

open Aeneas Aeneas.Std Result ControlFlow
open x509_verify X509.Spec.Der

namespace X509Verify

/-- The specification's date and time a Rust one stands for. -/
def dateTime (t : der.DateTime) : DateTime :=
  ⟨t.year.val, t.month.val, t.day.val, t.hour.val, t.minute.val, t.second.val⟩

theorem is_leap_spec (y : Std.U16) : der.is_leap y ⦃ r => r = isLeap y.val ⦄ := by
  unfold der.is_leap
  simp only [core.num.U16.is_multiple_of, UScalar.is_multiple_of, bind_ok]
  by_cases h4 : y.val % 4 = 0 <;> by_cases h100 : y.val % 100 = 0 <;>
    by_cases h400 : y.val % 400 = 0 <;> simp [isLeap, h4, h100, h400]

theorem days_in_month_spec (y : Std.U16) (m : Std.U8) :
    der.days_in_month y m ⦃ r => r.val = daysInMonth y.val m.val ⦄ := by
  unfold der.days_in_month
  split
  · step with is_leap_spec y as ⟨b, hb⟩
    have : (2#8#uscalar : Std.U8).val = 2 := rfl
    split <;> simp_all [daysInMonth]
  · simp only [WP.spec_ok]; rfl
  · simp only [WP.spec_ok]; rfl
  · simp only [WP.spec_ok]; rfl
  · simp only [WP.spec_ok]; rfl
  · rename_i h2 h4 h6 h9 h11
    have n : ∀ k : Std.U8, (m = k → False) → m.val ≠ k.val := fun k h e =>
      h (UScalar.eq_of_val_eq e)
    have a2 := n _ h2; have a4 := n _ h4; have a6 := n _ h6; have a9 := n _ h9
    have a11 := n _ h11
    rw [show (2#8#uscalar : Std.U8).val = 2 from rfl] at a2
    rw [show (4#8#uscalar : Std.U8).val = 4 from rfl] at a4
    rw [show (6#8#uscalar : Std.U8).val = 6 from rfl] at a6
    rw [show (9#8#uscalar : Std.U8).val = 9 from rfl] at a9
    rw [show (11#8#uscalar : Std.U8).val = 11 from rfl] at a11
    simp only [WP.spec_ok, daysInMonth]
    rw [if_neg a2, if_neg (by omega)]
    rfl

theorem take_two_suffix (c : Slice Std.U8) (pos : Nat) (h : pos + 1 < c.length) :
    (suffix c pos).take 2 = [byte (c.val[pos]!), byte (c.val[pos + 1]!)] := by
  rw [suffix_cons c _ (by omega), suffix_cons c _ h]; rfl

theorem digit_iff (b : Std.U8) :
    ((0x30 : UInt8) ≤ byte b ∧ byte b ≤ 0x39) ↔ (0x30 ≤ b.val ∧ b.val ≤ 0x39) := by
  simp only [UInt8.le_iff_toNat_le, byte_toNat]; rfl

theorem digits_two (x y : Std.U8) :
    digits? [byte x, byte y] =
      if 0x30 ≤ x.val ∧ x.val ≤ 0x39 then
        if 0x30 ≤ y.val ∧ y.val ≤ 0x39 then some (10 * (x.val - 48) + (y.val - 48)) else none
      else none := by
  simp only [digits?, List.foldlM_cons, List.foldlM_nil, digit_iff, byte_toNat]
  by_cases hx : 0x30 ≤ x.val ∧ x.val ≤ 0x39 <;> by_cases hy : 0x30 ≤ y.val ∧ y.val ≤ 0x39 <;>
    simp only [hx, hy] <;> simp

theorem two_digits_spec (c : Slice Std.U8) (pos : Std.Usize) (h : pos.val + 1 < c.length) :
    der.two_digits c pos ⦃ r => r.map (fun v => v.val) = digits? ((suffix c pos.val).take 2) ⦄ := by
  unfold der.two_digits
  rw [index_usize_spec c pos (by omega), bind_ok]
  step as ⟨p1, hp1⟩
  rw [index_usize_spec c p1 (by omega), bind_ok, take_two_suffix c _ h, digits_two, ← hp1]
  simp only [core.num.U8.is_ascii_digit, bind_ok]
  generalize c.val[pos.val]! = a
  generalize c.val[p1.val]! = b
  by_cases ha : 0x30 ≤ a.val ∧ a.val ≤ 0x39
  · by_cases hb : 0x30 ≤ b.val ∧ b.val ≤ 0x39
    · simp only [ha, hb, decide_true, ite_true, and_self]
      step*
      simp only [Option.map_some]
      scalar_tac
    · simp [ha, hb]
  · simp [ha]

theorem u16_saturating_sub_val (x y : Std.U16) :
    (core.num.U16.saturating_sub x y).val = x.val - y.val := by
  simp only [core.num.U16.saturating_sub, UScalar.saturating_sub]
  rw [UScalar.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  · simp
  · have := x.hBounds; simp only [Nat.zero_max]; omega

theorem u8_saturating_sub_val (x y : Std.U8) :
    (core.num.U8.saturating_sub x y).val = x.val - y.val := by
  simp only [core.num.U8.saturating_sub, UScalar.saturating_sub]
  rw [UScalar.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  · simp
  · have := x.hBounds; simp only [Nat.zero_max]; omega

theorem seconds_spec (t : der.DateTime) :
    der.DateTime.seconds t ⦃ r => r.val = (dateTime t).seconds ⦄ := by
  unfold der.DateTime.seconds
  have hd := u8_saturating_sub_val t.day 1#u8
  by_cases hm : t.month.val ≤ 2
  · rw [if_pos (by scalar_tac)]
    simp only [lift, bind_ok]
    have hs := u16_saturating_sub_val t.year 1#u16
    generalize core.num.U16.saturating_sub t.year 1#u16 = s at *
    generalize core.num.U8.saturating_sub t.day 1#u8 = d at *
    step*
    simp only [DateTime.seconds, dayNumber, dateTime, hm, ite_true] at *
    scalar_tac
  · rw [if_neg (by scalar_tac)]
    simp only [lift, bind_ok]
    generalize core.num.U8.saturating_sub t.day 1#u8 = d at *
    step*
    simp only [DateTime.seconds, dayNumber, dateTime, hm, ite_false] at *
    scalar_tac

/-- The two digits at `i` of a time's contents. -/
def field (c : Bytes) (i : Nat) : Option Nat := digits? ((c.drop i).take 2)

/-- `MMDDHHMMSS`'s five fields, or `none` if one isn't two digits. -/
def tailFields (c : Bytes) : Option (Nat × Nat × Nat × Nat × Nat) := do
  let mo ← field c 0
  let d ← field c 2
  let h ← field c 4
  let mi ← field c 6
  let se ← field c 8
  pure (mo, d, h, mi, se)

set_option linter.unusedSimpArgs false in
/-- `decodeTimeTail` once the length and the `Z` have been checked. -/
theorem decodeTimeTail_eq (y : Nat) (c : Bytes) (hl : c.length = 11)
    (hz : c.getLast? = some 0x5a) :
    decodeTimeTail y c = match tailFields c with
      | none => .error .timeFormat
      | some (mo, d, h, mi, se) =>
        if mo < 1 ∨ mo > 12 ∨ d < 1 ∨ d > daysInMonth y mo ∨ h > 23 ∨ mi > 59 ∨ se > 59
        then .error .timeRange else .ok ⟨y, mo, d, h, mi, se⟩ := by
  unfold decodeTimeTail tailFields
  simp only [hl, hz, ne_eq, not_true_eq_false, or_self, ite_false]
  simp only [field]
  cases digits? (List.take 2 (List.drop 0 c)) <;> simp only [Option.bind, except_throw,
    except_pure, except_error_bind, except_ok_bind, Option.pure_def, Option.bind_eq_bind] <;>
  cases digits? (List.take 2 (List.drop 2 c)) <;> simp only [Option.bind, except_throw,
    except_pure, except_error_bind, except_ok_bind, Option.pure_def, Option.bind_eq_bind] <;>
  cases digits? (List.take 2 (List.drop 4 c)) <;> simp only [Option.bind, except_throw,
    except_pure, except_error_bind, except_ok_bind, Option.pure_def, Option.bind_eq_bind] <;>
  cases digits? (List.take 2 (List.drop 6 c)) <;> simp only [Option.bind, except_throw,
    except_pure, except_error_bind, except_ok_bind, Option.pure_def, Option.bind_eq_bind] <;>
  cases digits? (List.take 2 (List.drop 8 c)) <;> simp only [Option.bind, except_throw,
    except_pure, except_error_bind, except_ok_bind, Option.pure_def, Option.bind_eq_bind] <;>
  first | rfl | (split <;> rfl)

theorem tailFields_none (c : Bytes) (j : Nat) (hj : j < 5)
    (hk : ∀ k < j, (field c (2 * k)).isSome) (hn : field c (2 * j) = none) :
    tailFields c = none := by
  unfold tailFields
  obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  all_goals
    simp only [Nat.mul_zero, Nat.mul_one, show 2 * 2 = 4 from rfl, show 2 * 3 = 6 from rfl,
      show 2 * 4 = 8 from rfl] at hn
    simp only [hn]
  · simp
  · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hk 0 (by omega))
    simp [ha]
  · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hk 0 (by omega))
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hk 1 (by omega))
    simp_all
  · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hk 0 (by omega))
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hk 1 (by omega))
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hk 2 (by omega))
    simp_all
  · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hk 0 (by omega))
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hk 1 (by omega))
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hk 2 (by omega))
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hk 3 (by omega))
    simp_all

/-- The loop's fields so far: the first `i` two-digit fields, in order. -/
def FieldsSoFar (tail : Slice Std.U8) (fields : Array Std.U8 5#usize) (i : Nat) : Prop :=
  ∀ k < i, field (bytes tail.val) (2 * k) = (fields.val[k]?).map (fun v => v.val)

theorem decode_time_tail_loop_spec (year : Std.U16) (tail : Slice Std.U8)
    (fields : Array Std.U8 5#usize) (i : Std.Usize) (hl : tail.length = 11)
    (hz : (bytes tail.val).getLast? = some 0x5a) (hi : i.val ≤ 5)
    (hf : FieldsSoFar tail fields i.val) :
    der.decode_time_tail_loop year tail fields i ⦃ r =>
      Agrees (fun a b => dateTime a = b) r (decodeTimeTail year.val (bytes tail.val)) ⦄ := by
  unfold der.decode_time_tail_loop
  rw [decodeTimeTail_eq _ _ (by simp [Slice.length] at hl ⊢; exact hl) hz]
  apply loop.spec_decr_nat (fun (s : Array Std.U8 5#usize × Std.Usize) => 5 - s.2.val)
    (fun s => s.2.val ≤ 5 ∧ FieldsSoFar tail s.1 s.2.val)
  · rintro ⟨f, j⟩ ⟨hj, hfj⟩
    simp only at hj hfj ⊢
    unfold der.decode_time_tail_loop.body
    simp only [lift, bind_ok, Array.to_slice]
    have hf5 : f.val.length = 5 := by simp
    have hlen : ∀ h, (Slice.from f.val h).len.val = 5 := fun h => by
      rw [Slice.len_val]; simp [Slice.length, hf5]
    split
    · rename_i hlt
      have hj5 : j.val < 5 := by have := hlen (by scalar_tac); scalar_tac
      step as ⟨i2, hi2⟩
      step with two_digits_spec tail i2 (by scalar_tac) as ⟨o, ho⟩
      cases o with
      | none =>
        rust_try_err
        have hn : field (bytes tail.val) (2 * j.val) = none := by
          simp only [field]; rw [← hi2]; simpa using ho.symm
        rw [tailFields_none _ j.val hj5 (fun k hk => by
          rw [hfj k hk, List.getElem?_eq_getElem (by omega)]; rfl) hn]
        simp [err]
      | some v =>
        simp only [core.option.Option.ok_or_some, core.result.Result.Insts.CoreOpsTry.branch,
          bind_ok]
        step as ⟨a, ha⟩
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        intro k hk
        rw [ha]
        simp only [Array.set_val_eq, List.getElem?_set]
        by_cases hkj : k = j.val
        · subst hkj
          simp only [if_true, hf5, hj5, Option.map_some]
          simp only [field]; rw [← hi2]; simpa using ho.symm
        · rw [if_neg (Ne.symm hkj)]; exact hfj k (by omega)
    · rename_i hge
      have hj5 : j.val = 5 := by have := hlen (by scalar_tac); scalar_tac
      step as ⟨x0, hx0⟩
      step as ⟨x1, hx1⟩
      step as ⟨x2, hx2⟩
      step as ⟨x3, hx3⟩
      step as ⟨x4, hx4⟩
      have e : ∀ k (hk : k < 5) (x : Std.U8), x = f.val[k]'(by omega) →
          field (bytes tail.val) (2 * k) = some x.val := by
        intro k hk x hx
        rw [hfj k (by omega), List.getElem?_eq_getElem (by omega), ← hx]; rfl
      have htf : tailFields (bytes tail.val) = some (x0.val, x1.val, x2.val, x3.val, x4.val) := by
        have e0 := e 0 (by omega) x0 hx0
        have e1 := e 1 (by omega) x1 hx1
        have e2 := e 2 (by omega) x2 hx2
        have e3 := e 3 (by omega) x3 hx3
        have e4 := e 4 (by omega) x4 hx4
        simp only [Nat.mul_zero, Nat.mul_one] at e0 e1 e2 e3 e4
        simp [tailFields, e0, e1, e2, e3, e4]
      rw [htf]
      dsimp only
      by_cases hbad : x0.val < 1 ∨ x0.val > 12 ∨ x1.val < 1 ∨
          x1.val > daysInMonth year.val x0.val ∨ x2.val > 23 ∨ x3.val > 59 ∨ x4.val > 59
      · rw [if_pos hbad]
        split
        · simp [err]
        split
        · simp [err]
        split
        · simp [err]
        step with days_in_month_spec year x0 as ⟨dm, hdm⟩
        split
        · simp [err]
        split
        · simp [err]
        split
        · simp [err]
        split
        · simp [err]
        exfalso; scalar_tac
      · rw [if_neg hbad]
        rw [if_neg (by scalar_tac), if_neg (by scalar_tac), if_neg (by scalar_tac)]
        step with days_in_month_spec year x0 as ⟨dm, hdm⟩
        rw [if_neg (by scalar_tac), if_neg (by scalar_tac), if_neg (by scalar_tac),
          if_neg (by scalar_tac)]
        simp [dateTime]
  · exact ⟨hi, hf⟩

theorem getLast_bytes (l : List Std.U8) (n : Nat) (h : l.length = n + 1) :
    (bytes l).getLast? = some (byte l[n]!) := by
  rw [bytes, List.getLast?_map, List.getLast?_eq_getElem?, h, Nat.add_sub_cancel,
    List.getElem?_eq_getElem (by omega), getElem!_pos l n (by omega)]
  rfl

/-- `decode_time_tail` is `Der.decodeTimeTail`. -/
theorem decode_time_tail_spec (year : Std.U16) (tail : Slice Std.U8) :
    der.decode_time_tail year tail ⦃ r =>
      Agrees (fun a b => dateTime a = b) r (decodeTimeTail year.val (bytes tail.val)) ⦄ := by
  unfold der.decode_time_tail
  dsimp only
  split
  · rename_i h
    have : (bytes tail.val).length ≠ 11 := by simp; scalar_tac
    simp only [decodeTimeTail]
    rw [if_pos (Or.inl this)]
    simp [err]
  · rename_i h
    have hl : tail.length = 11 := by scalar_tac
    rw [index_usize_spec tail 10#usize (by scalar_tac), bind_ok,
      show (10#usize : Std.Usize).val = 10 from rfl]
    have hlast := getLast_bytes tail.val 10 (by simpa [Slice.length] using hl)
    generalize tail.val[10]! = b at *
    split
    · rename_i hz
      have hz' : b ≠ 90#u8 := by simpa using hz
      have hne : byte b ≠ 0x5a := by
        intro e
        have : b.val = 90 := (byte_eq_iff _ 90 (by decide)).mp e
        exact hz' (UScalar.eq_of_val_eq (by rw [this]; rfl))
      simp only [decodeTimeTail]
      rw [if_pos (Or.inr (by rw [hlast]; intro e; exact hne (Option.some.inj e)))]
      simp [err]
    · rename_i hz
      have hv : b.val = 90 := by simpa using hz
      have he : byte b = 0x5a := by
        rw [show (0x5a : UInt8) = UInt8.ofNat 90 from rfl, byte_eq_iff _ 90 (by decide)]
        exact hv
      apply decode_time_tail_loop_spec year tail _ 0#usize hl (by rw [hlast, he]) (by simp)
      intro k hk; simp at hk

/-- `UTCTime`'s contents: `decode_utc_time` is `Der.decodeUtcTime`. -/
theorem decode_utc_time_spec (c : Slice Std.U8) :
    der.decode_utc_time c ⦃ r =>
      Agrees (fun a b => dateTime a = b) r (decodeUtcTime (bytes c.val)) ⦄ := by
  unfold der.decode_utc_time
  dsimp only
  split
  · rename_i h
    have : (bytes c.val).length ≠ 13 := by simp; scalar_tac
    simp only [decodeUtcTime]
    rw [if_pos this]
    simp [err]
  · rename_i h
    have hl : (bytes c.val).length = 13 := by simp; scalar_tac
    step with two_digits_spec c 0#usize (by simp at hl ⊢; scalar_tac) as ⟨o, ho⟩
    simp only [suffix, List.drop_zero] at ho
    cases o with
    | none =>
      rust_try_err
      simp [decodeUtcTime, hl, ← ho, err]
    | some v =>
      simp only [core.option.Option.ok_or_some, core.result.Result.Insts.CoreOpsTry.branch,
        bind_ok, lift, Option.map_some] at ho ⊢
      have tail_ok : ∀ year : Std.U16,
          year.val = (if v.val ≥ 50 then 1900 + v.val else 2000 + v.val) →
          (do
            let s ← core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := 2#usize } c
            der.decode_time_tail year s) ⦃ r =>
              Agrees (fun a b => dateTime a = b) r (decodeUtcTime (bytes c.val)) ⦄ := by
        intro year hy
        step as ⟨s, hs, _⟩
        have hspec : decodeUtcTime (bytes c.val) = decodeTimeTail year.val (bytes s.val) := by
          simp only [decodeUtcTime, hl, ne_eq, not_true_eq_false, ite_false, ← ho, hs,
            bytes_drop, hy]
        rw [hspec]; exact decode_time_tail_spec year s
      split
      · rename_i hge
        step as ⟨y, hy⟩
        apply tail_ok y
        rw [if_pos (by simp at hge; scalar_tac)]; scalar_tac
      · rename_i hge
        step as ⟨y, hy⟩
        apply tail_ok y
        rw [if_neg (by simp at hge; scalar_tac)]; scalar_tac

/-- `digits?`'s step. -/
def digitStep (acc : Nat) (b : UInt8) : Option Nat :=
  if 0x30 ≤ b ∧ b ≤ 0x39 then some (10 * acc + (b.toNat - 0x30)) else none

theorem digits_def (l : Bytes) : digits? l = l.foldlM digitStep 0 := rfl

theorem foldlM_digit (acc : Nat) (l : Bytes) :
    l.foldlM digitStep acc = (l.foldlM digitStep 0).map (10 ^ l.length * acc + ·) := by
  induction l generalizing acc with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldlM_cons, List.length_cons]
    by_cases hb : 0x30 ≤ b ∧ b ≤ 0x39
    · have e1 : digitStep acc b = some (10 * acc + (b.toNat - 0x30)) := by simp [digitStep, hb]
      have e0 : digitStep 0 b = some (10 * 0 + (b.toNat - 0x30)) := by simp [digitStep, hb]
      rw [e1, e0]
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [ih, ih (10 * 0 + _), Option.map_map]
      congr 1; funext x; simp only [Function.comp_def, Nat.pow_succ]; ring
    · have e1 : digitStep acc b = none := by simp [digitStep, hb]
      have e0 : digitStep 0 b = none := by simp [digitStep, hb]
      rw [e1, e0]; rfl

theorem digits_append (l1 l2 : Bytes) :
    digits? (l1 ++ l2) = (digits? l1).bind fun a => (digits? l2).map (10 ^ l2.length * a + ·) := by
  simp only [digits_def, List.foldlM_append]
  cases l1.foldlM digitStep 0 with
  | none => rfl
  | some a => simp only [Option.bind_eq_bind, Option.bind_some]; rw [foldlM_digit]

/-- `GeneralizedTime`'s contents: `decode_generalized_time` is `Der.decodeGeneralizedTime`. -/
theorem decode_generalized_time_spec (c : Slice Std.U8) :
    der.decode_generalized_time c ⦃ r =>
      Agrees (fun a b => dateTime a = b) r (decodeGeneralizedTime (bytes c.val)) ⦄ := by
  unfold der.decode_generalized_time
  dsimp only
  split
  · rename_i h
    have : (bytes c.val).length ≠ 15 := by simp; scalar_tac
    simp only [decodeGeneralizedTime]
    rw [if_pos this]
    simp [err]
  · rename_i h
    have hl : (bytes c.val).length = 15 := by simp; scalar_tac
    have h4 : digits? ((bytes c.val).take 4) = (digits? ((bytes c.val).take 2)).bind
        fun a => (digits? (((bytes c.val).drop 2).take 2)).map (100 * a + ·) := by
      rw [show 4 = 2 + 2 from rfl, List.take_add, digits_append]
      simp [hl]
    step with two_digits_spec c 0#usize (by simp at hl ⊢; scalar_tac) as ⟨o, ho⟩
    simp only [suffix, List.drop_zero] at ho
    cases o with
    | none =>
      rust_try_err
      simp only [decodeGeneralizedTime, hl, ne_eq, not_true_eq_false, ite_false, h4, ← ho]
      simp [err]
    | some v =>
      simp only [core.option.Option.ok_or_some, core.result.Result.Insts.CoreOpsTry.branch,
        bind_ok, lift, Option.map_some] at ho ⊢
      step with two_digits_spec c 2#usize (by simp at hl ⊢; scalar_tac) as ⟨o2, ho2⟩
      cases o2 with
      | none =>
        rust_try_err
        simp only [decodeGeneralizedTime, hl, ne_eq, not_true_eq_false, ite_false, h4, ← ho,
          ← ho2]
        simp [err]
      | some w =>
        simp only [core.option.Option.ok_or_some, core.result.Result.Insts.CoreOpsTry.branch,
          bind_ok, lift, Option.map_some] at ho2 ⊢
        step as ⟨i1, hi1⟩
        step as ⟨y, hy⟩
        step as ⟨s, hs, _⟩
        have hspec : decodeGeneralizedTime (bytes c.val) = decodeTimeTail y.val (bytes s.val) := by
          simp only [decodeGeneralizedTime, hl, ne_eq, not_true_eq_false, ite_false, h4, ← ho,
            ← ho2, hs, bytes_drop]
          simp only [Option.bind_some, Option.map_some]
          congr 1
          simp only [core.convert.num.FromU16U8.from_val_eq] at *
          scalar_tac
        rw [hspec]; exact decode_time_tail_spec y s

end X509Verify
