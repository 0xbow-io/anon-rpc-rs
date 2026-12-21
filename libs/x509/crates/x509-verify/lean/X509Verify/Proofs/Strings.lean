import X509Verify.Proofs.Times

/-!
# Character strings (X.680 §41, X.690 §8.23 and §10.2)

`check_string` of `src/der.rs`, proven on the extracted code for every input: it returns `None`
for the tag numbers that aren't string types, and otherwise accepts exactly the contents
`Der.decodeString` decodes, refusing the rest with its error.
-/

open Aeneas Aeneas.Std Result ControlFlow
open x509_verify X509.Spec.Der

namespace X509Verify

/-! ## Octet arithmetic -/

theorem fromLEBytes_toNat (l : List Byte) :
    (BitVec.fromLEBytes l).toNat = l.foldr (fun b acc => b.toNat + 256 * acc) 0 := by
  induction l with
  | nil => simp [BitVec.fromLEBytes]
  | cons b l ih =>
    rw [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      BitVec.toNat_setWidth, ih, List.foldr_cons]
    have hb : b.toNat < 256 := b.isLt
    have hr : (BitVec.fromLEBytes l).toNat < 2 ^ (8 * l.length) := BitVec.isLt _
    rw [ih] at hr
    have hw : 2 ^ (8 * (b :: l).length) = 256 * 2 ^ (8 * l.length) := by
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.pow_add]; omega
    rw [hw]
    generalize List.foldr (fun b acc => BitVec.toNat b + 256 * acc) 0 l = r at hr ⊢
    generalize BitVec.toNat b = x at hb ⊢
    have hp : 1 ≤ 2 ^ (8 * l.length) := Nat.one_le_two_pow
    rw [Nat.mod_eq_of_lt (by omega : x < 256 * 2 ^ (8 * l.length)),
      Nat.mod_eq_of_lt (by omega : r < 256 * 2 ^ (8 * l.length)), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by rw [show 2 ^ 8 = 256 from rfl]; omega)]
    rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : x < 2 ^ 8),
      Nat.shiftLeft_eq]
    omega

theorem u32_from_be_bytes_val (a b c d : Std.U8) :
    (core.num.U32.from_be_bytes (Array.make 4#usize [a, b, c, d])).val =
      octetsToNat [byte a, byte b, byte c, byte d] := by
  simp only [core.num.U32.from_be_bytes, BitVec.fromBEBytes, UScalar.val, BitVec.toNat_cast,
    fromLEBytes_toNat]
  simp [octetsToNat, Array.make]
  omega

theorem u16_from_be_bytes_val (a b : Std.U8) :
    (core.num.U16.from_be_bytes (Array.make 2#usize [a, b])).val = octetsToNat [byte a, byte b] := by
  simp only [core.num.U16.from_be_bytes, BitVec.fromBEBytes, UScalar.val, BitVec.toNat_cast,
    fromLEBytes_toNat]
  simp [octetsToNat, Array.make]
  omega

theorem contains_u32 (a b x : Std.U32) :
    (do
      let ri ← core.ops.range.RangeInclusive.new a b
      core.ops.range.RangeInclusive.contains core.cmp.PartialOrdU32 core.cmp.PartialOrdU32
        core.cmp.PartialOrdU32 ri x) = ok (decide (a.val ≤ x.val ∧ x.val ≤ b.val)) := by
  simp only [core.ops.range.RangeInclusive.new, bind_ok, core.ops.range.RangeInclusive.contains,
    core.cmp.PartialOrdU32, liftFun2, core.cmp.impls.PartialOrdU32.le, Bool.false_eq_true,
    ite_false]
  by_cases h : a.val ≤ x.val <;> simp [h]

theorem contains_u32' (a b x : Std.U32) :
    core.ops.range.RangeInclusive.contains core.cmp.PartialOrdU32 core.cmp.PartialOrdU32
        core.cmp.PartialOrdU32 ⟨a, b, false⟩ x = ok (decide (a.val ≤ x.val ∧ x.val ≤ b.val)) := by
  have := contains_u32 a b x
  simpa only [core.ops.range.RangeInclusive.new, bind_ok] using this

/-! ## Which tag numbers are string types -/

/-- The universal tag numbers of X.680 §41's restricted character string types this crate reads. -/
def stringTypes : List Nat := [12, 18, 19, 20, 22, 26, 28, 30]

theorem string_types_val : der.STRING_TYPES.val.map (·.val) = stringTypes := by
  unfold der.STRING_TYPES; rfl

theorem is_string_type_spec (n : Std.U32) :
    der.is_string_type n ⦃ r => r = decide (n.val ∈ stringTypes) ⦄ := by
  unfold der.is_string_type der.is_string_type_loop
  apply loop.spec_decr_nat (fun (j : Std.Usize) => 8 - j.val)
    (fun j => j.val ≤ 8 ∧ (n.val ∈ stringTypes.drop j.val ↔ n.val ∈ stringTypes))
  · rintro j ⟨hj, hmem⟩
    unfold der.is_string_type_loop.body
    have hl : der.STRING_TYPES.val.length = 8 := by simp
    simp only [lift, bind_ok, Array.to_slice]
    have hlen : ∀ h, (Slice.from der.STRING_TYPES.val h).len.val = 8 := fun h => by
      rw [Slice.len_val]; simp [Slice.length, hl]
    split
    · rename_i hlt
      have hj8 : j.val < 8 := by have := hlen (by scalar_tac); scalar_tac
      step as ⟨x, hx⟩
      have hd : stringTypes.drop j.val = x.val :: stringTypes.drop (j.val + 1) := by
        rw [← string_types_val, List.drop_eq_getElem_cons (by simp [hl, hj8])]
        simp [hx]
      split
      · rename_i he
        simp only [WP.spec_ok]
        rw [eq_comm, decide_eq_true_iff]
        apply hmem.mp
        rw [hd, he]; simp
      · rename_i hne
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hj1, ← hmem, hd]
        have : n.val ≠ x.val := fun e => hne (UScalar.eq_of_val_eq e).symm
        simp [this]
    · rename_i hge
      have hj8 : j.val = 8 := by have := hlen (by scalar_tac); scalar_tac
      simp only [WP.spec_ok]
      rw [eq_comm, decide_eq_false_iff_not]
      intro hm
      have := hmem.mpr hm
      rw [hj8] at this; simp [stringTypes] at this
  · exact ⟨by simp, by simp⟩

/-! ## Character sets -/

theorem byte_eq_lit (b : Std.U8) (k : UInt8) : byte b = k ↔ b.val = k.toNat := by
  rw [← UInt8.toNat_inj, byte_toNat]

theorem byte_le_lit (b : Std.U8) (k : UInt8) : k ≤ byte b ↔ k.toNat ≤ b.val := by
  rw [UInt8.le_iff_toNat_le, byte_toNat]

theorem byte_le_lit' (b : Std.U8) (k : UInt8) : byte b ≤ k ↔ b.val ≤ k.toNat := by
  rw [UInt8.le_iff_toNat_le, byte_toNat]

theorem isPrintable_iff (b : Std.U8) :
    isPrintable (byte b) = decide ((65 ≤ b.val ∧ b.val ≤ 90) ∨ (97 ≤ b.val ∧ b.val ≤ 122) ∨
      (48 ≤ b.val ∧ b.val ≤ 57) ∨ b.val ∈ [32, 39, 40, 41, 43, 44, 45, 46, 47, 58, 61, 63]) := by
  simp only [isPrintable, byte_le_lit, byte_le_lit', List.contains_eq_mem, List.mem_cons,
    byte_eq_lit, List.not_mem_nil]
  rfl

theorem is_printable_spec (b : Std.U8) : der.is_printable b ⦃ r => r = isPrintable (byte b) ⦄ := by
  unfold der.is_printable
  simp only [core.num.U8.is_ascii_alphanumeric, bind_ok, isPrintable_iff]
  split
  · rename_i h
    simp only [decide_eq_true_eq] at h
    simp only [WP.spec_ok, eq_comm (a := true), decide_eq_true_eq]; omega
  · rename_i h
    simp only [decide_eq_true_eq] at h
    split
    all_goals first
      | (simp only [WP.spec_ok]; decide)
      | skip
    rename_i _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    have n : ∀ k : Std.U8, (b = k → False) → b.val ≠ k.val := fun k h e =>
      h (UScalar.eq_of_val_eq e)
    have a1 : b.val ≠ 32 := n _ h1
    have a2 : b.val ≠ 39 := n _ h2
    have a3 : b.val ≠ 40 := n _ h3
    have a4 : b.val ≠ 41 := n _ h4
    have a5 : b.val ≠ 43 := n _ h5
    have a6 : b.val ≠ 44 := n _ h6
    have a7 : b.val ≠ 45 := n _ h7
    have a8 : b.val ≠ 46 := n _ h8
    have a9 : b.val ≠ 47 := n _ h9
    have a10 : b.val ≠ 58 := n _ h10
    have a11 : b.val ≠ 61 := n _ h11
    have a12 : b.val ≠ 63 := n _ h12
    simp only [WP.spec_ok, List.mem_cons, List.not_mem_nil, or_false]
    rw [eq_comm, decide_eq_false_iff_not]
    omega

/-- The character set test of `in_charset` for each string type, on code point values. -/
def charsetOk (n cp : Nat) : Bool :=
  if n = 18 then decide (cp = 32 ∨ (48 ≤ cp ∧ cp ≤ 57))
  else if n = 19 then decide (cp < 256) && isPrintable (UInt8.ofNat cp)
  else if n = 22 then decide (cp < 128)
  else if n = 26 then decide (32 ≤ cp ∧ cp ≤ 126)
  else if n = 28 then decide (cp ≤ 0x10ffff ∧ ¬ (0xd800 ≤ cp ∧ cp ≤ 0xdfff))
  else if n = 30 then decide (¬ (0xd800 ≤ cp ∧ cp ≤ 0xdfff))
  else true

theorem in_charset_spec (n cp : Std.U32) :
    der.in_charset n cp ⦃ r => r = charsetOk n.val cp.val ⦄ := by
  unfold der.in_charset
  split
  · split
    · rename_i h
      simp only [WP.spec_ok, charsetOk, show (18#32#uscalar : Std.U32).val = 18 from rfl, ite_true]
      have : cp.val = 32 := by rw [h]; rfl
      simp [this]
    · rename_i h
      have : cp.val ≠ 32 := fun e => h (UScalar.eq_of_val_eq (by rw [e]; rfl))
      rw [contains_u32]
      simp only [WP.spec_ok, charsetOk, show (18#32#uscalar : Std.U32).val = 18 from rfl, ite_true]
      simp [this]
  · simp only [U8.Insts.CoreConvertTryFromU32TryFromIntError.try_from, core.num.tryFromUScalar,
      UScalar.max_UScalarTy_U8_eq, U8.max_eq]
    simp only [charsetOk, show (19#32#uscalar : Std.U32).val = 19 from rfl]
    split
    · rename_i h
      simp only [bind_ok, core.result.Result.is_ok_and,
        P.Insts.CoreOpsFunctionFnOnceTupleU8Bool.call_once]
      step with is_printable_spec as ⟨r, hr⟩
      rw [hr]
      have hv : (UScalar.cast UScalarTy.U8 cp).val = cp.val := by
        rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)]
      simp [byte, hv, show cp.val < 256 by omega]
    · rename_i h
      simp only [bind_ok, core.result.Result.is_ok_and, WP.spec_ok]
      simp [show ¬ cp.val < 256 by omega]
  · simp only [WP.spec_ok, charsetOk, show (22#32#uscalar : Std.U32).val = 22 from rfl]
    simp
  · rw [contains_u32]
    simp only [WP.spec_ok, charsetOk, show (26#32#uscalar : Std.U32).val = 26 from rfl]
    simp
  · simp only [charsetOk, show (28#32#uscalar : Std.U32).val = 28 from rfl]
    split
    · rename_i h
      simp only [core.ops.range.RangeInclusive.new, bind_ok, contains_u32', WP.spec_ok]
      have : cp.val ≤ 0x10ffff := by scalar_tac
      simp [this]
    · rename_i h
      have : ¬ cp.val ≤ 0x10ffff := by scalar_tac
      simp [this]
  · simp only [core.ops.range.RangeInclusive.new, bind_ok, contains_u32', WP.spec_ok, charsetOk,
      show (30#32#uscalar : Std.U32).val = 30 from rfl]
    simp
  · rename_i h18 h19 h22 h26 h28 h30
    have ne : ∀ k : Std.U32, (n = k → False) → n.val ≠ k.val := fun k h e =>
      h (UScalar.eq_of_val_eq e)
    have a18 : n.val ≠ 18 := ne _ h18
    have a19 : n.val ≠ 19 := ne _ h19
    have a22 : n.val ≠ 22 := ne _ h22
    have a26 : n.val ≠ 26 := ne _ h26
    have a28 : n.val ≠ 28 := ne _ h28
    have a30 : n.val ≠ 30 := ne _ h30
    simp [charsetOk, a18, a19, a22, a26, a28, a30]

/-! ## The ASCII sets

`chars_in_set` tests a character below `0x80` with one bit of `ASCII_SETS`, chosen once per string
by `ascii_bit`. The table's bits are `charsetOk` on those characters. -/

/-- The bit of `ASCII_SETS` that `ascii_bit` chooses for the string type `n`. -/
def asciiBit (n : Nat) : Std.U8 :=
  if n = 18 then der.ASCII_NUMERIC
  else if n = 19 then der.ASCII_PRINTABLE
  else if n = 26 then der.ASCII_VISIBLE
  else der.ASCII_ANY

theorem ascii_bit_eq (n : Std.U32) : der.ascii_bit n = ok (asciiBit n.val) := by
  unfold der.ascii_bit asciiBit
  split
  · rfl
  · rfl
  · rfl
  · rename_i h18 h19 h26
    have ne : ∀ k : Std.U32, (n = k → False) → n.val ≠ k.val := fun k h e =>
      h (UScalar.eq_of_val_eq e)
    have a18 : n.val ≠ 18 := ne _ h18
    have a19 : n.val ≠ 19 := ne _ h19
    have a26 : n.val ≠ 26 := ne _ h26
    simp [a18, a19, a26]

/-- The values of `ASCII_SETS`. -/
def asciiSets : List Nat := der.ASCII_SETS.val.map (·.val)

set_option maxRecDepth 4096 in
theorem ascii_sets_eq : asciiSets = [
    8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
    15, 12, 12, 12, 12, 12, 12, 14, 14, 14, 12, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15,
    15, 15, 14, 12, 12, 14, 12, 14, 12, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14,
    14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 12, 12, 12, 12, 12, 12, 14, 14, 14, 14, 14, 14, 14,
    14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 12, 12, 12, 12, 8] :=
    by
  unfold asciiSets der.ASCII_SETS; rfl

theorem table_numeric : ∀ k < 128, (asciiSets.getD k 0 &&& 1 != 0) = charsetOk 18 k := by
  rw [ascii_sets_eq]; decide
theorem table_printable : ∀ k < 128, (asciiSets.getD k 0 &&& 2 != 0) = charsetOk 19 k := by
  rw [ascii_sets_eq]; decide
theorem table_visible : ∀ k < 128, (asciiSets.getD k 0 &&& 4 != 0) = charsetOk 26 k := by
  rw [ascii_sets_eq]; decide
theorem table_any : ∀ k < 128, (asciiSets.getD k 0 &&& 8 != 0) = true := by
  rw [ascii_sets_eq]; decide

/-- Every character below `0x80` is in the set of a type other than NumericString,
PrintableString and VisibleString. -/
theorem charset_any (n k : Nat) (hk : k < 128) (h18 : n ≠ 18) (h19 : n ≠ 19) (h26 : n ≠ 26) :
    charsetOk n k = true := by
  simp only [charsetOk, h18, h19, h26, ite_false]
  split_ifs <;> simp <;> omega

/-- The table's bit for the type `n` is `charsetOk n` on characters below `0x80`. -/
theorem table_bit (n k : Nat) (hk : k < 128) :
    (asciiSets.getD k 0 &&& (asciiBit n).val != 0) = charsetOk n k := by
  unfold asciiBit
  by_cases h18 : n = 18
  · subst h18; simp only [ite_true, der.ASCII_NUMERIC]; exact table_numeric k hk
  by_cases h19 : n = 19
  · subst h19; simp only [ite_true, der.ASCII_PRINTABLE]; exact table_printable k hk
  by_cases h26 : n = 26
  · subst h26; simp only [ite_true, der.ASCII_VISIBLE]; exact table_visible k hk
  simp only [h18, h19, h26, ite_false, der.ASCII_ANY]
  rw [show (8#u8 : Std.U8).val = 8 from rfl, table_any k hk, charset_any n k hk h18 h19 h26]

theorem in_ascii_set_spec (n : Nat) (b : Std.U8) (hb : b.val < 128) :
    der.in_ascii_set (asciiBit n) b ⦃ r => r = charsetOk n b.val ⦄ := by
  unfold der.in_ascii_set
  by_cases ha : asciiBit n = der.ASCII_ANY
  · rw [ite_eq_left ha]
    simp only [WP.spec_ok]
    have hn : n ≠ 18 ∧ n ≠ 19 ∧ n ≠ 26 := by
      unfold asciiBit at ha
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst h <;>
        simp [der.ASCII_NUMERIC, der.ASCII_PRINTABLE, der.ASCII_VISIBLE, der.ASCII_ANY] at ha
    exact (charset_any n b.val hb hn.1 hn.2.1 hn.2.2).symm
  rw [ite_eq_right ha]
  simp only [lift, bind_ok]
  have hm : (b &&& 127#u8).val = b.val := by
    rw [UScalar.val_and, show (127#u8 : Std.U8).val = 2 ^ 7 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb]
  have hi : (core.convert.num.FromUsizeU8.from (b &&& 127#u8)).val = b.val := by
    rw [core.convert.num.FromUsizeU8.from_val_eq, hm]
  have hlen : der.ASCII_SETS.val.length = 128 := by simp
  refine WP.spec_bind (Array.index_usize_spec der.ASCII_SETS _
    (by simp only [Array.length, hlen, hi]; omega)) ?_
  rintro x rfl
  rw [← table_bit n b.val hb]
  have hx : (der.ASCII_SETS.val[(core.convert.num.FromUsizeU8.from (b &&& 127#u8)).val]).val =
      asciiSets.getD b.val 0 := by
    simp only [hi, asciiSets, List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_eq_getElem (by rw [hlen]; exact hb)]
    rfl
  rw [← hx]
  generalize der.ASCII_SETS.val[(core.convert.num.FromUsizeU8.from (b &&& 127#u8)).val] = u
  cases h : u.val &&& (asciiBit n).val == 0 with
  | true =>
    have h0 : u &&& asciiBit n = 0#u8 := UScalar.eq_of_val_eq (by simpa using h)
    simp [h0, show u.val &&& (asciiBit n).val = 0 by simpa using h]
  | false =>
    have h0 : u &&& asciiBit n ≠ 0#u8 := fun e => by
      have := congrArg UScalar.val e; simp at this; simp [this] at h
    rw [show (u &&& asciiBit n != 0#u8) = true from bne_iff_ne.mpr h0]
    simp only [WP.spec_ok]
    rw [eq_comm, bne_iff_ne]
    simpa using h

/-! ## Code points -/

theorem code_point_at_narrow (n : Std.U32) (c : Slice Std.U8) (pos : Std.Usize)
    (h12 : n.val ≠ 12) (h28 : n.val ≠ 28) (h30 : n.val ≠ 30) (hp : pos.val < c.length) :
    der.code_point_at n c pos =
      ok (some (core.convert.num.FromU32U8.from (c.val[pos.val]!), 1#usize)) := by
  unfold der.code_point_at
  split
  · exact absurd rfl h12
  · exact absurd rfl h28
  · exact absurd rfl h30
  · rw [index_usize_spec c pos hp]; simp only [bind_ok, lift]

theorem code_point_at_28 (c : Slice Std.U8) (pos : Std.Usize) (hp : pos.val + 4 ≤ c.length) :
    der.code_point_at 28#u32 c pos ⦃ r => ∃ u : Std.U32, r = some (u, 4#usize) ∧
      u.val = octetsToNat ((suffix c pos.val).take 4) ⦄ := by
  unfold der.code_point_at
  split
  all_goals first
    | (rename_i h; exact absurd (congrArg UScalar.val h) (by decide))
    | (rename_i h _; exact absurd rfl h)
    | (rename_i _ h; exact absurd rfl h)
    | skip
  step as ⟨i1, hi1⟩
  rw [if_pos (by scalar_tac)]
  rw [index_usize_spec c pos (by omega), bind_ok]
  step as ⟨p1, hp1⟩
  rw [index_usize_spec c p1 (by omega), bind_ok]
  step as ⟨p2, hp2⟩
  rw [index_usize_spec c p2 (by omega), bind_ok]
  step as ⟨p3, hp3⟩
  rw [index_usize_spec c p3 (by omega), bind_ok]
  simp only [lift, bind_ok, WP.spec_ok]
  refine ⟨_, rfl, ?_⟩
  rw [u32_from_be_bytes_val, suffix_cons c _ (by omega), suffix_cons c _ (by omega),
    suffix_cons c _ (by omega), suffix_cons c _ (by omega), hp1, hp2, hp3]
  rfl

theorem code_point_at_30 (c : Slice Std.U8) (pos : Std.Usize) (hp : pos.val + 2 ≤ c.length) :
    der.code_point_at 30#u32 c pos ⦃ r => ∃ u : Std.U32, r = some (u, 2#usize) ∧
      u.val = octetsToNat ((suffix c pos.val).take 2) ⦄ := by
  unfold der.code_point_at
  split
  all_goals first
    | (rename_i h; exact absurd (congrArg UScalar.val h) (by decide))
    | (rename_i h _; exact absurd rfl h)
    | (rename_i _ h; exact absurd rfl h)
    | skip
  step as ⟨i1, hi1⟩
  rw [if_pos (by scalar_tac)]
  rw [index_usize_spec c pos (by omega), bind_ok]
  step as ⟨p1, hp1⟩
  rw [index_usize_spec c p1 (by omega), bind_ok]
  simp only [lift, bind_ok, WP.spec_ok]
  refine ⟨_, rfl, ?_⟩
  rw [core.convert.num.FromU32U16.from_val_eq, u16_from_be_bytes_val, suffix_cons c _ (by omega),
    suffix_cons c _ (by omega), hp1]
  rfl

theorem units_nil (k : Nat) : units k [] = [] := by simp [units]

theorem units_cons (k : Nat) (l : Bytes) (hk : 0 < k) (hl : k ≤ l.length) :
    units k l = octetsToNat (l.take k) :: units k (l.drop k) := by
  simp only [units, List.length_drop]
  rw [Nat.div_eq_sub_div hk hl, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.mul_zero, List.drop_zero, List.cons.injEq, true_and]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, List.drop_drop, Nat.mul_succ]
  rw [Nat.add_comm]

/-! ## The scan over the contents -/

/-- Octet-per-character types: each octet is one code point, tested by `p`. -/
theorem chars_in_set_narrow (n : Std.U32) (c : Slice Std.U8) (p : UInt8 → Bool)
    (h12 : n.val ≠ 12) (h28 : n.val ≠ 28) (h30 : n.val ≠ 30)
    (hin : ∀ b : Std.U8, der.in_charset n (core.convert.num.FromU32U8.from b) ⦃ r => r = p (byte b) ⦄)
    {bit : Std.U8}
    (hasc : ∀ b : Std.U8, b.val < 128 → der.in_ascii_set bit b ⦃ r => r = p (byte b) ⦄)
    (pos : Std.Usize) (hpos : pos.val ≤ c.length) :
    der.chars_in_set_loop n c Bool.false bit pos ⦃ r => r = (suffix c pos.val).all p ⦄ := by
  unfold der.chars_in_set_loop
  apply loop.spec_decr_nat (fun (j : Std.Usize) => c.length - j.val)
    (fun j => pos.val ≤ j.val ∧ j.val ≤ c.length ∧
      (suffix c j.val).all p = (suffix c pos.val).all p)
  · rintro j ⟨hpj, hj, heq⟩
    rw [← heq]
    unfold der.chars_in_set_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : j.val < c.length := by scalar_tac
      rw [suffix_cons c _ hlt', List.all_cons]
      simp only [Bool.false_eq_true, ite_false]
      rw [index_usize_spec c j hlt', bind_ok]
      have hstep : ∀ (x : Result Bool), x ⦃ r => r = p (byte (c.val[j.val]!)) ⦄ →
          (do
            let b ← x
            if b = true then do
              let pos1 ← j + 1#usize
              ok (cont pos1)
            else ok (done false)) ⦃ r => match r with
              | ControlFlow.done y => y = (p (byte c.val[j.val]!) && (suffix c (j.val + 1)).all p)
              | ControlFlow.cont x' => (pos.val ≤ x'.val ∧ x'.val ≤ c.length ∧
                  (suffix c x'.val).all p =
                    (p (byte c.val[j.val]!) && (suffix c (j.val + 1)).all p)) ∧
                  c.length - x'.val < c.length - j.val ⦄ := by
        intro x hx
        step with hx as ⟨b, hb⟩
        split
        · rename_i ht
          rw [ht] at hb
          step as ⟨j1, hj1⟩
          refine ⟨by omega, by scalar_tac, by rw [hj1, ← hb]; simp, by scalar_tac⟩
        · rename_i hf
          simp only [WP.spec_ok]
          rw [← hb]; simp [hf]
      split
      · rename_i hb
        refine WP.spec_mono (hstep _ (hasc _ (by scalar_tac))) ?_
        intro r hr; split <;> simp_all
      · rw [code_point_at_narrow n c j h12 h28 h30 hlt', bind_ok]
        simp only [uncurry_apply_pair]
        refine WP.spec_mono (hstep _ (hin _)) ?_
        intro r hr; split <;> simp_all
    · rename_i hge
      have : c.length ≤ j.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [suffix_nil c _ this]; rfl
  · exact ⟨le_refl _, hpos, rfl⟩

/-- The wide types: big-endian code units of `k` octets, each tested by `q`. -/
theorem chars_in_set_wide (n : Std.U32) (c : Slice Std.U8) (k : Std.Usize) (hk : 0 < k.val)
    (q : Nat → Bool) {bit : Std.U8}
    (hcp : ∀ pos : Std.Usize, pos.val + k.val ≤ c.length → der.code_point_at n c pos ⦃ r =>
      ∃ u : Std.U32, r = some (u, k) ∧ u.val = octetsToNat ((suffix c pos.val).take k.val) ⦄)
    (hin : ∀ u : Std.U32, der.in_charset n u ⦃ r => r = q u.val ⦄)
    (pos : Std.Usize) (hpos : pos.val ≤ c.length) (hmod : (c.length - pos.val) % k.val = 0) :
    der.chars_in_set_loop n c true bit pos ⦃ r =>
      r = (units k.val (suffix c pos.val)).all q ⦄ := by
  unfold der.chars_in_set_loop
  apply loop.spec_decr_nat (fun (j : Std.Usize) => c.length - j.val)
    (fun j => j.val ≤ c.length ∧ (c.length - j.val) % k.val = 0 ∧
      (units k.val (suffix c j.val)).all q = (units k.val (suffix c pos.val)).all q)
  · rintro j ⟨hj, hjm, heq⟩
    rw [← heq]
    unfold der.chars_in_set_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : j.val < c.length := by scalar_tac
      have hjk : j.val + k.val ≤ c.length := by
        have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hjm); omega
      have hsl : (suffix c j.val).length = c.length - j.val := by simp [suffix, Slice.length]
      rw [units_cons _ _ hk (by omega), List.all_cons]
      simp only [ite_true]
      step with hcp j hjk as ⟨o, u, ho, hu⟩
      subst ho
      simp only [uncurry_apply_pair]
      step with hin u as ⟨b, hb⟩
      have hd : (suffix c j.val).drop k.val = suffix c (j.val + k.val) := by
        simp [suffix, List.drop_drop, Nat.add_comm]
      rw [hd, ← hu]
      split
      · rename_i ht
        step as ⟨j1, hj1⟩
        refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
        · rw [hj1, show c.length - (j.val + k.val) = (c.length - j.val) - k.val by omega,
            Nat.sub_mod_eq_zero_of_mod_eq (by rw [hjm, Nat.mod_self])]
        · rw [hj1, ← hb, ht]; simp
      · rename_i hf
        simp only [WP.spec_ok]
        rw [← hb]; simp [hf]
    · rename_i hge
      have : c.length ≤ j.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [suffix_nil c _ this, units_nil]; rfl
  · exact ⟨hpos, hmod, rfl⟩

/-! ## UTF-8 (RFC 3629) -/

/-- The lead octet's sequence length, initial bits and smallest code point (RFC 3629 §3 and §4). -/
def leadClass (n : Nat) : Option (Nat × Nat × Nat) :=
  if n / 32 = 6 then some (1, n % 32, 0x80)
  else if n / 16 = 14 then some (2, n % 16, 0x800)
  else if n / 8 = 30 then some (3, n % 8, 0x10000)
  else none

theorem mapM_cont (T : Bytes) :
    T.mapM X509.Spec.Der.cont = if T.all (fun t => t.toNat / 64 = 2) then some (T.map (fun t => t.toNat % 64))
      else none := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    rw [List.mapM_cons, ih]
    by_cases ht : t.toNat / 64 = 2
    · by_cases hT : T.all (fun t => t.toNat / 64 = 2) <;> simp [X509.Spec.Der.cont, ht, hT]
    · simp [X509.Spec.Der.cont, ht]

@[simp] theorem isOk_bind_pure {α β : Type} (e : Except X509.Spec.Der.Error α) (f : α → β) :
    Except.isOk (e >>= fun x => pure (f x)) = e.isOk := by
  cases e <;> rfl

@[simp] theorem isOk_bind_ok {α β : Type} (e : Except X509.Spec.Der.Error α) (f : α → β) :
    Except.isOk (e >>= fun x => Except.ok (f x)) = e.isOk := by
  cases e <;> rfl

@[simp] theorem isOk_error {α : Type} (e : X509.Spec.Der.Error) :
    Except.isOk (Except.error e : Except X509.Spec.Der.Error α) = false := rfl

/-- One step of `decodeUtf8` on a lead octet of 0x80 or more: whether it succeeds. -/
theorem decodeUtf8_lead (F : Nat) (b : UInt8) (rest : Bytes) (hb : 0x80 ≤ b.toNat) :
    (decodeUtf8 (F + 1) (b :: rest)).isOk = match leadClass b.toNat with
      | none => false
      | some (len, init, minimum) =>
        if rest.length < len then false
        else if (rest.take len).all (fun t => t.toNat / 64 = 2) then
          if (rest.take len).foldl (fun a t => 64 * a + t.toNat % 64) init < minimum ∨
              (rest.take len).foldl (fun a t => 64 * a + t.toNat % 64) init > 0x10ffff ∨
              (0xd800 ≤ (rest.take len).foldl (fun a t => 64 * a + t.toNat % 64) init ∧
                (rest.take len).foldl (fun a t => 64 * a + t.toNat % 64) init ≤ 0xdfff)
          then false else (decodeUtf8 F (rest.drop len)).isOk
        else false := by
  rw [decodeUtf8]
  simp only [show ¬ b.toNat < 0x80 by omega, ite_false]
  unfold leadClass
  by_cases h1 : b.toNat / 32 = 6
  · simp only [h1, ite_true, except_pure, except_ok_bind]
    by_cases hl : rest.length < 1
    · simp [hl]
    · simp only [hl, ite_false, mapM_cont]
      by_cases ha : (rest.take 1).all (fun t => t.toNat / 64 = 2) = true
      · simp only [ha, ite_true, List.foldl_map]
        split_ifs <;> simp_all
      · simp [ha]
  · simp only [h1, ite_false]
    by_cases h2 : b.toNat / 16 = 14
    · simp only [h2, ite_true, except_pure, except_ok_bind]
      by_cases hl : rest.length < 2
      · simp [hl]
      · simp only [hl, ite_false, mapM_cont]
        by_cases ha : (rest.take 2).all (fun t => t.toNat / 64 = 2) = true
        · simp only [ha, ite_true, List.foldl_map]
          split_ifs <;> simp_all
        · simp [ha]
    · simp only [h2, ite_false]
      by_cases h3 : b.toNat / 8 = 30
      · simp only [h3, ite_true, except_pure, except_ok_bind]
        by_cases hl : rest.length < 3
        · simp [hl]
        · simp only [hl, ite_false, mapM_cont]
          by_cases ha : (rest.take 3).all (fun t => t.toNat / 64 = 2) = true
          · simp only [ha, ite_true, List.foldl_map]
            split_ifs <;> simp_all
          · simp [ha]
      · simp [h3]

theorem and_low (b : Std.U8) (m : Std.U8) (k : Nat) (hm : m.val = 2 ^ k - 1) :
    (b &&& m).val = b.val % 2 ^ k := by
  rw [UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod]

theorem utf8_lead_spec (lead : Std.U8) :
    der.utf8_lead lead ⦃ r =>
      r.map (fun x => (x.1.val, x.2.1.val, x.2.2.val)) = leadClass lead.val ⦄ := by
  unfold der.utf8_lead
  have a31 := and_low lead 31#u8 5 rfl
  have a15 := and_low lead 15#u8 4 rfl
  have a7 := and_low lead 7#u8 3 rfl
  repeat' split
  all_goals
    simp only [lift, bind_ok, WP.spec_ok, Option.map_some, Option.map_none, leadClass,
      core.convert.num.FromU32U8.from_val_eq, a31, a15, a7, Nat.reducePow]
    split_ifs <;> first | rfl | (exfalso; scalar_tac)

theorem and192 (b : Std.U8) : (b &&& 192#u8 = 128#u8) ↔ b.val / 64 = 2 := by
  have key : ∀ x : Fin 256, (x.val &&& 192 = 128) ↔ x.val / 64 = 2 := by decide +kernel
  have hb : b.val < 256 := by scalar_tac
  have := key ⟨b.val, hb⟩
  simp only at this
  rw [← this]
  constructor
  · intro h; have := congrArg UScalar.val h; rw [UScalar.val_and] at this; exact this
  · intro h; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; exact h

/-- The continuation octets' payload, accumulated six bits at a time. -/
def contFold (init : Nat) (T : Bytes) : Nat := T.foldl (fun a t => 64 * a + t.toNat % 64) init

/-- Whether every octet is a continuation octet `10xxxxxx`. -/
def allCont (T : Bytes) : Bool := T.all (fun t => t.toNat / 64 = 2)

theorem utf8_at_loop_spec (c : Slice Std.U8) (pos len : Std.Usize) (cp : Std.U32) (k : Bool)
    (i : Std.Usize) (hlen : pos.val + 1 + len.val ≤ c.length) (h3 : len.val ≤ 3)
    (hi : i.val ≤ len.val) (hcp : cp.val < 2 ^ (5 + 6 * i.val)) :
    der.utf8_at_loop c pos len cp k i ⦃ r =>
      r.1.val = contFold cp.val ((suffix c (pos.val + 1 + i.val)).take (len.val - i.val)) ∧
      r.2 = (k && allCont ((suffix c (pos.val + 1 + i.val)).take (len.val - i.val))) ⦄ := by
  unfold der.utf8_at_loop
  apply loop.spec_decr_nat (fun (s : Std.U32 × Bool × Std.Usize) => len.val - s.2.2.val)
    (fun s => i.val ≤ s.2.2.val ∧ s.2.2.val ≤ len.val ∧ s.1.val < 2 ^ (5 + 6 * s.2.2.val) ∧
      contFold s.1.val ((suffix c (pos.val + 1 + s.2.2.val)).take (len.val - s.2.2.val)) =
        contFold cp.val ((suffix c (pos.val + 1 + i.val)).take (len.val - i.val)) ∧
      (s.2.1 && allCont ((suffix c (pos.val + 1 + s.2.2.val)).take (len.val - s.2.2.val))) =
        (k && allCont ((suffix c (pos.val + 1 + i.val)).take (len.val - i.val))))
  · rintro ⟨v, kk, j⟩ ⟨hij, hj, hv, hf, hk⟩
    simp only at hij hj hv hf hk ⊢
    rw [← hf, ← hk]
    unfold der.utf8_at_loop.body
    split
    · rename_i hlt
      have hlt' : j.val < len.val := by scalar_tac
      have hd : (suffix c (pos.val + 1 + j.val)).take (len.val - j.val) =
          byte (c.val[pos.val + 1 + j.val]!) ::
            (suffix c (pos.val + 1 + (j.val + 1))).take (len.val - (j.val + 1)) := by
        rw [suffix_cons c _ (by omega), show len.val - j.val = (len.val - (j.val + 1)) + 1 by omega,
          List.take_succ_cons, show pos.val + 1 + j.val + 1 = pos.val + 1 + (j.val + 1) by omega]
      rw [hd]
      step as ⟨p1, hp1⟩
      step as ⟨p2, hp2⟩
      rw [index_usize_spec c p2 (by omega), bind_ok, show p2.val = pos.val + 1 + j.val by omega]
      generalize c.val[pos.val + 1 + j.val]! = b
      simp only [lift, bind_ok]
      have hsmall : v.val < 2 ^ 23 := by
        have : 2 ^ (5 + 6 * j.val) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      step as ⟨i4, hi4⟩
      step as ⟨j1, hj1⟩
      have hor : (i4 ||| core.convert.num.FromU32U8.from (b &&& 63#u8)).val = 64 * v.val + b.val % 64 := by
        rw [UScalar.val_or, core.convert.num.FromU32U8.from_val_eq, and_low b 63#u8 6 rfl, hi4]
        have hs : U32.size = 2 ^ 32 := by rw [U32.size, U32.numBits]; rfl
        rw [hs, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)]
        rw [show (2 : Nat) ^ 6 = 64 from rfl,
          ← Nat.shiftLeft_add_eq_or_of_lt (by omega : b.val % 64 < 2 ^ 6), Nat.shiftLeft_eq]
        omega
      refine ⟨by omega, by omega, ?_, ?_, ?_, by omega⟩
      · rw [hor, hj1]
        have : 2 ^ (5 + 6 * (j.val + 1)) = 2 ^ (5 + 6 * j.val) * 64 := by
          rw [show 5 + 6 * (j.val + 1) = (5 + 6 * j.val) + 6 by omega, Nat.pow_add]
        have := Nat.mod_lt b.val (by decide : 64 > 0)
        omega
      · rw [hor, hj1]; simp [contFold, byte_toNat]
      · rw [hj1]
        simp only [allCont, List.all_cons, byte_toNat, Bool.and_assoc]
        congr 1
        rw [show decide (b &&& 192#u8 = 128#u8) = decide (b.val / 64 = 2) from
          decide_eq_decide.mpr (and192 b)]
    · rename_i hge
      have : j.val = len.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [this, Nat.sub_self, List.take_zero]
      simp [contFold, allCont]
  · exact ⟨le_refl _, hi, hcp, rfl, rfl⟩

theorem leadClass_some (n l i m : Nat) (h : leadClass n = some (l, i, m)) :
    1 ≤ l ∧ l ≤ 3 ∧ i < 2 ^ 5 := by
  unfold leadClass at h
  split_ifs at h <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;> omega

/-- A sequence of two to four octets at `pos`: `utf8_at` reads the code point `decodeUtf8` does,
and refuses exactly where `decodeUtf8` throws. -/
theorem utf8_at_spec (c : Slice Std.U8) (pos : Std.Usize) (h : pos.val < c.length)
    (hb : 128 ≤ (c.val[pos.val]!).val) :
    der.utf8_at c pos ⦃ r => ∀ F, match r with
      | none => (decodeUtf8 (F + 1) (suffix c pos.val)).isOk = false
      | some (cp, k) => 2 ≤ k.val ∧ pos.val + k.val ≤ c.length ∧
        (decodeUtf8 (F + 1) (suffix c pos.val)).isOk =
          (decodeUtf8 F (suffix c (pos.val + k.val))).isOk ∧
        ∃ init minimum, leadClass (byte (c.val[pos.val]!)).toNat = some (k.val - 1, init, minimum) ∧
          cp.val = contFold init ((suffix c (pos.val + 1)).take (k.val - 1)) ⦄ := by
  unfold der.utf8_at
  rw [index_usize_spec c pos h, bind_ok]
  generalize hlead : c.val[pos.val]! = lead at hb
  have hs : suffix c pos.val = byte lead :: suffix c (pos.val + 1) := by
    rw [suffix_cons c _ h, hlead]
  rw [if_neg (by scalar_tac)]
  step with utf8_lead_spec lead as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok]
    intro F
    rw [hs, decodeUtf8_lead F _ _ (by rw [byte_toNat]; exact hb), byte_toNat]
    simp only [Option.map_none] at ho
    rw [← ho]
  | some val =>
    obtain ⟨len, init, minimum⟩ := val
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok, uncurry_apply_pair,
      Option.map_some] at ho ⊢
    obtain ⟨hl1, hl3, hinit⟩ := leadClass_some _ _ _ _ ho.symm
    have hspec : ∀ F, (decodeUtf8 (F + 1) (suffix c pos.val)).isOk =
        if (suffix c (pos.val + 1)).length < len.val then false
        else if allCont ((suffix c (pos.val + 1)).take len.val) then
          if contFold init.val ((suffix c (pos.val + 1)).take len.val) < minimum.val ∨
              contFold init.val ((suffix c (pos.val + 1)).take len.val) > 0x10ffff ∨
              (0xd800 ≤ contFold init.val ((suffix c (pos.val + 1)).take len.val) ∧
                contFold init.val ((suffix c (pos.val + 1)).take len.val) ≤ 0xdfff)
          then false else (decodeUtf8 F ((suffix c (pos.val + 1)).drop len.val)).isOk
        else false := by
      intro F
      rw [hs, decodeUtf8_lead F _ _ (by rw [byte_toNat]; exact hb), byte_toNat, ← ho]
      rfl
    have hsl : (suffix c (pos.val + 1)).length = c.length - (pos.val + 1) := by
      simp [suffix, Slice.length]
    step as ⟨p1, hp1⟩
    step as ⟨rem, hrem⟩
    split
    · rename_i hlt
      simp only [WP.spec_ok]
      intro F
      rw [hspec, if_pos (by rw [hsl]; scalar_tac)]
    · rename_i hge
      have hfit : pos.val + 1 + len.val ≤ c.length := by scalar_tac
      step with utf8_at_loop_spec c pos len init true 0#usize hfit hl3 (by simp)
        (by simpa using hinit) as ⟨cpv, kk, hcp, hk⟩
      simp only [Nat.add_zero, Nat.sub_zero, Bool.true_and] at hcp hk
      have hsp : ∀ F, (decodeUtf8 (F + 1) (suffix c pos.val)).isOk =
          if allCont ((suffix c (pos.val + 1)).take len.val) then
            if contFold init.val ((suffix c (pos.val + 1)).take len.val) < minimum.val ∨
                contFold init.val ((suffix c (pos.val + 1)).take len.val) > 0x10ffff ∨
                (0xd800 ≤ contFold init.val ((suffix c (pos.val + 1)).take len.val) ∧
                  contFold init.val ((suffix c (pos.val + 1)).take len.val) ≤ 0xdfff)
            then false else (decodeUtf8 F ((suffix c (pos.val + 1)).drop len.val)).isOk
          else false := by
        intro F; rw [hspec, if_neg (by rw [hsl]; omega)]
      rw [← hk, ← hcp] at hsp
      have hdrop : (suffix c (pos.val + 1)).drop len.val = suffix c (pos.val + (len.val + 1)) := by
        simp [suffix, List.drop_drop]; congr 1; omega
      split
      · rename_i hkk
        simp only [hkk, ite_true] at hsp
        split
        · rename_i hmin
          simp only [WP.spec_ok]
          intro F; rw [hsp, if_pos (Or.inl (by scalar_tac))]
        · rename_i hmin
          split
          · rename_i hmax
            simp only [WP.spec_ok]
            intro F; rw [hsp, if_pos (Or.inr (Or.inl (by scalar_tac)))]
          · rename_i hmax
            simp only [core.ops.range.RangeInclusive.new, bind_ok, contains_u32']
            split
            · rename_i hsur
              simp only [WP.spec_ok]
              intro F; rw [hsp, if_pos (Or.inr (Or.inr (by simpa using hsur)))]
            · rename_i hsur
              step as ⟨k1, hk1⟩
              intro F
              refine ⟨by omega, by omega, ?_, init.val, minimum.val, ?_, ?_⟩
              rotate_left
              · rw [byte_toNat, ← ho]; simp [hk1]
              · rw [hcp, hk1]; simp
              rw [hsp, if_neg (by
                simp only [decide_eq_true_eq] at hsur
                intro hc; rcases hc with hc | hc | hc
                · exact hmin (by scalar_tac)
                · exact hmax (by scalar_tac)
                · exact hsur hc), hdrop, hk1]
      · rename_i hkk
        simp only [WP.spec_ok]
        intro F; rw [hsp]; simp [hkk]

theorem der_bind_inv {α β : Type} {x : Except X509.Spec.Der.Error α}
    {f : α → Except X509.Spec.Der.Error β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- One step of `decodeUtf8` on a lead octet of 0x80 or more: the code points it gives. -/
theorem decodeUtf8_lead_ok (F : Nat) (b : UInt8) (rest : Bytes) (hb : 0x80 ≤ b.toNat)
    {l : List Nat} (h : decodeUtf8 (F + 1) (b :: rest) = .ok l) {len init minimum : Nat}
    (hc : leadClass b.toNat = some (len, init, minimum)) :
    ∃ l', decodeUtf8 F (rest.drop len) = .ok l' ∧ l = contFold init (rest.take len) :: l' := by
  rw [decodeUtf8] at h
  simp only [show ¬ b.toNat < 0x80 by omega, ite_false] at h
  unfold leadClass at hc
  split_ifs at hc with h1 h2 h3 <;> cases hc <;>
    simp only [*, ite_true, ite_false, except_pure, except_ok_bind, mapM_cont] at h
  all_goals
    split_ifs at h <;> try cases h
  all_goals
    simp only [List.foldl_map] at h
    split_ifs at h <;> try cases h
  all_goals
    obtain ⟨l', h1, h2⟩ := der_bind_inv h
    cases h2
    exact ⟨l', h1, rfl⟩

theorem decodeUtf8_ascii (F : Nat) (b : UInt8) (rest : Bytes) (hb : b.toNat < 0x80) :
    (decodeUtf8 (F + 1) (b :: rest)).isOk = (decodeUtf8 F rest).isOk := by
  rw [decodeUtf8]; simp [hb]

theorem code_point_at_12 (c : Slice Std.U8) (pos : Std.Usize) :
    der.code_point_at 12#u32 c pos = der.utf8_at c pos := by
  unfold der.code_point_at
  split
  · rfl
  all_goals first
    | (rename_i h; exact absurd (congrArg UScalar.val h) (by decide))
    | (rename_i h _ _; exact absurd rfl h)

/-- UTF8String: the scan accepts exactly the contents `decodeUtf8` decodes. -/
theorem chars_in_set_utf8 (c : Slice Std.U8) (pos : Std.Usize) (hpos : pos.val ≤ c.length)
    (F0 : Nat) (hF : (suffix c pos.val).length + 1 ≤ F0) :
    der.chars_in_set_loop 12#u32 c false (asciiBit 12) pos ⦃ r =>
      r = (decodeUtf8 F0 (suffix c pos.val)).isOk ⦄ := by
  unfold der.chars_in_set_loop
  apply loop.spec_decr_nat (fun (j : Std.Usize) => c.length - j.val)
    (fun j => pos.val ≤ j.val ∧ j.val ≤ c.length ∧ ∃ F, (suffix c j.val).length + 1 ≤ F ∧
      (decodeUtf8 F (suffix c j.val)).isOk = (decodeUtf8 F0 (suffix c pos.val)).isOk)
  · rintro j ⟨hpj, hj, F, hFj, heq⟩
    rw [← heq]
    unfold der.chars_in_set_loop.body
    dsimp only
    have hsl : ∀ p, (suffix c p).length = c.length - p := fun p => by simp [suffix, Slice.length]
    split
    · rename_i hlt
      have hlt' : j.val < c.length := by scalar_tac
      obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by rw [hsl] at hFj; omega⟩
      simp only [Bool.false_eq_true, ite_false]
      rw [index_usize_spec c j hlt', bind_ok]
      have hs : suffix c j.val = byte (c.val[j.val]!) :: suffix c (j.val + 1) := suffix_cons c _ hlt'
      split
      · rename_i hb
        step with in_ascii_set_spec 12 (c.val[j.val]!) (by scalar_tac) as ⟨b, hb'⟩
        have : b = true := by
          rw [hb']; simp [charsetOk]
        rw [if_pos this]
        step as ⟨j1, hj1⟩
        refine ⟨by omega, by scalar_tac, ⟨F', by rw [hsl] at *; scalar_tac, ?_⟩, by scalar_tac⟩
        rw [hj1, hs, decodeUtf8_ascii F' _ _ (by rw [byte_toNat]; scalar_tac)]
      · rename_i hb
        rw [code_point_at_12]
        step with utf8_at_spec c j hlt' (by scalar_tac) as ⟨o, ho⟩
        cases o with
        | none =>
          simp only [WP.spec_ok]
          rw [ho F']
        | some val =>
          obtain ⟨cp, k⟩ := val
          obtain ⟨hk2, hkl, hok, _⟩ := ho F'
          simp only [uncurry_apply_pair]
          step with in_charset_spec as ⟨b, hb'⟩
          have : b = true := by rw [hb']; simp [charsetOk]
          rw [if_pos this]
          step as ⟨j1, hj1⟩
          refine ⟨by omega, by scalar_tac, ⟨F', by rw [hsl] at *; scalar_tac, ?_⟩, by scalar_tac⟩
          rw [hj1, hok]
    · rename_i hge
      have : c.length ≤ j.val := by scalar_tac
      obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
      simp only [WP.spec_ok]
      rw [suffix_nil c _ this, decodeUtf8]; rfl
  · exact ⟨le_refl _, hpos, F0, hF, rfl⟩

/-- A specification computation whose only refusal is `utf8Invalid`. -/
def OnlyUtf8 {α : Type} (x : Except X509.Spec.Der.Error α) : Prop :=
  ∀ e, x = .error e → e = .utf8Invalid

theorem onlyUtf8_pure {α : Type} (a : α) : OnlyUtf8 (pure a : Except X509.Spec.Der.Error α) := by
  intro e h; cases h

theorem onlyUtf8_throw {α : Type} :
    OnlyUtf8 (throw .utf8Invalid : Except X509.Spec.Der.Error α) := by
  intro e h; cases h; rfl

theorem onlyUtf8_bind {α β : Type} (x : Except X509.Spec.Der.Error α)
    (f : α → Except X509.Spec.Der.Error β) (hx : OnlyUtf8 x) (hf : ∀ a, OnlyUtf8 (f a)) :
    OnlyUtf8 (x >>= f) := by
  intro e h
  cases x with
  | error e' => exact hx e (by cases h; rfl)
  | ok a => exact hf a e h

theorem decodeUtf8_only : ∀ (F : Nat) (l : Bytes), OnlyUtf8 (decodeUtf8 F l)
  | 0, l => by rw [decodeUtf8]; exact onlyUtf8_throw
  | F + 1, [] => by rw [decodeUtf8]; exact onlyUtf8_pure _
  | F + 1, b :: rest => by
    have ih := decodeUtf8_only F
    rw [decodeUtf8]
    dsimp only
    repeat (first | exact onlyUtf8_pure _ | exact onlyUtf8_throw | exact ih _ | apply onlyUtf8_bind | split | intro)

/-! ## `check_string` -/

/-- `check_string`'s answer and `decodeString`'s agree: both `None`, or both present and agreeing
on acceptance and on the refusal's error. -/
def StrAgrees : Option (core.result.Result Unit der.DerError) →
    Option (Except X509.Spec.Der.Error (List Nat)) → Prop
  | none, none => True
  | some a, some b => Agrees (fun _ _ => True) a b
  | _, _ => False

theorem is_wide_string_eq (n : Std.U32) :
    der.is_wide_string n = ok (decide (n.val = 28 ∨ n.val = 30)) := by
  unfold der.is_wide_string
  split
  · rfl
  · rfl
  · rename_i h28 h30
    have a28 : n.val ≠ 28 := fun e => h28 (UScalar.eq_of_val_eq e)
    have a30 : n.val ≠ 30 := fun e => h30 (UScalar.eq_of_val_eq e)
    simp [a28, a30]

theorem plain_agrees (r : Bool) (c : Bytes) (p : UInt8 → Bool) (e : der.DerError)
    (he : err e = .stringCharacter) (hr : r = c.all p) :
    Agrees (fun _ _ => True) (if r then core.result.Result.Ok () else core.result.Result.Err e)
      (if c.all p then pure (c.map (·.toNat)) else throw .stringCharacter) := by
  subst hr
  by_cases h : c.all p = true
  · simp only [h, ite_true, except_pure, agrees_ok_ok]
  · simp only [h, Bool.false_eq_true, ite_false, except_throw, agrees_err_err]; exact he

theorem wide_agrees (r : Bool) (cps : List Nat) (q : Nat → Bool) (hr : r = cps.all q) :
    Agrees (fun _ _ => True)
      (if r then core.result.Result.Ok () else core.result.Result.Err der.DerError.StringCharacter)
      (if cps.all q then pure cps else throw .stringCharacter) := by
  subst hr
  by_cases h : cps.all q = true
  · simp only [h, ite_true, except_pure, agrees_ok_ok]
  · simp only [h, Bool.false_eq_true, ite_false, except_throw, agrees_err_err]; rfl

theorem utf8_agrees (r : Bool) (x : Except X509.Spec.Der.Error (List Nat)) (hx : OnlyUtf8 x)
    (hr : r = x.isOk) :
    Agrees (fun _ _ => True)
      (if r then core.result.Result.Ok () else core.result.Result.Err der.DerError.Utf8Invalid) x := by
  subst hr
  cases x with
  | ok v => exact trivial
  | error e => show err _ = e; rw [hx e rfl]; rfl

theorem final_agrees (r : Bool) (bad : der.DerError) (x : Except X509.Spec.Der.Error (List Nat))
    (h : Agrees (fun _ _ => True)
      (if r then core.result.Result.Ok () else core.result.Result.Err bad) x) :
    (if r = true then ok (some (core.result.Result.Ok ()))
      else ok (some (core.result.Result.Err bad))) ⦃ r' => StrAgrees r' (some x) ⦄ := by
  split <;> simp_all [StrAgrees]

theorem narrow_in (n : Std.U32) (p : UInt8 → Bool)
    (hp : ∀ b : Std.U8, charsetOk n.val b.val = p (byte b)) (b : Std.U8) :
    der.in_charset n (core.convert.num.FromU32U8.from b) ⦃ r => r = p (byte b) ⦄ := by
  apply WP.spec_mono (in_charset_spec _ _)
  intro r hr
  rw [hr, core.convert.num.FromU32U8.from_val_eq, hp]

theorem ascii_in (n : Std.U32) (p : UInt8 → Bool)
    (hp : ∀ b : Std.U8, charsetOk n.val b.val = p (byte b)) (b : Std.U8) (hb : b.val < 128) :
    der.in_ascii_set (asciiBit n.val) b ⦃ r => r = p (byte b) ⦄ := by
  apply WP.spec_mono (in_ascii_set_spec _ _ hb)
  intro r hr
  rw [hr, hp]

/-- A narrow type's tests: `in_charset` on any octet and the table on those below `0x80`. -/
theorem narrow_both (n : Std.U32) (p : UInt8 → Bool)
    (hp : ∀ b : Std.U8, charsetOk n.val b.val = p (byte b)) :
    (∀ b : Std.U8,
      der.in_charset n (core.convert.num.FromU32U8.from b) ⦃ r => r = p (byte b) ⦄) ∧
      ∀ b : Std.U8, b.val < 128 →
        der.in_ascii_set (asciiBit n.val) b ⦃ r => r = p (byte b) ⦄ :=
  ⟨narrow_in n p hp, ascii_in n p hp⟩

theorem chars_in_set_eq (n : Std.U32) (c : Slice Std.U8) (w : Bool) :
    der.chars_in_set n c w = der.chars_in_set_loop n c w (asciiBit n.val) 0#usize := by
  unfold der.chars_in_set; rw [ascii_bit_eq, bind_ok]

/-- NumericString's characters (X.680 §41.4, Table 9). -/
def numericOk : UInt8 → Bool := fun b => b = 0x20 ∨ (0x30 ≤ b ∧ b ≤ 0x39)

/-- TeletexString: every octet, read as ISO 8859-1. -/
def teletexOk : UInt8 → Bool := fun _ => true

/-- IA5String: ASCII. -/
def ia5Ok : UInt8 → Bool := fun b => b.toNat < 128

/-- VisibleString: ASCII's printing characters and space. -/
def visibleOk : UInt8 → Bool := fun b => 0x20 ≤ b ∧ b ≤ 0x7e

/-- `check_string` is `Der.decodeString`: `None` for the tag numbers that aren't string types, and
otherwise acceptance exactly where the specification decodes, with its error where it refuses. -/
theorem check_string_spec (n : Std.U32) (c : Slice Std.U8) :
    der.check_string n c ⦃ r => StrAgrees r (decodeString n.val (bytes c.val)) ⦄ := by
  unfold der.check_string
  simp only [chars_in_set_eq]
  step with is_string_type_spec n as ⟨b, hb⟩
  split
  · rename_i hs
    rw [hs, eq_comm, decide_eq_true_iff] at hb
    simp only [stringTypes, List.mem_cons, List.not_mem_nil, or_false] at hb
    have hc0 : (bytes c.val) = suffix c 0 := by simp [suffix]
    rcases hb with h | h | h | h | h | h | h | h
    · obtain rfl : n = 12#u32 := UScalar.eq_of_val_eq h
      rw [show ((12#u32 : Std.U32)).val = 12 from rfl,
        show decodeString 12 (bytes c.val) =
          some (decodeUtf8 ((bytes c.val).length + 1) (bytes c.val)) from rfl]
      rw [if_pos rfl, bind_ok, if_neg (show ¬ ((12#u32 : Std.U32) = 28#u32) by decide),
        if_neg (show ¬ ((12#u32 : Std.U32) = 30#u32) by decide), is_wide_string_eq, bind_ok,
        show decide (((12#u32 : Std.U32)).val = 28 ∨ ((12#u32 : Std.U32)).val = 30) = false
          from by decide]
      step with chars_in_set_utf8 c 0#usize (by simp) ((bytes c.val).length + 1)
        (by simp [suffix]) as ⟨r, hr⟩
      apply final_agrees
      exact utf8_agrees _ _ (decodeUtf8_only _ _) (by rw [hr]; simp [suffix])
    · obtain rfl : n = 18#u32 := UScalar.eq_of_val_eq h
      have hK : ((18#u32 : Std.U32)).val = 18 := rfl
      obtain ⟨hin, hasc⟩ := narrow_both 18#u32 numericOk
        (fun b => by simp only [numericOk, charsetOk, hK, ite_true, byte_eq_lit, byte_le_lit, byte_le_lit']; rfl)
      rw [hK] at hasc
      rw [hK, show decodeString 18 (bytes c.val) = some (if (bytes c.val).all numericOk then
          pure ((bytes c.val).map (·.toNat)) else throw .stringCharacter) from rfl]
      rw [if_neg (show ¬ ((18#u32 : Std.U32) = 12#u32) by decide), bind_ok,
        if_neg (show ¬ ((18#u32 : Std.U32) = 28#u32) by decide),
        if_neg (show ¬ ((18#u32 : Std.U32) = 30#u32) by decide), is_wide_string_eq, bind_ok, hK,
        show decide ((18 : Nat) = 28 ∨ (18 : Nat) = 30) = false from rfl]
      step with chars_in_set_narrow 18#u32 c numericOk (by rw [hK]; decide) (by rw [hK]; decide)
        (by rw [hK]; decide) hin hasc 0#usize (by simp) as ⟨r, hr⟩
      apply final_agrees
      exact plain_agrees _ _ _ _ rfl (by rw [hr, hc0])
    · obtain rfl : n = 19#u32 := UScalar.eq_of_val_eq h
      have hK : ((19#u32 : Std.U32)).val = 19 := rfl
      obtain ⟨hin, hasc⟩ := narrow_both 19#u32 isPrintable
        (fun b => by simp [charsetOk, hK, byte, show b.val < 256 by scalar_tac])
      rw [hK] at hasc
      rw [hK, show decodeString 19 (bytes c.val) = some (if (bytes c.val).all isPrintable then
          pure ((bytes c.val).map (·.toNat)) else throw .stringCharacter) from rfl]
      rw [if_neg (show ¬ ((19#u32 : Std.U32) = 12#u32) by decide), bind_ok,
        if_neg (show ¬ ((19#u32 : Std.U32) = 28#u32) by decide),
        if_neg (show ¬ ((19#u32 : Std.U32) = 30#u32) by decide), is_wide_string_eq, bind_ok, hK,
        show decide ((19 : Nat) = 28 ∨ (19 : Nat) = 30) = false from rfl]
      step with chars_in_set_narrow 19#u32 c isPrintable (by rw [hK]; decide) (by rw [hK]; decide)
        (by rw [hK]; decide) hin hasc 0#usize (by simp) as ⟨r, hr⟩
      apply final_agrees
      exact plain_agrees _ _ _ _ rfl (by rw [hr, hc0])
    · obtain rfl : n = 20#u32 := UScalar.eq_of_val_eq h
      have hK : ((20#u32 : Std.U32)).val = 20 := rfl
      obtain ⟨hin, hasc⟩ := narrow_both 20#u32 teletexOk
        (fun b => by simp [teletexOk, charsetOk, hK])
      rw [hK] at hasc
      rw [hK, show decodeString 20 (bytes c.val) = some (pure ((bytes c.val).map (·.toNat))) from rfl,
        show (pure ((bytes c.val).map (·.toNat)) : Except X509.Spec.Der.Error (List Nat)) =
          (if (bytes c.val).all teletexOk then pure ((bytes c.val).map (·.toNat))
            else throw .stringCharacter) by simp [teletexOk]]
      rw [if_neg (show ¬ ((20#u32 : Std.U32) = 12#u32) by decide), bind_ok,
        if_neg (show ¬ ((20#u32 : Std.U32) = 28#u32) by decide),
        if_neg (show ¬ ((20#u32 : Std.U32) = 30#u32) by decide), is_wide_string_eq, bind_ok, hK,
        show decide ((20 : Nat) = 28 ∨ (20 : Nat) = 30) = false from rfl]
      step with chars_in_set_narrow 20#u32 c teletexOk (by rw [hK]; decide) (by rw [hK]; decide)
        (by rw [hK]; decide) hin hasc 0#usize (by simp) as ⟨r, hr⟩
      apply final_agrees
      exact plain_agrees _ _ _ _ rfl (by rw [hr, hc0])
    · obtain rfl : n = 22#u32 := UScalar.eq_of_val_eq h
      have hK : ((22#u32 : Std.U32)).val = 22 := rfl
      obtain ⟨hin, hasc⟩ := narrow_both 22#u32 ia5Ok
        (fun b => by simp [ia5Ok, charsetOk, hK, byte_toNat])
      rw [hK] at hasc
      rw [hK, show decodeString 22 (bytes c.val) = some (if (bytes c.val).all ia5Ok then
          pure ((bytes c.val).map (·.toNat)) else throw .stringCharacter) from rfl]
      rw [if_neg (show ¬ ((22#u32 : Std.U32) = 12#u32) by decide), bind_ok,
        if_neg (show ¬ ((22#u32 : Std.U32) = 28#u32) by decide),
        if_neg (show ¬ ((22#u32 : Std.U32) = 30#u32) by decide), is_wide_string_eq, bind_ok, hK,
        show decide ((22 : Nat) = 28 ∨ (22 : Nat) = 30) = false from rfl]
      step with chars_in_set_narrow 22#u32 c ia5Ok (by rw [hK]; decide) (by rw [hK]; decide)
        (by rw [hK]; decide) hin hasc 0#usize (by simp) as ⟨r, hr⟩
      apply final_agrees
      exact plain_agrees _ _ _ _ rfl (by rw [hr, hc0])
    · obtain rfl : n = 26#u32 := UScalar.eq_of_val_eq h
      have hK : ((26#u32 : Std.U32)).val = 26 := rfl
      obtain ⟨hin, hasc⟩ := narrow_both 26#u32 visibleOk
        (fun b => by simp [visibleOk, charsetOk, hK, byte_le_lit, byte_le_lit'])
      rw [hK] at hasc
      rw [hK, show decodeString 26 (bytes c.val) = some (if (bytes c.val).all visibleOk then
          pure ((bytes c.val).map (·.toNat)) else throw .stringCharacter) from rfl]
      rw [if_neg (show ¬ ((26#u32 : Std.U32) = 12#u32) by decide), bind_ok,
        if_neg (show ¬ ((26#u32 : Std.U32) = 28#u32) by decide),
        if_neg (show ¬ ((26#u32 : Std.U32) = 30#u32) by decide), is_wide_string_eq, bind_ok, hK,
        show decide ((26 : Nat) = 28 ∨ (26 : Nat) = 30) = false from rfl]
      step with chars_in_set_narrow 26#u32 c visibleOk (by rw [hK]; decide) (by rw [hK]; decide)
        (by rw [hK]; decide) hin hasc 0#usize (by simp) as ⟨r, hr⟩
      apply final_agrees
      exact plain_agrees _ _ _ _ rfl (by rw [hr, hc0])
    · obtain rfl : n = 28#u32 := UScalar.eq_of_val_eq h
      have hK : ((28#u32 : Std.U32)).val = 28 := rfl
      have hq : charsetOk 28 = fun u => decide (u ≤ 0x10ffff ∧ ¬ (0xd800 ≤ u ∧ u ≤ 0xdfff)) := by funext u; simp [charsetOk]
      rw [hK, show decodeString 28 (bytes c.val) = some (if (bytes c.val).length % 4 ≠ 0 then
          throw .stringCharacter else if (units 4 (bytes c.val)).all (fun u => decide (u ≤ 0x10ffff ∧ ¬ (0xd800 ≤ u ∧ u ≤ 0xdfff)))
          then pure (units 4 (bytes c.val)) else throw .stringCharacter) from rfl]
      rw [if_neg (show ¬ ((28#u32 : Std.U32) = 12#u32) by decide), bind_ok]
      rw [if_pos rfl]
      simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_ok]
      split
      · rename_i hm
        have hm' : c.length % 4 = 0 := by simpa [Slice.len_val] using hm
        rw [if_neg (show ¬ ((28#u32 : Std.U32) = 30#u32) by decide)]
        rw [is_wide_string_eq, bind_ok, hK, show decide ((28 : Nat) = 28 ∨ (28 : Nat) = 30) = true
          from rfl]
        step with chars_in_set_wide 28#u32 c 4#usize (by decide) (charsetOk 28)
          (fun pos hp => code_point_at_28 c pos hp)
          (fun u => by apply WP.spec_mono (in_charset_spec _ _); intro r hr; rw [hr, hK])
          0#usize (by simp) (by simpa using hm') as ⟨r, hr⟩
        apply final_agrees
        rw [if_neg (show ¬ ((bytes c.val).length % 4 ≠ 0) by simpa [Slice.length] using hm')]
        exact wide_agrees _ _ _ (by rw [hr, hc0, hq])
      · rename_i hm
        have hm' : c.length % 4 ≠ 0 := by simpa [Slice.len_val] using hm
        simp only [WP.spec_ok, StrAgrees]
        rw [if_pos (by simpa using hm')]
        rfl
    · obtain rfl : n = 30#u32 := UScalar.eq_of_val_eq h
      have hK : ((30#u32 : Std.U32)).val = 30 := rfl
      have hq : charsetOk 30 = fun u => decide (¬ (0xd800 ≤ u ∧ u ≤ 0xdfff)) := by funext u; simp [charsetOk]
      rw [hK, show decodeString 30 (bytes c.val) = some (if (bytes c.val).length % 2 ≠ 0 then
          throw .stringCharacter else if (units 2 (bytes c.val)).all (fun u => decide (¬ (0xd800 ≤ u ∧ u ≤ 0xdfff)))
          then pure (units 2 (bytes c.val)) else throw .stringCharacter) from rfl]
      rw [if_neg (show ¬ ((30#u32 : Std.U32) = 12#u32) by decide), bind_ok]
      rw [if_neg (show ¬ ((30#u32 : Std.U32) = 28#u32) by decide), if_pos rfl]
      simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_ok]
      split
      · rename_i hm
        have hm' : c.length % 2 = 0 := by simpa [Slice.len_val] using hm
        rw [is_wide_string_eq, bind_ok, hK, show decide ((30 : Nat) = 28 ∨ (30 : Nat) = 30) = true
          from rfl]
        step with chars_in_set_wide 30#u32 c 2#usize (by decide) (charsetOk 30)
          (fun pos hp => code_point_at_30 c pos hp)
          (fun u => by apply WP.spec_mono (in_charset_spec _ _); intro r hr; rw [hr, hK])
          0#usize (by simp) (by simpa using hm') as ⟨r, hr⟩
        apply final_agrees
        rw [if_neg (show ¬ ((bytes c.val).length % 2 ≠ 0) by simpa [Slice.length] using hm')]
        exact wide_agrees _ _ _ (by rw [hr, hc0, hq])
      · rename_i hm
        have hm' : c.length % 2 ≠ 0 := by simpa [Slice.len_val] using hm
        simp only [WP.spec_ok, StrAgrees]
        rw [if_pos (by simpa using hm')]
        rfl
  · rename_i hs
    simp only [WP.spec_ok]
    have : b = false := by simpa using hs
    rw [this, eq_comm, decide_eq_false_iff_not] at hb
    unfold decodeString
    split
    all_goals first
      | trivial
      | (rename_i h; exact absurd (by simp [stringTypes, h]) hb)

end X509Verify
