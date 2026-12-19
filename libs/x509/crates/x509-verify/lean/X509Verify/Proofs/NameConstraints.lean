import X509Verify.Proofs.Extensions

/-!
# nameConstraints (RFC 5280 §4.2.1.10)
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

/-! ## Prefix masks -/

theorem prefix_octet_spec (b : Std.U8) :
    extensions.prefix_octet b ⦃ x => x = prefixOctet (byte b) ⦄ := by
  have key : ∀ k : Std.U8, b = k → extensions.prefix_octet k ⦃ x => x = prefixOctet (byte k) ⦄ →
      extensions.prefix_octet b ⦃ x => x = prefixOctet (byte b) ⦄ := by
    rintro k rfl h; exact h
  by_cases h : b.val = 0 ∨ b.val = 0x80 ∨ b.val = 0xc0 ∨ b.val = 0xe0 ∨ b.val = 0xf0 ∨
      b.val = 0xf8 ∨ b.val = 0xfc ∨ b.val = 0xfe ∨ b.val = 0xff
  · have e : ∀ k : Std.U8, b.val = k.val → b = k := fun k h => UScalar.eq_of_val_eq h
    rcases h with h | h | h | h | h | h | h | h | h
    · exact key ⟨0#8⟩ (e _ h) (by simp [extensions.prefix_octet]; decide)
    · exact key ⟨0x80#8⟩ (e _ h) (by simp [extensions.prefix_octet]; decide)
    · exact key ⟨0xc0#8⟩ (e _ h) (by simp [extensions.prefix_octet]; decide)
    · exact key ⟨0xe0#8⟩ (e _ h) (by simp [extensions.prefix_octet]; decide)
    · exact key ⟨0xf0#8⟩ (e _ h) (by simp [extensions.prefix_octet]; decide)
    · exact key ⟨0xf8#8⟩ (e _ h) (by simp [extensions.prefix_octet]; decide)
    · exact key ⟨0xfc#8⟩ (e _ h) (by simp [extensions.prefix_octet]; decide)
    · exact key ⟨0xfe#8⟩ (e _ h) (by simp [extensions.prefix_octet]; decide)
    · exact key ⟨0xff#8⟩ (e _ h) (by simp [extensions.prefix_octet]; decide)
  · simp only [not_or] at h
    have hne : ∀ k : Std.U8, b.val ≠ k.val → b ≠ k := fun k h e => h (by rw [e])
    have hb : ∀ k : UInt8, b.val ≠ k.toNat → byte b ≠ k := fun k h e => h (by rw [← e, byte_toNat])
    have hr : prefixOctet (byte b) = false := by
      simp only [prefixOctet, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false,
        hb 0 h.1, hb 0x80 h.2.1, hb 0xc0 h.2.2.1, hb 0xe0 h.2.2.2.1, hb 0xf0 h.2.2.2.2.1,
        hb 0xf8 h.2.2.2.2.2.1, hb 0xfc h.2.2.2.2.2.2.1, hb 0xfe h.2.2.2.2.2.2.2.1,
        hb 0xff h.2.2.2.2.2.2.2.2, decide_false]
    rw [hr]
    simp only [extensions.prefix_octet, hne ⟨0#8⟩ h.1, hne ⟨0x80#8⟩ h.2.1, hne ⟨0xc0#8⟩ h.2.2.1,
      hne ⟨0xe0#8⟩ h.2.2.2.1, hne ⟨0xf0#8⟩ h.2.2.2.2.1, hne ⟨0xf8#8⟩ h.2.2.2.2.2.1,
      hne ⟨0xfc#8⟩ h.2.2.2.2.2.2.1, hne ⟨0xfe#8⟩ h.2.2.2.2.2.2.2.1,
      hne ⟨0xff#8⟩ h.2.2.2.2.2.2.2.2, imp_self, WP.spec_ok]

theorem prefix_mask_loop0_spec (m : Slice Std.U8) (i : Std.Usize) (hi : i.val ≤ m.length) :
    extensions.prefix_mask_loop0 m i ⦃ j => j.val ≤ m.length ∧
      prefixMask (suffix m i.val) = prefixMask (suffix m j.val) ∧
      (j.val < m.length → byte (m.val[j.val]!) ≠ 0xff) ⦄ := by
  unfold extensions.prefix_mask_loop0
  apply loop.spec_decr_nat (fun (j : Std.Usize) => m.length - j.val)
    (fun j => j.val ≤ m.length ∧ prefixMask (suffix m i.val) = prefixMask (suffix m j.val))
  · rintro j ⟨hj, he⟩
    unfold extensions.prefix_mask_loop0.body
    by_cases hlt : j.val < m.length
    · rw [ite_eq_left (by scalar_tac), index_usize_spec m j hlt, bind_ok]
      by_cases hf : m.val[j.val]! = 255#u8
      · simp only [hf, ite_true]
        refine WP.spec_bind (usize_succ (n := Slice.len m) (by simpa using hlt)) ?_
        intro k hk
        simp only [WP.spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [he, suffix_cons m j.val hlt, hf, hk]
        rfl
      · simp only [hf, ite_false, WP.spec_ok]
        refine ⟨hj, he, fun _ h => hf ?_⟩
        exact UScalar.eq_of_val_eq (by rw [← byte_toNat, h]; rfl)
    · rw [ite_eq_right (by scalar_tac)]
      simp only [WP.spec_ok]
      exact ⟨hj, he, fun h => absurd h hlt⟩
  · exact ⟨hi, rfl⟩

theorem prefix_mask_loop1_spec (m : Slice Std.U8) (i : Std.Usize) (hi : i.val ≤ m.length) :
    extensions.prefix_mask_loop1 m i ⦃ x => x = (suffix m i.val).all (· = 0) ⦄ := by
  unfold extensions.prefix_mask_loop1
  apply loop.spec_decr_nat (fun (j : Std.Usize) => m.length - j.val)
    (fun j => j.val ≤ m.length ∧
      (suffix m i.val).all (· = 0) = (suffix m j.val).all (· = 0))
  · rintro j ⟨hj, he⟩
    unfold extensions.prefix_mask_loop1.body
    by_cases hlt : j.val < m.length
    · rw [ite_eq_left (by scalar_tac), index_usize_spec m j hlt, bind_ok]
      by_cases hf : m.val[j.val]! = 0#u8
      · rw [ite_eq_right (by simp [hf])]
        refine WP.spec_bind (usize_succ (n := Slice.len m) (by simpa using hlt)) ?_
        intro k hk
        simp only [WP.spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [he, suffix_cons m j.val hlt, hf, hk]
        rfl
      · rw [ite_eq_left (by simpa using hf)]
        simp only [WP.spec_ok]
        rw [he, suffix_cons m j.val hlt, List.all_cons]
        have : byte (m.val[j.val]!) ≠ 0 := fun h => hf
          (UScalar.eq_of_val_eq (by rw [← byte_toNat, h]; rfl))
        rw [decide_eq_false this, Bool.false_and]
    · rw [ite_eq_right (by scalar_tac)]
      simp only [WP.spec_ok]
      rw [he, suffix_nil m j.val (by omega)]; rfl
  · exact ⟨hi, rfl⟩

theorem prefix_mask_spec (m : Slice Std.U8) :
    extensions.prefix_mask m ⦃ x => x = prefixMask (bytes m.val) ⦄ := by
  unfold extensions.prefix_mask
  refine WP.spec_bind (prefix_mask_loop0_spec m 0#usize (by simp)) ?_
  rintro j ⟨hj, he, hf⟩
  have h0 : suffix m (0#usize : Std.Usize).val = bytes m.val := by simp [suffix]
  rw [h0] at he
  rw [he]
  by_cases hlt : j.val < m.length
  · rw [ite_eq_right (by scalar_tac), index_usize_spec m j hlt, bind_ok, suffix_cons m j.val hlt]
    refine WP.spec_bind (prefix_octet_spec _) ?_
    rintro _ rfl
    have hm : ∀ b l, b ≠ 0xff → prefixMask (b :: l) = (prefixOctet b && l.all (· = 0)) := by
      intro b l hb
      unfold prefixMask
      split
      · simp_all
      · rename_i h; cases h; exact absurd rfl hb
      · rename_i h; cases h; simp only [Bool.decide_and, Bool.decide_eq_true]
    rw [hm _ _ (hf hlt)]
    cases prefixOctet (byte (m.val[j.val]!)) with
    | false => simp
    | true =>
      simp only [ite_true, Bool.true_and]
      refine WP.spec_bind (usize_succ (n := Slice.len m) (by simpa using hlt)) ?_
      intro k hk
      rw [← hk]
      exact prefix_mask_loop1_spec m k (by omega)
  · rw [ite_eq_left (by scalar_tac), suffix_nil m j.val (by omega)]
    simp [prefixMask]

/-! ## Subtrees -/

/-- What a subtree's element holds. -/
def subtreeIn (t : X509.Spec.Der.Tlv) : Except X509.Spec.Error GeneralName :=
  parseAll (do
    let base ← generalName
    if let some m ← optionalElement (ctx 0) then
      let v ← liftDer (decodeInteger m.contents)
      if v = 0 then throw (.der .explicitDefault) else throw .nameConstraintsMinMax
    if (← optionalElement (ctx 1)).isSome then throw .nameConstraintsMinMax
    if let .ipAddress b := base then
      if b.length ≠ 8 ∧ b.length ≠ 32 then throw .ipAddressLength
      if !prefixMask (b.drop (b.length / 2)) then throw .ipMask
    pure base) t.contents

theorem subtree_one : OneElement tagSequence subtreeIn generalSubtree := by
  intro s
  unfold generalSubtree subtreeIn
  rw [parser_bind]
  rfl

theorem half_spec (b : Slice Std.U8) :
    Slice.len b / 2#usize ⦃ k => k.val = b.length / 2 ⦄ := by
  step as ⟨k, hk⟩
  simpa using hk

theorem half_mask_bind {β : Type} (b : Slice Std.U8) (f : Bool → Result β) (Q : β → Prop)
    (h : f (prefixMask ((bytes b.val).drop ((bytes b.val).length / 2))) ⦃ x => Q x ⦄) :
    (do
      let i ← Slice.len b / 2#usize
      let s ← core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b { start := i }
      let m ← extensions.prefix_mask s
      f m) ⦃ x => Q x ⦄ := by
  refine WP.spec_bind (half_spec b) ?_
  intro i hi
  refine WP.spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
    { start := i } b (by simp only [hi]; omega)) ?_
  intro s hs
  have hs2 : bytes s.val = (bytes b.val).drop ((bytes b.val).length / 2) := by
    rw [hs.1, hi]; simp [bytes, List.map_drop]
  rw [← hs2] at h
  refine WP.spec_bind (prefix_mask_spec s) ?_
  rintro _ rfl
  exact h

theorem bne_usize (a b : Std.Usize) : (a != b) = decide (a.val ≠ b.val) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, ne_eq, UScalar.eq_equiv]

theorem general_subtree_spec {r : reader.Reader} (h : InBounds r) :
    extensions.general_subtree r ⦃ x =>
      Reads (fun _ _ => True) x (generalSubtree (left r)) ⦄ := by
  unfold extensions.general_subtree generalSubtree
  tags
  accepted
  reads (element_spec h der.SEQUENCE tag_SEQUENCE) with e s r1 hs1 hr1 hb1
  obtain ⟨⟨rfl, hw⟩, hT⟩ := hr1
  reads (general_name_spec (inBounds_new e.contents)) with g g' r2 hs2 hr2 hb2
  obtain ⟨rfl, ho⟩ := hr2
  reads (optional_spec hb2 (ctag false 0#u32) (T := ctx 0) rfl) with p q r3 hs3 hr3 hb3
  obtain ⟨rfl, hp⟩ := hr3
  cases p with
  | some p =>
    simp only [Option.map_some]
    accepted
    agrees (check_integer_spec p.contents) with u i h4 h5
    have hz := decodeInteger_small h4 0 (by omega)
    simp only [Nat.cast_zero] at hz
    have hlen : (Slice.len p.contents = 1#usize) = (p.contents.val.length = 1) := by
      rw [UScalar.eq_equiv]; rfl
    simp only [hlen, hz]
    by_cases h1 : p.contents.val.length = 1
    · obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp h1
      simp only [h1, ite_true]
      rw [index_usize_spec p.contents 0#usize (by simp [Slice.length, h1]), bind_ok]
      have h0 : p.contents.val[(0#usize : Std.Usize).val]! = c := by simp [hc]
      rw [h0]
      have hb : bytes p.contents.val = [byte c] := by simp [bytes, hc]
      have hiff : ([byte c] = [UInt8.ofNat 0]) = (c = 0#u8) := by
        rw [UScalar.eq_equiv, ← byte_toNat, List.cons.injEq, and_iff_left rfl, ← UInt8.toNat_inj]
        rfl
      simp only [hb, hiff]
      by_cases hc0 : c = 0#u8 <;>
        simp only [hc0, ite_true, ite_false, cert_bind_err, WP.spec_ok, Reads, match_err_err, errE, err]
    · have : bytes p.contents.val ≠ [UInt8.ofNat 0] := fun h => by
        have := congrArg List.length h; simp [bytes] at this; exact h1 this
      simp only [h1, this, ite_false, cert_bind_err, WP.spec_ok, Reads, match_err_err, errE]
  | none =>
    simp only [Option.map_none]
    accepted
    reads (optional_spec hb3 (ctag false 1#u32) (T := ctx 1) rfl) with p q r4 hs4 hr4 hb4
    obtain ⟨rfl, hp⟩ := hr4
    cases p with
    | some p =>
      simp only [core.option.Option.is_some, Option.map_some, Option.isSome_some, ite_true,
        cert_bind_err, WP.spec_ok, Reads, match_err_err, errE]
    | none =>
      simp only [Option.map_none, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
        ite_false]
      cases g
      case Ip b =>
        simp only [gnOf, bne_usize, Slice.len_val, show (8#usize : Std.Usize).val = 8 from rfl,
          show (32#usize : Std.Usize).val = 32 from rfl, decide_eq_true_eq]
        have hl : (bytes b.val).length = b.length := by simp [bytes, Slice.length]
        by_cases h8 : b.length = 8
        · have h2 : ¬((bytes b.val).length ≠ 8 ∧ (bytes b.val).length ≠ 32) := by omega
          simp only [h8, ne_eq, not_true, ite_false, h2]
          refine half_mask_bind b _ _ ?_
          cases prefixMask ((bytes b.val).drop ((bytes b.val).length / 2)) with
          | false => spec_run; simp [Reads, cert_bind_err, errE]
          | true =>
            simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
            accepted
            finishes hb4
            simp only [WP.spec_ok, Reads, match_ok_ok]
            exact ⟨trivial, hb1, trivial⟩
        · by_cases h32 : b.length = 32
          · have h2 : ¬((bytes b.val).length ≠ 8 ∧ (bytes b.val).length ≠ 32) := by omega
            simp only [h8, h32, ne_eq, not_true, not_false_eq_true, ite_true, ite_false, h2]
            refine half_mask_bind b _ _ ?_
            cases prefixMask ((bytes b.val).drop ((bytes b.val).length / 2)) with
            | false => spec_run; simp [Reads, cert_bind_err, errE]
            | true =>
              simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
              accepted
              finishes hb4
              simp only [WP.spec_ok, Reads, match_ok_ok]
              exact ⟨trivial, hb1, trivial⟩
          · have h2 : (bytes b.val).length ≠ 8 ∧ (bytes b.val).length ≠ 32 := by omega
            simp only [h8, h32, ne_eq, not_false_eq_true, ite_true, h2, and_self]
            spec_run
            simp only [WP.spec_ok, Reads, match_err_err, errE]
      all_goals
        simp only [gnOf]
        accepted
        finishes hb4
        simp only [WP.spec_ok, Reads, match_ok_ok]
        exact ⟨trivial, hb1, trivial⟩

theorem general_subtrees_spec (e : Option reader.Element) :
    extensions.general_subtrees e ⦃ x => match e with
      | none => x = .Ok none
      | some e => Match (fun a b => ∃ c, a = some c ∧ ListRel generalSubtree c b) x
          (generalSubtrees (elt e)) ⦄ := by
  unfold extensions.general_subtrees
  cases e with
  | none => simp
  | some e =>
  simp only [generalSubtrees]
  refine WP.spec_bind (components_spec extensions.Subtree.Insts.X509_verifyScanComponent0Tuple
    () e.contents () generalSubtree (fun _ _ => True) trivial ?_) ?_
  · intro r count l s hb hc hl ht _
    change extensions.Subtree.Insts.X509_verifyScanComponent0Tuple.read () r count s ⦃ _ ⦄
    unfold extensions.Subtree.Insts.X509_verifyScanComponent0Tuple.read
    refine WP.spec_bind (general_subtree_spec hb) ?_
    rintro ⟨x, r2⟩ hx
    rcases reads_cases hx with ⟨a, b, rfl, hs, _, hb2⟩ | ⟨e, rfl, hs⟩
    · accepted; simp [Component, hs, hb2]
    · refused; simp [Component, hs]
  · rintro ⟨x, s⟩ hx
    unfold Listed at hx
    rcases match_cases hx with ⟨n, l, hx, hs, hn, _⟩ | ⟨e, hx, hs⟩ <;> simp only at hx <;> subst hx
    · simp only [elt_contents, hs]
      accepted
      simp only [zero_count hn]
      cases hl : l.isEmpty with
      | true => simp [cert_bind_err, errE]
      | false =>
        simp only [ite_false, Bool.false_eq_true, WP.spec_ok, match_ok_ok]
        exact ⟨_, rfl, hs⟩
    · simp only [elt_contents, hs]
      refused

structure NcRel (a : extensions.NameConstraints) (b : NameConstraints) : Prop where
  permitted : Option.Rel (ListRel generalSubtree) a.permitted b.permitted
  excluded : match a.excluded with
    | none => b.excluded = []
    | some c => ListRel generalSubtree c b.excluded

theorem name_constraints_spec (v : Slice Std.U8) :
    extensions.name_constraints v ⦃ x =>
      Match NcRel x (NameConstraints.decode (bytes v.val)) ⦄ := by
  unfold extensions.name_constraints NameConstraints.decode
  tags
  matches (only_spec v der.SEQUENCE tag_SEQUENCE) with e s hs hr
  obtain ⟨⟨rfl, hw⟩, _⟩ := hr
  reads (optional_spec (inBounds_new e.contents) (ctag true 0#u32) (T := ctxC 0) rfl)
    with p q r2 hs2 hr2 hb2
  obtain ⟨rfl, hp⟩ := hr2
  reads (optional_spec hb2 (ctag true 1#u32) (T := ctxC 1) rfl) with p' q' r3 hs3 hr3 hb3
  obtain ⟨rfl, hp'⟩ := hr3
  finishes hb3
  cases p with
  | none =>
    cases p' with
    | none => simp [core.option.Option.is_none, cert_bind_err, errE]
    | some p' =>
      simp only [core.option.Option.is_none, Option.map_none, Option.map_some, Option.isNone_none,
        Option.isNone_some, ite_true, ite_false, Bool.false_eq_true, and_false, Option.mapM_none]
      refine WP.spec_bind (general_subtrees_spec none) ?_
      rintro _ rfl
      accepted
      matches (general_subtrees_spec (some p')) with a l h4 h5
      obtain ⟨c, rfl, h5⟩ := h5
      simp only [WP.spec_ok, match_ok_ok]
      exact ⟨.none, h5⟩
  | some p =>
    simp only [core.option.Option.is_none, Option.map_some, Option.isNone_some, Bool.false_eq_true,
      false_and, ite_false, Option.mapM_some]
    matches (general_subtrees_spec (some p)) with a l h4 h5
    obtain ⟨c, rfl, h5⟩ := h5
    cases p' with
    | none =>
      simp only [Option.map_none]
      refine WP.spec_bind (general_subtrees_spec none) ?_
      rintro _ rfl
      accepted
      simp only [WP.spec_ok, match_ok_ok]
      exact ⟨.some h5, rfl⟩
    | some p' =>
      simp only [Option.map_some]
      matches (general_subtrees_spec (some p')) with a l h6 h7
      obtain ⟨c, rfl, h7⟩ := h7
      simp only [WP.spec_ok, match_ok_ok]
      exact ⟨.some h5, h7⟩

end X509Verify
