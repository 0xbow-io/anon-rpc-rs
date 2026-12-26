import X509Verify.Proofs.Merkle

/-!
# Subtree consistency proofs (draft-ietf-plants-merkle-tree-certs-09 §4.4.3)
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der X509.Spec.Mtc

namespace X509Verify

/-- Array equality is equality of octets. -/
theorem array_eq_spec {n : Std.Usize} (a b : Array Std.U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      ok (decide (bytes a.val = bytes b.val)) := by
  have h := slice_eq_spec (Array.to_slice a) (Array.to_slice b)
  rw [Array.val_to_slice, Array.val_to_slice] at h
  rw [← h]
  have la : a.val.length = b.val.length := by simp
  unfold core.array.equality.PartialEqArray.eq core.slice.cmp.PartialEqSlice.eq
  simp [Slice.length, la]

theorem eq_usize_zero {x : Std.U64} (h : x.val = 0) : x = 0#u64 := UScalar.eq_of_val_eq (j := 0#u64) h

/-- The shift keeps `sn ≤ tn`. -/
theorem shiftUntilSnOdd_le : ∀ (a f s t : Nat), s ≤ t →
    (shiftUntilSnOdd a f s t).2.1 ≤ (shiftUntilSnOdd a f s t).2.2
  | 0, _, _, _, h => h
  | a + 1, f, s, t, h => by
    rw [shiftUntilSnOdd]
    split
    · exact h
    · exact shiftUntilSnOdd_le a _ _ _ (Nat.div_le_div_right h)

theorem alignConsistency_le (u : Bool) : ∀ (a f s t : Nat), s ≤ t →
    (alignConsistency u a f s t).2.1 ≤ (alignConsistency u a f s t).2.2
  | 0, _, _, _, h => h
  | a + 1, f, s, t, h => by
    rw [alignConsistency]
    split
    · exact h
    · exact alignConsistency_le u a _ _ _ (Nat.div_le_div_right h)

/-- The state of the loop stands for a call of `foldConsistency`. -/
def Folds (proof : Slice Std.U8) (node root : Bytes) (v : Bool)
    (x : Std.U64 × Std.U64 × Std.U64 × Std.Usize × Array Std.U8 32#usize × Array Std.U8 32#usize) :
    Prop :=
  x.2.2.2.1.val % 32 = 0 ∧ x.2.2.2.1.val ≤ proof.length ∧ x.2.1.val ≤ x.2.2.1.val ∧
    foldConsistency Mtc.hash node root x.1.val x.2.1.val x.2.2.1.val (bytes x.2.2.2.2.1.val)
      (bytes x.2.2.2.2.2.val) (hashes (suffix proof x.2.2.2.1.val)) = v

/-- One hash of the proof, where both halves hash it on the left. -/
theorem fold_left (proof : Slice Std.U8) (node root : Bytes) (v : Bool) (c : Slice Std.U8)
    (hcl : c.length = 32) (rest : List Bytes) (f s t : Std.U64) (fr sr : Array Std.U8 32#usize)
    (hst : s.val ≤ t.val) (ht : t.val ≠ 0) (ho : s.val % 2 = 1 ∨ s.val = t.val)
    (he : foldConsistency Mtc.hash node root f.val s.val t.val (bytes fr.val) (bytes sr.val)
      (bytes c.val :: rest) = v) :
    (do
      let fr2 ←
        if f < s
        then do
          let s2 ← lift (Array.to_slice fr)
          mtc.node c s2
        else ok fr
      let s2 ← lift (Array.to_slice sr)
      let sr2 ← mtc.node c s2
      let (f2, s3, t2) ← mtc.shift_until_s_odd f s t
      ok (f2, s3, t2, fr2, sr2) :
        Result (Std.U64 × Std.U64 × Std.U64 × Array Std.U8 32#usize × Array Std.U8 32#usize)) ⦃ x =>
        x.2.1.val ≤ x.2.2.1.val ∧
        foldConsistency Mtc.hash node root (x.1.val / 2) (x.2.1.val / 2) (x.2.2.1.val / 2)
          (bytes x.2.2.2.1.val) (bytes x.2.2.2.2.val) rest = v ⦄ := by
  rw [foldConsistency, ite_eq_right ht, ite_eq_left ho] at he
  have hs : 0 < s.val := by omega
  have hl : ∀ a : Array Std.U8 32#usize, (Array.to_slice a).length ≤ 32 := fun a => by simp
  refine WP.spec_bind (Pₘ := fun fr2 : Array Std.U8 32#usize => bytes fr2.val =
    if f.val < s.val then Mtc.hash (0x01 :: (bytes c.val ++ bytes fr.val)) else bytes fr.val) ?_ ?_
  · by_cases hfs : f.val < s.val
    · rw [ite_eq_left (show f < s from hfs), ite_eq_left hfs]
      simp only [lift, bind_ok]
      refine WP.spec_mono (node_spec c _ (by omega) (hl fr)) ?_
      intro r hr
      rw [hr, Array.val_to_slice]
    · rw [ite_eq_right (show ¬ f < s from hfs), ite_eq_right hfs]
      simp only [WP.spec_ok]
  · intro fr2 hfr2
    simp only [lift, bind_ok]
    refine WP.spec_bind (node_spec c _ (by omega) (hl sr)) ?_
    intro sr2 hsr2
    refine WP.spec_bind (shift_until_s_odd_spec f s t hs hst) ?_
    rintro ⟨f2, s3, t2⟩ hfs
    refine (WP.spec_ok _).mpr ?_
    simp only at hfs ⊢
    have hle := shiftUntilSnOdd_le (bitWidth t.val + 1) f.val s.val t.val hst
    rw [← hfs] at hle he
    refine ⟨hle, ?_⟩
    rw [hfr2, hsr2, Array.val_to_slice]
    exact he

theorem consistency_loop_spec (proof : Slice Std.U8) (hlen : proof.length % 32 = 0)
    (node root : Array Std.U8 32#usize) (f s t : Std.U64) (pos : Std.Usize)
    (fr sr : Array Std.U8 32#usize) (v : Bool)
    (h : Folds proof (bytes node.val) (bytes root.val) v (f, s, t, pos, fr, sr)) :
    mtc.verify_consistency_proof_loop0 proof node root f s t pos fr sr ⦃ b => b = v ⦄ := by
  unfold mtc.verify_consistency_proof_loop0
  apply loop.spec_decr_nat
    (fun (x : Std.U64 × Std.U64 × Std.U64 × Std.Usize × Array Std.U8 32#usize ×
      Array Std.U8 32#usize) => proof.length - x.2.2.2.1.val)
    (Folds proof (bytes node.val) (bytes root.val) v)
  · rintro ⟨f, s, t, p, fr, sr⟩ ⟨hp0, hp, hst, he⟩
    simp only at hp0 hp hst he ⊢
    unfold mtc.verify_consistency_proof_loop0.body
    dsimp only
    have hmax : proof.length ≤ Usize.max := proof.property
    split
    · rename_i hlt
      have hlt' : p.val < proof.length := by scalar_tac
      have h32 : p.val + 32 ≤ proof.length := by omega
      have hsz := hash_size
      step as ⟨e, hne⟩
      have he32 : e.val = p.val + 32 := by omega
      refine WP.spec_bind (hash_slice proof p e he32 (by omega)) ?_
      rintro c ⟨hc, hcl⟩
      rw [show hashes (suffix proof p.val) = bytes c.val :: hashes (suffix proof e.val) by
        rw [hashes_cons (by rw [suffix_length]; omega), hc, suffix_drop, he32]] at he
      by_cases ht : t.val = 0
      · rw [ite_eq_left (eq_usize_zero ht)]
        rw [foldConsistency, ite_eq_left ht] at he
        simp only [WP.spec_ok]
        exact he
      · rw [ite_eq_right (fun h => ht (by rw [h]; rfl))]
        have left := fun ho => fold_left proof (bytes node.val) (bytes root.val) v c hcl
          (hashes (suffix proof e.val)) f s t fr sr hst ht ho he
        simp only [lift, bind_ok] at left ⊢
        refine WP.spec_bind (Pₘ := fun (x : Std.U64 × Std.U64 × Std.U64 ×
          Array Std.U8 32#usize × Array Std.U8 32#usize) => x.2.1.val ≤ x.2.2.1.val ∧
          foldConsistency Mtc.hash (bytes node.val) (bytes root.val) (x.1.val / 2) (x.2.1.val / 2)
            (x.2.2.1.val / 2) (bytes x.2.2.2.1.val) (bytes x.2.2.2.2.val)
            (hashes (suffix proof e.val)) = v) ?_ ?_
        · by_cases ho : s.val % 2 = 1
          · rw [ite_eq_left ((and_one_iff s).mpr ho)]
            exact left (Or.inl ho)
          · rw [ite_eq_right (fun h => ho ((and_one_iff s).mp h))]
            by_cases hgt : s = t
            · rw [ite_eq_left hgt]
              exact left (Or.inr (by rw [hgt]))
            · rw [ite_eq_right hgt]
              have hno : ¬ (s.val % 2 = 1 ∨ s.val = t.val) := by
                rintro (h | h); exacts [ho h, hgt (UScalar.eq_of_val_eq h)]
              rw [foldConsistency, ite_eq_right ht, ite_eq_right hno] at he
              refine WP.spec_bind (node_spec _ c (by simp) (by omega)) ?_
              intro r2 hr2
              refine (WP.spec_ok _).mpr ⟨hst, ?_⟩
              simp only
              rw [hr2, Array.val_to_slice]
              exact he
        · rintro ⟨f1, s1, t1, fr1, sr1⟩ ⟨hx1, hx2⟩
          simp only at hx1 hx2 ⊢
          refine WP.spec_bind (u64_half f1) ?_
          intro f2 hf2
          refine WP.spec_bind (u64_half s1) ?_
          intro s2 hs2
          refine WP.spec_bind (u64_half t1) ?_
          intro t2 ht2
          refine (WP.spec_ok _).mpr ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
          · show e.val % 32 = 0; omega
          · show e.val ≤ proof.length; omega
          · show s2.val ≤ t2.val; rw [hs2, ht2]; exact Nat.div_le_div_right hx1
          · simp only [hf2, hs2, ht2]; exact hx2
          · show proof.length - e.val < proof.length - p.val; omega
    · rename_i hge
      have : p.val = proof.length := by scalar_tac
      have hnil : suffix proof p.val = [] := by
        rw [← List.length_eq_zero_iff, suffix_length]; omega
      rw [hnil, hashes_nil, foldConsistency] at he
      simp only [array_eq_spec, bind_ok]
      subst he
      by_cases ht : t.val = 0
      · rw [ite_eq_left (eq_usize_zero ht)]
        by_cases hfr : bytes fr.val = bytes node.val
        · simp [hfr, ht, WP.spec_ok, beq_eq_decide]
        · simp [hfr, ht, WP.spec_ok]
      · rw [ite_eq_right (fun h => ht (by rw [h]; rfl))]
        simp [ht, WP.spec_ok]
  · exact h

theorem consistency_loop_eq :
    mtc.verify_consistency_proof_loop1 = mtc.verify_consistency_proof_loop0 := rfl

theorem hash_at_zero (proof : Slice Std.U8) (h : 32 ≤ proof.length) :
    mtc.hash_at proof 0#usize ⦃ r => bytes r.val = (suffix proof 0).take 32 ⦄ := by
  unfold mtc.hash_at
  have hsz := hash_size
  have hmax : proof.length ≤ Usize.max := proof.property
  simp only [lift, bind_ok, Array.to_slice_mut]
  step as ⟨i, hi⟩
  have hi32 : i.val = (0#usize : Std.Usize).val + 32 := by simp at hi ⊢; omega
  refine WP.spec_bind (hash_slice proof 0#usize i hi32 (by simp at hi32; omega)) ?_
  rintro c ⟨hc, hcl⟩
  refine WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simp [hcl])) ?_
  rintro _ rfl
  simp only [WP.spec_ok]
  rw [Array.from_slice_val _ _ (by simpa using hcl)]
  simpa using hc

/-- **`verify_consistency_proof` is §4.4.3's verification.** -/
theorem verify_consistency_proof_spec (n start stop : Std.U64) (proof : Slice Std.U8)
    (node root : Array Std.U8 32#usize) :
    mtc.verify_consistency_proof n start stop proof node root ⦃ b =>
      b = match splitHashes (bytes proof.val) with
        | none => false
        | some hs => verifyConsistencyProof Mtc.hash n.val start.val stop.val hs (bytes node.val)
            (bytes root.val) ⦄ := by
  unfold mtc.verify_consistency_proof
  rw [splitHashes_eq, bytes_length, show proof.val.length = proof.length from rfl]
  refine WP.spec_bind (valid_subtree_spec start stop) ?_
  intro b hb
  by_cases h3 : proof.length % 32 = 0
  swap
  · simp only [h3, ne_eq, not_false_eq_true, ite_true]
    split
    · split
      · simp only [WP.spec_ok]
      · refine WP.spec_bind (multiple_of_32 proof) ?_
        rintro _ rfl
        simp only [h3, decide_false, Bool.false_eq_true, ite_false, WP.spec_ok]
    · simp only [WP.spec_ok]
  simp only [h3, ne_eq, not_true_eq_false, ite_false]
  unfold verifyConsistencyProof
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false, WP.spec_ok, ← hb, Bool.not_false, true_or, ite_true]
  | true =>
    simp only [ite_true, ← hb, Bool.not_true, Bool.false_eq_true, false_or]
    have hle : start.val ≤ stop.val := by
      unfold validSubtree at hb
      exact (decide_eq_true_eq.mp hb.symm).1
    by_cases h1 : n.val < stop.val
    · rw [ite_eq_left (show n < stop from h1), ite_eq_left h1]
      simp only [WP.spec_ok]
    rw [ite_eq_right (show ¬ n < stop from h1), ite_eq_right h1]
    refine WP.spec_bind (multiple_of_32 proof) ?_
    rintro _ rfl
    simp only [h3, decide_true, ite_true]
    have empty : core.slice.Slice.is_empty proof = ok (decide (proof.length = 0)) := rfl
    have emptyH : (hashes (bytes proof.val)).isEmpty = decide (proof.length = 0) := by
      have : (bytes proof.val).length = proof.length := bytes_length _
      by_cases h0 : proof.length = 0
      · rw [List.length_eq_zero_iff.mp (by omega : (bytes proof.val).length = 0)]
        simp [h0, hashes_nil]
      · rw [hashes_cons (by omega)]; simp [h0]
    by_cases h2 : start = stop
    · rw [ite_eq_left h2, ite_eq_left (by rw [h2]), emptyH, empty, bind_ok]
      by_cases h0 : proof.length = 0
      · simp only [h0, decide_true, ite_true]
        refine WP.spec_bind absorb_new ?_
        intro h hh
        refine WP.spec_bind (absorb_finalize _ _ hh (by simp)) ?_
        intro d hd
        rw [array_eq_spec, hd]
        simp only [WP.spec_ok, beq_eq_decide, Mtc.hash, bytes_nil, true_and, Bool.decide_eq_true]
        exact decide_eq_decide.mpr Iff.rfl
      · simp [h0, WP.spec_ok]
    · have h2' : start.val ≠ stop.val := fun h => h2 (UScalar.eq_of_val_eq h)
      rw [ite_eq_right h2, ite_eq_right h2']
      have h4 : 1 ≤ stop.val := by omega
      have h5 : 1 ≤ n.val := by omega
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      have hw := lt_bitWidth n.val
      have hdec : decide (stop = n) = decide (stop.val - 1 = n.val - 1) := by
        rw [decide_eq_decide]
        constructor
        · rintro rfl; rfl
        · intro h; exact UScalar.eq_of_val_eq (by omega)
      refine WP.spec_bind (align_spec (decide (stop = n)) start i1 i2 (bitWidth n.val + 1)
        (by rw [Nat.pow_succ]; omega) (by rw [Nat.pow_succ]; omega)) ?_
      rintro ⟨f, s, t⟩ hx
      change (if (f != s) = true then _ else _) ⦃ _ ⦄
      simp only at hx
      have hst := alignConsistency_le (decide (stop = n)) (bitWidth n.val + 1) start.val i1.val i2.val
        (by omega)
      rw [← hx] at hst
      rw [show i1.val = stop.val - 1 by omega, show i2.val = n.val - 1 by omega, hdec] at hx
      rw [← hx]
      simp only
      by_cases hfs : f = s
      · rw [hfs]
        simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true]
        rw [consistency_loop_eq]
        exact consistency_loop_spec proof h3 node root s s t 0#usize node node
          (foldConsistency Mtc.hash (bytes node.val) (bytes root.val) s.val s.val t.val
            (bytes node.val) (bytes node.val) (hashes (bytes proof.val)))
          ⟨rfl, by simp, hst, by simp [suffix]⟩
      · have hfs' : f.val ≠ s.val := fun h => hfs (UScalar.eq_of_val_eq h)
        simp only [bne_iff_ne, ne_eq, hfs, not_false_eq_true, ite_true, hfs', ite_false, empty, bind_ok]
        by_cases h0 : proof.length = 0
        · simp only [h0, decide_true, ite_true, WP.spec_ok]
          have : (hashes (bytes proof.val)).isEmpty = true := by rw [emptyH]; simp [h0]
          rw [List.isEmpty_iff.mp this]
        · simp only [h0, decide_false, Bool.false_eq_true, ite_false]
          refine WP.spec_bind (hash_at_zero proof (by omega)) ?_
          intro fr hfr
          have hb' : (bytes proof.val).length = proof.length := bytes_length _
          rw [hashes_cons (by omega)]
          simp only
          refine consistency_loop_spec proof h3 node root f s t mtc.HASH_SIZE fr fr _
            ⟨by rw [hash_size], by rw [hash_size]; omega, hst, ?_⟩
          simp only [hash_size, hfr, suffix, List.drop_zero]

end X509Verify
