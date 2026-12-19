import X509Verify.Proofs.MerkleArith
import X509.Spec.Mtc.Certificate
import Sha2Hmac.Proofs.Hash256

/-!
# Merkle Tree proofs (draft-ietf-plants-merkle-tree-certs-09 §4.3.2, §4.4.3)

The loops keep the proof's position; the specification consumes a list of hashes. The shifting
loops run 64 times at most, and the specification's fuel is the value's width: both end at the
same shift.
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der X509.Spec.Mtc

namespace X509Verify

/-! ## SHA-256 -/

/-- The hasher has absorbed `m`. -/
def Absorbed (m : List Std.U8) (h : sha2_hmac.sha256.Sha256) : Prop :=
  Sha2Hmac.C256.Abs Sha2.Spec.Sha256.H0_256 m h.engine

theorem absorb_new : sha2_hmac.sha256.Sha256.new ⦃ h => Absorbed [] h ⦄ :=
  Sha2Hmac.C256.sha256_new_spec

theorem absorb (m : List Std.U8) (h : sha2_hmac.sha256.Sha256) (d : Slice Std.U8)
    (hm : Absorbed m h) (hb : m.length + d.length < 2 ^ 64) :
    sha2_hmac.sha256.Sha256.update h d ⦃ h' => Absorbed (m ++ d.val) h' ⦄ :=
  Sha2Hmac.C256.sha256_update_spec _ m h d hm hb

theorem absorb_finalize (m : List Std.U8) (h : sha2_hmac.sha256.Sha256) (hm : Absorbed m h)
    (hb : m.length < 2 ^ 64) :
    sha2_hmac.sha256.Sha256.finalize h ⦃ r => bytes r.val = sha256 (bytes m) ⦄ := by
  refine WP.spec_mono (Sha2Hmac.C256.sha256_finalize_spec m h hm hb) ?_
  intro r hr
  have e : ∀ l : List Std.U8, l.map Sha2Hmac.w8 = bytes l := fun l =>
    List.map_congr_left fun b _ => by rw [← UInt8.toNat_inj, Sha2Hmac.w8_toNat, byte_toNat]
  rw [e, e] at hr
  unfold sha256 toByteArray ofByteArray
  change _ = (Sha2.Spec.Bytes.sha256 (Sha2Hmac.Model.bytes (bytes m))).data.toList
  rw [← hr]
  simp [Sha2Hmac.Model.bytes]

theorem slice_len_lt (d : Slice Std.U8) : d.length < 2 ^ 63 + 2 ^ 63 := by
  have := Sha2Hmac.C256.slice_lt d; omega

/-! ## Interior nodes -/

theorem node_spec (a b : Slice Std.U8) (ha : a.length ≤ 32) (hb : b.length ≤ 32) :
    mtc.node a b ⦃ r => bytes r.val = Mtc.hash (0x01 :: (bytes a.val ++ bytes b.val)) ⦄ := by
  unfold mtc.node
  have la : a.val.length = a.length := rfl
  have lb : b.val.length = b.length := rfl
  refine WP.spec_bind absorb_new ?_
  intro h hh
  simp only [lift, bind_ok]
  have h1 : (Array.to_slice (Array.make 1#usize [1#u8])).val = [1#u8] := by
    simp [Array.make, Array.val_to_slice]
  refine WP.spec_bind (absorb _ h _ hh (by simp [Slice.length, h1])) ?_
  intro h1' hh1
  rw [h1] at hh1
  refine WP.spec_bind (absorb _ _ a hh1 (by simp; omega)) ?_
  intro h2 hh2
  refine WP.spec_bind (absorb _ _ b hh2 (by simp at *; omega)) ?_
  intro h3 hh3
  refine WP.spec_mono (absorb_finalize _ _ hh3 (by simp at *; omega)) ?_
  intro r hr
  rw [hr]
  simp only [List.nil_append, List.cons_append, bytes_cons, bytes_append]
  rfl

theorem hash_bytes_length (r : Array Std.U8 32#usize) : (Array.to_slice r).length = 32 := by
  simp

/-! ## The hashes of a proof -/

/-- The proof's hashes, as `splitHashes` cuts them. -/
def hashes (b : Bytes) : List Bytes :=
  (List.range (b.length / 32)).map fun i => (b.drop (32 * i)).take 32

theorem splitHashes_eq (b : Bytes) :
    splitHashes b = if b.length % 32 ≠ 0 then none else some (hashes b) := rfl

theorem hashes_nil : hashes [] = [] := rfl

theorem hashes_cons {b : Bytes} (h : 32 ≤ b.length) : hashes b = b.take 32 :: hashes (b.drop 32) := by
  unfold hashes
  have : b.length / 32 = (b.drop 32).length / 32 + 1 := by simp; omega
  rw [this, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, List.drop_drop]
  congr 2
  omega

/-- The octets of one hash. -/
theorem hash_slice (proof : Slice Std.U8) (pos e : Std.Usize) (he : e.val = pos.val + 32)
    (hlen : e.val ≤ proof.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
      { start := pos, «end» := e } ⦃ p =>
        bytes p.val = (suffix proof pos.val).take 32 ∧ p.length = 32 ⦄ := by
  have hv : proof.val.slice pos.val e.val = (proof.val.drop pos.val).take 32 := by
    rw [List.slice, he, Nat.add_sub_cancel_left]
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index]
  rw [ite_eq_left ⟨show pos.val ≤ e.val by omega, hlen⟩]
  simp only [WP.spec_ok, Slice.length, Slice.from_val]
  refine ⟨?_, ?_⟩
  · rw [hv, suffix]; simp
  · rw [hv, List.length_take, List.length_drop]
    have : proof.val.length = proof.length := rfl
    omega

theorem hash_size : mtc.HASH_SIZE.val = 32 := by unfold mtc.HASH_SIZE; rfl

/-! ## The shifts -/

theorem shiftUntilOdd_fuel : ∀ (a b f s : Nat), 0 < f → f < 2 ^ a → f < 2 ^ b →
    shiftUntilOdd a f s = shiftUntilOdd b f s
  | 0, _, f, _, h, ha, _ => by simp at ha; omega
  | _ + 1, 0, f, _, h, _, hb => by simp at hb; omega
  | a + 1, b + 1, f, s, h, ha, hb => by
    rw [shiftUntilOdd, shiftUntilOdd]
    split
    · rfl
    · exact shiftUntilOdd_fuel a b _ _ (by omega) (by rw [Nat.pow_succ] at ha; omega)
        (by rw [Nat.pow_succ] at hb; omega)

theorem and_one_iff (x : Std.U64) : (x &&& 1#u64) = 1#u64 ↔ x.val % 2 = 1 := by
  have h : (x &&& 1#u64).val = x.val % 2 := by rw [UScalar.val_and]; simp [Nat.and_one_is_mod]
  rw [← h]
  exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩

theorem u64_half (x : Std.U64) : (x >>> 1#i32 : Result Std.U64) ⦃ r => r.val = x.val / 2 ⦄ := by
  step as ⟨r, hr⟩
  rw [hr]; simp [Nat.shiftRight_eq_div_pow]

theorem shift_until_odd_spec (f s : Std.U64) (hf : 0 < f.val) :
    mtc.shift_until_odd f s ⦃ r =>
      (r.1.val, r.2.val) = shiftUntilOdd (bitWidth f.val + 1) f.val s.val ⦄ := by
  have key : mtc.shift_until_odd_loop f s 0#u32 ⦃ r =>
      (r.1.val, r.2.val) = shiftUntilOdd 64 f.val s.val ⦄ := by
    unfold mtc.shift_until_odd_loop
    apply loop.spec_decr_nat (fun (x : Std.U64 × Std.U64 × Std.U32) => 64 - x.2.2.val)
      (fun x => x.2.2.val ≤ 64 ∧
        shiftUntilOdd (64 - x.2.2.val) x.1.val x.2.1.val = shiftUntilOdd 64 f.val s.val)
    · rintro ⟨g, t, i⟩ ⟨hi, he⟩
      simp only at hi he ⊢
      unfold mtc.shift_until_odd_loop.body
      simp only [lift, bind_ok, show core.num.U64.BITS = 64#u32 from rfl]
      split
      · rename_i hlt
        have hlt' : i.val < 64 := by scalar_tac
        rw [show 64 - i.val = (64 - (i.val + 1)) + 1 by omega, shiftUntilOdd] at he
        by_cases ho : g.val % 2 = 1
        · rw [ite_eq_left ((and_one_iff g).mpr ho)]
          rw [ite_eq_left ho] at he
          simpa only [WP.spec_ok] using he
        · rw [ite_eq_right (fun h => ho ((and_one_iff g).mp h))]
          rw [ite_eq_right ho] at he
          refine WP.spec_bind (u64_half g) ?_
          intro g' hg
          refine WP.spec_bind (u64_half t) ?_
          intro t' ht
          step as ⟨i', hi'⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hg, ht, hi', he]
      · rename_i hge
        have : i.val = 64 := by scalar_tac
        rw [this, Nat.sub_self] at he
        simp only [WP.spec_ok]
        exact he
    · exact ⟨by simp, rfl⟩
  refine WP.spec_mono key ?_
  intro r hr
  rw [hr]
  exact shiftUntilOdd_fuel _ _ _ _ hf (u64_lt f)
    (Nat.lt_of_lt_of_le (lt_bitWidth _) (Nat.pow_le_pow_right (by decide) (by omega)))

theorem shiftUntilSnOdd_fuel : ∀ (a b f s t : Nat), 0 < s → s < 2 ^ a → s < 2 ^ b →
    shiftUntilSnOdd a f s t = shiftUntilSnOdd b f s t
  | 0, _, _, s, _, h, ha, _ => by simp at ha; omega
  | _ + 1, 0, _, s, _, h, _, hb => by simp at hb; omega
  | a + 1, b + 1, f, s, t, h, ha, hb => by
    rw [shiftUntilSnOdd, shiftUntilSnOdd]
    split
    · rfl
    · exact shiftUntilSnOdd_fuel a b _ _ _ (by omega) (by rw [Nat.pow_succ] at ha; omega)
        (by rw [Nat.pow_succ] at hb; omega)

theorem shift_until_s_odd_spec (f s t : Std.U64) (hs : 0 < s.val) (hst : s.val ≤ t.val) :
    mtc.shift_until_s_odd f s t ⦃ r =>
      (r.1.val, r.2.1.val, r.2.2.val) =
        shiftUntilSnOdd (bitWidth t.val + 1) f.val s.val t.val ⦄ := by
  have key : mtc.shift_until_s_odd_loop f s t 0#u32 ⦃ r =>
      (r.1.val, r.2.1.val, r.2.2.val) = shiftUntilSnOdd 64 f.val s.val t.val ⦄ := by
    unfold mtc.shift_until_s_odd_loop
    apply loop.spec_decr_nat (fun (x : Std.U64 × Std.U64 × Std.U64 × Std.U32) => 64 - x.2.2.2.val)
      (fun x => x.2.2.2.val ≤ 64 ∧ shiftUntilSnOdd (64 - x.2.2.2.val) x.1.val x.2.1.val x.2.2.1.val =
        shiftUntilSnOdd 64 f.val s.val t.val)
    · rintro ⟨g, u, v, i⟩ ⟨hi, he⟩
      simp only at hi he ⊢
      unfold mtc.shift_until_s_odd_loop.body
      simp only [lift, bind_ok, show core.num.U64.BITS = 64#u32 from rfl]
      split
      · rename_i hlt
        have hlt' : i.val < 64 := by scalar_tac
        rw [show 64 - i.val = (64 - (i.val + 1)) + 1 by omega, shiftUntilSnOdd] at he
        by_cases ho : u.val % 2 = 1
        · rw [ite_eq_left ((and_one_iff u).mpr ho)]
          rw [ite_eq_left ho] at he
          simpa only [WP.spec_ok] using he
        · rw [ite_eq_right (fun h => ho ((and_one_iff u).mp h))]
          rw [ite_eq_right ho] at he
          refine WP.spec_bind (u64_half g) ?_
          intro g' hg
          refine WP.spec_bind (u64_half u) ?_
          intro u' hu
          refine WP.spec_bind (u64_half v) ?_
          intro v' hv
          step as ⟨i', hi'⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hg, hu, hv, hi', he]
      · rename_i hge
        have : i.val = 64 := by scalar_tac
        rw [this, Nat.sub_self] at he
        simp only [WP.spec_ok]
        exact he
    · exact ⟨by simp, rfl⟩
  refine WP.spec_mono key ?_
  intro r hr
  rw [hr]
  exact shiftUntilSnOdd_fuel _ _ _ _ _ hs (u64_lt s)
    (Nat.lt_of_le_of_lt hst
      (Nat.lt_of_lt_of_le (lt_bitWidth _) (Nat.pow_le_pow_right (by decide) (by omega))))

theorem align_fuel (u : Bool) : ∀ (a b f s t : Nat), f < 2 ^ a → s < 2 ^ a → f < 2 ^ b →
    s < 2 ^ b → alignConsistency u a f s t = alignConsistency u b f s t
  | 0, 0, _, _, _, _, _, _, _ => rfl
  | 0, b + 1, f, s, t, h1, h2, _, _ => by
    have : f = s := by simp at h1 h2; omega
    rw [alignConsistency, alignConsistency, ite_eq_left (Or.inl this)]
  | a + 1, 0, f, s, t, _, _, h1, h2 => by
    have : f = s := by simp at h1 h2; omega
    rw [alignConsistency, alignConsistency, ite_eq_left (Or.inl this)]
  | a + 1, b + 1, f, s, t, h1, h2, h3, h4 => by
    rw [alignConsistency, alignConsistency]
    split
    · rfl
    · rw [Nat.pow_succ] at h1 h2 h3 h4
      exact align_fuel u a b _ _ _ (by omega) (by omega) (by omega) (by omega)

theorem align_spec (u : Bool) (f s t : Std.U64) (n : Nat) (hf : f.val < 2 ^ n) (hs : s.val < 2 ^ n) :
    mtc.align u f s t ⦃ r =>
      (r.1.val, r.2.1.val, r.2.2.val) = alignConsistency u n f.val s.val t.val ⦄ := by
  have key : mtc.align_loop u f s t 0#u32 ⦃ r =>
      (r.1.val, r.2.1.val, r.2.2.val) = alignConsistency u 65 f.val s.val t.val ⦄ := by
    unfold mtc.align_loop
    apply loop.spec_decr_nat (fun (x : Std.U64 × Std.U64 × Std.U64 × Std.U32) => 65 - x.2.2.2.val)
      (fun x => x.2.2.2.val ≤ 65 ∧
        alignConsistency u (65 - x.2.2.2.val) x.1.val x.2.1.val x.2.2.1.val =
          alignConsistency u 65 f.val s.val t.val)
    · rintro ⟨g, v, w, i⟩ ⟨hi, he⟩
      simp only at hi he ⊢
      have next : i.val < 65 → ¬ (g.val = v.val ∨ ((!u) = true ∧ v.val % 2 = 0)) →
          (do
            let g' ← g >>> 1#i32
            let v' ← v >>> 1#i32
            let w' ← w >>> 1#i32
            let i' ← i + 1#u32
            ok (ControlFlow.cont (g', v', w', i')) :
              Result (ControlFlow (Std.U64 × Std.U64 × Std.U64 × Std.U32)
                (Std.U64 × Std.U64 × Std.U64))) ⦃ r =>
            match r with
            | .done y => (y.1.val, y.2.1.val, y.2.2.val) = alignConsistency u 65 f.val s.val t.val
            | .cont x => (x.2.2.2.val ≤ 65 ∧
                alignConsistency u (65 - x.2.2.2.val) x.1.val x.2.1.val x.2.2.1.val =
                  alignConsistency u 65 f.val s.val t.val) ∧ 65 - x.2.2.2.val < 65 - i.val ⦄ := by
        intro hlt hn
        rw [show 65 - i.val = (65 - (i.val + 1)) + 1 by omega, alignConsistency,
          ite_eq_right hn] at he
        refine WP.spec_bind (u64_half g) ?_
        intro g' hg
        refine WP.spec_bind (u64_half v) ?_
        intro v' hv
        refine WP.spec_bind (u64_half w) ?_
        intro w' hw
        step as ⟨i', hi'⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hg, hv, hw, hi', he]
      have stop : i.val < 65 → (g.val = v.val ∨ ((!u) = true ∧ v.val % 2 = 0)) →
          (g.val, v.val, w.val) = alignConsistency u 65 f.val s.val t.val := by
        intro hlt hn
        rw [show 65 - i.val = (65 - (i.val + 1)) + 1 by omega, alignConsistency,
          ite_eq_left hn] at he
        exact he
      have even : (v &&& 1#u64) = 0#u64 ↔ v.val % 2 = 0 := by
        have h : (v &&& 1#u64).val = v.val % 2 := by
          rw [UScalar.val_and]; simp [Nat.and_one_is_mod]
        rw [← h]
        exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
      unfold mtc.align_loop.body
      simp only [lift, bind_ok, show core.num.U64.BITS = 64#u32 from rfl]
      split
      · rename_i hlt
        have hlt' : i.val < 65 := by scalar_tac
        by_cases hgv : g = v
        · rw [ite_eq_left hgv]
          simp only [WP.spec_ok]
          exact stop hlt' (Or.inl (by rw [hgv]))
        · have hgv' : g.val ≠ v.val := fun h => hgv (UScalar.eq_of_val_eq h)
          rw [ite_eq_right hgv]
          cases u with
          | true =>
            simp only [ite_true]
            exact WP.spec_mono (next hlt' (by simp [hgv'])) (by rintro (x | y) h <;> exact h)
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            by_cases h2 : v.val % 2 = 0
            · rw [ite_eq_left (even.mpr h2)]
              simp only [WP.spec_ok]
              exact stop hlt' (Or.inr ⟨rfl, h2⟩)
            · rw [ite_eq_right (fun h => h2 (even.mp h))]
              exact WP.spec_mono (next hlt' (by simp [hgv', h2]))
                (by rintro (x | y) h <;> exact h)
      · rename_i hge
        have : i.val = 65 := by scalar_tac
        rw [this, Nat.sub_self] at he
        simp only [WP.spec_ok]
        exact he
    · exact ⟨by simp, rfl⟩
  refine WP.spec_mono key ?_
  intro r hr
  rw [hr]
  have := u64_lt f
  have := u64_lt s
  exact align_fuel u _ _ _ _ _ (by omega) (by omega) hf hs

/-! ## Inclusion proofs -/

theorem suffix_length (s : Slice Std.U8) (n : Nat) : (suffix s n).length = s.length - n := by
  unfold suffix; rw [List.length_drop, bytes_length]

theorem suffix_drop (s : Slice Std.U8) (n k : Nat) : (suffix s n).drop k = suffix s (n + k) := by
  unfold suffix; rw [List.drop_drop]

theorem evaluate_loop_spec (proof : Slice Std.U8) (hlen : proof.length % 32 = 0)
    (f s : Std.U64) (r : Array Std.U8 32#usize) (pos : Std.Usize) (h0 : pos.val % 32 = 0)
    (hpos : pos.val ≤ proof.length) :
    mtc.evaluate_inclusion_proof_loop proof f s r pos ⦃ o =>
      o.map (fun a => bytes a.val) =
        foldInclusion Mtc.hash f.val s.val (bytes r.val) (hashes (suffix proof pos.val)) ⦄ := by
  unfold mtc.evaluate_inclusion_proof_loop
  apply loop.spec_decr_nat
    (fun (x : Std.U64 × Std.U64 × Array Std.U8 32#usize × Std.Usize) => proof.length - x.2.2.2.val)
    (fun x => x.2.2.2.val % 32 = 0 ∧ x.2.2.2.val ≤ proof.length ∧
      foldInclusion Mtc.hash x.1.val x.2.1.val (bytes x.2.2.1.val) (hashes (suffix proof x.2.2.2.val)) =
        foldInclusion Mtc.hash f.val s.val (bytes r.val) (hashes (suffix proof pos.val)))
  · rintro ⟨g, t, a, p⟩ ⟨hp0, hp, he⟩
    simp only at hp0 hp he ⊢
    unfold mtc.evaluate_inclusion_proof_loop.body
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
      have hal : (Array.to_slice a).length ≤ 32 := by simp
      have hcons : hashes (suffix proof p.val) = bytes c.val :: hashes (suffix proof e.val) := by
        rw [hashes_cons (by rw [suffix_length]; omega), hc, suffix_drop, he32]
      rw [hcons, foldInclusion] at he
      by_cases hs : t.val = 0
      · rw [ite_eq_left (UScalar.eq_of_val_eq (j := 0#u64) hs)]
        rw [ite_eq_left hs] at he
        simp only [WP.spec_ok, Option.map_none]
        exact he
      · rw [ite_eq_right (fun h => hs (by rw [h]; rfl))]
        rw [ite_eq_right hs] at he
        have left : (g.val % 2 = 1 ∨ g.val = t.val) →
            (do
              let s2 ← lift (Array.to_slice a)
              let r2 ← mtc.node c s2
              let (f2, s3) ← mtc.shift_until_odd g t
              ok (f2, s3, r2) : Result (Std.U64 × Std.U64 × Array Std.U8 32#usize)) ⦃ x =>
                foldInclusion Mtc.hash (x.1.val / 2) (x.2.1.val / 2) (bytes x.2.2.val)
                  (hashes (suffix proof e.val)) =
                foldInclusion Mtc.hash f.val s.val (bytes r.val) (hashes (suffix proof pos.val)) ⦄ := by
          intro ho
          rw [ite_eq_left ho] at he
          simp only [lift, bind_ok]
          refine WP.spec_bind (node_spec c _ (by omega) hal) ?_
          intro r2 hr2
          refine WP.spec_bind (shift_until_odd_spec g t (by omega)) ?_
          rintro ⟨f2, s3⟩ hfs
          refine (WP.spec_ok _).mpr ?_
          rw [← he, ← hfs, hr2, Array.val_to_slice]
        have right : ¬ (g.val % 2 = 1 ∨ g.val = t.val) →
            (do
              let s2 ← lift (Array.to_slice a)
              let r2 ← mtc.node s2 c
              ok (g, t, r2) : Result (Std.U64 × Std.U64 × Array Std.U8 32#usize)) ⦃ x =>
                foldInclusion Mtc.hash (x.1.val / 2) (x.2.1.val / 2) (bytes x.2.2.val)
                  (hashes (suffix proof e.val)) =
                foldInclusion Mtc.hash f.val s.val (bytes r.val) (hashes (suffix proof pos.val)) ⦄ := by
          intro ho
          rw [ite_eq_right ho] at he
          simp only [lift, bind_ok]
          refine WP.spec_bind (node_spec _ c hal (by omega)) ?_
          intro r2 hr2
          simp only [WP.spec_ok]
          rw [← he, hr2, Array.val_to_slice]
        simp only [lift, bind_ok] at left right
        simp only [lift, bind_ok]
        refine WP.spec_bind (Pₘ := fun x =>
          foldInclusion Mtc.hash (x.1.val / 2) (x.2.1.val / 2) (bytes x.2.2.val)
              (hashes (suffix proof e.val)) =
            foldInclusion Mtc.hash f.val s.val (bytes r.val) (hashes (suffix proof pos.val))) ?_ ?_
        · by_cases ho : g.val % 2 = 1
          · rw [ite_eq_left ((and_one_iff g).mpr ho)]
            exact left (Or.inl ho)
          · rw [ite_eq_right (fun h => ho ((and_one_iff g).mp h))]
            by_cases hgt : g = t
            · rw [ite_eq_left hgt]
              exact left (Or.inr (by rw [hgt]))
            · rw [ite_eq_right hgt]
              exact right (by rintro (h | h); exacts [ho h, hgt (UScalar.eq_of_val_eq h)])
        · rintro ⟨f1, s1, r1⟩ hx
          simp only at hx ⊢
          refine WP.spec_bind (u64_half f1) ?_
          intro f2 hf2
          refine WP.spec_bind (u64_half s1) ?_
          intro s2 hs2
          simp only [WP.spec_ok]
          refine ⟨by omega, by omega, ?_, by omega⟩
          rw [hf2, hs2, hx]
    · rename_i hge
      have : p.val = proof.length := by scalar_tac
      have hnil : suffix proof p.val = [] := by
        rw [← List.length_eq_zero_iff, suffix_length]; omega
      rw [hnil, hashes_nil, foldInclusion] at he
      by_cases hs : t.val = 0
      · rw [ite_eq_left (UScalar.eq_of_val_eq (j := 0#u64) hs)]
        rw [ite_eq_left hs] at he
        simpa only [WP.spec_ok, Option.map_some] using he
      · rw [ite_eq_right (fun h => hs (by rw [h]; rfl))]
        rw [ite_eq_right hs] at he
        simpa only [WP.spec_ok, Option.map_none] using he
  · exact ⟨h0, hpos, rfl⟩

theorem multiple_of_32 (proof : Slice Std.U8) :
    core.num.Usize.is_multiple_of (Slice.len proof) mtc.HASH_SIZE ⦃ b =>
      b = decide (proof.length % 32 = 0) ⦄ := by
  refine WP.spec_mono (core.num.Usize.is_multiple_of.spec _ _) ?_
  intro b hb
  rw [Bool.eq_iff_iff, hb, hash_size]
  simp

/-- **`evaluate_inclusion_proof` is §4.3.2's evaluation.** -/
theorem evaluate_inclusion_proof_spec (start stop index : Std.U64)
    (entry : Array Std.U8 32#usize) (proof : Slice Std.U8) :
    mtc.evaluate_inclusion_proof start stop index entry proof ⦃ o =>
      o.map (fun a => bytes a.val) = (splitHashes (bytes proof.val)).bind fun hs =>
        evaluateInclusionProof Mtc.hash start.val stop.val index.val (bytes entry.val) hs ⦄ := by
  unfold mtc.evaluate_inclusion_proof evaluateInclusionProof
  rw [splitHashes_eq, bytes_length]
  refine WP.spec_bind (valid_subtree_spec start stop) ?_
  intro b hb
  have none' : ∀ c : Prop, [Decidable c] → ∀ l : List Bytes,
      ((if c then none else some l).bind fun _ => (none : Option Bytes)) = none := by
    intro c _ l; split <;> rfl
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false, WP.spec_ok, ← hb, Bool.not_false, true_or, ite_true,
      Option.map_none]
    exact (none' _ _).symm
  | true =>
    simp only [ite_true, ← hb, Bool.not_true, Bool.false_eq_true, false_or]
    by_cases h1 : index.val < start.val
    · rw [ite_eq_left (show index < start from h1)]
      simp only [h1, true_or, ite_true, WP.spec_ok, Option.map_none]
      exact (none' _ _).symm
    · rw [ite_eq_right (show ¬ index < start from h1)]
      by_cases h2 : stop.val ≤ index.val
      · rw [ite_eq_left (show stop ≤ index from h2)]
        simp only [h2, or_true, ite_true, WP.spec_ok, Option.map_none]
        exact (none' _ _).symm
      · rw [ite_eq_right (show ¬ stop ≤ index from h2)]
        refine WP.spec_bind (multiple_of_32 proof) ?_
        intro m hm
        subst hm
        have hl : proof.val.length = proof.length := rfl
        by_cases h3 : proof.length % 32 = 0
        · simp only [h3, decide_true, ite_true, h1, h2, or_self, ite_false, hl, ne_eq,
            not_true_eq_false, Option.bind_some]
          step as ⟨f, hf⟩
          step as ⟨i1, hi1⟩
          step as ⟨s, hs⟩
          refine WP.spec_mono (evaluate_loop_spec proof h3 f s entry 0#usize rfl (by simp)) ?_
          intro o ho
          rw [ho, show f.val = index.val - start.val by omega,
            show s.val = stop.val - start.val - 1 by omega]
          simp [suffix]
        · simp only [h3, decide_false, Bool.false_eq_true, ite_false, WP.spec_ok, hl, ne_eq,
            not_false_eq_true, ite_true, Option.map_none, Option.bind_none]

end X509Verify
