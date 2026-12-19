/-
MGF1 in `src/pss.rs` against RFC 8017 appendix B.2.1: `mgf1_xor` XORs `MGF1(seed, data.len())`
into `data`, or refuses a mask longer than `2^32 hLen` octets as the specification does. The mask
is `Sha2Hmac.Mgf1P.gL`, the closed form the SHA-2 library proves equal to the specification's.
-/
import RsaVerify.Proofs.Hash

open Aeneas Aeneas.Std Result
open rsa_verify
open Sha2Hmac (w8)
open Sha2Hmac.Mgf1P (gL get_set)

namespace RsaVerify

theorem take_setSlice (l s : List Std.U8) (h : s.length ≤ l.length) :
    (l.setSlice! 0 s).take s.length = s := by
  have hl : (l.setSlice! 0 s).length = l.length := by simp
  apply List.ext_getElem! (by rw [List.length_take, hl]; omega)
  intro i
  by_cases hi : i < s.length
  · rw [List.getElem!_take_of_lt _ _ _ hi, List.getElem!_setSlice!_middle _ _ _ _ (by omega)]
    simp
  · rw [getElem!_neg _ i (by simp; omega), getElem!_neg _ i hi]

theorem ceil_cover (n d : Nat) (hd : 0 < d) : n ≤ (n + d - 1) / d * d := by
  have h := Nat.div_add_mod (n + d - 1) d
  have := Nat.mod_lt (n + d - 1) hd
  rw [Nat.mul_comm] at h
  omega

section
variable {H : Type} {inst : hash_id.Hashes H} {hashes : H}
  {hashOf : Rsa.Spec.HashId → Option Rsa.Spec.Hash}

/-- A lawful provider's digest, with its length. -/
theorem digest_spec (law : Lawful inst hashes hashOf) (id : hash_id.HashId) (h : Rsa.Spec.Hash)
    (hh : hashOf (idS id) = some h) (p0 p1 p2 out : Slice Std.U8)
    (hout : out.length = outLen (idS id)) (hlen : p0.length + p1.length + p2.length < 2 ^ 64) :
    inst.digest hashes id (Array.make 3#usize [p0, p1, p2]) out ⦃ r =>
      oct r.val = h.fn.hash (oct (p0.val ++ p1.val ++ p2.val)) ∧ r.length = outLen (idS id) ⦄ := by
  apply WP.spec_mono (law.digest id h hh _ p0 p1 p2 out rfl hout hlen)
  intro r hr
  refine ⟨hr, ?_⟩
  have := congrArg ByteArray.size hr
  rw [size_oct, law.size _ _ hh, law.hLen _ _ hh] at this
  exact this

theorem mgf1_max_blocks_eq : pss.MGF1_MAX_BLOCKS ⦃ x => x.val = 2 ^ 32 ⦄ := by
  unfold pss.MGF1_MAX_BLOCKS
  apply WP.spec_mono (U64.ShiftLeft_IScalar_spec 1#u64 32#i32 (by decide) (by decide))
  rintro z ⟨hz, _⟩
  rw [hz]
  simp [Nat.shiftLeft_eq, U64.size, IScalar.toNat, U64.numBits]

theorem empty_val : (Array.to_slice (Std.Array.empty Std.U8)).val = [] := rfl

theorem slice_len_lt (s : Slice Std.U8) : s.val.length < 2 ^ 64 := by
  have h : s.val.length ≤ Usize.max := s.property
  have : Usize.max ≤ 2 ^ 64 - 1 := by
    simp only [Usize.max, Usize.numBits]
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  omega

/-- The inner loop XORs `take` octets of the block into `data` from `offset`. -/
theorem mgf1_inner_spec (data : Slice Std.U8) (block : Array Std.U8 64#usize)
    (offset take : Std.Usize) (hb : take.val ≤ 64) (hd : offset.val + take.val ≤ data.length) :
    pss.mgf1_xor_loop0_loop0 data block offset take 0#usize ⦃ d =>
      d.length = data.length ∧ ∀ j, d.val[j]! =
        if offset.val ≤ j ∧ j < offset.val + take.val then
          data.val[j]! ^^^ block.val[j - offset.val]!
        else data.val[j]! ⦄ := by
  have hbl : block.val.length = 64 := block.property
  unfold pss.mgf1_xor_loop0_loop0
  apply loop.spec_decr_nat (fun (x : Slice Std.U8 × Std.Usize) => take.val - x.2.val)
    (fun x => x.2.val ≤ take.val ∧ x.1.length = data.length ∧ ∀ j, x.1.val[j]! =
        if offset.val ≤ j ∧ j < offset.val + x.2.val then
          data.val[j]! ^^^ block.val[j - offset.val]!
        else data.val[j]!)
  · rintro ⟨d, i⟩ ⟨hi, hdl, hdj⟩
    simp only at hi hdl hdj ⊢
    unfold pss.mgf1_xor_loop0_loop0.body
    split
    case isTrue hlt =>
      have hlt' : i.val < take.val := by scalar_tac
      have hdl' : d.val.length = data.val.length := hdl
      have hd' : offset.val + take.val ≤ data.val.length := hd
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, _, hi4⟩
      step as ⟨s, hs⟩
      step as ⟨i5, hi5⟩
      have hi4' : i4 = i3 ^^^ i1 := (U8.eq_equiv_bv_eq _ _).mpr hi4
      have hi3' : i3 = data.val[i2.val]! := by
        rw [hi3, ← getElem!_pos d.val _ (by omega), hdj, ite_eq_right (by omega)]
      have hi1' : i1 = block.val[i2.val - offset.val]! := by
        rw [hi1, hi2, Nat.add_sub_cancel_left, getElem!_pos block.val _ (by omega)]
      refine ⟨by omega, by rw [hs]; simpa using hdl, ?_, by omega⟩
      intro j
      rw [hs, Slice.set_val_eq, get_set _ _ _ _ (by omega), hdj, hi4', hi3', hi1']
      by_cases hj : j = i2.val
      · subst hj
        rw [ite_eq_left rfl, ite_eq_left (by omega)]
      · rw [ite_eq_right hj]
        split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega)
    case isFalse hge =>
      have : i.val = take.val := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨hdl, by rw [← this]; exact hdj⟩
  · exact ⟨by simp, rfl, fun j => by rw [ite_eq_right (by simp)]⟩

/-- The outer loop XORs the first `data.length` octets of `T` into `data`. -/
theorem mgf1_outer_spec (law : Lawful inst hashes hashOf) (id : hash_id.HashId)
    (h : Rsa.Spec.Hash) (hh : hashOf (idS id) = some h) (blocks : Std.U64)
    (hblocks : blocks.val = 2 ^ 32) (seed data : Slice Std.U8) (h_len : Std.Usize)
    (hhl : h_len.val = outLen (idS id)) (hseed : seed.length < 2 ^ 63)
    (hLo : data.length ≤ 2 ^ 32 * h.fn.L) (block : Array Std.U8 64#usize) :
    pss.mgf1_xor_loop0 inst blocks hashes id seed data h_len block 0#u64 0#usize ⦃ d =>
      d.length = data.length ∧ ∀ j, (d.val.map w8)[j]! =
        if j < data.length then (data.val.map w8)[j]! ^^^
          (gL h.fn (seed.val.map w8) ((data.length + h.fn.L - 1) / h.fn.L))[j]!
        else (data.val.map w8)[j]! ⦄ := by
  have hL := law.hLen _ _ hh
  obtain ⟨hL0, hL64⟩ := outLen_bounds (idS id)
  have hHL : ∀ l, (h.fn.hash (Sha2Hmac.Model.bytes l)).size = h.fn.L := fun l => law.size _ _ hh _
  unfold pss.mgf1_xor_loop0
  apply loop.spec_decr_nat (fun (x : Slice Std.U8 × Array Std.U8 64#usize × Std.U64 × Std.Usize) =>
      data.length - x.2.2.2.val)
    (fun x => ∃ c, x.2.2.1.val = c ∧ x.2.2.2.val = min (c * h.fn.L) data.length ∧
      x.1.length = data.length ∧
      ∀ j, (x.1.val.map w8)[j]! =
        if j < x.2.2.2.val then (data.val.map w8)[j]! ^^^ (gL h.fn (seed.val.map w8) c)[j]!
        else (data.val.map w8)[j]!)
  · rintro ⟨d, blk, cnt, off⟩ ⟨c, hc, hoff, hdl, hd⟩
    simp only at hc hoff hdl hd ⊢
    unfold pss.mgf1_xor_loop0.body
    by_cases hlt : off < Slice.len d
    · have hlt' : off.val < d.length := by scalar_tac
      have hoffc : off.val = c * h.fn.L := by omega
      have hcL : c * h.fn.L < data.length := by omega
      have hc32 : c < 2 ^ 32 := Nat.lt_of_mul_lt_mul_right (a := h.fn.L) (by omega)
      have hcb : cnt < blocks := by rw [UScalar.lt_equiv, hc, hblocks]; exact hc32
      simp only [hlt, hcb, massert, not_true_eq_false, decide_false, decide_true, Bool.or_true,
        ite_true, bind_ok, lift]
      clear hoff
      step as ⟨s2, back, hs2, hs2l, hback⟩
      have hcval : (UScalar.cast .U32 cnt).val = c := by
        rw [UScalar.cast_val_eq, hc]
        exact Nat.mod_eq_of_lt hc32
      have hsa : (Array.to_slice (core.num.U32.to_be_bytes (UScalar.cast .U32 cnt))).val.map w8 =
          Sha2Hmac.Model.beBytes 4 c := by
        have ha : (core.num.U32.to_be_bytes (UScalar.cast .U32 cnt)).val =
            (UScalar.cast .U32 cnt).bv.toBEBytes.map (@UScalar.mk UScalarTy.U8) := by
          simp [core.num.U32.to_be_bytes]
        rw [Array.val_to_slice, ha, Sha2Hmac.be_bytes_w8 (UScalar.cast .U32 cnt) 4 rfl, hcval]
      have hsl : (Array.to_slice (core.num.U32.to_be_bytes (UScalar.cast .U32 cnt))).length = 4 := by
        simp [Slice.length]
      step with digest_spec law id h hh seed _ (Array.to_slice (Std.Array.empty Std.U8)) s2 (by rw [hs2l, hhl])
        (by rw [hsl]; simp only [Slice.length, empty_val, List.length_nil] at hseed ⊢; omega)
        as ⟨s3, hs3, hs3l⟩
      have hblk : s3.val.map w8 = Sha2Hmac.HmacP.hl h.fn (seed.val.map w8 ++
          Sha2Hmac.Model.beBytes 4 c) := by
        apply bytes_inj
        rw [Sha2Hmac.HmacP.bytes_hl, ← hsa, ← List.map_append]
        rw [empty_val, List.append_nil] at hs3
        exact hs3
      have hbl : s3.val.length = h.fn.L := by rw [hL]; exact hs3l
      have hblk64 : blk.val.length = 64 := blk.property
      have hget : ∀ j < h.fn.L, (back s3).val[j]! = s3.val[j]! := by
        intro j hj
        rw [hback, ← take_setSlice blk.val s3.val (by omega),
          List.getElem!_take_of_lt _ _ _ (by omega)]
        rw [take_setSlice blk.val s3.val (by omega)]
      clear hsa hsl hs3 hs2 hs2l hback
      step as ⟨i3, hi3⟩
      have htake : (core.cmp.impls.OrdUsize.min h_len i3).val = min h_len.val i3.val := by
        unfold core.cmp.impls.OrdUsize.min
        split <;> scalar_tac
      generalize core.cmp.impls.OrdUsize.min h_len i3 = take at htake ⊢
      have hi3' : i3.val = d.length - off.val := by scalar_tac
      step with mgf1_inner_spec d (back s3) off take (by omega) (by omega) as ⟨d1, hd1l, hd1⟩
      step as ⟨off1, hoff1⟩
      step as ⟨cnt1, hcnt1⟩
      have hcn : cnt1.val = c + 1 := by rw [hcnt1, hc]
      have hgl : (gL h.fn (seed.val.map w8) c).length = off.val := by
        rw [Sha2Hmac.Mgf1P.gL_len h.fn _ hHL, hoffc]
      refine ⟨?_, hd1l.trans hdl, ?_, by omega⟩
      · rw [hcn, Nat.succ_mul]
        omega
      · intro j
        have hgc : (gL h.fn (seed.val.map w8) (c + 1))[j]! = if j < off.val then
            (gL h.fn (seed.val.map w8) c)[j]! else
            (Sha2Hmac.HmacP.hl h.fn (seed.val.map w8 ++ Sha2Hmac.Model.beBytes 4 c))[j - off.val]! := by
          rw [gL, Sha2Hmac.Mgf1P.get_append, hgl]
        rw [Sha2Hmac.Mgf1P.map_get, hd1 j, hcn, hgc]
        by_cases h1 : off.val ≤ j ∧ j < off.val + take.val
        · have hj1 : j < off1.val := by omega
          have hj0 : ¬ j < off.val := by omega
          rw [ite_eq_left h1, ite_eq_left hj1, ite_eq_right hj0, hget _ (by omega),
            Sha2Hmac.HmacP.w8_xor, ← Sha2Hmac.Mgf1P.map_get, ← Sha2Hmac.Mgf1P.map_get, hd j, hblk,
            ite_eq_right hj0]
        · rw [ite_eq_right h1, ← Sha2Hmac.Mgf1P.map_get, hd j]
          by_cases hj0 : j < off.val
          · rw [ite_eq_left hj0, ite_eq_left (by omega), ite_eq_left hj0]
          · rw [ite_eq_right hj0, ite_eq_right (by omega)]
    · have hLo' : data.length ≤ off.val := by scalar_tac
      have hoffLo : off.val = data.length := by omega
      have hcover : data.length ≤ c * h.fn.L := by omega
      simp only [hlt, massert, not_false_eq_true, decide_true, Bool.true_or, ite_true, ite_false,
        bind_ok]
      rw [WP.spec_ok]
      refine ⟨hdl, fun j => ?_⟩
      rw [hd j, hoffLo]
      split_ifs with hj
      · congr 1
        rw [← Sha2Hmac.Mgf1P.get_take _ data.length j hj,
          ← Sha2Hmac.Mgf1P.get_take (gL _ _ _) data.length j hj,
          Sha2Hmac.Mgf1P.take_gL h.fn _ hHL c _ _ hcover (ceil_cover _ _ (by omega))]
      · rfl
  · refine ⟨0, rfl, ?_, rfl, fun j => ?_⟩
    · rw [Nat.zero_mul, Nat.zero_min]; rfl
    · rw [ite_eq_right (by simp)]

/-- `mgf1_xor` is MGF1 XORed into `data`, and refuses exactly when MGF1 outputs "mask too long". -/
theorem mgf1_xor_spec (law : Lawful inst hashes hashOf) (id : hash_id.HashId) (h : Rsa.Spec.Hash)
    (hh : hashOf (idS id) = some h) (seed data : Slice Std.U8) (hseed : seed.length < 2 ^ 63) :
    pss.mgf1_xor inst hashes id seed data ⦃ r d => d.length = data.length ∧
      match Sha2.Spec.mgf1 h.fn (oct seed.val) data.length with
      | none => r = .Err .MaskTooLong
      | some mask => r = .Ok () ∧ oct d.val = Sha2.Spec.xorBytes (oct data.val) mask ⦄ := by
  have hL := law.hLen _ _ hh
  obtain ⟨hL0, hL64⟩ := outLen_bounds (idS id)
  have hHL : ∀ l, (h.fn.hash (Sha2Hmac.Model.bytes l)).size = h.fn.L := fun l => law.size _ _ hh _
  have cast : ∀ x : Std.Usize, (UScalar.cast .U64 x).val = x.val := by
    intro x
    rw [UScalar.cast_val_mod_pow_greater_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  unfold pss.mgf1_xor
  step with output_len_spec id as ⟨h_len, hhl⟩
  simp only [lift, bind_ok]
  step with mgf1_max_blocks_eq as ⟨blocks, hblocks⟩
  step as ⟨i4, hi4⟩
  rw [oct, Sha2Hmac.Mgf1P.mgf1_eq h.fn _ (by omega)]
  rw [hblocks, cast, hhl, ← hL] at hi4
  have hlen : data.len.val = data.length := by scalar_tac
  by_cases hbig : data.length > 2 ^ 32 * h.fn.L
  · have hgt : UScalar.cast .U64 (Slice.len data) > i4 := by
      rw [gt_iff_lt, UScalar.lt_equiv, cast, hi4, hlen]; exact hbig
    simp only [hgt, hbig, ite_true]
    simp [WP.spec_ok]
  · have hgt : ¬ UScalar.cast .U64 (Slice.len data) > i4 := by
      rw [gt_iff_lt, UScalar.lt_equiv, cast, hi4, hlen]; exact hbig
    simp only [hgt, hbig, ite_false]
    step with mgf1_outer_spec law id h hh blocks hblocks seed data h_len hhl hseed (by omega) _
      as ⟨d, hdl, hd⟩
    refine ⟨hdl, ?_⟩
    apply Sha2Hmac.Mgf1P.xor_bytes_eq
    · simpa using hdl
    · rw [List.length_take, Sha2Hmac.Mgf1P.gL_len h.fn _ hHL, List.length_map]
      exact Nat.min_eq_left (ceil_cover _ _ (by omega))
    · intro j hj
      rw [List.length_map] at hj
      rw [hd j, ite_eq_left (by simpa using hj), Sha2Hmac.Mgf1P.get_take _ _ _ hj]

end

end RsaVerify
