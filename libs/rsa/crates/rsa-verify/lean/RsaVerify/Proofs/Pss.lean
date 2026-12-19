/-
`src/pss.rs` against RFC 8017 section 9.1.2: `emsa_pss_verify` is EMSA-PSS-VERIFY, refusing at the
step the specification refuses at.
-/
import RsaVerify.Proofs.Pkcs1
import RsaVerify.Proofs.Primitive

open Aeneas Aeneas.Std Result
open rsa_verify
open Sha2Hmac (w8)
open Sha2.Spec (mgf1 xorBytes zeroBytes)

namespace RsaVerify

/-- The Rust refusal for a step of section 9.1.2. -/
def stepS : Rsa.Spec.Inconsistent → pss.Inconsistent
  | .messageTooLong => .MessageTooLong
  | .emLenTooShort => .EmLenTooShort
  | .trailer => .Trailer
  | .maskedDbTopBits => .MaskedDbTopBits
  | .maskTooLong => .MaskTooLong
  | .paddingNonzero => .PaddingNonzero
  | .separator => .Separator
  | .hashMismatch => .HashMismatch

/-- The Rust result for an EMSA-PSS-VERIFY result. -/
def resS : Except Rsa.Spec.Inconsistent Unit → core.result.Result Unit pss.Inconsistent
  | .ok () => .Ok ()
  | .error e => .Err (stepS e)

/-- Steps 3, 4 and 6 as one nested conditional. -/
def checkSpec (hLen sLen emLen t : Nat) (last first : Nat) : Except Rsa.Spec.Inconsistent Unit :=
  if emLen < hLen + sLen + 2 then .error .emLenTooShort
  else if last ≠ 0xbc then .error .trailer
  else if first / 2 ^ (8 - t) ≠ 0 then .error .maskedDbTopBits
  else .ok ()

theorem saturating_add_val (x y : Std.Usize) :
    (core.num.Usize.saturating_add x y).val = min (x.val + y.val) Usize.max := by
  change (BitVec.ofNat _ (min (UScalar.max .Usize) (x.val + y.val))).toNat = _
  have h : UScalar.max .Usize = Usize.max := by
    simp [UScalar.max, Usize.max, Usize.numBits]
  have h2 : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
    simp only [Usize.max, Usize.numBits]
    have := Nat.two_pow_pos UScalarTy.Usize.numBits
    omega
  rw [h, BitVec.toNat_ofNat, Nat.min_comm, Nat.mod_eq_of_lt (by omega)]

theorem check_encoding_spec (params : pss.PssParams) (em : Slice Std.U8) (em_bits : Std.Usize)
    (hem : em.length = (em_bits.val + 7) / 8) (hmax : em.length ≤ 1024) (hpos : 0 < em_bits.val) :
    pss.check_encoding params em em_bits ⦃ r =>
      r = resS (checkSpec (outLen (idS params.hash)) params.salt_len.val em.length
        (8 * em.length - em_bits.val) (em.val[em.length - 1]!).val (em.val[0]!).val) ⦄ := by
  have hum := usize_max_ge
  obtain ⟨hL0, hL64⟩ := outLen_bounds (idS params.hash)
  have hel : em.length = em.val.length := rfl
  unfold pss.check_encoding checkSpec
  step with output_len_spec params.hash as ⟨h_len, hhl⟩
  simp only [lift, bind_ok]
  split
  · rename_i hlt
    rw [UScalar.lt_equiv, saturating_add_val, saturating_add_val] at hlt
    have : em.length < outLen (idS params.hash) + params.salt_len.val + 2 := by
      simp at hlt ⊢; omega
    simp [WP.spec_ok, this, resS, stepS]
  rename_i hge
  rw [UScalar.lt_equiv, saturating_add_val, saturating_add_val] at hge
  have hge' : ¬ em.length < outLen (idS params.hash) + params.salt_len.val + 2 := by
    simp at hge ⊢; omega
  simp only [hge', ite_false]
  step as ⟨i2, hi2⟩
  step as ⟨x, hx⟩
  have hx' : x = em.val[em.length - 1]! := by
    rw [hx, getElem!_pos em.val _ (by omega)]; simp [hi2]
  split
  · rename_i h
    have : (em.val[em.length - 1]!).val ≠ 188 := by
      rw [← hx']
      intro hc
      have : x = 188#u8 := UScalar.eq_of_val_eq hc
      simp [this] at h
    simp only [WP.spec_ok, this, ne_eq, not_false_eq_true, ite_true, resS, stepS]
  rename_i h
  have h4 : ¬ (em.val[em.length - 1]!).val ≠ 188 := by
    rw [← hx']
    simpa using h
  simp only [h4, ite_false]
  step as ⟨i4, hi4⟩
  step as ⟨t, ht⟩
  step
  step as ⟨x0, hx0⟩
  have hx0' : x0 = em.val[0]! := by
    rw [hx0, getElem!_pos em.val _ (by omega)]
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  have ht' : t.val = 8 * em.length - em_bits.val := by rw [ht, hi4]; simp
  have hi8' : i8.val = (em.val[0]!).val / 2 ^ (8 - (8 * em.length - em_bits.val)) := by
    rw [hi8, core.convert.num.FromU32U8.from_val_eq, hx0', hi7, ht', Nat.shiftRight_eq_div_pow]
  rw [← hi8']
  have hz : (i8 != 0#u32) = true ↔ i8.val ≠ 0 := by simp
  by_cases h6 : i8.val ≠ 0
  · simp only [hz, h6, ne_eq, not_false_eq_true, ite_true, WP.spec_ok, resS, stepS]
  · simp only [hz, h6, ite_false, WP.spec_ok, resS]

/-! ## Steps 7 to 10 -/

/-- Step 10 as one nested conditional on the octets of `DB`. -/
def paddingSpec (DB : ByteArray) (psLen : Nat) : Except Rsa.Spec.Inconsistent Unit :=
  if (DB.extract 0 psLen).data.any (· ≠ 0) then .error .paddingNonzero
  else if DB.get! psLen ≠ 0x01 then .error .separator
  else .ok ()

theorem any_nonzero (l : List Std.U8) (n : Nat) (hn : n ≤ l.length) :
    ((oct l).extract 0 n).data.any (· ≠ 0) = true ↔ ∃ i < n, l[i]! ≠ 0#u8 := by
  rw [oct_extract, List.drop_zero, oct_data]
  simp only [List.any_toArray, List.any_map, List.any_eq_true, Function.comp, decide_eq_true_eq,
    ne_eq]
  have hw : ∀ x : Std.U8, w8 x = 0 ↔ x = 0#u8 := fun x => by
    rw [← w8_eq_iff]; rfl
  simp only [hw]
  constructor
  · rintro ⟨x, hx, hx0⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.length_take] at hi
    refine ⟨i, by omega, ?_⟩
    rw [getElem!_pos l i (by omega)]
    rwa [List.getElem_take] at hx0
  · rintro ⟨i, hi, hx0⟩
    refine ⟨l[i]!, ?_, hx0⟩
    rw [getElem!_pos l i (by omega)]
    exact List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩

theorem unmask_loop_spec (db : Slice Std.U8) (n : Std.Usize) (hn : n.val < db.length) :
    pss.unmask_loop db n 0#usize ⦃ r => r = resS (paddingSpec (oct db.val) n.val) ⦄ := by
  have hn' : n.val < db.val.length := hn
  unfold pss.unmask_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => n.val - i.val)
    (fun i => i.val ≤ n.val ∧ ∀ j < i.val, db.val[j]! = 0#u8)
  · rintro i ⟨hi, hz⟩
    unfold pss.unmask_loop.body
    split
    · rename_i hlt
      have hlt' : i.val < n.val := by scalar_tac
      step as ⟨x, hx⟩
      have hx' : x = db.val[i.val]! := by rw [hx, getElem!_pos db.val _ (by omega)]
      split
      · rename_i h
        have hne : db.val[i.val]! ≠ 0#u8 := by rw [← hx']; simpa using h
        have := (any_nonzero db.val n.val (by omega)).mpr ⟨i.val, hlt', hne⟩
        simp only [WP.spec_ok, paddingSpec, this, ite_true, resS, stepS]
      · rename_i h
        have he : db.val[i.val]! = 0#u8 := by
          rw [← hx']; exact UScalar.eq_of_val_eq (by simpa using h)
        step as ⟨i2, hi2⟩
        refine ⟨by omega, fun j hj => ?_, by omega⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : j < i.val + 1) with h | h
        · exact hz j h
        · rw [h]; exact he
    · rename_i hge
      have hge' : i.val = n.val := by scalar_tac
      step as ⟨x, hx⟩
      have hx' : x = db.val[n.val]! := by rw [hx, getElem!_pos db.val _ (by omega)]
      have hany : ¬ ((oct db.val).extract 0 n.val).data.any (· ≠ 0) = true := by
        rw [any_nonzero db.val n.val (by omega)]
        rintro ⟨j, hj, h⟩
        exact h (hz j (by omega))
      have hw : (oct db.val).get! n.val = 0x01 ↔ x = 1#u8 := by
        rw [oct_get! _ _ hn', ← hx', ← w8_eq_iff]; rfl
      simp only [paddingSpec, hany, ne_eq, hw]
      by_cases h : x = 1#u8
      · simp [h, WP.spec_ok, resS]
      · simp [h, WP.spec_ok, resS, stepS]
  · exact ⟨by simp, by simp⟩

theorem low_octet32 (x : Std.U32) (a : Array Std.U8 4#usize)
    (ha : a.val = x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)) : (a.val[0]!).val = x.val % 256 := by
  have h : a.val[0]! = ⟨x.bv.setWidth 8⟩ := by rw [ha]; simp [BitVec.toLEBytes]
  rw [h]
  change (x.bv.setWidth 8).toNat = x.bv.toNat % 256
  rw [BitVec.toNat_setWidth]

/-- `x & (0xff >> t)` keeps the low `8 - t` bits. -/
theorem mask_octet (x t : Nat) (ht : t < 8) : x &&& (255 / 2 ^ t) % 256 = x % 2 ^ (8 - t) := by
  have : 255 / 2 ^ t % 256 = 2 ^ (8 - t) - 1 := by interval_cases t <;> rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

theorem oct_set (l : List Std.U8) (x : Std.U8) (hl : 0 < l.length) :
    (oct l).set! 0 (w8 x) = oct (l.set 0 x) := by
  apply ByteArray.ext
  cases l with
  | nil => simp at hl
  | cons a t => simp [ByteArray.set!, oct_data]

section
variable {H : Type} {inst : hash_id.Hashes H} {hashes : H}
  {hashOf : Rsa.Spec.HashId → Option Rsa.Spec.Hash}

/-- Step 9: `DB` with the leftmost `t` bits of its first octet cleared. -/
def clearTop (DB : ByteArray) (t : Nat) : ByteArray :=
  DB.set! 0 (UInt8.ofNat ((DB.get! 0).toNat % 2 ^ (8 - t)))

theorem unmask_spec (law : Lawful inst hashes hashOf) (params : pss.PssParams) (mh : Rsa.Spec.Hash)
    (hmh : hashOf (idS params.mgf_hash) = some mh) (seed db : Slice Std.U8) (t : Std.Usize)
    (ht : t.val < 8) (hseed : seed.length < 2 ^ 63) (hsalt : params.salt_len.val < db.length) :
    pss.unmask inst hashes params seed db t ⦃ r db' =>
      match mgf1 mh.fn (oct seed.val) db.length with
      | none => r = .Err .MaskTooLong
      | some mask => db'.length = db.length ∧
          oct db'.val = clearTop (xorBytes (oct db.val) mask) t.val ∧
          r = resS (paddingSpec (oct db'.val) (db.length - params.salt_len.val - 1)) ⦄ := by
  unfold pss.unmask
  step with mgf1_xor_spec law params.mgf_hash mh hmh seed db hseed as ⟨r, db1, hl1, hm⟩
  cases hmask : mgf1 mh.fn (oct seed.val) db.length with
  | none =>
    rw [hmask] at hm
    simp only at hm
    subst hm
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok]
  | some mask =>
    rw [hmask] at hm
    simp only at hm
    obtain ⟨rfl, hx⟩ := hm
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step as ⟨i, hi⟩
    step as ⟨a, ha⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨db2, hdb2⟩
    step as ⟨i5, hi5⟩
    step as ⟨n, hn⟩
    have hdb1 : 0 < db1.val.length := by
      have : db1.val.length = db.length := hl1
      omega
    have hal : a.val.length = 4 := a.property
    have hi1' : i1.val = 255 / 2 ^ t.val % 256 := by
      rw [hi1, ← getElem!_pos a.val 0 (by omega), low_octet32 i a ha, hi]
      simp [Nat.shiftRight_eq_div_pow]
    have hi2' : i2 = db1.val[0]! := by rw [hi2, getElem!_pos db1.val _ (by simpa using hdb1)]
    have hi3' : i3.val = (db1.val[0]!).val % 2 ^ (8 - t.val) := by
      rw [hi3, UScalar.val_and, hi1', hi2', mask_octet _ _ ht]
    have hdb2v : db2.val = db1.val.set 0 i3 := by rw [hdb2, Slice.set_val_eq]; rfl
    have hl2 : db2.length = db.length := by rw [← hl1, hdb2]; simp [Slice.length]
    have hw : UInt8.ofNat (((oct db1.val).get! 0).toNat % 2 ^ (8 - t.val)) = w8 i3 := by
      rw [oct_get! _ _ hdb1, Sha2Hmac.w8_toNat, ← hi3']
      exact ((w8_eq_ofNat i3 _ (u8_lt i3)).mpr rfl).symm
    have hn' : n.val = db.length - params.salt_len.val - 1 := by
      rw [hn, hi5, ← hl2]; simp
    step with unmask_loop_spec db2 n (by omega) as ⟨r1, hr1⟩
    refine ⟨hl2, ?_, by rw [← hn']; exact hr1⟩
    rw [← hx, clearTop, hw, oct_set _ _ hdb1, hdb2v]

/-! ## EMSA-PSS-VERIFY -/

/-- Steps 11 to 14, on `DB`. -/
def compareSpec (P : Rsa.Spec.PssParams) (M H DB : ByteArray) : Except Rsa.Spec.Inconsistent Unit :=
  if H.data == (P.hash.fn.hash (zeroBytes 8 ++ P.hash.fn.hash M ++
      DB.extract (DB.size - P.sLen) DB.size)).data then .ok () else .error .hashMismatch

/-- Steps 10 to 14 in the specification's form. -/
theorem steps_10_to_14 (P : Rsa.Spec.PssParams) (M H DB : ByteArray) (psLen : Nat) :
    (do
      if (DB.extract 0 psLen).data.any (· ≠ 0) then throw .paddingNonzero
      if DB.get! psLen ≠ 0x01 then throw .separator
      let salt := DB.extract (DB.size - P.sLen) DB.size
      let M' := zeroBytes 8 ++ P.hash.fn.hash M ++ salt
      let H' := P.hash.fn.hash M'
      if H.data == H'.data then pure () else throw .hashMismatch : Except Rsa.Spec.Inconsistent Unit) =
      match paddingSpec DB psLen with
      | .error e => .error e
      | .ok () => compareSpec P M H DB := by
  unfold paddingSpec compareSpec
  by_cases h10 : (DB.extract 0 psLen).data.any (· ≠ 0) = true
  · rw [ite_eq_left h10, ite_eq_left h10]; rfl
  rw [ite_eq_right h10, ite_eq_right h10]
  by_cases h11 : DB.get! psLen ≠ 0x01
  · rw [ite_eq_left h11, ite_eq_left h11]; rfl
  rw [ite_eq_right h11, ite_eq_right h11]
  rfl

/-- EMSA-PSS-VERIFY as its groups of steps. -/
theorem emsaPssVerify_eq (P : Rsa.Spec.PssParams) (M EM : ByteArray) (emBits : Nat) :
    Rsa.Spec.emsaPssVerify P M EM emBits =
      if M.size > P.hash.id.maxOctets then .error .messageTooLong
      else match checkSpec P.hash.fn.L P.sLen ((emBits + 7) / 8) (8 * ((emBits + 7) / 8) - emBits)
          (EM.get! ((emBits + 7) / 8 - 1)).toNat
          ((EM.extract 0 ((emBits + 7) / 8 - P.hash.fn.L - 1)).get! 0).toNat with
        | .error e => .error e
        | .ok () =>
          match mgf1 P.mgfHash.fn (EM.extract ((emBits + 7) / 8 - P.hash.fn.L - 1)
              ((emBits + 7) / 8 - 1)) ((emBits + 7) / 8 - P.hash.fn.L - 1) with
          | none => .error .maskTooLong
          | some mask =>
            match paddingSpec (clearTop (xorBytes (EM.extract 0
                ((emBits + 7) / 8 - P.hash.fn.L - 1)) mask) (8 * ((emBits + 7) / 8) - emBits))
                ((emBits + 7) / 8 - P.hash.fn.L - P.sLen - 2) with
            | .error e => .error e
            | .ok () => compareSpec P M (EM.extract ((emBits + 7) / 8 - P.hash.fn.L - 1)
                ((emBits + 7) / 8 - 1)) (clearTop (xorBytes (EM.extract 0
                ((emBits + 7) / 8 - P.hash.fn.L - 1)) mask) (8 * ((emBits + 7) / 8) - emBits)) := by
  have h4 : ∀ x : UInt8, (x ≠ 0xbc) ↔ (x.toNat ≠ 0xbc) := fun x => by
    rw [ne_eq, ne_eq, ← UInt8.toNat_inj]; rfl
  unfold Rsa.Spec.emsaPssVerify checkSpec Rsa.Spec.Hash.hLen
  by_cases h1 : M.size > P.hash.id.maxOctets
  · simp only [h1, ite_true]; rfl
  simp only [h1, ite_false]
  generalize (emBits + 7) / 8 = emLen
  by_cases h2 : emLen < P.hash.fn.L + P.sLen + 2
  · simp only [h2, ite_true]; rfl
  simp only [h2, ite_false, h4]
  by_cases h3 : (EM.get! (emLen - 1)).toNat ≠ 0xbc
  · simp only [h3, ne_eq, not_false_eq_true, ite_true]; rfl
  simp only [h3, ite_false]
  by_cases h6 : ((EM.extract 0 (emLen - P.hash.fn.L - 1)).get! 0).toNat /
      2 ^ (8 - (8 * emLen - emBits)) ≠ 0
  · simp only [h6, ne_eq, not_false_eq_true, ite_true]; rfl
  simp only [h6, ite_false]
  cases hm : mgf1 P.mgfHash.fn (EM.extract (emLen - P.hash.fn.L - 1) (emLen - 1))
    (emLen - P.hash.fn.L - 1) with
  | none => rfl
  | some mask =>
    exact steps_10_to_14 P M _ (clearTop (xorBytes (EM.extract 0 (emLen - P.hash.fn.L - 1)) mask)
      (8 * emLen - emBits)) (emLen - P.hash.fn.L - P.sLen - 2)

theorem emsa_pss_verify_spec (law : Lawful inst hashes hashOf) (params : pss.PssParams)
    (h mh : Rsa.Spec.Hash) (hh : hashOf (idS params.hash) = some h)
    (hmh : hashOf (idS params.mgf_hash) = some mh) (message em : Slice Std.U8)
    (em_bits : Std.Usize) (hem : em.length = (em_bits.val + 7) / 8) (hmax : em.length ≤ 1024)
    (hpos : 0 < em_bits.val) :
    pss.emsa_pss_verify inst hashes params message em em_bits ⦃ r =>
      r = resS (Rsa.Spec.emsaPssVerify ⟨h, mh, params.salt_len.val⟩ (oct message.val) (oct em.val)
        em_bits.val) ⦄ := by
  have hid := law.id_eq _ _ hh
  have hL := law.hLen _ _ hh
  obtain ⟨hL0, hL64⟩ := outLen_bounds (idS params.hash)
  have hum := usize_max_ge
  have hel : em.length = em.val.length := rfl
  unfold pss.emsa_pss_verify
  rw [emsaPssVerify_eq, max_octets_eq]
  simp only [hid, hL, size_oct]
  step with output_len_spec params.hash as ⟨h_len, hhl⟩
  step as ⟨em_len, heml⟩
  have heml' : em_len.val = em.length := by
    rw [heml, Nat.ceilDiv_eq_add_pred_div, hem]; simp
  step
  step
  step with too_long_spec params.hash message.len as ⟨b, hb⟩
  have hml : message.len.val = message.val.length := by simp
  rw [hml] at hb
  by_cases hbig : message.val.length > (idS params.hash).maxOctets
  · have : b = true := by rw [hb]; simpa using hbig
    simp only [this, hbig, ite_true, WP.spec_ok, resS, stepS]
  have : b = false := by rw [hb]; simpa using hbig
  simp only [this, hbig, ite_false, Bool.false_eq_true, lift, bind_ok]
  step as ⟨s2, back, hs2, hs2l, hback⟩
  step with digest_spec law params.hash h hh message (Array.to_slice (Std.Array.empty Std.U8))
    (Array.to_slice (Std.Array.empty Std.U8)) s2 (by rw [hs2l, hhl])
    (by have := slice_len_lt message; simp only [Slice.length, empty_val, List.length_nil]; omega)
    as ⟨s3, hs3, hs3l⟩
  rw [empty_val, List.append_nil, List.append_nil] at hs3
  step with check_encoding_spec params em em_bits hem hmax hpos as ⟨rc, hrc⟩
  have hcheck : checkSpec (outLen (idS params.hash)) params.salt_len.val ((em_bits.val + 7) / 8)
      (8 * ((em_bits.val + 7) / 8) - em_bits.val)
      ((oct em.val).get! ((em_bits.val + 7) / 8 - 1)).toNat
      (((oct em.val).extract 0 ((em_bits.val + 7) / 8 - outLen (idS params.hash) - 1)).get! 0).toNat
      = checkSpec (outLen (idS params.hash)) params.salt_len.val em.length
        (8 * em.length - em_bits.val) (em.val[em.length - 1]!).val (em.val[0]!).val := by
    rw [← hem]
    by_cases hs : em.length < outLen (idS params.hash) + params.salt_len.val + 2
    · simp only [checkSpec, hs, ite_true]
    · rw [oct_get! _ _ (by omega), Sha2Hmac.w8_toNat, oct_extract, List.drop_zero,
        oct_get! _ _ (by rw [List.length_take]; omega), Sha2Hmac.w8_toNat,
        Sha2Hmac.Mgf1P.get_take _ _ _ (by omega)]
  rw [hcheck, ← hem]
  cases hc : checkSpec (outLen (idS params.hash)) params.salt_len.val em.length
      (8 * em.length - em_bits.val) (em.val[em.length - 1]!).val (em.val[0]!).val with
  | error e =>
    rw [hc] at hrc
    simp [hrc, resS, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok]
  | ok u =>
  rw [hc] at hrc
  have hlong : outLen (idS params.hash) + params.salt_len.val + 2 ≤ em.length := by
    by_contra hs
    simp only [checkSpec, show em.length < outLen (idS params.hash) + params.salt_len.val + 2 by omega,
      ite_true, reduceCtorEq] at hc
  clear hcheck hc
  have hrc' : rc = .Ok () := hrc
  simp only [hrc', core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step as ⟨i3, hi3⟩
  step as ⟨db_len, hdl⟩
  have hdl' : db_len.val = em.length - outLen (idS params.hash) - 1 := by omega
  step as ⟨masked, rest, _, _, hmasked, hrest⟩
  step as ⟨h1, hh1, hh1l⟩
  step as ⟨db, dback, hdb, hdbl, _⟩
  step as ⟨db1, hdb1⟩
  step as ⟨i4, hi4⟩
  step as ⟨t, ht⟩
  have ht' : t.val = 8 * em.length - em_bits.val := by omega
  have hdl1 : db1.length = em.length - outLen (idS params.hash) - 1 := by
    simp only [Slice.length, hdb1, hmasked, List.length_take]; omega
  have eh1 : (oct em.val).extract (em.length - outLen (idS params.hash) - 1) (em.length - 1) =
      oct h1.val := by
    rw [oct_extract, hh1, slice_zero, hrest, hhl, hdl', List.take_drop]
    congr 3
    omega
  have edb : (oct em.val).extract 0 (em.length - outLen (idS params.hash) - 1) = oct db1.val := by
    rw [oct_extract, List.drop_zero, hdb1, hmasked, hdl']
  rw [eh1, edb]
  step with unmask_spec law params mh hmh h1 db1 t (by omega)
    (by rw [hh1l, hhl]; omega) (by omega) as ⟨r1, db2, hun⟩
  rw [hdl1] at hun
  cases hmask : mgf1 mh.fn (oct h1.val) (em.length - outLen (idS params.hash) - 1) with
  | none =>
    rw [hmask] at hun
    simp only at hun
    simp [hun, resS, stepS,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok]
  | some mask =>
  rw [hmask] at hun
  obtain ⟨hl2, hdb2, hr1⟩ := hun
  simp only
  rw [← ht', ← hdb2, show em.length - outLen (idS params.hash) - params.salt_len.val - 2 =
    em.length - outLen (idS params.hash) - 1 - params.salt_len.val - 1 by omega]
  cases hpad : paddingSpec (oct db2.val)
      (em.length - outLen (idS params.hash) - 1 - params.salt_len.val - 1) with
  | error e =>
    rw [hpad] at hr1
    simp [hr1, resS,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok]
  | ok u2 =>
  rw [hpad] at hr1
  have hr1' : r1 = .Ok () := hr1
  simp only [hr1', bind_ok]
  have hl2' : db2.val.length = em.length - outLen (idS params.hash) - 1 := hl2
  step as ⟨i6, hi6⟩
  step as ⟨salt, hsalt, hsaltl⟩
  step as ⟨s5, hs5, hs5l⟩
  step as ⟨s6, back1, hs6, hs6l, hback1⟩
  have hz : pss.M_PRIME_ZEROS.to_slice.val = List.replicate 8 0#u8 := by
    simp [pss.M_PRIME_ZEROS]
  step with digest_spec law params.hash h hh pss.M_PRIME_ZEROS.to_slice s5 salt s6
    (by rw [hs6l, hhl])
    (by
      have : pss.M_PRIME_ZEROS.to_slice.length = 8 := by simp only [Slice.length, hz]; rfl
      rw [this, hs5l, hsaltl, hhl, hl2]; omega) as ⟨s7, hs7, hs7l⟩
  step as ⟨s8, hs8, _⟩
  · have : (back1 s7).to_slice.length = 64 := by
      simp only [Slice.length, Array.val_to_slice]; exact (back1 s7).property
    rw [this, hhl]; exact hL64
  step with slice_eq_spec h1 s8 as ⟨b1, hb1⟩
  have hs3l' : s3.val.length = outLen (idS params.hash) := hs3l
  have hs7l' : s7.val.length = outLen (idS params.hash) := hs7l
  have hs5' : s5.val = s3.val := by
    rw [hs5, slice_zero, Array.val_to_slice, hback, hhl, ← hs3l']
    exact take_setSlice _ _ (by rw [Array.repeat_val]; simp; omega)
  have hs8' : s8.val = s7.val := by
    rw [hs8, slice_zero, Array.val_to_slice, hback1, hhl, ← hs7l']
    exact take_setSlice _ _ (by rw [Array.repeat_val]; simp; omega)
  have hsalt' : (oct db2.val).extract ((oct db2.val).size - params.salt_len.val)
      (oct db2.val).size = oct salt.val := by
    rw [oct_extract, size_oct, List.take_length, hsalt]
    congr 2
    simp [hi6, hl2', hdl']
  have hz' : zeroBytes 8 = oct (List.replicate 8 0#u8) := by decide
  simp only [compareSpec]
  rw [hsalt', ← hs3, hz', oct_append, oct_append, ← hz, ← hs5', ← hs7]
  have hd : ((oct h1.val).data == (oct s7.val).data) = decide (h1.val = s8.val) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, hs8', ← oct_eq_iff]
    exact ⟨fun h => ByteArray.ext h, fun h => by rw [h]⟩
  rw [hd, hb1]
  by_cases he : h1.val = s8.val
  · simp [he, WP.spec_ok, resS]
  · simp [he, WP.spec_ok, resS, stepS]

end

end RsaVerify
