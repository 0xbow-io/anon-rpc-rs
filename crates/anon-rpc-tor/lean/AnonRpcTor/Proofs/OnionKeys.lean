/-
`src/onion/keys.rs` against rend-spec-v3's time periods, blinding factor, blinded key and
subcredential (`Spec.OnionKeys`).
-/
import AnonRpcTor.Spec.OnionKeys
import AnonRpcTor.Proofs.AuthPrims
import AnonRpcTor.Proofs.OnionDesc
import AnonRpcTor.Proofs.OnionOuter
import AnonRpcTor.Proofs.CgoPrf
import Ecc25519.Proofs.EdwardsDecodeSpec
import Ecc25519.Proofs.EdwardsMul
import Ecc25519.Proofs.EdwardsEncode
import Ecc25519.Proofs.EdwardsGroup
import Ecc25519.Proofs.Scalar

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.OnionKeys

open AnonRpcTor.Spec AnonRpcTor.Spec.OnionKeys AnonRpcTor.Proofs
open AnonRpcTor.Proofs.OnionDesc (nats_append nats_sha3)
open AnonRpcTor.Proofs.OnionAddress (u64_to_be)

/-- What `TimePeriod::at` gives: the period of `Spec.periodNum`, or the first bound it breaks. -/
def PeriodOk (when_s : Std.U64) (length_minutes : Std.U32) (offset_s : Std.U64) :
    core.result.Result onion.keys.TimePeriod onion.keys.PeriodError → Prop
  | .Ok p => p.interval_num.val = periodNum when_s.val length_minutes.val offset_s.val ∧
      p.length_minutes = length_minutes ∧ p.offset_s.val = offset_s.val ∧
      0 < length_minutes.val ∧ length_minutes.val * 60 ≤ U32.max ∧ offset_s.val ≤ U32.max ∧
      offset_s.val ≤ when_s.val
  | .Err .LengthInvalid => length_minutes.val = 0 ∨ U32.max < length_minutes.val * 60
  | .Err .OffsetInvalid => 0 < length_minutes.val ∧ length_minutes.val * 60 ≤ U32.max ∧
      U32.max < offset_s.val
  | .Err .BeforeEpoch => 0 < length_minutes.val ∧ length_minutes.val * 60 ≤ U32.max ∧
      offset_s.val ≤ U32.max ∧ when_s.val < offset_s.val

theorem at_spec (when_s : Std.U64) (length_minutes : Std.U32) (offset_s : Std.U64) :
    onion.keys.TimePeriod.at when_s length_minutes offset_s ⦃ r =>
      PeriodOk when_s length_minutes offset_s r ⦄ := by
  unfold onion.keys.TimePeriod.at
  step*
  rcases o with _ | z
  · simp [core.option.Option.filter, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from, PeriodOk]
    exact Or.inr o_post
  · obtain ⟨hle, hz, -⟩ := o_post
    simp only [core.option.Option.filter, bind_ok,
      onion.keys.TimePeriod.at.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U32Bool.call_once]
    by_cases h0 : z > 0#u32
    · have hL : 0 < length_minutes.val := by
        have : 0 < z.val := h0
        omega
      simp only [h0, decide_true, if_true, core.option.Option.ok_or, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch,
        U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from, core.num.tryFromUScalar]
      by_cases ho : offset_s.val ≤ UScalar.max .U32
      · simp only [ho, if_true, core.result.Result.map_err, bind_ok, lift,
          core.convert.num.FromU64U32.from]
        have hov : (BitVec.setWidth UScalarTy.U64.numBits
            (U32.bv (UScalar.cast UScalarTy.U32 offset_s)))#uscalar = offset_s := by
          have hc : (UScalar.cast UScalarTy.U32 offset_s).val = offset_s.val := by
            rw [UScalar.cast_val_eq]
            rw [UScalar.max_UScalarTy_U32_eq, U32.max_eq] at ho
            simp only [UScalarTy.numBits]; omega
          apply UScalar.eq_of_val_eq
          show (BitVec.setWidth _ (UScalar.cast UScalarTy.U32 offset_s).bv).toNat = offset_s.val
          rw [BitVec.toNat_setWidth]
          change (UScalar.cast UScalarTy.U32 offset_s).val % _ = _
          rw [hc]
          exact Nat.mod_eq_of_lt offset_s.hBounds
        rw [hov]
        have hs := U64.checked_sub_bv_spec when_s offset_s
        generalize U64.checked_sub when_s offset_s = c at hs ⊢
        rcases c with _ | w
        · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, core.convert.FromSame.from, PeriodOk]
          rw [UScalar.max_UScalarTy_U32_eq] at ho
          exact ⟨hL, hle, ho, hs⟩
        · obtain ⟨hw1, hw2, -⟩ := hs
          simp only [bind_ok]
          have hzv : ((BitVec.setWidth UScalarTy.U64.numBits z.bv)#uscalar : Std.U64).val = z.val := by
            show (BitVec.setWidth _ z.bv).toNat = z.val
            rw [BitVec.toNat_setWidth]
            change z.val % _ = _
            have := z.hBounds; simp only [UScalarTy.numBits] at this ⊢; omega
          step*
          simp only [PeriodOk]
          rw [UScalar.max_UScalarTy_U32_eq] at ho
          refine ⟨?_, by first | rfl | trivial, ?_, hL, hle, ho, hw1⟩
          · simp_all [periodNum]
          · rw [UScalar.cast_val_eq]
            rw [U32.max_eq] at ho
            simp only [UScalarTy.numBits]; omega
      · simp only [ho, if_false, core.result.Result.map_err, bind_ok,
          onion.keys.TimePeriod.at.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorPeriodError.call_once,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        simp only [bind_tc_eq, bind_ok, WP.spec_ok, PeriodOk]
        refine ⟨hL, hle, ?_⟩
        rw [UScalar.max_UScalarTy_U32_eq] at ho; omega
    · have : z.val = 0 := by simp at h0; omega
      simp [h0, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, PeriodOk]
      omega


/-! ## The blinding factor and the subcredential -/

theorem blind_string_val : nats onion.keys.BLIND_STRING.val = BLIND_STRING := by
  unfold onion.keys.BLIND_STRING; decide

theorem basepoint_val : nats onion.keys.ED25519_BASEPOINT.val = BASEPOINT := by
  unfold onion.keys.ED25519_BASEPOINT; decide +kernel

theorem key_blind_val : nats onion.keys.KEY_BLIND.val = OnionAddress.ascii "key-blind" := by
  unfold onion.keys.KEY_BLIND; decide

theorem credential_val : nats onion.keys.CREDENTIAL.val = OnionAddress.ascii "credential" := by
  unfold onion.keys.CREDENTIAL; decide

theorem subcredential_val :
    nats onion.keys.SUBCREDENTIAL.val = OnionAddress.ascii "subcredential" := by
  unfold onion.keys.SUBCREDENTIAL; decide

theorem map_b8_append (a b : List Std.U8) :
    a.map keccak_kmac.Sponge.b8 ++ b.map keccak_kmac.Sponge.b8 = (a ++ b).map keccak_kmac.Sponge.b8 :=
  (List.map_append ..).symm

/-- `blinding_factor` is `h = SHA3_256(BLIND_STRING | A | B | N)`. -/
theorem blinding_factor_spec (identity : Array Std.U8 32#usize) (period : onion.keys.TimePeriod) :
    onion.keys.blinding_factor identity period ⦃ h =>
      nats h.val = blindingFactor (nats identity.val) period.interval_num.val
        period.length_minutes.val ⦄ := by
  unfold onion.keys.blinding_factor
  step with sha3_new_spec as ⟨h0, hh0⟩
  step with sha3_update_spec _ _ _ hh0 as ⟨h1, hh1⟩
  simp only [lift, bind_ok]
  step with sha3_update_spec _ _ _ hh1 as ⟨h2, hh2⟩
  step with sha3_update_spec _ _ _ hh2 as ⟨h3, hh3⟩
  step with sha3_update_spec _ _ _ hh3 as ⟨h4, hh4⟩
  step with sha3_update_spec _ _ _ hh4 as ⟨h5, hh5⟩
  step with sha3_update_spec _ _ _ hh5 as ⟨h6, hh6⟩
  apply WP.spec_mono (sha3_finalize_spec _ _ hh6)
  intro out hout
  simp only [List.nil_append, map_b8_append] at hout
  rw [nats_sha3 _ _ hout]
  simp only [blindingFactor, nonce, nats_append, blind_string_val, basepoint_val, key_blind_val,
    Array.to_slice, Slice.from_val, u64_to_be, core.convert.num.FromU64U32.from, List.append_assoc]
  have hlv : ((BitVec.setWidth UScalarTy.U64.numBits period.length_minutes.bv)#uscalar : Std.U64).val =
      period.length_minutes.val := by
    show (BitVec.setWidth _ period.length_minutes.bv).toNat = _
    rw [BitVec.toNat_setWidth]
    change period.length_minutes.val % _ = _
    have := period.length_minutes.hBounds; simp only [UScalarTy.numBits] at this ⊢; omega
  rw [hlv]

/-- `subcredential` is `SHA3_256("subcredential" | SHA3_256("credential" | A) | A')`. -/
theorem subcredential_spec (identity blinded : Array Std.U8 32#usize) :
    onion.keys.subcredential identity blinded ⦃ s =>
      nats s.val = subcredential (nats identity.val) (nats blinded.val) ⦄ := by
  unfold onion.keys.subcredential
  step with sha3_new_spec as ⟨h0, hh0⟩
  step with sha3_update_spec _ _ _ hh0 as ⟨h1, hh1⟩
  simp only [lift, bind_ok]
  step with sha3_update_spec _ _ _ hh1 as ⟨h2, hh2⟩
  step with sha3_finalize_spec _ _ hh2 as ⟨c, hc⟩
  step with sha3_update_spec _ _ _ hh0 as ⟨g1, hg1⟩
  step with sha3_update_spec _ _ _ hg1 as ⟨g2, hg2⟩
  step with sha3_update_spec _ _ _ hg2 as ⟨g3, hg3⟩
  apply WP.spec_mono (sha3_finalize_spec _ _ hg3)
  intro out hout
  simp only [List.nil_append, map_b8_append] at hout hc
  rw [nats_sha3 _ _ hout]
  have hcv := nats_sha3 _ _ hc
  simp only [nats_append, credential_val, Array.to_slice, Slice.from_val] at hcv
  simp only [subcredential, credential, nats_append, subcredential_val,
    Array.to_slice, Slice.from_val, List.append_assoc, hcv]


/-! ## The blinded key -/

/-- What `blind` gives: the key `Spec.blindedKey` and its subcredential, or no key. -/
def BlindOk (identity : Array Std.U8 32#usize) (period : onion.keys.TimePeriod) :
    core.result.Result onion.keys.Blinded onion.keys.BlindError → Prop
  | .Ok b => blindedKey (nats identity.val) period.interval_num.val period.length_minutes.val =
      some (nats b.key.val) ∧
      nats b.subcredential.val = subcredential (nats identity.val) (nats b.key.val)
  | .Err _ => blindedKey (nats identity.val) period.interval_num.val period.length_minutes.val = none

theorem first_mut_spec (s : Slice Std.U8) (h : 0 < s.length) :
    core.slice.Slice.first_mut s ⦃ r => r.1 = some s.val[0]! ∧
      ∀ y, (r.2 (some y)).val = s.val.set 0 y ⦄ := by
  unfold core.slice.Slice.first_mut
  simp only [WP.spec_ok]
  refine ⟨?_, fun y => by simp [Slice.setAtNat]⟩
  have : 0 < s.val.length := by simp [Slice.length] at h ⊢; omega
  cases hs : s.val with
  | nil => simp [hs] at this
  | cons x l => simp

theorem clamp_high : ∀ n < 256, (n &&& 127) ||| 64 = (n &&& 63) ||| 64 := by decide +kernel

theorem le_nats (l : List Std.U8) : le (nats l) = l.foldr (fun x acc => x.val + 256 * acc) 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [le, nats] at ih ⊢; rw [ih]

theorem nats_set (l : List Std.U8) (i : Nat) (x : Std.U8) :
    nats (l.set i x) = (nats l).set i x.val := by
  simp [nats, List.map_set]

theorem getD_nats (l : List Std.U8) (i : Nat) (h : i < l.length) :
    (nats l).getD i 0 = (l[i]!).val := by
  simp [nats, List.getD_eq_getElem?_getD, h, getElem!_pos l i h]

theorem clamp_nats (l : List Std.U8) (hl : l.length = 32) :
    nats ((l.set 0 (l[0]! &&& 248#u8)).set 31 (((l.set 0 (l[0]! &&& 248#u8))[31]! &&& 127#u8) ||| 64#u8)) =
      clamp (nats l) := by
  have h31 : (l.set 0 (l[0]! &&& 248#u8))[31]! = l[31]! := by
    rw [getElem!_pos _ 31 (by simp [hl]), getElem!_pos _ 31 (by simp [hl])]
    simp
  rw [h31, nats_set, nats_set, clamp, getD_nats l 0 (by omega), List.getD_eq_getElem?_getD]
  have hg : (nats l)[31]?.getD 0 = (l[31]!).val := by
    rw [← List.getD_eq_getElem?_getD, getD_nats l 31 (by omega)]
  have hb : (l[31]!).val < 256 := by have := (l[31]!).hBounds; simpa using this
  simp only [UScalar.val_and, UScalar.val_or]
  congr 1
  rw [hg]; exact clamp_high _ hb

theorem blind_spec (identity : Array Std.U8 32#usize) (period : onion.keys.TimePeriod) :
    onion.keys.blind identity period ⦃ r => BlindOk identity period r ⦄ := by
  unfold onion.keys.blind
  step with ecc_25519.decompress_lenient_spec identity as ⟨o, hrej, hacc⟩
  have hoct : ecc_25519.octets identity = (nats identity.val).map UInt8.ofNat := by
    unfold ecc_25519.octets; exact OnionOuter.map_w8 _
  rw [hoct] at hrej hacc
  rcases o with _ | q
  · have hd : Ecc.Spec.Ed25519.decodePointLenient? ((nats identity.val).map UInt8.ofNat) = none := by
      cases hq : Ecc.Spec.Ed25519.decodePointLenient? ((nats identity.val).map UInt8.ofNat) with
      | none => rfl
      | some Q => obtain ⟨_, h, _⟩ := hacc Q hq; cases h
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_eq, bind_ok, WP.spec_ok, BlindOk, blindedKey, hd]
  · obtain ⟨Q, hQ⟩ : ∃ Q, Ecc.Spec.Ed25519.decodePointLenient? ((nats identity.val).map UInt8.ofNat) = some Q := by
      cases hq : Ecc.Spec.Ed25519.decodePointLenient? ((nats identity.val).map UInt8.ofNat) with
      | none => cases hrej hq
      | some Q => exact ⟨Q, rfl⟩
    obtain ⟨q', hq', hrep⟩ := hacc Q hQ
    cases hq'
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with blinding_factor_spec identity period as ⟨f, hf⟩
    step as ⟨s, back, hs, hback⟩
    step with first_mut_spec s (by simp [Slice.length, hs]) as ⟨o1, b1, ho1, hb1⟩
    subst ho1
    simp only [lift, bind_ok]
    generalize hF1 : back (b1 (some ((↑s : List Std.U8)[0]! &&& onion.keys.CLAMP_LOW))) = F1
    have hF1v : F1.val = f.val.set 0 (f.val[0]! &&& 248#u8) := by
      rw [← hF1, hback, Array.from_slice_val _ _ (by rw [hb1]; simp [hs])]
      rw [hb1, hs]; unfold onion.keys.CLAMP_LOW; rfl
    simp only [Array.to_slice_mut]
    first
      | (simp only [Std.uncurry_apply_pair, WP.uncurry'_pair]; done)
      | simp only [Std.uncurry_apply_pair, WP.uncurry'_pair]
      | simp only []
    step with AnonRpcTor.Cgo.last_mut_spec F1.to_slice (by simp [Slice.length, Array.to_slice, hF1v]) as ⟨o2, b2, ho2, hb2⟩
    subst ho2
    dsimp only
    generalize hF2 : F1.from_slice (b2 (some ((↑F1.to_slice : List Std.U8)[F1.to_slice.length - 1]! &&& onion.keys.CLAMP_HIGH |||
      onion.keys.SET_HIGH))) = F2
    have hl1 : F1.to_slice.length - 1 = 31 := by simp [Slice.length, Array.to_slice, hF1v]
    have hF2v : F2.val = F1.val.set 31 ((F1.val[31]! &&& 127#u8) ||| 64#u8) := by
      rw [← hF2, Array.from_slice_val _ _ (by rw [hb2]; simp [Array.to_slice, hF1v])]
      rw [hb2, hl1]; unfold onion.keys.CLAMP_HIGH onion.keys.SET_HIGH
      simp only [Array.to_slice, Slice.from_val]
    simp only [bind_ok]
    step with ecc_25519.scalar.from_bytes_reduced_spec F2 as ⟨sc, hsc⟩
    step with ecc_25519.scalar.to_bytes_spec sc _ hsc as ⟨red, hred⟩
    step as ⟨_u, _hu⟩
    step with ecc_25519.mul_spec hrep red as ⟨ep, hep⟩
    rw [← ecc_25519.smul_spec Q hrep.1] at hep
    step with ecc_25519.compress_encode hep.proj as ⟨key, hkey⟩
    step with subcredential_spec identity key as ⟨sub, hsub⟩
    simp only [BlindOk]
    refine ⟨?_, hsub⟩
    have hF2c : nats F2.val = clamp (blindingFactor (nats identity.val) period.interval_num.val
        period.length_minutes.val) := by
      rw [hF2v, hF1v, ← hf]
      have hl : f.val.length = 32 := by simp
      exact clamp_nats f.val hl
    have hk : Ecc25519.leNat red = le (clamp (blindingFactor (nats identity.val)
        period.interval_num.val period.length_minutes.val)) % Ecc.Spec.Ed25519.L := by
      rw [hred, Nat.mod_mod, ← hF2c, le_nats]; rfl
    have hkey' : nats key.val = (Ecc.Spec.Ed25519.encodePoint
        (Ecc.Spec.Ed25519.curve.smul (Ecc25519.leNat red) Q)).map (·.toNat) := by
      rw [← hkey]
      simp only [nats, ecc_25519.octets, List.map_map]
      exact List.map_congr_left (fun x _ => (OnionOuter.w8_val x).symm)
    unfold blindedKey
    rw [hQ, hkey', hk]

end AnonRpcTor.Proofs.OnionKeys
