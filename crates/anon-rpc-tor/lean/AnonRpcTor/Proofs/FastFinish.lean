/-
`FastClient::finish` against tor-spec's CREATE_FAST client (section 5.1.3,
`Spec.Fast.clientFinish`): key material from `kdf_tor_spec`, the `KH` check from ct-choice's
`ct_eq` (`ct_choice.slice_ct_difference_spec`).
-/
import AnonRpcTor.Proofs.Fast
import Ct.Proofs.Collections

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.Fast

/-- A `finish` result is the specification's: the key material on `Ok`, and each refusal with
`out` untouched. -/
def Matches (out : Slice Std.U8) :
    Except Spec.Fast.Refusal (List UInt8) →
      core.result.Result Unit handshake.HandshakeError × Slice Std.U8 → Prop
  | .ok k, r => r.1 = .Ok () ∧ r.2.length = out.length ∧ oct r.2.val = k
  | .error .malformed, r => r = (.Err .Malformed, out)
  | .error .refused, r => r = (.Err .Refused, out)
  | .error .tooLong, r => r = (.Err .KeyMaterialTooLong, out)

theorem u8_distinguishes : ct_choice.Distinguishes (ctEqOf U8.Insts.Ct_choiceTraitsCtEq) :=
  fun a b => ct_choice.u8_ct_difference_spec a b

theorem ct_eq_to_bool (a b : Slice Std.U8) :
    ∃ c, anon_rpc_tor.ct_choice.traits.CtEq.ct_eq.default
        (Slice.Insts.Ct_choiceTraitsCtEq U8.Insts.Ct_choiceTraitsCtEq) a b = ok c ∧
      ct_choice.choice.Choice.to_bool c = ok (decide (a = b)) := by
  have hd := ct_choice.slice_ct_difference_spec _ u8_distinguishes a b
  obtain ⟨d, hd1, hd2⟩ : ∃ d, _root_.ct_choice.Slice.Insts.Ct_choiceTraitsCtEq.ct_difference
      (ctEqOf U8.Insts.Ct_choiceTraitsCtEq) a b = ok d ∧ ct_choice.Differs a b d := by
    revert hd
    cases _root_.ct_choice.Slice.Insts.Ct_choiceTraitsCtEq.ct_difference
      (ctEqOf U8.Insts.Ct_choiceTraitsCtEq) a b <;> simp [WP.spec_ok, WP.spec_vis, WP.spec_div]
  have hz := ct_choice.from_zero_spec d
  obtain ⟨c, hc1, hc2⟩ : ∃ c, _root_.ct_choice.choice.Choice.from_zero d = ok c ∧
      ct_choice.IsChoice c (d.val == 0) := by
    revert hz
    cases _root_.ct_choice.choice.Choice.from_zero d <;> simp [WP.spec_ok, WP.spec_vis, WP.spec_div]
  refine ⟨c, ?_, ?_⟩
  · simp [anon_rpc_tor.ct_choice.traits.CtEq.ct_eq.default,
      Slice.Insts.Ct_choiceTraitsCtEq.ct_difference, hd1, hc1]
  · apply eq_ok_of_spec
    apply WP.spec_mono (ct_choice.to_bool_spec c _ hc2)
    intro r hr
    rw [hr]
    unfold ct_choice.Differs at hd2
    by_cases h : a = b <;> simp_all

/-- `s.get_mut(..t)` past the end is `None`. -/
theorem get_mut_none (s : Slice Std.U8) (t : Std.Usize) (h : ¬ t.val ≤ s.length) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s
      { «end» := t } ⦃ o _ => o = none ⦄ := by
  have h' : ¬ t ≤ s.length := by scalar_tac
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice.get_mut, h',
    ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]

theorem key_len : handshake.FAST_KEY_LEN = 20#usize := by unfold handshake.FAST_KEY_LEN; rfl

/-- Octet slices are equal exactly when their octets are. -/
theorem slice_eq_iff (a b : Slice Std.U8) : a = b ↔ oct a.val = oct b.val := by
  constructor
  · intro h; rw [h]
  · intro h
    exact Slice.ext _ _ (List.map_injective_iff.mpr Sha2Hmac.HmacP.w8_injective h)

/-- The end of `finish`: `out` gets the keys only when the check passed. -/
theorem tail_spec (okay : Bool) (out keys : Slice Std.U8) (mat : Array Std.U8 148#usize)
    (hk : out.length = keys.length) :
    (do
      let out1 ← if okay then core.slice.Slice.copy_from_slice core.marker.CopyU8 out keys
        else ok out
      let (s9, _) ← lift (Array.to_slice_mut mat)
      let _ ← core.slice.Slice.fill core.clone.CloneU8 s9 0#u8
      if okay then ok (core.result.Result.Ok (), out1)
      else ok (core.result.Result.Err handshake.HandshakeError.Refused, out1)) ⦃ r =>
      r = if okay then (.Ok (), keys) else (.Err .Refused, out) ⦄ := by
  cases okay
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    step with Array.to_slice_mut_spec as ⟨s9, b9, _hs9, _hb9⟩
    step with core.slice.Slice.fill.spec core.clone.CloneU8 s9 0#u8 (by simp) as ⟨f9, _hf9⟩
  · simp only [↓reduceIte]
    step with core.slice.Slice.copy_from_slice.step_spec _ out keys hk as ⟨o1, ho1⟩
    subst ho1
    step with Array.to_slice_mut_spec as ⟨s9, b9, _hs9, _hb9⟩
    step with core.slice.Slice.fill.spec core.clone.CloneU8 s9 0#u8 (by simp) as ⟨f9, _hf9⟩

/-- `FastClient::finish` is tor-spec's CREATE_FAST client (section 5.1.3): `Ok` exactly when the
relay's `KH` is the first 20 octets of KDF-TOR(`X | Y`), and then `out` holds the next
`out.length` octets; otherwise the specification's refusal, `out` untouched. The bound on
`out.length` is the Rust `FAST_KEY_LEN + out.len()` staying within `usize`. -/
theorem finish_spec (self : handshake.FastClient) (reply out : Slice Std.U8)
    (hout : out.length + 20 ≤ Usize.max) :
    handshake.FastClient.finish self reply out ⦃ r =>
      Matches out (Spec.Fast.clientFinish (oct self.entropy.val) (oct reply.val) out.length) r ⦄ := by
  obtain ⟨g, hg⟩ := Ntor.prims.guard
  unfold handshake.FastClient.finish
  simp only [hg, bind_ok, wire.Reader.new]
  step with array_spec 20#usize { rest := reply } as ⟨r, rd, hok, herr⟩
  by_cases h1 : reply.length < 20
  · obtain ⟨rfl, -⟩ := herr h1
    have : reply.val.length < 40 := by have : reply.val.length = reply.length := rfl; omega
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      handshake.FastClient.finish.closure.Insts.CoreOpsFunctionFnOnceTupleTruncatedHandshakeError.call_once,
      Spec.Fast.clientFinish, this, Matches]
  obtain ⟨Y, rfl, hY, hrd⟩ := hok (by omega)
  simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with array_spec 20#usize rd as ⟨r2, rd2, hok2, herr2⟩
  have hl : rd.rest.length = reply.length - 20 := by
    simp only [Slice.length, hrd, List.length_drop]
  by_cases h2 : reply.length < 40
  · obtain ⟨rfl, -⟩ := herr2 (by omega)
    have : reply.val.length < 40 := h2
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      handshake.FastClient.finish.closure_1.Insts.CoreOpsFunctionFnOnceTupleTruncatedHandshakeError.call_once,
      Spec.Fast.clientFinish, this, Matches]
  obtain ⟨KH, rfl, hKH, -⟩ := hok2 (by omega)
  simp only [bind_ok, key_len]
  step with Array.to_slice_mut_spec as ⟨s, sback, hs, hsback⟩
  subst hsback
  step with core.slice.Slice.split_at_mut.spec s 20#usize (by simp [Slice.length, hs]) as
    ⟨ch, sh, back, hr1, hr2, hr3, hr4, hback⟩
  step as ⟨e1, he1⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ ch e1
    (by simp [hr1, he1, Slice.length]) as ⟨c1, hc1⟩
  step as ⟨y1, hy1⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ sh y1
    (by simp [hr2, Slice.length, hs, hy1]) as ⟨c2, hc2⟩
  subst hc1 hc2
  step as ⟨total, htot⟩
  step with Array.to_slice_mut_spec as ⟨m, mback, hm, hmback⟩
  subst hmback
  have hml : m.length = 148 := by simp [Slice.length, hm]
  have hrl : reply.val.length = reply.length := rfl
  have hnot : ¬ (oct reply.val).length < 40 := by simp [List.length_map]; omega
  by_cases hn : out.length ≤ 128
  swap
  · have hgt : ¬ total ≤ m.length := by simp only [Slice.len] at htot; scalar_tac
    step with get_mut_none m total hgt as ⟨o, gback, ho⟩
    subst ho
    simp only
    have hn' : Spec.Fast.KEY_MATERIAL_MAX < out.length := by unfold Spec.Fast.KEY_MATERIAL_MAX; omega
    simp only [Spec.Fast.clientFinish, hnot, ↓reduceIte, hn', WP.spec_ok, Matches]
  have htl : total.val ≤ m.length := by simp only [Slice.len] at htot; scalar_tac
  step with NtorKdf.get_mut_spec m total htl as ⟨o, gback, wanted, ho, hw, hgback⟩
  subst ho
  simp only
  step as ⟨s5, hs5⟩
  have hwl : wanted.length = 20 + out.length := by
    simp only [Slice.length, hw, List.length_take, hm, Array.repeat] at *
    simp only [Slice.len] at htot; scalar_tac
  step with kdf_tor_spec s5 wanted (by omega) as ⟨w1, hw1l, hw1⟩
  step with Array.to_slice_mut_spec as ⟨s6, b6, _hs6, _hb6⟩
  step with core.slice.Slice.fill.spec core.clone.CloneU8 s6 0#u8 (by simp) as ⟨f6, _hf6⟩
  step with core.slice.Slice.split_at.spec w1 20#usize (by scalar_tac) as
    ⟨chk, keys, hk1, hk2, hk3, hk4⟩
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index,
    bind_ok]
  obtain ⟨c, hce, hcb⟩ := ct_eq_to_bool chk KH.to_slice
  simp only [hce, hcb, bind_ok]
  have hsl : s.length = 40 := by simp [Slice.length, hs]
  obtain ⟨hbv, hbl⟩ := hback c1 c2 (by simp [he1, Slice.length]) (by simp [hy1, Slice.length, hsl])
  have hs5v : s5.val = self.entropy.val ++ Y.val := by
    rw [hs5]
    simp only [Array.val_to_slice]
    rw [Array.from_slice_val _ _ (by simpa [Slice.length, hsl] using hbl), hbv, he1, hy1]
    simp
  have hK : oct w1.val = Spec.Fast.kdfTor (oct self.entropy.val ++ (oct reply.val).take 20)
      (20 + out.length) := by
    rw [hw1, hs5v, hwl, hY]
    simp [oct, List.map_append, List.map_take]
  have hKH : oct KH.val = ((oct reply.val).drop 20).take 20 := by
    simp only [oct, hKH, hrd, List.map_take, List.map_drop]
  have hiff : chk = KH.to_slice ↔ (Spec.Fast.kdfTor (oct self.entropy.val ++ (oct reply.val).take 20)
      (20 + out.length)).take 20 = ((oct reply.val).drop 20).take 20 := by
    rw [slice_eq_iff, ← hK, ← hKH, ← List.map_take, ← hk3]
    simp
  have hn' : ¬ Spec.Fast.KEY_MATERIAL_MAX < out.length := by unfold Spec.Fast.KEY_MATERIAL_MAX; omega
  simp only [Spec.Fast.clientFinish, hnot, ↓reduceIte, hn']
  apply WP.spec_mono (tail_spec _ out keys _ (by simp only [hk2, hw1l, hwl]; omega))
  rintro r rfl
  by_cases heq : chk = KH.to_slice
  · simp only [heq, decide_true, ↓reduceIte, hiff.mp heq, Matches]
    refine ⟨trivial, by simp only [hk2, hw1l, hwl]; omega, ?_⟩
    rw [hk4]
    simp only [oct, List.map_drop] at hK ⊢
    rw [hK]
  · have hspec : ¬ _ := fun h => heq (hiff.mpr h)
    simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, hspec, Matches]

end AnonRpcTor.Proofs.Fast
