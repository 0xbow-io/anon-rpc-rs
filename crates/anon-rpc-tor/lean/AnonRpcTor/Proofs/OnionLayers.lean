/-
`zero_padding_start`, `VerifiedOuter::decrypt` and `Middle::decrypt` (`src/onion/desc.rs`)
against the layers' plaintexts (`Spec.OnionLayers`).
-/
import AnonRpcTor.Spec.OnionLayers
import AnonRpcTor.Proofs.OnionDesc
import AnonRpcTor.Proofs.OnionDescSpec

open Aeneas Aeneas.Std Result
open anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.OnionLayers

open AnonRpcTor.Spec AnonRpcTor.Spec.OnionLayers AnonRpcTor.Proofs

theorem find_range (P : Nat → Bool) (n j : Nat) (hj : j ≤ n) (hP : P j)
    (hmin : ∀ i < j, P i = false) : (List.range (n + 1)).find? P = some j := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨hP, j, by simp; omega, by simp, fun i hi => ?_⟩
  simp only [List.getElem_range]
  simpa using hmin i hi

theorem unpad_eq (l : List Nat) (j : Nat) (hj : j ≤ l.length) (hz : ∀ i, j ≤ i → i < l.length → l[i]? = some 0)
    (hlast : j = 0 ∨ l[j - 1]? ≠ some 0) : unpad l = l.take j := by
  unfold unpad
  rw [find_range _ _ j hj ?_ ?_]
  · rfl
  · simp only [List.all_eq_true, beq_iff_eq]
    intro x hx
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hx
    have := hz (j + i) (by omega) (by simp at hi; omega)
    rw [List.getElem?_eq_getElem (by simp at hi; omega)] at this
    simp only [List.getElem_drop] at e
    injection this with this; rw [← e]; exact this
  · intro i hi
    rcases hlast with h0 | hne
    · omega
    · simp only [List.all_eq_false, beq_iff_eq]
      refine ⟨l[j - 1], ?_, ?_⟩
      · have : (l.drop i)[j - 1 - i]? = some l[j - 1] := by
          rw [List.getElem?_drop, show i + (j - 1 - i) = j - 1 by omega,
            List.getElem?_eq_getElem (by omega)]
        exact List.mem_of_getElem? this
      · intro e; apply hne; rw [List.getElem?_eq_getElem (by omega), e]

/-- `zero_padding_start` is the length of the bytes without their trailing NULs. -/
theorem zero_padding_start_spec (bytes : Slice Std.U8) :
    onion.desc.zero_padding_start bytes ⦃ n =>
      unpad (nats bytes.val) = (nats bytes.val).take n.val ∧ n.val ≤ bytes.length ⦄ := by
  unfold onion.desc.zero_padding_start onion.desc.zero_padding_start_loop
  dsimp only
  refine WP.spec_mono (loop.spec_decr_nat (fun n : Std.Usize => n.val)
      (fun n => n.val ≤ bytes.length ∧ ∀ i, n.val ≤ i → i < bytes.length → bytes.val[i]? = some 0#u8)
      (fun n : Std.Usize => n.val ≤ bytes.length ∧
        (∀ i, n.val ≤ i → i < bytes.length → bytes.val[i]? = some 0#u8) ∧
        (n.val = 0 ∨ bytes.val[n.val - 1]? ≠ some 0#u8))
      (fun len1 => onion.desc.zero_padding_start_loop.body bytes len1) (Slice.len bytes) ?_ ?_) ?_
  · · rintro len ⟨hl, hz⟩
      unfold onion.desc.zero_padding_start_loop.body
      by_cases hp : len > 0#usize
      · have hp' : 0 < len.val := hp
        simp only [hp, if_true]
        step as ⟨i, hi⟩
        simp only [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
          core.option.OptionShared0T.copied, bind_ok,
          core.option.Option.Insts.CoreCmpPartialEqOption.eq]
        have hb : i.val < bytes.val.length := by simp [Slice.length] at hl; omega
        rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hb]
        simp only [liftFun2, bind_ok]
        by_cases h0 : bytes.val[i.val] = 0#u8
        · rw [h0]
          simp only [core.cmp.impls.PartialEqU8.eq, decide_true, if_true, WP.spec_ok]
          have hbl : bytes.length = bytes.val.length := rfl
          refine ⟨by omega, fun k hk1 hk2 => ?_, by omega⟩
          by_cases e : k = i.val
          · subst e; rw [List.getElem?_eq_getElem hb, h0]
          · exact hz k (by omega) hk2
        · simp only [core.cmp.impls.PartialEqU8.eq, h0, decide_false, Bool.false_eq_true, if_false,
            WP.spec_ok]
          refine ⟨hl, hz, Or.inr ?_⟩
          rw [show len.val - 1 = i.val by omega, List.getElem?_eq_getElem hb]
          intro e; injection e with e; exact h0 e
      · have h0 : len.val = 0 := by simp at hp; omega
        simp only [hp, if_false, WP.spec_ok]
        exact ⟨hl, hz, Or.inl h0⟩
  · exact ⟨by simp [Slice.len], fun i h1 h2 => by simp [Slice.len, Slice.length] at h1 h2; omega⟩
  · rintro n ⟨hl, hz, hlast⟩
    refine ⟨?_, hl⟩
    have hlen : (nats bytes.val).length = bytes.length := by simp [nats, Slice.length]
    apply unpad_eq _ _ (by omega)
    · intro i h1 h2
      have := hz i h1 (by omega)
      simp [nats, this]
    · rcases hlast with h | h
      · exact Or.inl h
      · right; intro e; apply h
        simp only [nats, List.getElem?_map] at e
        cases hg : bytes.val[n.val - 1]? with
        | none => rw [hg] at e; cases e
        | some x =>
          rw [hg] at e; simp at e
          rw [show x = 0#u8 from UScalar.eq_of_val_eq (by simpa using e)]


/-! ## The layers -/

theorem ends_nl (s : Slice Std.U8) :
    core.slice.Slice.ends_with core.cmp.PartialEqU8 s (Array.to_slice (Array.make 1#usize [10#u8])) =
      ok (decide ((nats s.val).getLast? = some 10)) := by
  unfold core.slice.Slice.ends_with
  simp only [Array.to_slice, Slice.length, Slice.from_val, Array.make]
  cases h : s.val.reverse with
  | nil =>
    have : s.val = [] := List.reverse_eq_nil_iff.mp h
    simp [this, nats]
  | cons x t =>
    have hs : s.val = t.reverse ++ [x] := by
      rw [← List.reverse_reverse s.val, h]; simp
    rw [hs]
    simp only [List.length_append, List.length_reverse, List.length_singleton,
      show 1 ≤ t.length + 1 by omega, if_true, Nat.add_sub_cancel,
      List.drop_left' (List.length_reverse ..), onionListEq, bind_ok]
    simp only [core.cmp.PartialEqU8, liftFun2, core.cmp.impls.PartialEqU8.eq, bind_ok, nats,
      List.map_append, List.getLast?_append, List.map_cons, List.map_nil, List.getLast?_singleton]
    by_cases hx : x = 10#u8
    · subst hx; simp [onionListEq]
    · have : x.val ≠ 10 := fun e => hx (UScalar.eq_of_val_eq (by simpa using e))
      simp [hx, this, onionListEq]

theorem decrypt_length (blinded subcred : List Nat) (rev : Nat) (c d : List Nat) (m : List Nat)
    (h : OnionDesc.decrypt OnionDesc.aesKs blinded subcred rev c d = some m) :
    m.length = d.length - 48 := by
  unfold OnionDesc.decrypt at h
  by_cases h1 : d.length < 48
  · simp [h1] at h
  · simp only [h1, if_false] at h
    split at h
    · injection h with h; subst h
      rw [OnionDescSpec.xorFrom_length]; simp; omega
    · cases h

theorem vec_deref_val {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem vec_from_val {T : Type} (l : List T) (h : l.length ≤ Usize.max) :
    (alloc.vec.Vec.from l h).val = l := alloc.vec.Vec.from_val l h

theorem superencrypted_val : nats onion.desc.SUPERENCRYPTED_CONSTANT.val = SUPERENCRYPTED := by
  unfold onion.desc.SUPERENCRYPTED_CONSTANT; decide

theorem encrypted_val : nats onion.desc.ENCRYPTED_CONSTANT.val = ENCRYPTED := by
  unfold onion.desc.ENCRYPTED_CONSTANT; decide

/-- `VerifiedOuter::decrypt` is the first layer's document. -/
theorem verified_decrypt_spec (hcpu : aes_gcm.cpuHasAes = true) (self : onion.desc.VerifiedOuter)
    (subcredential : Array Std.U8 32#usize) :
    onion.desc.VerifiedOuter.decrypt self subcredential ⦃ r =>
      r.map (fun v => nats v.val) = middleText OnionDesc.aesKs (nats self.outer.blinded_key.val)
        (nats subcredential.val) self.outer.revision.val (nats self.outer.superencrypted.val) ⦄ := by
  unfold onion.desc.VerifiedOuter.decrypt
  step with OnionDesc.decrypt_aes_spec hcpu as ⟨o, ho⟩
  simp only [superencrypted_val] at ho
  rcases o with _ | v
  · simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok]
    simp only [Option.map_none, alloc.vec.Vec.deref, Slice.from_val] at ho
    simp [middleText, ← ho]
  · simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
    simp only [Option.map_some] at ho
    have hvl := decrypt_length _ _ _ _ _ _ ho.symm
    step with zero_padding_start_spec as ⟨n, hn1, hn2⟩
    simp only [alloc.vec.Vec.truncate, bind_ok, lift]
    rw [ends_nl]
    simp only [alloc.vec.Vec.deref, Slice.from_val] at ho hvl hn1 hn2
    have hnt : nats (List.take n.val v.val) = (nats v.val).take n.val := by
      simp [nats, List.map_take]
    simp only [middleText, ← ho, Option.map_some, Function.comp, hn1, vec_deref_val, vec_from_val,
      hnt, bind_ok]
    by_cases hl : ((nats v.val).take n.val).getLast? = some 10
    · simp only [hl, decide_true, if_true, WP.spec_ok, Option.map_some, endLine, hnt,
        vec_from_val]
    · simp only [hl, decide_false, Bool.false_eq_true, if_false]
      have hlt : (List.take n.val v.val).length < Usize.max := by
        have := self.outer.superencrypted.property
        simp [nats] at hvl
        simp; scalar_tac
      step with alloc.vec.Vec.push_spec (alloc.vec.Vec.from (List.take n.val v.val) (by omega)) _ (by rw [vec_from_val]; exact hlt) as ⟨w, hw⟩
      simp only [WP.spec_ok, Option.map_some, endLine, hl, if_false, Option.some.injEq]
      rw [hw, vec_from_val, ← hnt]; simp [nats]


/-- `Middle::decrypt` is the second layer's document, keyed by the blinded key: the service has
no client authorization, so there is no descriptor cookie. -/
theorem middle_decrypt_spec (hcpu : aes_gcm.cpuHasAes = true) (self : onion.desc.Middle)
    (outer : onion.desc.VerifiedOuter) (subcredential : Array Std.U8 32#usize) :
    onion.desc.Middle.decrypt self outer subcredential ⦃ r =>
      r.map (fun v => nats v.val) = innerText OnionDesc.aesKs (nats outer.outer.blinded_key.val)
        (nats subcredential.val) outer.outer.revision.val (nats self.encrypted.val) ⦄ := by
  unfold onion.desc.Middle.decrypt
  step with OnionDesc.decrypt_aes_spec hcpu as ⟨o, ho⟩
  simp only [encrypted_val, alloc.vec.Vec.deref, Slice.from_val] at ho
  rcases o with _ | v
  · simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok]
    simp only [Option.map_none] at ho
    simp [innerText, ← ho]
  · simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok, lift]
    simp only [Option.map_some] at ho
    have hvl := decrypt_length _ _ _ _ _ _ ho.symm
    rw [ends_nl]
    simp only [innerText, ← ho, Option.map_some, Function.comp, vec_deref_val, bind_ok]
    by_cases hl : (nats v.val).getLast? = some 10
    · simp only [hl, decide_true, if_true, WP.spec_ok, Option.map_some, endLine]
    · simp only [hl, decide_false, Bool.false_eq_true, if_false]
      have hlt : v.val.length < Usize.max := by
        have := self.encrypted.property
        simp [nats] at hvl
        scalar_tac
      step with alloc.vec.Vec.push_spec v _ hlt as ⟨w, hw⟩
      simp only [WP.spec_ok, Option.map_some, endLine, hl, if_false, Option.some.injEq]
      rw [hw]; simp [nats]

end AnonRpcTor.Proofs.OnionLayers
