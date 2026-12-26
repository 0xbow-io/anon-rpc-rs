/-
`OnionAddress::from_host` (`src/onion/address.rs`) against address-spec section 3: the host's
`[onion_address].onion` part (`Spec.OnionKeys.onionName`) is read as `Spec.OnionAddress.parse`
reads an address.
-/
import AnonRpcTor.Spec.OnionKeys
import AnonRpcTor.Proofs.OnionChecksum

open Aeneas Aeneas.Std Result
open anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.OnionHost

open AnonRpcTor.Spec AnonRpcTor.Spec.OnionKeys AnonRpcTor.Proofs

/-! ## The longest suffix with at most one dot -/

theorem find_range (P : Nat → Bool) (n j : Nat) (hj : j ≤ n) (hP : P j)
    (hmin : ∀ i < j, P i = false) : (List.range (n + 1)).find? P = some j := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨hP, j, by simp; omega, by simp, fun i hi => ?_⟩
  simp only [List.getElem_range]
  simpa using hmin i hi

theorem onionName_eq (host : List Nat) (j : Nat) (hj : j ≤ host.length)
    (hP : (host.drop j).count 46 ≤ 1) (hmin : ∀ i < j, 2 ≤ (host.drop i).count 46) :
    onionName host = host.drop j := by
  unfold onionName
  rw [find_range _ _ j hj (by simpa using hP) (fun i hi => by have := hmin i hi; simp; omega)]
  rfl

/-! ## `last_dot` -/

theorem lastDot_snoc (l : List Std.U8) (x : Std.U8) :
    lastDot (l ++ [x]) = if x.val = 46 then some l.length else lastDot l := by
  unfold lastDot
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.findIdx?_cons]
  by_cases hx : x.val = 46
  · simp [hx]
  · simp only [hx, decide_false, Bool.false_eq_true, if_false, ite_false]
    cases h : List.findIdx? (fun b => decide (b.val = 46)) l.reverse with
    | none => simp
    | some k =>
      have := List.findIdx?_eq_some_iff_getElem.mp h
      obtain ⟨hk, -⟩ := this
      simp only [List.length_reverse] at hk
      simp [List.length_append]; omega

theorem lastDot_none (l : List Std.U8) (h : lastDot l = none) : (nats l).count 46 = 0 := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [lastDot_snoc] at h
    split_ifs at h with hx
    have := ih h
    simp only [nats, List.map_append, List.count_append] at this ⊢
    rw [this]
    simp [List.count_singleton]; omega

theorem lastDot_some (l : List Std.U8) (k : Nat) (h : lastDot l = some k) :
    k < l.length ∧ (nats l)[k]? = some 46 ∧ ((nats l).drop (k + 1)).count 46 = 0 := by
  induction l using List.reverseRecOn generalizing k with
  | nil => simp [lastDot] at h
  | append_singleton l x ih =>
    rw [lastDot_snoc] at h
    split_ifs at h with hx
    · cases h
      simp [nats, hx]
    · obtain ⟨h1, h2, h3⟩ := ih k h
      refine ⟨by simp; omega, ?_, ?_⟩
      · simp only [nats, List.map_append] at h2 ⊢
        rw [List.getElem?_append_left (by simp; omega)]; exact h2
      · simp only [nats, List.map_append] at h3 ⊢
        rw [List.drop_append_of_le_length (by simp; omega), List.count_append]
        rw [h3]
        simp [List.count_singleton]; omega


/-! ## An accepted address starts with a base32 symbol -/

theorem symbol_lt (c : Nat) (h : (OnionAddress.symbol c).isSome) : c < 128 := by
  unfold OnionAddress.symbol at h
  split_ifs at h with hi
  · have hm : OnionAddress.lower c ∈ OnionAddress.ALPHABET := List.idxOf_lt_length_iff.mp (by
      have : OnionAddress.ALPHABET.length = 32 := by decide
      omega)
    have hlt : ∀ x ∈ OnionAddress.ALPHABET, x < 128 := by decide
    have := hlt _ hm
    unfold OnionAddress.lower at this
    split_ifs at this <;> omega
  · simp at h

theorem parse_ok_head (h : List Nat) (k : List Nat) (hp : OnionAddress.parse h = .ok k) :
    ∃ c t, h = c :: t ∧ c < 128 := by
  unfold OnionAddress.parse at hp
  split_ifs at hp with h1 h2
  generalize hl : List.take (h.length - OnionAddress.SUFFIX.length) h = label at hp
  cases hlab : label with
  | nil =>
    rw [hlab] at hp
    simp at hp
  | cons c t =>
    rw [hlab] at hp
    simp only [List.mapM_cons] at hp
    cases hs : OnionAddress.symbol c with
    | none => simp only [hs] at hp; split_ifs at hp <;> cases hp
    | some v =>
      have hc := symbol_lt c (by rw [hs]; rfl)
      cases h with
      | nil => simp at hl; rw [hlab] at hl; cases hl
      | cons c' t' =>
        have : (c' :: t').take ((c' :: t').length - OnionAddress.SUFFIX.length) = c :: t := by
          rw [hl, hlab]
        have hne : (c' :: t').length - OnionAddress.SUFFIX.length ≠ 0 := by
          intro e; rw [e] at this; simp at this
        obtain ⟨m, hm⟩ : ∃ m, (c' :: t').length - OnionAddress.SUFFIX.length = m + 1 :=
          ⟨_, (Nat.succ_pred_eq_of_ne_zero hne).symm⟩
        rw [hm, List.take_succ_cons] at this
        injection this with e
        exact ⟨c', t', rfl, e ▸ hc⟩

/-! ## `from_host` -/

theorem count_drop_take (l : List Nat) (i k : Nat) :
    (l.drop i).count 46 = ((l.take k).drop i).count 46 + (l.drop (max i k)).count 46 := by
  rw [← List.count_append]
  congr 1
  by_cases h : i ≤ k
  · rw [Nat.max_eq_right h, List.drop_take]
    have : (List.take (k - i) (List.drop i l)) ++ List.drop (k - i) (List.drop i l) = l.drop i :=
      List.take_append_drop _ _
    have e : List.drop (k - i) (List.drop i l) = l.drop k := by
      rw [List.drop_drop]; congr 1; omega
    rw [e] at this; exact this.symm
  · rw [Nat.max_eq_left (by omega)]
    simp [List.drop_take, show k - i = 0 by omega]

theorem last_dot_spec (s : Slice Std.U8) :
    onion.address.last_dot s ⦃ o => match o with
      | none => lastDot s.val = none
      | some k => lastDot s.val = some k.val ⦄ := by
  unfold onion.address.last_dot
  split
  · rename_i h; simpa using h
  · rename_i k h; simp only [WP.spec_ok]; rw [UScalar.ofNatCore_val_eq]; exact h

/-- What `from_host` does once it has the start of the host's `[onion_address].onion` part. -/
theorem tail_spec (host : Str) (start : Std.Usize)
    (hname : onionName (nats host.val) = (nats host.val).drop start.val) :
    (do
      let o3 ← core.str.Str.get core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr
        host { start := start }
      let r ← core.option.Option.ok_or o3 onion.address.AddressError.NotOnion
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
        | core.ops.control_flow.ControlFlow.Continue val => onion.address.OnionAddress.parse val
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            onion.address.OnionAddress (core.convert.FromSame onion.address.AddressError) residual) ⦃
    r => match r with
      | .Ok a => OnionAddress.parse (onionName (nats host.val)) = .ok (nats a.identity.val)
      | .Err _ => ∀ k, OnionAddress.parse (onionName (nats host.val)) ≠ .ok k ⦄ := by
  simp only [core.str.Str.get, core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get]
  by_cases hb : isCharBoundary host start.val = true
  · simp only [hb, if_true, bind_ok, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch]
    apply WP.spec_mono (OnionChecksum.parse_spec (strFrom host start.val))
    intro r hr
    have hv : nats (strFrom host start.val).val = onionName (nats host.val) := by
      rw [hname]; simp [strFrom, Slice.from_val, nats, List.map_drop]
    rw [hv] at hr
    cases r with
    | Ok a => exact hr
    | Err e => intro k hk; rw [hr] at hk; cases hk
  · have hfr : ∀ e, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        onion.address.OnionAddress (core.convert.FromSame onion.address.AddressError) (.Err e) =
          ok (.Err e) := fun e => by
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_tc_eq, bind_ok]
    simp only [hb, Bool.false_eq_true, if_false, ite_false, bind_ok, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, hfr, WP.spec_ok]
    intro k hk
    obtain ⟨c, t, hct, hc⟩ := parse_ok_head _ _ hk
    rw [hname] at hct
    apply hb
    have hl : start.val < host.val.length := by
      by_contra hn
      rw [List.drop_eq_nil_of_le (by simp [nats]; omega)] at hct
      cases hct
    have hg : (nats host.val)[start.val]? = some c := by
      rw [← List.head?_drop, hct]; rfl
    simp only [nats, List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some] at hg
    injection hg with hg
    unfold isCharBoundary
    simp [List.getElem?_eq_getElem hl, hg, hc]

/-- `from_host` reads the host's `[onion_address].onion` part as `Spec.OnionAddress.parse` reads
an address: it accepts a host exactly when the specification accepts that part, with the same
key. -/
theorem from_host_spec (host : Str) :
    onion.address.OnionAddress.from_host host ⦃ r =>
      match r with
      | .Ok a => OnionAddress.parse (onionName (nats host.val)) = .ok (nats a.identity.val)
      | .Err _ => ∀ k, OnionAddress.parse (onionName (nats host.val)) ≠ .ok k ⦄ := by
  unfold onion.address.OnionAddress.from_host
  have hb : ∀ (f : Slice Std.U8 → Result (core.result.Result onion.address.OnionAddress
      onion.address.AddressError)),
      (do let bytes ← core.str.Str.as_bytes host; f bytes) = f host := fun f => by
    unfold core.str.Str.as_bytes; exact bind_tc_ok (α := Str) host f
  rw [hb]; clear hb
  have hlen : (nats host.val).length = host.val.length := by simp [nats]
  step with last_dot_spec host as ⟨o, ho⟩
  rcases o with _ | k
  · -- no dot: the host is the name
    have hc := lastDot_none _ ho
    simp only [core.option.Option.unwrap_or, lift, bind_ok, core.slice.Slice.get,
      core.slice.index.SliceIndexRangeToUsizeSlice,
      core.slice.index.SliceIndexRangeToUsizeSlice.get]
    rw [if_pos (by simp)]
    simp only [bind_ok, core.option.Option.unwrap_or_default]
    step with last_dot_spec _ as ⟨o2, ho2⟩
    rcases o2 with _ | d
    · simp only [bind_ok]
      apply tail_spec
      rw [onionName_eq _ 0 (by omega) (by simp [hc]) (fun i hi => by omega)]
      rfl
    · have := (lastDot_some _ _ ho2).1
      simp [List.slice] at this
  · obtain ⟨hk1, hk2, hk3⟩ := lastDot_some _ _ ho
    simp only [core.option.Option.unwrap_or, lift, bind_ok, core.slice.Slice.get,
      core.slice.index.SliceIndexRangeToUsizeSlice,
      core.slice.index.SliceIndexRangeToUsizeSlice.get]
    rw [if_pos (by simp [Slice.length]; omega)]
    simp only [bind_ok, core.option.Option.unwrap_or_default]
    step with last_dot_spec _ as ⟨o2, ho2⟩
    have htk : nats (host.val.slice 0 k.val) = (nats host.val).take k.val := by
      simp [List.slice, nats, List.map_take]
    have hsplit : (nats host.val).drop k.val = 46 :: (nats host.val).drop (k.val + 1) := by
      rw [List.drop_eq_getElem_cons (by omega)]
      congr 1
      rw [List.getElem?_eq_getElem (by omega)] at hk2
      injection hk2
    rcases o2 with _ | d
    · have hc := lastDot_none _ ho2
      simp only [Slice.from_val] at hc
      rw [htk] at hc
      simp only [bind_ok]
      apply tail_spec
      have hcount : (nats host.val).count 46 = 1 := by
        rw [← List.take_append_drop k.val (nats host.val), List.count_append, hc, hsplit,
          List.count_cons, hk3]; simp
      rw [onionName_eq _ 0 (by omega) (by simp [hcount]) (fun i hi => by omega)]
      rfl
    · obtain ⟨hd1, hd2, hd3⟩ := lastDot_some _ _ ho2
      simp only [Slice.from_val] at hd1 hd2 hd3
      rw [htk] at hd2 hd3
      have hdk : d.val < k.val := by simp [List.slice] at hd1; omega
      step as ⟨st, hst⟩
      apply tail_spec
      rw [hst]
      apply onionName_eq
      · omega
      · rw [count_drop_take _ _ k.val, Nat.max_eq_right (by omega), hsplit, List.count_cons, hk3]
        have : ((List.take k.val (nats host.val)).drop (d.val + 1)).count 46 = 0 := hd3
        rw [this]; simp
      · intro i hi
        rw [count_drop_take _ _ k.val, Nat.max_eq_right (by omega), hsplit, List.count_cons]
        have : 1 ≤ ((List.take k.val (nats host.val)).drop i).count 46 := by
          apply List.count_pos_iff.mpr
          have hdi : ((List.take k.val (nats host.val)).drop i)[d.val - i]? = some 46 := by
            rw [List.getElem?_drop, show i + (d.val - i) = d.val by omega]; exact hd2
          exact List.mem_of_getElem? hdi
        simp; omega

end AnonRpcTor.Proofs.OnionHost
