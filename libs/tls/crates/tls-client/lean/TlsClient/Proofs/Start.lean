import TlsClient.Proofs.Handle

/-!
# The first ClientHello (RFC 9846 sections 4.2.2 and 4.3.8)

`State::start` sends a ClientHello that offers the configured suites and groups and one key share
for each group it keeps a private key for, and leaves the client in `WAIT_SH`.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.SessionP

open TlsClient.CodecP TlsClient.RecordP TlsClient.MessageP TlsClient.ChecksP TlsClient.SuiteP
  TlsClient.ProtectP TlsClient.AgreeP TlsClient.ScheduleP TlsClient.EncodeP TlsClient.MachineP
  TlsClient.HkdfP

variable {P V H K E D : Type}

/-! ## The configuration's checks -/

deriving instance DecidableEq for tls_client.group.NamedGroup

theorem group_eq (a b : group.NamedGroup) :
    group.NamedGroup.Insts.CoreCmpPartialEqNamedGroup.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [group.NamedGroup.Insts.CoreCmpPartialEqNamedGroup.eq,
      group.NamedGroup.read_discriminant]

theorem contains_group (s : Slice group.NamedGroup) (g : group.NamedGroup) :
    core.slice.Slice.contains group.NamedGroup.Insts.CoreCmpPartialEqNamedGroup s g =
      ok (decide (g ∈ s.val)) := by
  rw [contains_eq _ (fun a b => decide (a = b)) group_eq]
  congr 1
  rw [Bool.eq_iff_iff]
  simp

theorem distinct_spec (g : Slice group.NamedGroup) :
    handshake.distinct g ⦃ b => b = true → g.val.Nodup ⦄ := by
  unfold handshake.distinct handshake.distinct_loop
  have hl : (Slice.len g).val = g.val.length := by rw [Slice.len_val]
  apply WP.spec_bind (Pₘ := fun i : Std.Usize => i.val ≤ g.val.length ∧ (g.val.take i.val).Nodup)
  · apply loop.spec_decr_nat (fun i : Std.Usize => g.val.length - i.val)
      (fun i => i.val ≤ g.val.length ∧ (g.val.take i.val).Nodup)
    · rintro i ⟨hi, hn⟩
      unfold handshake.distinct_loop.body
      dsimp only
      by_cases hlt : i < Slice.len g
      swap
      · rw [ite_of_neg hlt, WP.spec_ok]; exact ⟨hi, hn⟩
      rw [ite_of_pos hlt]
      have hlt' : i.val < g.val.length := by rw [← hl]; exact hlt
      step as ⟨s, hs⟩
      step as ⟨x, hx⟩
      rw [contains_group]; simp only [bind_ok]
      have hs : s.val = g.val.take i.val := by rw [hs]; simp [List.slice]
      split
      · rw [WP.spec_ok]; exact ⟨hi, hn⟩
      · rename_i hc
        step as ⟨i2, hi2⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hi2, List.take_succ_eq_append_getElem hlt', List.nodup_append]
        rw [hs, hx] at hc
        simp only [decide_eq_true_eq] at hc
        refine ⟨hn, by simp, ?_⟩
        rintro a ha b hb rfl
        simp only [List.mem_singleton] at hb
        exact hc (hb ▸ ha)
    · exact ⟨by simp, by simp⟩
  · rintro i ⟨hi, hn⟩
    rw [WP.spec_ok]
    intro h
    have : i.val = g.val.length := by rw [← hl]; simpa using congrArg UScalar.val (of_decide_eq_true h)
    rw [this, List.take_length] at hn; exact hn

theorem all_in_spec (a b : Slice group.NamedGroup) :
    handshake.all_in a b ⦃ r => r = true → ∀ g ∈ a.val, g ∈ b.val ⦄ := by
  unfold handshake.all_in handshake.all_in_loop
  have hl : (Slice.len a).val = a.val.length := by rw [Slice.len_val]
  apply WP.spec_bind (Pₘ := fun i : Std.Usize => i.val ≤ a.val.length ∧
    ∀ g ∈ a.val.take i.val, g ∈ b.val)
  · apply loop.spec_decr_nat (fun i : Std.Usize => a.val.length - i.val)
      (fun i => i.val ≤ a.val.length ∧ ∀ g ∈ a.val.take i.val, g ∈ b.val)
    · rintro i ⟨hi, hn⟩
      unfold handshake.all_in_loop.body
      dsimp only
      by_cases hlt : i < Slice.len a
      swap
      · rw [ite_of_neg hlt, WP.spec_ok]; exact ⟨hi, hn⟩
      rw [ite_of_pos hlt]
      have hlt' : i.val < a.val.length := by rw [← hl]; exact hlt
      step as ⟨x, hx⟩
      rw [contains_group]; simp only [bind_ok]
      split
      · rename_i hc
        step as ⟨i2, hi2⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hi2, List.take_succ_eq_append_getElem hlt']
        intro g hg
        rcases List.mem_append.mp hg with hg | hg
        · exact hn g hg
        · rw [List.mem_singleton.mp hg, ← hx]; simpa using hc
      · rw [WP.spec_ok]; exact ⟨hi, hn⟩
    · exact ⟨by simp, by simp⟩
  · rintro i ⟨hi, hn⟩
    rw [WP.spec_ok]
    intro h
    have : i.val = a.val.length := by rw [← hl]; simpa using congrArg UScalar.val (of_decide_eq_true h)
    rw [this, List.take_length] at hn; exact hn

/-- A configuration that the client accepts: section 4.3.8's rules on the shared groups. -/
structure ConfigOk (c : client.Config V) : Prop where
  suites : 1 ≤ c.cipher_suites.val.length ∧ c.cipher_suites.val.length ≤ 3
  groups : 1 ≤ c.groups.val.length ∧ c.groups.val.length ≤ 6
  shares : 1 ≤ c.key_shares.val.length ∧ c.key_shares.val.length ≤ 3
  distinct : c.groups.val.Nodup
  offered : ∀ g ∈ c.key_shares.val, g ∈ c.groups.val

theorem offer_is_valid_spec (c : client.Config V) :
    handshake.offer_is_valid c ⦃ b => b = true → ConfigOk c ⦄ := by
  have e : ∀ {α : Type} (s : Slice α), core.slice.Slice.is_empty s = ok (decide (s.val = [])) := by
    intro α s
    simp [core.slice.Slice.is_empty]
  have hm : handshake.MAX_SUITES.val = 3 := by simp [handshake.MAX_SUITES]
  have hg : handshake.MAX_GROUPS.val = 6 := by simp [handshake.MAX_GROUPS]
  have hk : group.MAX_KEY_SHARES.val = 3 := by simp [group.MAX_KEY_SHARES]
  have pos : ∀ {α : Type} {l : List α}, ¬ decide (l = []) = true → 1 ≤ l.length := by
    intro α l h
    cases l with
    | nil => simp at h
    | cons a l => simp
  unfold handshake.offer_is_valid
  simp only [e, bind_ok]
  split
  · simp
  rename_i h1
  split
  swap
  · simp
  rename_i h2
  split
  · simp
  rename_i h3
  split
  swap
  · simp
  rename_i h4
  step with distinct_spec as ⟨b, hb⟩
  split
  swap
  · simp
  rename_i h5
  split
  · simp
  rename_i h6
  split
  swap
  · simp
  rename_i h7
  step with distinct_spec as ⟨b', hb'⟩
  split
  swap
  · simp
  apply WP.spec_mono (all_in_spec _ _)
  intro r hr h
  have l1 : (Slice.len c.cipher_suites).val ≤ handshake.MAX_SUITES.val := h2
  have l2 : (Slice.len c.groups).val ≤ handshake.MAX_GROUPS.val := h4
  have l3 : (Slice.len c.key_shares).val ≤ group.MAX_KEY_SHARES.val := h7
  rw [Slice.len_val] at l1 l2 l3
  simp only [Slice.length] at l1 l2 l3
  exact ⟨⟨pos h1, by omega⟩, ⟨pos h3, by omega⟩, ⟨pos h6, by omega⟩, hb h5, hr h⟩

/-! ## The groups to share -/

/-- Section 4.3.8: "Each KeyShareEntry value MUST correspond to a group offered in the
"supported_groups" extension and MUST appear in the same order", and "Clients MUST NOT offer
multiple KeyShareEntry values for the same group". -/
structure Picked (c : client.Config V) (out : Array group.NamedGroup 3#usize) (n : Std.Usize) :
    Prop where
  one : 1 ≤ n.val
  three : n.val ≤ 3
  order : (out.val.take n.val).Sublist c.groups.val

theorem take_set_front {α : Type} (l : List α) (n : Nat) (x : α) (h : n < l.length) :
    (l.set n x).take (n + 1) = l.take n ++ [x] := by
  rw [List.take_succ_eq_append_getElem (by simpa using h)]
  simp [List.take_set_of_le]

theorem shared_in_order_spec (c : client.Config V) (hc : ConfigOk c)
    (out : Array group.NamedGroup 3#usize) :
    handshake.shared_in_order c.groups c.key_shares out ⦃ x => Picked c x.2 x.1 ⦄ := by
  unfold handshake.shared_in_order handshake.shared_in_order_loop
  have hl : (Slice.len c.groups).val = c.groups.val.length := by rw [Slice.len_val]
  have hk : group.MAX_KEY_SHARES.val = 3 := by simp [group.MAX_KEY_SHARES]
  have h3 : (3#usize).val = 3 := by simp
  let p : group.NamedGroup → Bool := fun g => decide (g ∈ c.key_shares.val)
  apply loop.spec_decr_nat
    (fun x : Array group.NamedGroup 3#usize × Std.Usize × Std.Usize =>
      c.groups.val.length - x.2.2.val)
    (fun x => x.2.2.val ≤ c.groups.val.length ∧ x.2.1.val ≤ 3 ∧
      x.1.val.take x.2.1.val = (c.groups.val.take x.2.2.val).filter p)
  · rintro ⟨out, n, i⟩ ⟨hi, hn, hf⟩
    dsimp only at hi hn hf ⊢
    have hol := out.property
    unfold handshake.shared_in_order_loop.body
    dsimp only
    have hsub : (out.val.take n.val).Sublist c.groups.val := by
      rw [hf]; exact List.filter_sublist.trans (List.take_sublist _ _)
    by_cases hlt : i < Slice.len c.groups
    swap
    · rw [ite_of_neg hlt, WP.spec_ok]
      refine ⟨?_, hn, hsub⟩
      have hi' : i.val = c.groups.val.length := by
        have : ¬ i.val < (Slice.len c.groups).val := hlt
        omega
      rw [hi', List.take_length] at hf
      obtain ⟨g, hg⟩ := List.exists_mem_of_length_pos hc.shares.1
      have hm : g ∈ c.groups.val.filter p :=
        List.mem_filter.mpr ⟨hc.offered g hg, by simpa [p] using hg⟩
      have := List.length_pos_of_mem hm
      rw [← hf, List.length_take] at this
      exact Nat.lt_of_lt_of_le this (Nat.min_le_left _ _)
    rw [ite_of_pos hlt]
    have hlt' : i.val < c.groups.val.length := by rw [← hl]; exact hlt
    split
    · rename_i hn3
      have hn3 : n.val < 3 := by rw [← hk]; exact hn3
      step as ⟨g, hg⟩
      rw [contains_group]; simp only [bind_ok]
      have hstep : (c.groups.val.take (i.val + 1)).filter p =
          out.val.take n.val ++ [g].filter p := by
        rw [List.take_succ_eq_append_getElem hlt', List.filter_append, ← hf, hg]
      split
      · rename_i hin
        step as ⟨a, ha⟩
        step as ⟨n2, hn2⟩
        step as ⟨i2, hi2⟩
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [hi2, hstep, ha, hn2]
        have hpg : p g = true := hin
        rw [List.filter_cons_of_pos hpg, List.filter_nil]
        simpa using take_set_front out.val n.val g (by omega)
      · rename_i hin
        step as ⟨i2, hi2⟩
        refine ⟨by omega, hn, ?_, by omega⟩
        rw [hi2, hstep]
        have hpg : ¬ p g = true := hin
        rw [List.filter_cons_of_neg hpg, List.filter_nil, List.append_nil]
    · rename_i hn3
      have hn3 : ¬ n.val < 3 := by rw [← hk]; exact hn3
      rw [WP.spec_ok]
      exact ⟨show 1 ≤ n.val by omega, hn, hsub⟩
  · exact ⟨by simp, by simp, by simp⟩

theorem groups_to_share_spec (c : client.Config V) (cached : Option group.NamedGroup) :
    handshake.groups_to_share c cached ⦃ r => match r with
      | .Ok (out, n) => ConfigOk c ∧ Picked c out n
      | .Err e => e = .Config ⦄ := by
  unfold handshake.groups_to_share
  step with offer_is_valid_spec c as ⟨b, hb⟩
  split
  swap
  · simp
  rename_i hbt
  have hc := hb hbt
  have := hc.groups.1
  step as ⟨g0, hg0⟩
  have plain : (do
      let (n, out1) ← handshake.shared_in_order c.groups c.key_shares (Array.repeat 3#usize g0)
      ok (core.result.Result.Ok (E := error.Error) (out1, n))) ⦃ r => match r with
        | .Ok (out, n) => ConfigOk c ∧ Picked c out n
        | .Err e => e = .Config ⦄ := by
    step with shared_in_order_spec c hc as ⟨n, out1, h⟩
    exact ⟨hc, h⟩
  cases cached with
  | none => exact plain
  | some g =>
    dsimp only
    rw [contains_group]; simp only [bind_ok]
    split
    · rename_i hg
      step as ⟨a, ha⟩
      refine ⟨hc, by simp, by simp, ?_⟩
      have : a.val.take (1#usize : Std.Usize).val = [g] := by
        rw [ha]
        have := take_set_front (Array.repeat 3#usize g0).val 0 g (by simp)
        simpa using this
      rw [this, List.singleton_sublist]
      simpa using hg
    · exact plain

/-! ## The offer -/

theorem write_codes_spec (g : Slice group.NamedGroup) (out : Slice Std.U16)
    (h : g.val.length ≤ out.val.length) :
    handshake.write_codes g out ⦃ o => o.val.length = out.val.length ∧
      (o.val.take g.val.length).map (·.val) = g.val.map fun x => (specGroup x).code ⦄ := by
  unfold handshake.write_codes handshake.write_codes_loop
  have hl : (Slice.len g).val = g.val.length := by rw [Slice.len_val]
  apply loop.spec_decr_nat (fun x : Slice Std.U16 × Std.Usize => g.val.length - x.2.val)
    (fun x => x.2.val ≤ g.val.length ∧ x.1.val.length = out.val.length ∧
      (x.1.val.take x.2.val).map (·.val) = (g.val.take x.2.val).map fun x => (specGroup x).code)
  · rintro ⟨o, i⟩ ⟨hi, hol, hm⟩
    dsimp only at hi hol hm ⊢
    unfold handshake.write_codes_loop.body
    dsimp only
    by_cases hlt : i < Slice.len g
    swap
    · rw [ite_of_neg hlt, WP.spec_ok]
      have : i.val = g.val.length := by
        have : ¬ i.val < (Slice.len g).val := hlt
        omega
      rw [this, List.take_length] at hm
      exact ⟨hol, hm⟩
    rw [ite_of_pos hlt]
    have hlt' : i.val < g.val.length := by rw [← hl]; exact hlt
    step as ⟨x, hx⟩
    step with group_code_spec x as ⟨c, hc⟩
    step as ⟨s, hs⟩
    step as ⟨i3, hi3⟩
    refine ⟨by omega, by rw [hs]; simpa using hol, ?_, by omega⟩
    rw [hi3, hs, List.take_succ_eq_append_getElem hlt', List.map_append, ← hm]
    simp only [Slice.set_val_eq]
    rw [take_set_front _ _ _ (by omega), List.map_append]
    simp [hc, hx]
  · exact ⟨by simp, rfl, by simp⟩

theorem write_suites_spec (g : Slice suite.CipherSuite) (out : Slice Std.U16)
    (h : g.val.length ≤ out.val.length) :
    handshake.write_suites g out ⦃ o => o.val.length = out.val.length ∧
      (o.val.take g.val.length).map (·.val) = g.val.map fun x => (specSuite x).code ⦄ := by
  unfold handshake.write_suites handshake.write_suites_loop
  have hl : (Slice.len g).val = g.val.length := by rw [Slice.len_val]
  apply loop.spec_decr_nat (fun x : Slice Std.U16 × Std.Usize => g.val.length - x.2.val)
    (fun x => x.2.val ≤ g.val.length ∧ x.1.val.length = out.val.length ∧
      (x.1.val.take x.2.val).map (·.val) = (g.val.take x.2.val).map fun x => (specSuite x).code)
  · rintro ⟨o, i⟩ ⟨hi, hol, hm⟩
    dsimp only at hi hol hm ⊢
    unfold handshake.write_suites_loop.body
    dsimp only
    by_cases hlt : i < Slice.len g
    swap
    · rw [ite_of_neg hlt, WP.spec_ok]
      have : i.val = g.val.length := by
        have : ¬ i.val < (Slice.len g).val := hlt
        omega
      rw [this, List.take_length] at hm
      exact ⟨hol, hm⟩
    rw [ite_of_pos hlt]
    have hlt' : i.val < g.val.length := by rw [← hl]; exact hlt
    step as ⟨x, hx⟩
    have hcode : suite.CipherSuite.code x ⦃ c => c.val = (specSuite x).code ⦄ := by
      cases x <;> simp [suite.CipherSuite.code, specSuite, Tls.Spec.CipherSuite.code]
    step with hcode as ⟨c, hc⟩
    step as ⟨s, hs⟩
    step as ⟨i3, hi3⟩
    refine ⟨by omega, by rw [hs]; simpa using hol, ?_, by omega⟩
    rw [hi3, hs, List.take_succ_eq_append_getElem hlt', List.map_append, ← hm]
    simp only [Slice.set_val_eq]
    rw [take_set_front _ _ _ (by omega), List.map_append]
    simp [hc, hx]
  · exact ⟨by simp, rfl, by simp⟩

/-- The offer is the configuration's, and its shares are for the groups picked. -/
structure Configured (c : client.Config V) (picked : List group.NamedGroup)
    (o : handshake.OfferData) : Prop where
  bounds : OfferOk o
  suites : (o.suites.val.take o.n_suites.val).map (·.val) =
    c.cipher_suites.val.map fun x => (specSuite x).code
  groups : (o.groups.val.take o.n_groups.val).map (·.val) =
    c.groups.val.map fun x => (specGroup x).code
  shares : (o.share_groups.val.take o.n_shares.val).map (·.val) =
    picked.map fun x => (specGroup x).code
  count : o.n_shares.val = picked.length

theorem offer_data_spec {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D} {env : handshake.Env P V}
    (law : GenLaw inst env.p) (hc : ConfigOk env.config)
    (out : Array group.NamedGroup 3#usize) (n : Std.Usize) (hp : Picked env.config out n) :
    handshake.offer_data inst vinst env out n ⦃ r => match r with
      | .Ok o => Configured env.config (out.val.take n.val) o
      | .Err e => e = .Provider ⦄ := by
  have h3 : (3#usize).val = 3 := by simp
  have h6 : (6#usize).val = 6 := by simp
  obtain ⟨s1, s2⟩ := hc.suites
  obtain ⟨g1, g2⟩ := hc.groups
  obtain ⟨p1, p2, p3⟩ := hp
  have hol := out.property
  unfold handshake.offer_data
  simp only [lift, Array.to_slice_mut, bind_ok, uncurry_apply_pair]
  have hrand := law.random
  step with hrand as ⟨r, s1', hs1⟩
  cases r with
  | Err e => simp [core.result.Result.is_err]
  | Ok u =>
  simp only [core.result.Result.is_err, bind_ok, Bool.false_eq_true, ite_false]
  step with hrand as ⟨r, s3, hs3⟩
  cases r with
  | Err e => simp [core.result.Result.is_err]
  | Ok u =>
  simp only [core.result.Result.is_err, bind_ok, Bool.false_eq_true, ite_false]
  step with write_suites_spec env.config.cipher_suites
    (Array.to_slice (Array.repeat 3#usize 0#u16)) (by simp; omega) as ⟨s5, hl5, h5⟩
  step with write_codes_spec env.config.groups
    (Array.to_slice (Array.repeat 6#usize 0#u16)) (by simp; omega) as ⟨s7, hl7, h7⟩
  step as ⟨s8, hs8⟩
  have hs8 : s8.val = out.val.take n.val := by rw [hs8]; simp [List.slice]
  have hs8l : s8.val.length = n.val := by rw [hs8, List.length_take]; omega
  step with write_codes_spec s8
    (Array.to_slice (Array.repeat 3#usize 0#u16)) (by simp; omega) as ⟨s10, hl10, h10⟩
  have b5 : (Array.from_slice (Array.repeat 3#usize 0#u16) s5).val = s5.val :=
    Array.from_slice_val _ _ (by rw [hl5]; simp)
  have b7 : (Array.from_slice (Array.repeat 6#usize 0#u16) s7).val = s7.val :=
    Array.from_slice_val _ _ (by rw [hl7]; simp)
  have b10 : (Array.from_slice (Array.repeat 3#usize 0#u16) s10).val = s10.val :=
    Array.from_slice_val _ _ (by rw [hl10]; simp)
  have e1 : (Slice.len env.config.cipher_suites).val = env.config.cipher_suites.val.length := by
    rw [Slice.len_val]
  have e2 : (Slice.len env.config.groups).val = env.config.groups.val.length := by
    rw [Slice.len_val]
  rw [hs8l, hs8] at h10
  refine ⟨⟨?_, ?_, p2⟩, ?_, ?_, ?_, ?_⟩
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; rw [b5, e1]; exact h5
  · dsimp only; rw [b7, e2]; exact h7
  · dsimp only; rw [b10]; exact h10
  · dsimp only; rw [List.length_take]; omega

/-! ## `Send ClientHello` -/

/-- A client that has sent its first ClientHello: it offers the configured suites and groups, and
one key share for each private key that it keeps, for distinct groups in the configured order. -/
structure FirstHello (c : client.Config V) (h : Tls.Spec.Hello) : Prop where
  retry : h.retry = none
  sent : ∃ ch, Tls.Spec.encodeClientHello h.hello = .ok ch ∧ h.messages = [ch]
  suites : h.hello.cipherSuites = c.cipher_suites.val.map fun x => (specSuite x).code
  groups : (Tls.Spec.Offer.ofClientHello h.hello).supportedGroups =
    c.groups.val.map fun x => (specGroup x).code
  shares : ∃ es, Tls.Spec.findExtension 51 h.hello.extensions = some (.keyShareClient es) ∧
    List.Forall₂ (fun (gk : Tls.Spec.NamedGroup × Tls.Spec.ClientKey)
      (e : Tls.Spec.KeyShareEntry) => e.group = gk.1.code ∧
        Tls.Spec.clientShare gk.1 gk.2 = some e.keyExchange) h.keys es
  some : h.keys ≠ []
  once : (h.keys.map (·.1)).Nodup
  order : (h.keys.map (·.1)).Sublist (c.groups.val.map specGroup)

theorem built_shares (env : handshake.Env P V) (o : handshake.OfferData)
    (es : List Tls.Spec.KeyShareEntry) (cookie : Option ByteArray) :
    Tls.Spec.findExtension 51 (builtHello env o es cookie).extensions =
      some (.keyShareClient es) := by
  unfold builtHello
  cases dnsOf env.server <;> rfl

theorem zip_shares : ∀ (keys : List (Tls.Spec.NamedGroup × Tls.Spec.ClientKey))
    (gs : List Std.U16) (pubs : List ByteArray),
    gs.map (·.val) = keys.map (fun k => k.1.code) → List.Forall₂ PubOf keys pubs →
    List.Forall₂ (fun (gk : Tls.Spec.NamedGroup × Tls.Spec.ClientKey)
      (e : Tls.Spec.KeyShareEntry) => e.group = gk.1.code ∧
        Tls.Spec.clientShare gk.1 gk.2 = some e.keyExchange) keys
      (List.zipWith (fun (g : Std.U16) p => (⟨g.val, p⟩ : Tls.Spec.KeyShareEntry)) gs pubs)
  | [], _, _, _, .nil => by simp
  | k :: ks, [], _, h, _ => by simp at h
  | k :: ks, g :: gs, _, h, .cons h1 h2 => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact .cons ⟨h.1, h1.1⟩ (zip_shares ks gs _ h.2 h2)

theorem specGroup_inj {a b : group.NamedGroup} (h : specGroup a = specGroup b) : a = b := by
  cases a <;> cases b <;> simp_all [specGroup]

theorem state_start_spec {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D} {env : handshake.Env P V} (henv : EnvOk env)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (law : GenLaw inst env.p)
    (io : connection.Io P H K E D) (hcap : io.out.val.length ≤ outCap)
    (cached : Option group.NamedGroup) :
    handshake.State.start inst vinst env io cached ⦃ x =>
      x.2.out.val.length ≤ outCap ∧ x.2.read = io.read ∧ x.2.write = io.write ∧
      x.2.ccs_sent = io.ccs_sent ∧ match x.1 with
      | .Ok st => ∃ w h, st = .WaitServerHello w ∧ HelloRep inst Abs env w h ∧
          FirstHello env.config h ∧ ∃ ch r, h.messages = [ch] ∧ PlainRecords 0x0301 ch r ∧
            bs x.2.out.val = bs io.out.val ++ r
      | .Err e => LocalErr e ⦄ := by
  unfold handshake.State.start
  step with groups_to_share_spec env.config cached as ⟨r, hr⟩
  cases r with
  | Err e => question; exact ⟨hcap, trivial, trivial, trivial, Or.inr (Or.inr (Or.inr (Or.inl hr)))⟩
  | Ok x =>
  obtain ⟨out, n⟩ := x
  obtain ⟨hc, hp⟩ := hr
  question
  step with offer_data_spec (vinst := vinst) law hc out n hp as ⟨r, hr⟩
  cases r with
  | Err e => question; exact ⟨hcap, trivial, trivial, trivial, Or.inr (Or.inl hr)⟩
  | Ok o =>
  question
  step with generate_shares_spec law out n hp.three handshake.Publics.NONE none_lens
    as ⟨r, pu, hg⟩
  cases r with
  | Err e => question; exact ⟨hcap, trivial, trivial, trivial, Or.inr (Or.inl hg.1)⟩
  | Ok shares =>
  obtain ⟨l, keys, pubs, hl, hsh, hf, hpub, hpu, hgr⟩ := hg
  question
  have hcount : pubs.length = o.n_shares.val := by
    rw [hr.count, ← hpub.length_eq, ← hf.length_eq, hl, List.length_take, out.property]
    have := hp.three
    simp; omega
  have hne : ∀ p ∈ pubs, 1 ≤ p.size := by
    intro p hp'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp'
    exact (List.forall₂_iff_get.mp hpub).2 i (by rw [hpub.length_eq]; exact hi) hi |>.2
  step with encode_hello_spec (vinst := vinst) henv o hr.bounds pu hpu hcount hne none
    (by simp) as ⟨r, next, hx⟩
  cases r with
  | Err e => question; exact ⟨hcap, trivial, trivial, trivial, Or.inr (Or.inr (Or.inr (Or.inl hx.1)))⟩
  | Ok val =>
  obtain ⟨ch, at_⟩ := val
  obtain ⟨henc, ⟨ext, ne, hnext⟩, hoffs, hin⟩ := hx
  question
  step with send_plaintext_spec inst io hcap (alloc.vec.Vec.deref ch) 769#u16
    as ⟨r, io1, s1, s2, s3, s4, s5⟩
  cases r with
  | Err e => question; exact ⟨s1, s2, s3, s4, by rw [s5.1]; exact Or.inr (Or.inr (Or.inl rfl))⟩
  | Ok u =>
  obtain ⟨r, hrec, hout⟩ := s5
  question
  have hd : (alloc.vec.Vec.deref ch).val = ch.val := by
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  rw [hd] at hrec
  have hkg : (o.share_groups.val.take o.n_shares.val).map (·.val) =
      keys.map (fun k => k.1.code) := by
    rw [hr.shares, show keys.map (fun k => k.1.code) = (keys.map (·.1)).map (·.code) from by simp,
      hgr, List.map_map]; rfl
  have hkeys : keys ≠ [] := by
    rintro rfl
    have h0 := hf.length_eq
    have h1 := hp.one
    rw [hl, List.length_nil] at h0
    omega
  have hob := hr.bounds
  refine ⟨s1, s2, s3, s4, _,
    { hello := builtHello env o (entriesOf o pubs) none, messages := [bs ch.val], keys,
      retry := none }, rfl, ⟨?_, hoffs, ?_, ⟨rfl, by rw [hd], encoded_short henc⟩, ?_⟩,
    ⟨rfl, ⟨_, henc, rfl⟩, hr.suites, ?_, ?_, hkeys, ?_, ?_⟩, bs ch.val, r, rfl, ?_, hout⟩
  · rw [hnext]; exact ⟨hob.suites, hob.groups, hob.shares⟩
  · have := hp.three
    exact ⟨l, by omega, by rw [hsh, hl], hf⟩
  · intro c a h
    cases h
    refine ⟨_, pubs, rfl, ?_, hne, ?_, ?_⟩
    · rw [hnext]; exact hcount
    · rw [hnext]; rfl
    · rw [hd]; exact ⟨rfl, hin⟩
  · rw [built_offer]; exact hr.groups
  · exact ⟨_, built_shares env o _ none, zip_shares _ _ _ hkg hpub⟩
  · rw [hgr]
    exact List.Nodup.map (fun _ _ h => specGroup_inj h) (hp.order.nodup hc.distinct)
  · rw [hgr]; exact hp.order.map _
  · simpa using hrec

end TlsClient.SessionP
