import TlsClient.Proofs.DualStart

/-!
# The dual client's key shares

`handshake::resume::draw` generates the first ClientHello's shares as `State::start` does and joins
their public values; `Drawn::entries` hands them back as key share entries.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.DualP

open TlsClient.EncodeP TlsClient.SessionP

variable {P V H K E D : Type}

/-- The public value of slot `j`. -/
def chunk (pu : handshake.Publics) (j : Nat) : List Std.U8 :=
  (pu.bytes.val[j]!).val.take (pu.lens.val[j]!).val

theorem chunk_len {pu : handshake.Publics} (hl : LensOk pu) {j : Nat} (hj : j < 3) :
    (chunk pu j).length = (pu.lens.val[j]!).val := by
  have hb := pu.bytes.property
  have h3 : (3#usize).val = 3 := by simp
  unfold chunk
  rw [List.length_take]
  have : (pu.bytes.val[j]!).val.length = 1665 := by
    rw [(pu.bytes.val[j]!).property]; simp
  have := hl j hj
  omega

theorem flat_len {pu : handshake.Publics} (hl : LensOk pu) :
    ∀ k, k ≤ 3 → (((List.range k).map (chunk pu)).flatten).length ≤ 1665 * k
  | 0, _ => by simp
  | k + 1, hk => by
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append]
    have := flat_len hl k (by omega)
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [chunk_len hl (by omega)]
    have := hl k (by omega)
    omega

theorem joined_spec (pu : handshake.Publics) (hl : LensOk pu) :
    handshake.resume.joined pu ⦃ v => v.val = chunk pu 0 ++ chunk pu 1 ++ chunk pu 2 ⦄ := by
  have hk3 : group.MAX_KEY_SHARES.val = 3 := by simp [group.MAX_KEY_SHARES]
  have h3 : (3#usize).val = 3 := by simp
  have g2 := pu.bytes.property
  have g3 := pu.lens.property
  unfold handshake.resume.joined handshake.resume.joined_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec Std.U8 × Std.Usize) => 3 - p.2.val)
    (fun p => p.2.val ≤ 3 ∧ p.1.val = ((List.range p.2.val).map (chunk pu)).flatten)
  · rintro ⟨v, i⟩ ⟨hi, hv⟩
    simp only at hi hv ⊢
    unfold handshake.resume.joined_loop.body
    split
    · rename_i hlt
      have hlt' : i.val < 3 := by scalar_tac
      simp only [lift, bind_ok]
      step with PrfP.get_usize_spec (Array.to_slice pu.lens) i (by simp [Slice.length]; omega)
        as ⟨o, ho⟩
      subst ho
      simp only [core.option.OptionShared0T.copied, core.option.Option.unwrap_or_default, bind_ok,
        Option.map_some]
      step with PrfP.get_usize_spec (Array.to_slice pu.bytes) i (by simp [Slice.length]; omega)
        as ⟨o2, ho2⟩
      subst ho2
      simp only
      have hn := hl i.val hlt'
      rw [getElem!_pos _ _ (by omega)] at hn
      simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get]
      split_ifs with hc
      swap
      · exfalso; apply hc; simp [Slice.length]; omega
      simp only [bind_ok, core.option.Option.unwrap_or_default]
      generalize hT : (Slice.from _ _ : Slice Std.U8) = t
      have ht : t.val = chunk pu i.val := by
        rw [← hT, Slice.from_val]; unfold chunk
        rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)]
        simp [List.slice]
      have hvl : v.val.length ≤ 1665 * i.val := by
        rw [hv]; exact flat_len hl i.val hi
      have htl : t.val.length ≤ 1665 := by
        rw [ht, chunk_len hl hlt']; exact hl i.val hlt'
      step with extend_max v t (by scalar_tac) as ⟨w, hw⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hw, hv, hi1, ht, List.range_succ, List.map_append, List.flatten_append]
      simp
    · rename_i hge
      rw [WP.spec_ok]
      dsimp only
      have : i.val = 3 := by scalar_tac
      rw [hv, this]
      simp [List.range_succ, chunk]
  · exact ⟨by simp, by simp⟩

/-- A `Drawn` whose public values are those of `pu`, joined. -/
structure DrawnOk (d : handshake.resume.Drawn P H K E D) (pu : handshake.Publics) : Prop where
  lens : LensOk pu
  joined : d.publics.val = chunk pu 0 ++ chunk pu 1 ++ chunk pu 2
  same : d.lens = pu.lens

theorem share_len_spec (inst : provider.Provider P H K E D) (d : handshake.resume.Drawn P H K E D)
    (i : Std.Usize) (hi : i.val < 3) :
    handshake.resume.Drawn.share_len inst d i ⦃ n => n = d.lens.val[i.val]! ⦄ := by
  have g := d.lens.property
  have h3 : (3#usize).val = 3 := by simp
  unfold handshake.resume.Drawn.share_len
  simp only [lift, bind_ok]
  step with PrfP.get_usize_spec (Array.to_slice d.lens) i (by simp [Slice.length]; omega)
    as ⟨o, ho⟩
  subst ho
  simp only [core.option.OptionShared0T.copied, core.option.Option.unwrap_or_default, bind_ok,
    Option.map_some, WP.spec_ok]
  rw [getElem!_pos _ _ (by omega)]
  simp

theorem slice_part (a b c : List Std.U8) :
    List.slice 0 a.length (a ++ b ++ c) = a ∧
    List.slice a.length (a.length + b.length) (a ++ b ++ c) = b ∧
    List.slice (a.length + b.length) (a.length + b.length + c.length) (a ++ b ++ c) = c := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [List.slice, List.drop_append, List.take_append]

/-- `Drawn::entry` for slot `i`, whose value starts at `at`. -/
theorem entry_d_spec (inst : provider.Provider P H K E D) (d : handshake.resume.Drawn P H K E D)
    {pu : handshake.Publics} (hd : DrawnOk d pu) (i at_ : Std.Usize) (hi : i.val < 3)
    (hat : at_.val = ((List.range i.val).map fun j => (chunk pu j).length).sum) :
    handshake.resume.Drawn.entry inst d i at_ ⦃ k => k.group = d.offer.share_groups.val[i.val]! ∧
      k.key_exchange.val = chunk pu i.val ⦄ := by
  have g := d.offer.share_groups.property
  have h3 : (3#usize).val = 3 := by simp
  have c0 := chunk_len hd.lens (j := 0) (by omega)
  have c1 := chunk_len hd.lens (j := 1) (by omega)
  have c2 := chunk_len hd.lens (j := 2) (by omega)
  have l0 := hd.lens 0 (by omega)
  have l1 := hd.lens 1 (by omega)
  have l2 := hd.lens 2 (by omega)
  unfold handshake.resume.Drawn.entry
  simp only [lift, bind_ok]
  step with PrfP.get_usize_spec (Array.to_slice d.offer.share_groups) i
    (by simp [Slice.length]; omega) as ⟨o, ho⟩
  subst ho
  simp only [core.option.OptionShared0T.copied, core.option.Option.unwrap_or_default, bind_ok,
    Option.map_some]
  step with share_len_spec inst d i hi as ⟨n, hn⟩
  have hnl : n.val = (chunk pu i.val).length := by
    rw [hn, hd.same, chunk_len hd.lens hi]
  have hpl : (alloc.vec.Vec.deref d.publics).val = chunk pu 0 ++ chunk pu 1 ++ chunk pu 2 := by
    rw [← hd.joined]; exact SessionP.deref_val _
  have hsum : at_.val + n.val ≤ (chunk pu 0 ++ chunk pu 1 ++ chunk pu 2).length := by
    rw [hat, hnl]
    have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases this with h | h | h <;> rw [h] <;> simp [List.range_succ] <;> omega
  step as ⟨e, he⟩
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
  split_ifs with hc
  swap
  · exfalso; apply hc; simp only [Slice.length, hpl]; constructor <;> scalar_tac
  simp only [bind_ok, core.option.Option.unwrap_or_default, WP.spec_ok]
  refine ⟨by rw [getElem!_pos _ _ (by omega)]; simp, ?_⟩
  rw [Slice.from_val, hpl, he]
  obtain ⟨s0, s1, s2⟩ := slice_part (chunk pu 0) (chunk pu 1) (chunk pu 2)
  have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases this with h | h | h
  · rw [h] at hat hnl ⊢; simp at hat; rw [hat, hnl]; simpa using s0
  · rw [h] at hat hnl ⊢; simp at hat; rw [hat, hnl]; exact s1
  · rw [h] at hat hnl ⊢; simp [List.range_succ] at hat; rw [hat, hnl]; exact s2

/-- `Drawn::entries`: the three slots' entries, and how many the offer shares. -/
theorem entries_d_spec (inst : provider.Provider P H K E D) (d : handshake.resume.Drawn P H K E D)
    {pu : handshake.Publics} (hd : DrawnOk d pu) :
    handshake.resume.Drawn.entries inst d ⦃ x => x.2 = d.offer.n_shares ∧
      ∀ j (hj : j < x.1.val.length), (x.1.val[j]).group = d.offer.share_groups.val[j]! ∧
        (x.1.val[j]).key_exchange.val = chunk pu j ⦄ := by
  have c0 := chunk_len hd.lens (j := 0) (by omega)
  have c1 := chunk_len hd.lens (j := 1) (by omega)
  have l0 := hd.lens 0 (by omega)
  have l1 := hd.lens 1 (by omega)
  unfold handshake.resume.Drawn.entries
  step with share_len_spec inst d 0#usize (by simp) as ⟨a1, ha1⟩
  step with share_len_spec inst d 1#usize (by simp) as ⟨b1, hb1⟩
  have ha1' : a1.val = (chunk pu 0).length := by rw [ha1, hd.same, c0]
  have hb1' : b1.val = (chunk pu 1).length := by rw [hb1, hd.same, c1]
  step as ⟨a2, ha2⟩
  step with entry_d_spec inst d hd 0#usize 0#usize (by simp) (by simp) as ⟨k0, k0g, k0k⟩
  step with entry_d_spec inst d hd 1#usize a1 (by simp) (by simp [ha1'] <;> omega) as ⟨k1, k1g, k1k⟩
  step with entry_d_spec inst d hd 2#usize a2 (by simp)
    (by simp [List.range_succ, ha2, ha1', hb1'] <;> omega) as ⟨k2, k2g, k2k⟩
  intro j hj
  simp only [Array.make] at hj ⊢
  have : j = 0 ∨ j = 1 ∨ j = 2 := by simp at hj; omega
  rcases this with rfl | rfl | rfl
  · exact ⟨k0g, k0k⟩
  · exact ⟨k1g, k1k⟩
  · exact ⟨k2g, k2k⟩

/-- `push_record`: one record of type 22 with `msg`, or `Config` for a message over 2^14 octets. -/
theorem push_hs_spec (out : alloc.vec.Vec Std.U8) (version : Std.U16) (msg : Slice Std.U8)
    (hcap : out.val.length + 5 + 2 ^ 14 ≤ Usize.max) :
    inbox.push_record out .Handshake version msg ⦃ x => match x.1 with
      | .Ok _ => msg.val.length ≤ 2 ^ 14 ∧
          bs x.2.val = bs out.val ++ Tls.Spec.encodeRecord 22 version.val (bs msg.val)
      | .Err e => e = .Config ∧ x.2 = out ∧ 2 ^ 14 < msg.val.length ⦄ := by
  unfold inbox.push_record
  step with RecordP.max_plaintext_spec as ⟨mp, hmp⟩
  have hl : (Slice.len msg).val = msg.val.length := by rw [Slice.len_val]
  split_ifs with hgt
  · have h1 : mp.val < (Slice.len msg).val := hgt
    simp only [WP.spec_ok]
    refine ⟨by first | rfl | trivial, by first | rfl | trivial, ?_⟩
    rw [← hl]; omega
  have hle : msg.val.length ≤ 2 ^ 14 := by
    have : ¬ (Slice.len msg).val > mp.val := by scalar_tac
    omega
  step as ⟨r, hr⟩
  rcases hr with ⟨y, rfl, hy, -⟩ | ⟨e, rfl, he⟩
  swap
  · exfalso; omega
  simp only [record.ContentType.code, bind_ok]
  step with RecordP.header_bytes_spec { content_type := 22#u8, version, len := y } (bs msg.val)
    (by rw [bs_size, hy, hl]) as ⟨a, ha⟩
  simp only [lift, bind_ok]
  step with extend_max out (Array.to_slice a) (by simp; omega) as ⟨o1, ho1⟩
  step with extend_max o1 msg (by rw [ho1]; simp; omega) as ⟨o2, ho2⟩
  refine ⟨hle, ?_⟩
  rw [ho2, ho1, bs_append, bs_append, ByteArray.append_assoc]
  simp only [Array.val_to_slice] at ha ⊢
  rw [ha]

theorem ecdhe_ok (g : group.NamedGroup) : versions.dual.ecdhe g ⦃ _ => True ⦄ := by
  unfold versions.dual.ecdhe
  cases g <;> simp [group.NamedGroup.parts]

theorem code_ok (g : group.NamedGroup) : group.NamedGroup.code g ⦃ _ => True ⦄ := by
  cases g <;> simp [group.NamedGroup.code]

/-- `groups_12`: at most three groups. -/
theorem groups_12_spec (groups : Slice group.NamedGroup) :
    versions.dual.groups_12 groups ⦃ r => r.2.val ≤ 3 ⦄ := by
  unfold versions.dual.groups_12 versions.dual.groups_12_loop
  apply loop.spec_decr_nat
    (fun (y : Array Std.U16 3#usize × Std.Usize × Std.Usize) => groups.length - y.2.2.val)
    (fun y => y.2.2.val ≤ groups.length ∧ y.2.1.val ≤ 3)
  · rintro ⟨out, n, i⟩ ⟨hi, hn⟩
    simp only at hi hn ⊢
    unfold versions.dual.groups_12_loop.body
    dsimp only
    split
    case isTrue hlt =>
      have hlt' : i.val < groups.length := by scalar_tac
      step with PrfP.get_usize_spec groups i hlt' as ⟨o, ho⟩
      subst ho
      simp only
      apply WP.spec_bind (Pₘ := fun (q : Array Std.U16 3#usize × Std.Usize) => q.2.val ≤ 3)
      · apply WP.spec_bind (ecdhe_ok _)
        intro b _
        split
        · rcases hsm : Array.to_slice_mut out with ⟨s2, tback⟩
          simp only [Array.to_slice_mut, Prod.mk.injEq] at hsm
          obtain ⟨hs2', htback⟩ := hsm
          have hs2 : s2.val = out.val := by rw [← hs2']; simp [Array.to_slice]
          subst htback
          simp only [lift, bind_ok]
          by_cases hn3 : n.val < 3
          · step with PrfP.get_mut_usize_spec s2 n
              (by simp [Slice.length, hs2]; omega) as ⟨o1, back, ho1, hback⟩
            subst ho1
            simp only
            step with code_ok as ⟨slot, _⟩
            step as ⟨n2, hn2⟩
            omega
          · step with Offer12P.get_mut_none_spec s2 n (by simp [Slice.length, hs2]; omega)
              as ⟨o1, back, ho1, hb⟩
            subst ho1
            simp only [WP.spec_ok]
            exact hn
        · simp only [WP.spec_ok]; exact hn
      · rintro ⟨out1, n1⟩ hn1
        step as ⟨i1, hi1⟩
        exact ⟨by omega, hn1, by omega⟩
    case isFalse =>
      simp only [WP.spec_ok]
      exact hn
  · simp

/-- What `draw` gives: the offer `State::start` makes, and its shares, generated. -/
structure Drew (inst : provider.Provider P H K E D) (env : handshake.Env P V)
    (d : handshake.resume.Drawn P H K E D) (pu : handshake.Publics)
    (keys : List (Tls.Spec.NamedGroup × Tls.Spec.ClientKey)) (pubs : List ByteArray) : Prop where
  config : ConfigOk env.config
  drawn : DrawnOk d pu
  offer : ∃ out n, Picked env.config out n ∧ Configured env.config (out.val.take n.val) d.offer ∧
    keys.map (·.1) = (out.val.take n.val).map AgreeP.specGroup
  shares : SharesRep inst d.shares keys
  pubOf : List.Forall₂ PubOf keys pubs
  pubsAt : PubsAt pu pubs
  count : pubs.length = d.offer.n_shares.val

theorem draw_spec {inst : provider.Provider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {env : handshake.Env P V} (law : GenLaw inst env.p) (cached : Option group.NamedGroup) :
    handshake.resume.draw inst vinst env cached ⦃ r => match r with
      | .Ok d => ∃ pu keys pubs, Drew inst env d pu keys pubs
      | .Err e => LocalErr e ⦄ := by
  unfold handshake.resume.draw
  step with groups_to_share_spec env.config cached as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp only [MessageP.branch_err, bind_ok, MessageP.residual_err, WP.spec_ok]
    exact Or.inr (Or.inr (Or.inr (Or.inl hr)))
  | Ok x =>
  obtain ⟨out, n⟩ := x
  obtain ⟨hc, hp⟩ := hr
  simp only [MessageP.branch_ok, bind_ok]
  step with offer_data_spec (vinst := vinst) law hc out n hp as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp only [MessageP.branch_err, bind_ok, MessageP.residual_err, WP.spec_ok]
    exact Or.inr (Or.inl hr)
  | Ok o =>
  simp only [MessageP.branch_ok, bind_ok]
  step with generate_shares_spec law out n hp.three handshake.Publics.NONE none_lens
    as ⟨r, pu, hg⟩
  cases r with
  | Err e =>
    simp only [MessageP.branch_err, bind_ok, MessageP.residual_err, WP.spec_ok]
    exact Or.inr (Or.inl hg.1)
  | Ok shares =>
  obtain ⟨l, keys, pubs, hl, hsh, hf, hpub, hpu, hgr⟩ := hg
  simp only [MessageP.branch_ok, bind_ok]
  step with joined_spec pu hpu.1 as ⟨v, hv⟩
  have := hp.three
  have hcount : pubs.length = o.n_shares.val := by
    rw [hr.count, ← hpub.length_eq, ← hf.length_eq, hl, List.length_take, out.property]
    simp; omega
  exact ⟨pu, keys, pubs, hc, ⟨hpu.1, hv, rfl⟩, ⟨out, n, hp, hr, hgr⟩,
    ⟨l, by omega, by rw [hsh, hl], hf⟩, hpub, hpu, hcount⟩

end TlsClient.DualP
