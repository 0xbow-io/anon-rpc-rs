import TlsClient.Proofs.ServerHello
import TlsClient.Proofs.EncodeFwd

/-!
# The client's key shares (RFC 9846 section 4.3.8)

`KeyShare::generate` gives a key share that holds a private key and writes section 4.3.8.2's
public value of that key, for any provider whose generators do so for each component (`GenLaw`).
`generate_shares` does it for each group that the client shares, and `copy_publics` reads the
public values back from the first ClientHello.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.SessionP

open TlsClient.CodecP TlsClient.RecordP TlsClient.MessageP TlsClient.ProtectP TlsClient.AgreeP

variable {P V H K E D : Type}

/-- An ML-KEM encapsulation key's length. -/
def ekLen : group.MlKem → Nat
  | .MlKem768 => 1184 | .MlKem1024 => 1568

@[step]
theorem ek_len_spec (m : group.MlKem) : group.MlKem.ek_len m ⦃ n => n.val = ekLen m ⦄ := by
  cases m <;> simp [group.MlKem.ek_len, ekLen]

/-- What the provider's key generation gives: a secret that computes the specification's functions
for some private key, and that key's public value. Its randomness fills the buffer it is given. -/
structure GenLaw (inst : provider.Provider P H K E D) (p : P) : Prop where
  ecdh : ∀ e (out : Slice Std.U8), out.length = shareLen e → inst.ecdh_generate p e out ⦃ x =>
    x.2.length = out.length ∧ match x.1 with
      | .Ok k => ∃ d, EcdhRep inst.EcdhSecretInst e d k ∧
          Tls.Spec.ecdhePublic (specEcdh e) d = some (bs x.2.val)
      | .Err _ => True ⦄
  kem : ∀ m (out : Slice Std.U8), out.length = ekLen m → inst.kem_generate p m out ⦃ x =>
    x.2.length = out.length ∧ match x.1 with
      | .Ok k => ∃ seed dk, KemRep inst.KemSecretInst m seed k ∧
          Tls.Spec.mlkemKeyGen (specKem m) seed = some (bs x.2.val, dk)
      | .Err _ => True ⦄
  random : ∀ out : Slice Std.U8, inst.fill_random p out ⦃ x => x.2.length = out.length ⦄

/-- A key share holds `gk`'s private key, and `pub` is the public value that the client sends. -/
def Generated (inst : provider.Provider P H K E D) (sh : group.KeyShare P H K E D)
    (gk : Tls.Spec.NamedGroup × Tls.Spec.ClientKey) (pub : ByteArray) : Prop :=
  KeptShare inst sh gk ∧ Tls.Spec.clientShare gk.1 gk.2 = some pub ∧ 1 ≤ pub.size

theorem front_take {l s : List Std.U8} {n : Nat} (hs : s.length = n) (h : n ≤ l.length) :
    (l.setSlice! 0 s).take n = s := by
  have := take_setSlice l s 0 [] (by simp) (by omega)
  simpa [hs] using this

/-- `clientShare` from its two parts. -/
theorem clientShare_eq {g : Tls.Spec.NamedGroup} {d seed e : ByteArray}
    (he : Tls.Spec.ecdhePublic g.parts.ecdhe d = some e) :
    Tls.Spec.clientShare g ⟨d, seed⟩ = match g.parts.mlkem with
      | none => some e
      | some P => (Tls.Spec.mlkemKeyGen P seed).bind fun x =>
          some (Tls.Spec.orderParts g.parts.mlkemFirst e x.1) := by
  unfold Tls.Spec.clientShare
  simp only [he]
  cases g.parts.mlkem <;> rfl

theorem generate_spec {inst : provider.Provider P H K E D} {p : P} (law : GenLaw inst p)
    (g : group.NamedGroup) (out : Array Std.U8 1665#usize) :
    group.KeyShare.generate inst p g out ⦃ x => match x.1 with
      | .Ok (sh, n) => n.val ≤ 1665 ∧ sh.group = g ∧
          ∃ key, Generated inst sh (specGroup g, key) (bs (x.2.val.take n.val))
      | .Err e => e = .Provider ∧ ProviderFails inst p ⦄ := by
  unfold group.KeyShare.generate
  obtain ⟨parts, hparts, hp, -, -⟩ := TlsClient.ChecksP.ok_of_spec (parts_spec g)
  rw [hparts]; simp only [bind_ok]
  step as ⟨elen, helen⟩
  have hel : elen.val ≤ 97 := by rw [helen]; cases parts.ecdh <;> decide
  step as ⟨s, back, hs, hsl, hback⟩
  step with self_spec (law.ecdh parts.ecdh s (by omega)) as ⟨r, s1, hs1, hr, hcall⟩
  cases r with
  | Err e =>
    simp only [core.result.Result.map_err,
      group.KeyShare.generate.closure.Insts.CoreOpsFunctionFnOnceTupleProviderErrorError.call_once]
    question
    first
      | exact ⟨rfl, Or.inr (Or.inl ⟨_, _, _, _, hcall⟩)⟩
      | exact ⟨trivial, Or.inr (Or.inl ⟨_, _, _, _, hcall⟩)⟩
      | exact Or.inr (Or.inl ⟨_, _, _, _, hcall⟩)
  | Ok k =>
  obtain ⟨d, hd, hpub⟩ := hr
  simp only [core.result.Result.map_err, bind_ok]
  question
  have hpe : (specGroup g).parts.ecdhe = specEcdh parts.ecdh := by rw [hp]
  have hpm : (specGroup g).parts.mlkem = parts.mlkem.map specKem := by rw [hp]
  have hpf : (specGroup g).parts.mlkemFirst = parts.mlkem_first := by rw [hp]
  have hl1 : (back s1).val.take elen.val = s1.val := by
    rw [hback]; exact front_take (by simp only [Slice.length] at hs1 hsl ⊢; omega) (by simp; omega)
  have hsz : s1.val.length = elen.val := by simp only [Slice.length] at hs1 hsl ⊢; omega
  have hgt : 1 ≤ elen.val := by rw [helen]; cases parts.ecdh <;> decide
  cases hm : parts.mlkem with
  | none =>
    dsimp only
    step as ⟨s2, back1, hs2, hs2l, hback1⟩
    step as ⟨s3, hs3⟩
    have hs3' : s3.val = s1.val := by rw [hs3]; simpa [List.slice] using hl1
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s2 s3
      (by simp only [Slice.length] at hs2l ⊢; rw [hs3']; omega) as ⟨s4, hs4⟩
    have hout : (back1 s4).val.take elen.val = s1.val := by
      rw [hback1, hs4, hs3']; exact front_take hsz (by simp; omega)
    refine ⟨by omega, ⟨d, ByteArray.empty⟩, ⟨rfl, ⟨?_, ?_⟩⟩, ?_, ?_⟩
    · intro p' hp'; rw [hparts] at hp'; obtain rfl : parts = p' := (by simpa using hp'); exact hd
    · intro p' hp'; rw [hparts] at hp'; obtain rfl : parts = p' := (by simpa using hp'); rw [hm]; trivial
    · rw [clientShare_eq (by rw [hpe]; exact hpub), hpm, hm, hout]; rfl
    · rw [hout]; simp; omega
  | some m =>
    dsimp only
    step as ⟨klen, hklen⟩
    have hkl : klen.val ≤ 1568 := by rw [hklen]; cases m <;> decide
    step as ⟨s2, back1, hs2, hs2l, hback1⟩
    step with self_spec (law.kem m s2 (by omega)) as ⟨r2, s3, hs3, hr2, hcall2⟩
    cases r2 with
    | Err e =>
      simp only [core.result.Result.map_err,
        group.KeyShare.generate.closure_1.Insts.CoreOpsFunctionFnOnceTupleProviderErrorError.call_once]
      question
      first
        | exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨_, _, _, _, hcall2⟩))⟩
        | exact ⟨trivial, Or.inr (Or.inr (Or.inl ⟨_, _, _, _, hcall2⟩))⟩
        | exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, hcall2⟩))
    | Ok k2 =>
    obtain ⟨seed, dk, hk2, hgen⟩ := hr2
    simp only [core.result.Result.map_err, bind_ok]
    question
    have hl2 : (back1 s3).val.take klen.val = s3.val := by
      rw [hback1]; exact front_take (by simp only [Slice.length] at hs3 hs2l ⊢; omega)
        (by rw [(Array.repeat 1568#usize 0#u8).property]; exact hkl)
    have hsz3 : s3.val.length = klen.val := by simp only [Slice.length] at hs3 hs2l ⊢; omega
    step as ⟨s4, hs4⟩
    have hs4' : s4.val = s1.val := by rw [hs4]; simpa [List.slice] using hl1
    step as ⟨s5, hs5⟩
    have hs5' : s5.val = s3.val := by rw [hs5]; simpa [List.slice] using hl2
    have hmax : elen.val + klen.val ≤ 1665 := by
      rw [helen, hklen]; cases parts.ecdh <;> cases m <;> decide
    simp only [Array.to_slice_mut, lift, bind_ok, uncurry_apply_pair]
    have hol : (Array.to_slice out).length = 1665 := by simp
    step with compose_parts_spec parts.mlkem_first s4 s5 (Array.to_slice out) (by
      rw [hol]; simp only [Slice.length, hs4', hs5', hsz, hsz3]; exact hmax)
      as ⟨n, s7, hn, hs7, hcomp⟩
    rw [hol] at hs7
    simp only [Slice.length, hs4', hs5', hsz, hsz3] at hn hcomp
    have hback2 : (Array.from_slice out s7).val = s7.val := by
      apply Array.from_slice_val
      simp only [Slice.length] at hs7
      rw [hs7]; simp
    refine ⟨by omega, ⟨d, seed⟩, ⟨rfl, ⟨?_, ?_⟩⟩, ?_, ?_⟩
    · intro p' hp'; rw [hparts] at hp'; obtain rfl : parts = p' := (by simpa using hp'); exact hd
    · intro p' hp'; rw [hparts] at hp'; obtain rfl : parts = p' := (by simpa using hp'); rw [hm]; exact hk2
    · rw [clientShare_eq (by rw [hpe]; exact hpub), hpm, hm, hpf, hn, hback2, hcomp]
      simp only [Option.map_some, hgen, Option.bind_some]
    · rw [hback2]
      simp only [bs_size, List.length_take]
      simp only [Slice.length] at hs7
      omega

/-- Every length that `Publics` holds is within its octets. -/
def LensOk (publics : handshake.Publics) : Prop := ∀ j, j < 3 → (publics.lens.val[j]!).val ≤ 1665

/-- The public values that `Publics` holds, in order. -/
def PubsAt (publics : handshake.Publics) (pubs : List ByteArray) : Prop :=
  LensOk publics ∧ pubs.length ≤ 3 ∧ ∀ j (h : j < pubs.length), (publics.lens.val[j]!).val ≤ 1665 ∧
    pubs[j] = bs ((publics.bytes.val[j]!).val.take (publics.lens.val[j]!).val)

/-- A private key's public value, as the client sends it. -/
def PubOf (gk : Tls.Spec.NamedGroup × Tls.Spec.ClientKey) (pub : ByteArray) : Prop :=
  Tls.Spec.clientShare gk.1 gk.2 = some pub ∧ 1 ≤ pub.size

/-- After `i` groups: a share for each, with its public value. -/
def Gen (inst : provider.Provider P H K E D) (groups : List group.NamedGroup) (i : Nat)
    (publics : handshake.Publics) (shares : Array (Option (group.KeyShare P H K E D)) 3#usize) :
    Prop :=
  ∃ (l : List (group.KeyShare P H K E D)) (keys : List (Tls.Spec.NamedGroup × Tls.Spec.ClientKey))
    (pubs : List ByteArray), l.length = i ∧
    shares.val = l.map some ++ List.replicate (3 - i) none ∧ List.Forall₂ (KeptShare inst) l keys ∧
    List.Forall₂ PubOf keys pubs ∧ PubsAt publics pubs ∧
    keys.map (·.1) = (groups.take i).map specGroup

theorem pubs_snoc {publics : handshake.Publics} {pubs : List ByteArray} (h : PubsAt publics pubs)
    {i : Std.Usize} (hi : i.val = pubs.length) (h3 : i.val < 3) (a : Array Std.U8 1665#usize)
    (n : Std.Usize) (hn : n.val ≤ 1665) :
    PubsAt { bytes := publics.bytes.set i a, lens := publics.lens.set i n }
      (pubs ++ [bs (a.val.take n.val)]) := by
  have hb := publics.bytes.property
  have hl := publics.lens.property
  have h3' : (3#usize).val = 3 := by simp
  have e1 : ∀ {α : Type} [Inhabited α] (l : List α) (x : α) (j : Nat), i.val ≠ j →
      (l.set i.val x)[j]! = l[j]! := by
    intro α _ l x j hj; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne hj]
  have e2 : ∀ {α : Type} [Inhabited α] (l : List α) (x : α), i.val < l.length →
      (l.set i.val x)[i.val]! = x := by
    intro α _ l x hl; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl]
  refine ⟨fun j hj => ?_, by simp; omega, fun j hj => ?_⟩
  · simp only [Array.set_val_eq]
    by_cases hji : i.val = j
    · rw [← hji, e2 _ _ (by omega)]; exact hn
    · rw [e1 _ _ _ hji]; exact h.1 j hj
  simp only [List.length_append, List.length_cons, List.length_nil] at hj
  simp only [Array.set_val_eq]
  by_cases hji : j < pubs.length
  · obtain ⟨q1, q2⟩ := h.2.2 j hji
    rw [List.getElem_append_left hji]
    rw [e1 _ _ _ (by omega), e1 _ _ _ (by omega)]; exact ⟨q1, q2⟩
  · obtain rfl : j = pubs.length := by omega
    have e3 : ∀ {α : Type} [Inhabited α] (l : List α) (x : α), i.val < l.length →
        (l.set i.val x)[pubs.length]! = x := by
      intro α _ l x hl; rw [← hi]; exact e2 l x hl
    rw [e3 _ _ (by omega), e3 _ _ (by omega)]
    exact ⟨hn, by simp⟩

theorem gen_snoc {inst : provider.Provider P H K E D} {groups : List group.NamedGroup}
    {i : Std.Usize} {publics : handshake.Publics}
    {shares shares' : Array (Option (group.KeyShare P H K E D)) 3#usize}
    (h : Gen inst groups i.val publics shares) (h3 : i.val < 3) (hg : i.val < groups.length)
    {sh : group.KeyShare P H K E D} {key : Tls.Spec.ClientKey} {a : Array Std.U8 1665#usize}
    {n : Std.Usize} (hn : n.val ≤ 1665)
    (hk : Generated inst sh (specGroup groups[i.val], key) (bs (a.val.take n.val)))
    (hs : shares'.val = shares.val.set i.val (some sh)) :
    Gen inst groups (i.val + 1) { bytes := publics.bytes.set i a, lens := publics.lens.set i n }
      shares' := by
  obtain ⟨l, keys, pubs, hl, hsh, hf, hp, hpubs, hgr⟩ := h
  obtain ⟨h1, h2, h4⟩ := hk
  have hlk := hf.length_eq
  have hlp := hp.length_eq
  refine ⟨l ++ [sh], keys ++ [(specGroup groups[i.val], key)], pubs ++ [bs (a.val.take n.val)],
    by simp [hl], ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs, hsh, show 3 - i.val = (3 - (i.val + 1)) + 1 by omega, List.replicate_succ]
    have e := List.set_append_right (s := l.map some) (t := none :: List.replicate (3 - (i.val + 1)) none)
      i.val (some sh) (by simp [hl])
    rw [e]; simp [hl]
  · exact List.rel_append hf (.cons h1 .nil)
  · exact List.rel_append hp (.cons ⟨h2, h4⟩ .nil)
  · exact pubs_snoc hpubs (by omega) h3 a n hn
  · rw [List.map_append, hgr, List.take_succ_eq_append_getElem hg, List.map_append]; rfl

theorem generate_shares_spec {inst : provider.Provider P H K E D} {p : P} (law : GenLaw inst p)
    (groups : Array group.NamedGroup 3#usize) (n : Std.Usize) (hn : n.val ≤ 3)
    (publics : handshake.Publics) (hlens : LensOk publics) :
    handshake.generate_shares inst p groups n publics ⦃ x => match x.1 with
      | .Ok shares => Gen inst groups.val n.val x.2 shares
      | .Err e => e = .Provider ∧ ProviderFails inst p ⦄ := by
  unfold handshake.generate_shares handshake.generate_shares_loop
  apply WP.spec_bind (Pₘ := fun x : handshake.Publics × _ × Option error.Error => match x.2.2 with
    | none => Gen inst groups.val n.val x.1 x.2.1
    | some e => e = .Provider ∧ ProviderFails inst p)
  · apply loop.spec_decr_nat
      (fun x : handshake.Publics × _ × Option error.Error × Std.Usize => n.val - x.2.2.2.val)
      (fun x => x.2.2.2.val ≤ n.val ∧ match x.2.2.1 with
        | none => Gen inst groups.val x.2.2.2.val x.1 x.2.1
        | some e => e = .Provider ∧ ProviderFails inst p)
    · rintro ⟨pu, sh, failed, i⟩ ⟨hi, hinv⟩
      dsimp only at hi hinv ⊢
      unfold handshake.generate_shares_loop.body
      cases failed with
      | some e => simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ite_false, WP.spec_ok]; exact hinv
      | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ite_true]
      by_cases hlt : i < n
      swap
      · rw [ite_of_neg hlt]
        have : i.val = n.val := by scalar_tac
        rw [this] at hinv; rw [WP.spec_ok]; exact hinv
      rw [ite_of_pos hlt]
      have hlt' : i.val < n.val := by scalar_tac
      step as ⟨ng, hng⟩
      step as ⟨a, back, ha, hback⟩
      step with generate_spec law ng a as ⟨r, a1, hr⟩
      have h3 : i.val < 3 := by omega
      have hgl : i.val < groups.val.length := by rw [groups.property]; simpa using h3
      cases r with
      | Err e =>
        simp only [bind_ok, uncurry_apply_pair]
        step as ⟨i1, hi1⟩
        obtain ⟨hr1, hr2⟩ := hr
        first
          | exact ⟨by omega, hr1, hr2, by omega⟩
          | exact ⟨by omega, ⟨hr1, hr2⟩, by omega⟩
      | Ok p1 =>
        obtain ⟨share, len⟩ := p1
        obtain ⟨hlen, -, key, hgen⟩ := hr
        simp only [bind_ok, uncurry_apply_pair]
        rw [(massert_ok _).mpr (show i < 3#usize from by scalar_tac)]
        simp only [bind_ok]
        step as ⟨x, hx1, hback1⟩
        obtain ⟨o, back1⟩ := x
        dsimp only at hx1 hback1
        simp only [uncurry_apply_pair]
        step as ⟨a3, ha3⟩
        step as ⟨a4, ha4⟩
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hi1, hback, ha4]
        refine gen_snoc hinv h3 hgl hlen (by rw [← hng]; exact hgen) ?_
        rw [ha3, hback1]; simp
    · refine ⟨by simp, [], [], [], rfl, ?_, .nil, .nil, ⟨hlens, by simp, ?_⟩, rfl⟩
      · simp [Array.make]
      · intro j hj; simp at hj
  · rintro ⟨pu, sh, failed⟩ h
    cases failed <;> (simp only [uncurry_apply_pair, WP.spec_ok]; exact h)

end TlsClient.SessionP
