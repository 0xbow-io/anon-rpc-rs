import TlsClient.Proofs.Protect
import TlsClient.Proofs.Schedule
import Tls.Spec.KeyShare

/-!
# Key agreement (RFC 9846 sections 4.3.8.2 and 7.4.2, RFC 10024)

`KeyShare::agree` against `Tls.Spec.clientSharedSecret`, for any provider whose ECDH and ML-KEM
secrets compute the specification's functions.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.AgreeP

open TlsClient.CodecP TlsClient.RecordP TlsClient.MessageP TlsClient.ProtectP

/-! ## The groups -/

def specGroup : group.NamedGroup → Tls.Spec.NamedGroup
  | .Secp256r1 => .secp256r1
  | .Secp384r1 => .secp384r1
  | .X25519 => .x25519
  | .X25519MlKem768 => .x25519MLKEM768
  | .SecP256r1MlKem768 => .secp256r1MLKEM768
  | .SecP384r1MlKem1024 => .secp384r1MLKEM1024

def specEcdh : group.Ecdh → Tls.Spec.Ecdhe
  | .X25519 => .x25519
  | .P256 => .curve Ecc.Spec.P256.curve
  | .P384 => .curve Ecc.Spec.P384.curve

def specKem : group.MlKem → XwingMlkem.Spec.MlKem.ParamSet
  | .MlKem768 => XwingMlkem.Spec.MlKem.MLKEM768
  | .MlKem1024 => XwingMlkem.Spec.MlKem.MLKEM1024

/-- An ECDHE component's public value and shared secret lengths. -/
def shareLen : group.Ecdh → Nat
  | .X25519 => 32 | .P256 => 65 | .P384 => 97
def secretLen : group.Ecdh → Nat
  | .X25519 => 32 | .P256 => 32 | .P384 => 48
def ctLen : Option group.MlKem → Nat
  | none => 0 | some .MlKem768 => 1088 | some .MlKem1024 => 1568

theorem shareLen_eq (e : group.Ecdh) : (specEcdh e).shareLength = shareLen e := by
  cases e <;> rfl

@[step]
theorem share_len_spec (e : group.Ecdh) : group.Ecdh.share_len e ⦃ n => n.val = shareLen e ⦄ := by
  cases e <;> simp [group.Ecdh.share_len, shareLen]

@[step]
theorem secret_len_spec (e : group.Ecdh) : group.Ecdh.secret_len e ⦃ n => n.val = secretLen e ⦄ := by
  cases e <;> simp [group.Ecdh.secret_len, secretLen]

/-- A group's parts are the specification's. -/
@[step]
theorem parts_spec (g : group.NamedGroup) : group.NamedGroup.parts g ⦃ p =>
    (specGroup g).parts = ⟨specEcdh p.ecdh, p.mlkem.map specKem, p.mlkem_first⟩ ∧
      Tls.Spec.serverShareLength (specGroup g) = shareLen p.ecdh + ctLen p.mlkem ∧
      group.NamedGroup.server_share_len g ⦃ n => n.val = shareLen p.ecdh + ctLen p.mlkem ⦄ ⦄ := by
  cases g <;> simp only [group.NamedGroup.parts, WP.spec_ok] <;>
    refine ⟨rfl, rfl, ?_⟩ <;>
    simp [group.NamedGroup.server_share_len, group.NamedGroup.parts, group.Ecdh.share_len,
      group.MlKem.ct_len, shareLen, ctLen] <;> step as ⟨n, hn⟩ <;> simpa using hn

def isX : group.Ecdh → Bool
  | .X25519 => true | _ => false

theorem ecdh_eq_spec (e : group.Ecdh) :
    group.Ecdh.Insts.CoreCmpPartialEqEcdh.eq e .X25519 = ok (isX e) := by
  cases e <;> simp [group.Ecdh.Insts.CoreCmpPartialEqEcdh.eq, isX, group.Ecdh.read_discriminant]

theorem ecdh_ne_spec (e : group.Ecdh) :
    core.cmp.PartialEq.ne.trait_default group.Ecdh.Insts.CoreCmpPartialEqEcdh e .X25519 =
      ok (!isX e) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, ecdh_eq_spec]

/-! ## The two parts of a hybrid -/

/-- `split_parts` is `splitParts`. -/
theorem split_parts_spec (first : Bool) (elen : Std.Usize) (value : Slice Std.U8)
    (h : elen.val ≤ value.length) :
    group.split_parts first elen value ⦃ x => x.1.length = elen.val ∧
      x.2.length = value.length - elen.val ∧
      Tls.Spec.splitParts first elen.val (bs value.val) = (bs x.1.val, bs x.2.val) ⦄ := by
  have hex : ∀ (l : List Std.U8) (a b : Nat), (bs l).extract a b = bs (l.slice a b) := by
    intro l a b
    apply ByteArray.ext
    simp [bs, List.slice, List.map_take, List.map_drop]
  have hs : (bs value.val).size = value.length := by simp [Slice.length]
  have hL : value.len.val = value.length := by simp [Slice.length]
  unfold group.split_parts
  show (do
    massert (Slice.len value >= elen)
    if first = true then do
      let i2 ← Slice.len value - elen
      let (k, e) ← core.slice.Slice.split_at value i2
      ok (e, k)
    else core.slice.Slice.split_at value elen) ⦃ _ ⦄
  rw [(massert_ok _).mpr (show Slice.len value >= elen from by scalar_tac)]
  simp only [bind_ok]
  cases first with
  | true =>
    simp only [if_true, Tls.Spec.splitParts]
    step as ⟨i, hi⟩
    step as ⟨a, b, ha, hb, hal, hbl⟩
    refine ⟨by omega, by omega, ?_⟩
    rw [hs, hex, hex, hal, hbl, show value.length - elen.val = i.val from by omega]
    simp only [List.slice, List.drop_zero, Nat.sub_zero]
    rw [List.take_of_length_le (show (value.val.drop i.val).length ≤ _ from by
      simp only [List.length_drop, Slice.length]; omega)]
    exact ⟨rfl, trivial⟩
  | false =>
    simp only [Tls.Spec.splitParts, Bool.false_eq_true, if_false]
    apply WP.spec_mono (core.slice.Slice.split_at.spec value elen h)
    rintro ⟨a, b⟩ ⟨ha, hb, hal, hbl⟩
    refine ⟨ha, hb, ?_⟩
    rw [hs, hex, hex]
    simp only [hal, hbl, List.slice, List.drop_zero, Nat.sub_zero]
    rw [List.take_of_length_le (show (value.val.drop elen.val).length ≤ _ from by
      simp only [List.length_drop, Slice.length]; omega)]

/-- `compose_parts` is `orderParts`, in the front of the output. -/
theorem compose_parts_spec (first : Bool) (e k out : Slice Std.U8)
    (h : e.length + k.length ≤ out.length) :
    group.compose_parts first e k out ⦃ x => x.1.val = e.length + k.length ∧
      x.2.length = out.length ∧
      bs (x.2.val.take (e.length + k.length)) = Tls.Spec.orderParts first (bs e.val) (bs k.val) ⦄ := by
  unfold group.compose_parts
  have hE : e.len.val = e.length := by simp [Slice.length]
  have hK : k.len.val = k.length := by simp [Slice.length]
  have hO : out.len.val = out.length := by simp [Slice.length]
  step as ⟨n, hn⟩
  rw [hE, hK] at hn
  rw [(massert_ok _).mpr (show Slice.len out >= n from by scalar_tac)]
  simp only [bind_ok]
  have key : ∀ (a b : Slice Std.U8), a.length + b.length = n.val →
      (do
        let (s, index_mut_back) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) out
            { «end» := Slice.len a }
        let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s a
        let out1 := index_mut_back s1
        let (s2, index_mut_back1) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out1
            { start := Slice.len a, «end» := n }
        let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 b
        ok (n, index_mut_back1 s3)) ⦃ x => x.1.val = n.val ∧ x.2.length = out.length ∧
          x.2.val.take n.val = a.val ++ b.val ⦄ := by
    intro a b hab
    have hA : a.len.val = a.length := by simp [Slice.length]
    step as ⟨s, back, hs, hsl, hback⟩
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s a
      (by omega) as ⟨s1, hs1⟩
    have hb1 : (back s1).val = a.val ++ out.val.drop a.length := by
      rw [hback, hs1]; simp only [List.setSlice!, List.take_zero, List.nil_append, Slice.length]
      rw [Nat.min_eq_left (by simp only [Slice.length] at h hab hn ⊢; omega), List.take_of_length_le (le_refl _)]
      simp
    have hbl : (back s1).length = out.length := by
      simp only [Slice.length, hb1, List.length_append, List.length_drop] at h hab hn ⊢; omega
    step as ⟨s2, back2, hs2, hs2l, hback2⟩
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s2 b
      (by omega) as ⟨s3, hs3⟩
    have hb2 : (back2 s3).val = (back s1).val.setSlice! a.length b.val := by
      rw [hback2, Slice.setSlice!_val, hs3, hA]
    refine ⟨by simp only [Slice.length, hb2, length_setSlice]; exact hbl, ?_⟩
    rw [hb2, ← hab]
    exact take_setSlice _ _ _ _ (by rw [hb1]; exact List.take_left' rfl)
      (by have := hbl; simp only [Slice.length] at this hab h hn ⊢; omega)
  cases first <;> simp only [if_true, Bool.false_eq_true, if_false, bind_ok, uncurry_apply_pair]
  · apply WP.spec_mono (key e k (by omega))
    rintro x ⟨h1, h2, h3⟩
    exact ⟨by omega, h2, by rw [← hn, h3, bs_append]; rfl⟩
  · apply WP.spec_mono (key k e (by omega))
    rintro x ⟨h1, h2, h3⟩
    exact ⟨by omega, h2, by rw [← hn, h3, bs_append]; rfl⟩

/-! ## What a provider's secrets compute -/

/-- An ECDH secret `k` computes the shared secret of the private key `d` (RFC 9846 section 7.4.2).
X25519's output is the raw one: `KeyShare::agree` makes the all-zero check, so a provider may
leave it or refuse the value itself. A secp peer value is in the uncompressed form, which
`KeyShare::agree` checks. -/
structure EcdhRep {E : Type} (I : provider.EcdhSecret E) (e : group.Ecdh) (d : ByteArray) (k : E) :
    Prop where
  agrees : ∀ peer out : Slice Std.U8, peer.length = shareLen e →
    (isX e = false → peer.val[0]! = 4#u8) → out.length = secretLen e →
    I.agree k peer out ⦃ x => x.2.length = out.length ∧ match x.1 with
      | .Ok n => n.val = secretLen e ∧
          if isX e then bs x.2.val =
            Tls.Spec.ofList (Ecc.Spec.X25519.x25519 d.toList (bs peer.val).toList)
          else Tls.Spec.ecdheShared (specEcdh e) d (bs peer.val) = .ok (bs x.2.val)
      | .Err _ => Tls.Spec.ecdheShared (specEcdh e) d (bs peer.val) = .error .illegalParameter ⦄

/-- A decapsulation key `k` computes FIPS 203's `ML-KEM.Decaps` under the key `seed` generates. -/
structure KemRep {D : Type} (I : provider.KemSecret D) (m : group.MlKem) (seed : ByteArray)
    (k : D) : Prop where
  keygen : ∃ ek dk, Tls.Spec.mlkemKeyGen (specKem m) seed = some (ek, dk) ∧
    ∀ ct out, ct.length = ctLen (some m) → I.decapsulate k ct out ⦃ x => match x.1 with
      | .Ok _ => ∃ z, XwingMlkem.Spec.MlKem.Decaps (specKem m) dk.toList (bs ct.val).toList =
          some z ∧ Tls.Spec.ofList z = bs x.2.val
      | .Err _ => XwingMlkem.Spec.MlKem.Decaps (specKem m) dk.toList (bs ct.val).toList = none ⦄

/-- The key share holds the specification's private `key` for its group. -/
structure ShareRep {P H K E D : Type} (inst : provider.Provider P H K E D) (key : Tls.Spec.ClientKey)
    (sh : group.KeyShare P H K E D) : Prop where
  ecdh : ∀ p, group.NamedGroup.parts sh.group = ok p →
    EcdhRep inst.EcdhSecretInst p.ecdh key.ecdh sh.ecdh
  kem : ∀ p, group.NamedGroup.parts sh.group = ok p → match p.mlkem, sh.kem with
    | none, none => True
    | some m, some k => KemRep inst.KemSecretInst m key.mlkemSeed k
    | _, _ => False

/-! ## The agreement -/

theorem bs_head (l : List Std.U8) (h : 0 < l.length) : (bs l)[0]! = w8 l[0] := by
  cases l with
  | nil => simp at h
  | cons x l => rfl

theorem not_point {C : Ecc.Spec.Curve} {d b : ByteArray} (h : b.size ≠ 2 * C.fieldLen + 1 ∨ b[0]! ≠ 4) :
    Tls.Spec.ecdheShared (.curve C) d b = .error .illegalParameter := by
  have : Tls.Spec.decodeEcPoint C b = none := by
    unfold Tls.Spec.decodeEcPoint
    rw [ite_of_pos h]; rfl
  unfold Tls.Spec.ecdheShared
  simp only [this]; rfl

/-- `clientSharedSecret` as a chain of refusals. -/
theorem shared_eq (g : Tls.Spec.NamedGroup) (key : Tls.Spec.ClientKey) (share : ByteArray) :
    Tls.Spec.clientSharedSecret g key share = match g.parts.mlkem with
      | none => Tls.Spec.ecdheShared g.parts.ecdhe key.ecdh share
      | some P =>
        if share.size ≠ Tls.Spec.serverShareLength g then .error .illegalParameter
        else (Tls.Spec.ecdheShared g.parts.ecdhe key.ecdh
            (Tls.Spec.splitParts g.parts.mlkemFirst g.parts.ecdhe.shareLength share).1).bind fun ssE =>
          match Tls.Spec.mlkemKeyGen P key.mlkemSeed with
          | none => .error .internalError
          | some (_, dk) =>
            match XwingMlkem.Spec.MlKem.Decaps P dk.toList
                (Tls.Spec.splitParts g.parts.mlkemFirst g.parts.ecdhe.shareLength share).2.toList with
            | none => .error .internalError
            | some ssK => .ok (Tls.Spec.orderParts g.parts.mlkemFirst ssE (Tls.Spec.ofList ssK)) := by
  unfold Tls.Spec.clientSharedSecret
  cases h : g.parts.mlkem with
  | none => simp only [h]
  | some P =>
    simp only [h]
    split
    · rfl
    · show Except.bind _ _ = Except.bind _ _
      congr 1
      funext ssE
      cases Tls.Spec.mlkemKeyGen P key.mlkemSeed with
      | none => rfl
      | some x =>
        obtain ⟨_, dk⟩ := x
        dsimp only
        cases XwingMlkem.Spec.MlKem.Decaps P dk.toList
          (Tls.Spec.splitParts g.parts.mlkemFirst g.parts.ecdhe.shareLength share).2.toList <;> rfl

theorem illegal_spec (r : error.Reason) :
    error.Error.illegal r ⦃ e => errAlert e = some .illegalParameter ⦄ := by
  simp [error.Error.illegal, errAlert, specAlert]

theorem allZero_bs (l : List Std.U8) (n : Nat) (h : l.length = n) :
    Tls.Spec.allZero (bs l) = decide (l = List.replicate n 0#u8) := by
  subst h
  have hz : ∀ x : Std.U8, w8 x = 0 ↔ x = 0#u8 := fun x =>
    ⟨fun h => w8_inj _ _ h, fun h => by subst h; rfl⟩
  have : ∀ l : List Std.U8, ((l.map w8).all (· == 0)) = decide (l = List.replicate l.length 0#u8) := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.all_cons, ih, List.length_cons, List.replicate_succ,
        List.cons.injEq, Bool.decide_and]
      congr 1
      rw [Bool.eq_iff_iff]
      simp [hz]
  rw [← this]
  simp [Tls.Spec.allZero, bs]

/-- The raw and the checked X25519 secret. -/
theorem x25519_shared (d peer z : ByteArray) (hp : peer.size = 32)
    (hz : z = Tls.Spec.ofList (Ecc.Spec.X25519.x25519 d.toList peer.toList)) :
    Tls.Spec.ecdheShared .x25519 d peer =
      if Tls.Spec.allZero z then .error .illegalParameter else .ok z := by
  subst hz
  unfold Tls.Spec.ecdheShared
  simp only [hp, ne_eq, not_true_eq_false, if_false]
  split <;> rfl

/-- What follows the ECDHE secret `ssE` in `clientSharedSecret`: nothing, or the ML-KEM part. -/
def rest (m : Option group.MlKem) (first : Bool) (seed ct ssE : ByteArray) :
    Except Tls.Spec.AlertDescription ByteArray :=
  match m with
  | none => .ok ssE
  | some m => match Tls.Spec.mlkemKeyGen (specKem m) seed with
    | none => .error .internalError
    | some (_, dk) => match XwingMlkem.Spec.MlKem.Decaps (specKem m) dk.toList ct.toList with
      | none => .error .internalError
      | some ssK => .ok (Tls.Spec.orderParts first ssE (Tls.Spec.ofList ssK))

theorem split_whole (first : Bool) (b : ByteArray) (n : Nat) (h : b.size = n) :
    (Tls.Spec.splitParts first n b).1 = b := by
  subst h
  cases first <;> simp [Tls.Spec.splitParts]

/-- The spec, on the ECDHE part that `split_parts` returns. -/
theorem shared_split (g : Tls.Spec.NamedGroup) (p : group.Parts) (key : Tls.Spec.ClientKey)
    (share ep ct : ByteArray)
    (hparts : g.parts = ⟨specEcdh p.ecdh, p.mlkem.map specKem, p.mlkem_first⟩)
    (hl : Tls.Spec.serverShareLength g = shareLen p.ecdh + ctLen p.mlkem)
    (hsz : share.size = shareLen p.ecdh + ctLen p.mlkem)
    (hsp : Tls.Spec.splitParts p.mlkem_first (shareLen p.ecdh) share = (ep, ct)) :
    Tls.Spec.clientSharedSecret g key share =
      (Tls.Spec.ecdheShared (specEcdh p.ecdh) key.ecdh ep).bind
        (rest p.mlkem p.mlkem_first key.mlkemSeed ct) := by
  rw [shared_eq, hparts, hl]
  obtain ⟨e, m, f⟩ := p
  cases m with
  | none =>
    have hep : ep = share := by
      have := split_whole f share (shareLen e) (by simpa [ctLen] using hsz)
      rw [hsp] at this; exact this
    subst hep
    simp only [Option.map_none]
    cases Tls.Spec.ecdheShared (specEcdh e) key.ecdh ep <;> rfl
  | some m =>
    simp only [Option.map_some, shareLen_eq]
    rw [ite_of_neg (by simpa using hsz), hsp]
    rfl

/-- `KeyShare::agree`: `clientSharedSecret` of the server's `key_exchange`, with its alert on a
refusal. -/
theorem agree_spec {P H K E D : Type} {inst : provider.Provider P H K E D}
    {key : Tls.Spec.ClientKey} {sh : group.KeyShare P H K E D} (hr : ShareRep inst key sh)
    (server : Slice Std.U8) (out : Array Std.U8 80#usize) :
    group.KeyShare.agree inst sh server out ⦃ x =>
      Agrees (fun (n : Std.Usize) (z : ByteArray) => n.val ≤ 80 ∧ bs (x.2.val.take n.val) = z) x.1
        (Tls.Spec.clientSharedSecret (specGroup sh.group) key (bs server.val)) ⦄ := by
  have hL : server.len.val = server.length := by simp [Slice.length]
  have hbsz : (bs server.val).size = server.length := by simp [Slice.length]
  unfold group.KeyShare.agree
  have h1 := parts_spec sh.group
  obtain ⟨p, hp⟩ : ∃ p, group.NamedGroup.parts sh.group = ok p := by
    cases sh.group <;> exact ⟨_, rfl⟩
  rw [hp, WP.spec_ok] at h1
  obtain ⟨hparts, hslen, hsl⟩ := h1
  have hE := hr.ecdh p hp
  have hK := hr.kem p hp
  simp only [hp, bind_ok]
  step with hsl as ⟨i1, hi1⟩
  rw [shared_eq, hslen, hparts]
  simp only [shareLen_eq]
  by_cases hlen : server.length = shareLen p.ecdh + ctLen p.mlkem
  swap
  · rw [ite_of_pos (show (Slice.len server != i1) = true from by
      simp only [bne_iff_ne, ne_eq]; intro hc; apply hlen; rw [← hL, hc, hi1])]
    step with illegal_spec as ⟨e, he⟩
    cases hm : p.mlkem with
    | none =>
      simp only [Option.map_none]
      rw [hm] at hlen; simp only [ctLen, Nat.add_zero] at hlen
      have : Tls.Spec.ecdheShared (specEcdh p.ecdh) key.ecdh (bs server.val) =
          .error .illegalParameter := by
        rw [← hbsz] at hlen
        cases hc : p.ecdh <;> rw [hc] at hlen
        · unfold specEcdh Tls.Spec.ecdheShared
          simp only [shareLen] at hlen
          simp only [ne_eq, hlen, not_false_eq_true, if_true]; rfl
        · exact not_point (Or.inl hlen)
        · exact not_point (Or.inl hlen)
      rw [this]; exact he
    | some m =>
      simp only [Option.map_some]
      rw [ite_of_pos (by rw [hbsz, ← hm]; exact hlen)]
      exact he
  rw [ite_of_neg (show ¬ (Slice.len server != i1) = true from by
    simp only [bne_iff_ne, ne_eq, not_not]; apply UScalar.val_eq_imp; omega)]
  step as ⟨elen, helen⟩
  step with split_parts_spec p.mlkem_first elen server (by omega) as ⟨ep, ct, hepl, hctl, hsp⟩
  rw [helen] at hsp hepl hctl
  have hbs : (bs server.val).size = shareLen p.ecdh + ctLen p.mlkem := by rw [hbsz, hlen]
  have hspec := shared_split (specGroup sh.group) p key (bs server.val) (bs ep.val) (bs ct.val)
    hparts hslen hbs hsp
  rw [shared_eq, hslen, hparts] at hspec
  simp only [shareLen_eq] at hspec
  rw [hspec]
  clear hspec
  simp only [ecdh_ne_spec, ecdh_eq_spec, bind_ok]
  obtain ⟨e, m, f⟩ := p
  simp only at *
  cases hx : isX e with
  | false =>
    simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]
    have hepos : 0 < ep.val.length := by
      have : ep.val.length = shareLen e := hepl
      rw [this]; cases e <;> simp [shareLen]
    step with Slice.index_usize_spec ep 0#usize (by simpa [Slice.length] using hepos) as ⟨b0, hb0⟩

    by_cases h4 : b0 = 4#u8
    swap
    · rw [ite_of_pos (show (b0 != 4#u8) = true from by simp [h4])]
      step with illegal_spec as ⟨er, her⟩
      have : Tls.Spec.ecdheShared (specEcdh e) key.ecdh (bs ep.val) = .error .illegalParameter := by
        have hne : (bs ep.val)[0]! ≠ 4 := by
          rw [bs_head ep.val hepos]
          intro hc
          exact h4 (hb0 ▸ w8_inj _ _ (hc.trans rfl))
        cases e <;> simp [isX] at hx
        · exact not_point (Or.inr hne)
        · exact not_point (Or.inr hne)
      rw [this]; exact her
    rw [ite_of_neg (show ¬ (b0 != 4#u8) = true from by simp [h4])]
    step as ⟨slen, hsn⟩
    have h48 : secretLen e ≤ 48 := by cases e <;> simp [secretLen]
    step with Array.index_mut_SliceIndexRangeToUsizeSlice (Array.repeat 48#usize 0#u8)
      { «end» := slen } (by simp [hsn, h48]) as ⟨s, back, hs, hsl2, hback⟩
    step with hE.agrees ep s hepl (by intro _; rw [getElem!_pos ep.val 0 hepos]; exact hb0 ▸ h4) (by rw [hsl2]; exact hsn) as ⟨r, s1, hs1, hag⟩
    have hs1l : s1.val.length = slen.val := by rw [← hsl2, ← hs1]
    have hbv : (back s1).val.take slen.val = s1.val := by
      rw [hback]
      have := take_setSlice (Array.repeat 48#usize 0#u8).val s1.val 0 [] rfl
        (by simp only [Array.repeat, List.length_replicate]; simp; try omega)
      simpa [hs1l] using this
    cases r with
    | Err pe =>
      simp only [core.result.Result.map_err,
        group.KeyShare.agree.closure.Insts.CoreOpsFunctionFnOnceTupleProviderErrorError.call_once,
        error.Error.illegal, bind_ok]
      question
      simp only at hag
      rw [hag]; rfl
    | Ok v =>
    simp only [core.result.Result.map_err_ok]
    question
    obtain ⟨hvn, hag⟩ := hag
    rw [(massert_ok _).mpr (show v = slen from by apply UScalar.val_eq_imp; omega)]
    simp only [bind_ok]
    simp only [hx, Bool.false_eq_true, if_false] at hag
    rw [hag]
    show _ ⦃ x => Agrees _ _ (rest m f key.mlkemSeed (bs ct.val) (bs s1.val)) ⦄
    cases m with
    | none =>
      cases hk : sh.kem with
      | some k => rw [hk] at hK; exact hK.elim
      | none =>
      dsimp only
      step with Array.index_mut_SliceIndexRangeToUsizeSlice out { «end» := slen } (by simp; omega)
        as ⟨o, bo, ho, hol, hbo⟩
      step as ⟨z, hz, hzl⟩
      have hz1 : z.val = s1.val := by rw [hz, ← hbv]; simp [List.slice]
      step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 o z
        (by rw [hol, hzl]) as ⟨o1, ho1⟩
      step as ⟨_, _⟩
      refine ⟨by omega, ?_⟩
      rw [hbo, ho1, hz1]
      have := take_setSlice out.val s1.val 0 [] rfl (by simp; omega)
      rw [Nat.zero_add, hs1l] at this
      rw [this]; rfl
    | some m =>
      cases hk : sh.kem with
      | none => rw [hk] at hK; exact hK.elim
      | some k =>
      rw [hk] at hK
      obtain ⟨ek, dk, hkg, hdec⟩ := hK.keygen
      dsimp only
      step with hdec ct (Array.repeat 32#usize 0#u8) (by rw [hctl, hlen]; omega) as ⟨rd, ssk, hd⟩
      cases rd with
      | Err pe =>
        simp only [core.result.Result.is_err, bind_ok, if_true]
        step as ⟨_, _⟩
        simp only [rest, hkg, hd]
        rfl
      | Ok u =>
      obtain ⟨w, hw, hwb⟩ := hd
      simp only [core.result.Result.is_err, bind_ok, Bool.false_eq_true, if_false]
      step as ⟨z, hz, hzl⟩
      have hz1 : z.val = s1.val := by rw [hz, ← hbv]; simp [List.slice]
      simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
      step with compose_parts_spec f z (Array.to_slice ssk) (Array.to_slice out)
        (by simp [hzl]; omega) as ⟨n, o1, hn, hol, ho⟩
      step as ⟨_, _⟩
      step as ⟨_, _⟩
      simp only [rest, hkg, hw]
      have hsl : (Array.to_slice ssk).length = 32 := by simp [Slice.length, Array.to_slice]
      have hov : (out.from_slice o1).val = o1.val := Array.from_slice_val out o1 (by
        show o1.length = _
        rw [hol]; simp [Slice.length, Array.to_slice])
      refine ⟨by omega, ?_⟩
      rw [hov, hn, ho, hz1, hwb]
      simp [Array.to_slice]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true]
    step as ⟨slen, hsn⟩
    have h48 : secretLen e ≤ 48 := by cases e <;> simp [secretLen]
    step with Array.index_mut_SliceIndexRangeToUsizeSlice (Array.repeat 48#usize 0#u8)
      { «end» := slen } (by simp [hsn, h48]) as ⟨s, back, hs, hsl2, hback⟩
    step with hE.agrees ep s hepl (by intro h; rw [hx] at h; cases h) (by rw [hsl2]; exact hsn) as ⟨r, s1, hs1, hag⟩
    have hs1l : s1.val.length = slen.val := by rw [← hsl2, ← hs1]
    have hbv : (back s1).val.take slen.val = s1.val := by
      rw [hback]
      have := take_setSlice (Array.repeat 48#usize 0#u8).val s1.val 0 [] rfl
        (by simp only [Array.repeat, List.length_replicate]; simp; try omega)
      simpa [hs1l] using this
    cases r with
    | Err pe =>
      simp only [core.result.Result.map_err,
        group.KeyShare.agree.closure.Insts.CoreOpsFunctionFnOnceTupleProviderErrorError.call_once,
        error.Error.illegal, bind_ok]
      question
      simp only at hag
      rw [hag]; rfl
    | Ok v =>
    simp only [core.result.Result.map_err_ok]
    question
    obtain ⟨hvn, hag⟩ := hag
    rw [(massert_ok _).mpr (show v = slen from by apply UScalar.val_eq_imp; omega)]
    simp only [bind_ok]
    simp only [hx, if_true] at hag
    have hex : e = .X25519 := by cases e <;> simp [isX] at hx ⊢
    step as ⟨z, hz, hzl⟩
    have hz1 : z.val = s1.val := by rw [hz, ← hbv]; simp [List.slice]
    simp only [lift, bind_ok]
    step with TlsClient.ScheduleP.ct_equal_spec as ⟨b2, hb2⟩
    have hsh := x25519_shared key.ecdh (bs ep.val) (bs s1.val)
      (by have : ep.val.length = shareLen e := hepl
          rw [bs_size, this, hex]; rfl) hag
    rw [show specEcdh e = .x25519 from by rw [hex]; rfl, hsh,
      allZero_bs s1.val 32 (by rw [hs1l, hsn, hex]; rfl)]
    have hzz : (Array.to_slice (Array.repeat 32#usize 0#u8)).val = List.replicate 32 0#u8 := by
      simp [Array.to_slice, Array.repeat]
    by_cases h0 : s1.val = List.replicate 32 0#u8
    · rw [ite_of_pos (show b2 = true from by rw [hb2, hz1, hzz]; exact decide_eq_true h0),
        ite_of_pos (show decide _ = true from decide_eq_true h0)]
      step with illegal_spec as ⟨er, her⟩
      exact her
    rw [ite_of_neg (show ¬ b2 = true from by rw [hb2, hz1, hzz]; exact fun hc => h0 (of_decide_eq_true hc)),
      ite_of_neg (show ¬ decide _ = true from fun hc => h0 (of_decide_eq_true hc))]
    show _ ⦃ x => Agrees _ _ (rest m f key.mlkemSeed (bs ct.val) (bs s1.val)) ⦄
    cases m with
    | none =>
      cases hk : sh.kem with
      | some k => rw [hk] at hK; exact hK.elim
      | none =>
      dsimp only
      step with Array.index_mut_SliceIndexRangeToUsizeSlice out { «end» := slen } (by simp; omega)
        as ⟨o, bo, ho, hol, hbo⟩
      step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 o z
        (by rw [hol, hzl]) as ⟨o1, ho1⟩
      step as ⟨_, _⟩
      refine ⟨by omega, ?_⟩
      rw [hbo, ho1, hz1]
      have := take_setSlice out.val s1.val 0 [] rfl (by simp; omega)
      rw [Nat.zero_add, hs1l] at this
      rw [this]; rfl
    | some m =>
      cases hk : sh.kem with
      | none => rw [hk] at hK; exact hK.elim
      | some k =>
      rw [hk] at hK
      obtain ⟨ek, dk, hkg, hdec⟩ := hK.keygen
      dsimp only
      step with hdec ct (Array.repeat 32#usize 0#u8) (by rw [hctl, hlen]; omega) as ⟨rd, ssk, hd⟩
      cases rd with
      | Err pe =>
        simp only [core.result.Result.is_err, bind_ok, if_true]
        step as ⟨_, _⟩
        simp only [rest, hkg, hd]
        rfl
      | Ok u =>
      obtain ⟨w, hw, hwb⟩ := hd
      simp only [core.result.Result.is_err, bind_ok, Bool.false_eq_true, if_false]
      simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
      step with compose_parts_spec f z (Array.to_slice ssk) (Array.to_slice out)
        (by simp [hzl]; omega) as ⟨n, o1, hn, hol, ho⟩
      step as ⟨_, _⟩
      step as ⟨_, _⟩
      simp only [rest, hkg, hw]
      have hsl : (Array.to_slice ssk).length = 32 := by simp [Slice.length, Array.to_slice]
      have hov : (out.from_slice o1).val = o1.val := Array.from_slice_val out o1 (by
        show o1.length = _
        rw [hol]; simp [Slice.length, Array.to_slice])
      refine ⟨by omega, ?_⟩
      rw [hov, hn, ho, hz1, hwb]
      simp [Array.to_slice]

end TlsClient.AgreeP
