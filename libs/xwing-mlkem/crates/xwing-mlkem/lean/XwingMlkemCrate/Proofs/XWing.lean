/-
X-Wing (`draft-connolly-cfrg-xwing-kem-11` §5) end to end. `DecapsulationKeyWith::from_seed` is
§5.2's key expansion and `encapsulation_key_bytes` is GenerateKeyPairDerand's encapsulation key,
`EncapsulationKeyWith::from_bytes` runs FIPS 203 §7.2's check that §4 requires,
`encapsulate_derand` is §5.4.1's EncapsulateDerand and `decapsulate` is §5.5's Decapsulate. The
X25519 implementation is a parameter, so each theorem assumes it computes RFC 7748's X25519
(`X25519Ok`), which `first_party_x25519_ok` proves of the x25519 crate's.
-/
import MlKemCrate.Proofs.MlKemApi
import XwingMlkemCrate.Proofs.Combiner
import XwingMlkemCrate.Proofs.Wipe
import X25519.Proofs.X25519Group

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem
open xwing_mlkem ml_kem
open MlKemCrate

namespace XwingMlkemCrate

/-- An X25519 implementation computes RFC 7748's `X25519(k, u)`, and its base form `X25519(k, 9)`
on §4's X25519_BASE. -/
def X25519Ok {D : Type} (X : xwing.X25519 D) : Prop :=
  (∀ k u : Std.Array Std.U8 32#usize, ∃ r : Std.Array Std.U8 32#usize, X.x25519 k u = ok r ∧
      specBytes r.val = Ecc.Spec.X25519.x25519 (specBytes k.val) (specBytes u.val)) ∧
  (∀ k : Std.Array Std.U8 32#usize, ∃ r : Std.Array Std.U8 32#usize, X.x25519_base k = ok r ∧
      specBytes r.val = Ecc.Spec.X25519.x25519 (specBytes k.val) XWing.X25519_BASE)

/-- The X-Wing types' X25519 is the x25519 crate's. -/
abbrev FirstParty := xwing.FirstPartyX25519.Insts.Xwing_mlkemXwingX25519

/-- The x25519 crate's `x25519` and `x25519_base` are RFC 7748's, which its proofs show
(`x25519.x25519_spec`, `x25519.x25519_base_rfc_spec`). -/
theorem first_party_x25519_ok : X25519Ok FirstParty :=
  ⟨fun k u => Sample.ok_of_spec (_root_.x25519.x25519_spec k u),
    fun k => Sample.ok_of_spec (_root_.x25519.x25519_base_rfc_spec k)⟩

theorem x25519_step {D : Type} {X : xwing.X25519 D} (hX : X25519Ok X)
    (k u : Std.Array Std.U8 32#usize) :
    X.x25519 k u ⦃ r =>
      specBytes r.val = Ecc.Spec.X25519.x25519 (specBytes k.val) (specBytes u.val) ⦄ := by
  obtain ⟨r, h1, h2⟩ := hX.1 k u
  simp only [h1, WP.spec_ok]; exact h2

theorem x25519_base_step {D : Type} {X : xwing.X25519 D} (hX : X25519Ok X)
    (k : Std.Array Std.U8 32#usize) :
    X.x25519_base k ⦃ r =>
      specBytes r.val = Ecc.Spec.X25519.x25519 (specBytes k.val) XWing.X25519_BASE ⦄ := by
  obtain ⟨r, h1, h2⟩ := hX.2 k
  simp only [h1, WP.spec_ok]; exact h2

theorem combiner_step (ss_m ss_x ct_x pk_x : Std.Array Std.U8 32#usize) :
    xwing.combiner ss_m ss_x ct_x pk_x ⦃ r =>
      specBytes r.val = XWing.Combiner (specBytes ss_m.val) (specBytes ss_x.val)
        (specBytes ct_x.val) (specBytes pk_x.val) ⦄ := by
  obtain ⟨r, h1, h2⟩ := combiner_spec ss_m ss_x ct_x pk_x
  simp only [h1, WP.spec_ok]; exact h2

@[step]
theorem split_first_chunk_spec {T : Type} (N : Std.Usize) (s : Slice T) (h : N.val ≤ s.length) :
    core.slice.Slice.split_first_chunk N s ⦃ o =>
      ∃ a b, o = some (a, b) ∧ a.val = s.val.take N.val ∧ b.val = s.val.drop N.val ⦄ := by
  unfold core.slice.Slice.split_first_chunk
  have hl : (s.val.take N.val).length = N.val := by
    simp only [List.length_take]; exact Nat.min_eq_left h
  simp only [hl, ↓reduceDIte, WP.spec_ok]
  exact ⟨_, _, rfl, by simp, by simp⟩

@[step]
theorem try_from_shared_spec {T : Type} (N : Std.Usize) (s : Slice T) (h : s.length = N.val) :
    core.array.TryFromSharedArraySlice.try_from N s ⦃ r =>
      ∃ a, r = .Ok a ∧ a.val = s.val ⦄ := by
  unfold core.array.TryFromSharedArraySlice.try_from
  have : s.len = N := UScalar.eq_of_val_eq (by simp; exact h)
  simp only [this, ↓reduceDIte, WP.spec_ok]
  exact ⟨_, rfl, by simp⟩

theorem as_chunks_64 (s : Slice Std.U8) (h : s.length = 64) :
    core.slice.Slice.as_chunks 32#usize s ⦃ s1 _ =>
      ∃ c0 c1 : Std.Array Std.U8 32#usize, s1.val = [c0, c1] ∧ c0.val = s.val.take 32 ∧
        c1.val = s.val.drop 32 ⦄ := by
  have h' : s.val.length = 64 := h
  unfold core.slice.Slice.as_chunks
  split
  · rename_i h0; simp at h0
  apply (WP.spec_ok _).mpr
  simp only [WP.uncurry'_pair]
  refine ⟨chunkOf 32#usize s.val ⟨0, by simp [h']⟩, chunkOf 32#usize s.val ⟨1, by simp [h']⟩,
    ?_, ?_, ?_⟩
  · apply List.ext_getElem
    · simp [h']
    · intro n h1 h2
      simp only [List.length_cons, List.length_nil] at h2
      match n, h2 with
      | 0, _ => simp
      | 1, _ => simp
  · simp [chunkOf]
  · simp only [chunkOf, Std.Array.from_val]
    rw [List.take_of_length_le (by simp [h'])]
    simp

theorem slice_take_of_le (B : Bytes) (n a b : Nat) (h : b ≤ n) :
    slice (B.take n) a b = slice B a b := by
  simp only [slice, List.drop_take, List.take_take]
  congr 1; omega

theorem slice_zero (B : Bytes) (n : Nat) : slice B 0 n = B.take n := by
  simp [slice]

theorem slice_to_end (B : Bytes) (a b : Nat) (h : B.length = b) : slice B a b = B.drop a := by
  simp only [slice]
  exact List.take_of_length_le (by simp; omega)

@[step]
theorem ek_len_spec : mlkem768.ENCAPSULATION_KEY_LEN ⦃ n => n.val = 1184 ⦄ := by
  unfold mlkem768.ENCAPSULATION_KEY_LEN mlkem.encapsulation_key_len mlkem768.K
  simp [mlkem.encode.POLY_BYTES]
  step*

@[step]
theorem ct_len_spec : mlkem768.CIPHERTEXT_LEN ⦃ n => n.val = 1088 ⦄ := by
  unfold mlkem768.CIPHERTEXT_LEN mlkem.ciphertext_len mlkem.poly_bytes_du mlkem.poly_bytes_dv
    mlkem768.K
  simp [mlkem.encode.POLY_BYTES_10, mlkem.encode.POLY_BYTES_4]
  step*

/-- An X-Wing encapsulation key holds the 1216-byte `pk`: ML-KEM-768's part passes §7.2's check
and is `EkOk`, and the X25519 part is `pk_X`. -/
def XEkOk {D : Type} (ek : xwing.EncapsulationKeyWith D) (pk : Bytes) : Prop :=
  encapsKeyCheck MLKEM768 (slice pk 0 1184) = true ∧
  specBytes (ek.mlkem : mlkem.EncapsulationKey 3#usize 1184#usize 1088#usize).bytes.val =
    slice pk 0 1184 ∧
  EkOk (ek.mlkem : mlkem.EncapsulationKey 3#usize 1184#usize 1088#usize) ∧
  specBytes ek.pk_x.val = slice pk 1184 1216

/-- An X-Wing decapsulation key holds the seed `sk` and §5.2's expansion of it. -/
def XDkOk {D : Type} (dk : xwing.DecapsulationKeyWith D) (sk : Bytes) : Prop :=
  specBytes dk.seed.val = sk ∧
  ∃ e, XWing.expandDecapsulationKey sk = some e ∧ DkOk W768 dk.mlkem e.sk_M ∧
    specBytes dk.sk_x.val = e.sk_X ∧ specBytes dk.pk_x.val = e.pk_X ∧
    ∃ ek, W768.inner dk.mlkem.ek = ok ek ∧ specBytes ek.bytes.val = e.pk_M

/-- §5.2's key expansion: `from_seed` holds the seed and its expansion. -/
theorem xwing_from_seed_spec {D : Type} (X : xwing.X25519 D)
    (hX : X25519Ok X) (seed : Std.Array Std.U8 32#usize)
    (hF : Fills (G (slice (SHAKE256 (specBytes seed.val) 96) 0 32 ++ [byte 3])).1 3) :
    xwing.DecapsulationKeyWith.from_seed X seed ⦃ dk => XDkOk dk (specBytes seed.val) ⦄ := by
  unfold xwing.DecapsulationKeyWith.from_seed
  step*
  have hs : s.val = seed.val := by rw [s_post]; simp
  have hs1l : s1.length = 96 := by simp [Slice.length, s1_post]
  have hEl : (SHAKE256 (specBytes seed.val) 96).length = 96 := Sample.SHAKE256_length _ _
  have hs2v : s2.val = rustBytes (SHAKE256 (specBytes seed.val) 96) := by
    rw [s2_post, hs1l, hs]
  have hs3 : s3.val = rustBytes (SHAKE256 (specBytes seed.val) 96) := by
    rw [s3_post, Std.Array.val_to_slice, to_slice_mut_back_post,
      Std.Array.from_slice_val _ _ (by simp [hs2v, rustBytes, hEl]), hs2v]
  rw [o_post]
  simp only [core.option.Option.expect, Result.ofOption, bind_ok]
  step as ⟨r, hr⟩
  have hbl : b.length = 32 := by simp [Slice.length, o_post2, hs3, rustBytes, hEl]
  rcases r with sk | err
  · have hsk : specBytes sk.val = slice (SHAKE256 (specBytes seed.val) 96) 64 96 := by
      rw [hr.1, o_post2, hs3, specBytes_drop, specBytes_rustBytes, slice_to_end _ _ _ hEl]
    have ha : specBytes a.val = (SHAKE256 (specBytes seed.val) 96).take 64 := by
      rw [o_post1, hs3, specBytes_take, specBytes_rustBytes]
    have hs0 : slice (specBytes a.val) 0 32 = slice (SHAKE256 (specBytes seed.val) 96) 0 32 := by
      rw [ha, slice_take_of_le _ _ _ _ (by omega)]
    have hs32 : slice (specBytes a.val) 32 64 =
        slice (SHAKE256 (specBytes seed.val) 96) 32 64 := by
      rw [ha, slice_take_of_le _ _ _ _ (by omega)]
    simp only [core.result.Result.expect, bind_ok]
    step with mlkem768_dk_from_seed_spec a (by rw [hs0]; exact hF)
      as ⟨mk, ek, dkB, hKG, hDk, e, hW, heb⟩
    step with x25519_base_step hX sk as ⟨pk_x, hpk⟩
    step*
    rw [hs0, hs32] at hKG
    refine ⟨rfl, ⟨XWing.Expanded.mk dkB (slice (SHAKE256 (specBytes seed.val) 96) 64 96) ek
      (Ecc.Spec.X25519.x25519 (slice (SHAKE256 (specBytes seed.val) 96) 64 96)
        XWing.X25519_BASE), ?_, hDk, hsk, ?_, e, hW, heb⟩⟩
    · simp only [XWing.expandDecapsulationKey, hKG]
      rfl
    · rw [hpk, hsk]
  · exact absurd hbl hr
theorem w768_inner (e : mlkem.EncapsulationKey 3#usize 1184#usize 1088#usize) :
    W768.inner e = ok e := rfl

/-- GenerateKeyPairDerand's encapsulation key: `encapsulation_key_bytes` is `pk_M ‖ pk_X`. -/
theorem xwing_encapsulation_key_bytes_spec {D : Type} (X : xwing.X25519 D)
    (dk : xwing.DecapsulationKeyWith D) (sk : Bytes) (hD : XDkOk dk sk) :
    xwing.DecapsulationKeyWith.encapsulation_key_bytes X dk ⦃ out =>
      XWing.GenerateKeyPairDerand sk = some (sk, specBytes out.val) ⦄ := by
  obtain ⟨-, e, hexp, -, -, hpk, ek, hW, heb⟩ := hD
  rw [w768_inner] at hW
  have hW := Result.ok_injective hW
  subst hW
  unfold xwing.DecapsulationKeyWith.encapsulation_key_bytes
  simp only [mlkem768.DecapsulationKey.encapsulation_key, mlkem.DecapsulationKey.encapsulation_key,
    mlkem768.EncapsulationKey.as_bytes, mlkem.EncapsulationKey.as_bytes, bind_ok]
  step*
  have hsl : s.length = 1216 := by
    rw [Slice.length, s_post, Std.Array.repeat_val, List.length_replicate]; rfl
  have hb1 : pk_m1.length = i.val := by
    rw [pk_m1_post, s1_post, i_post]
    simp only [Slice.length, Std.Array.val_to_slice]
    exact dk.mlkem.ek.bytes.property
  have hb2 : pk_x1.length = s.length - i.val := by
    rw [pk_x1_post, s2_post, hsl, i_post]
    simp only [Slice.length, Std.Array.val_to_slice]
    exact dk.pk_x.property
  obtain ⟨hv, hl⟩ := pk_m_post4 pk_m1 pk_x1 hb1 hb2
  rw [to_slice_mut_back_post, Std.Array.from_slice_val _ _
    (by simp only [Slice.length] at hl hsl; rw [hl, hsl]; rfl), hv, pk_m1_post,
    pk_x1_post, s1_post, s2_post]
  simp only [XWing.GenerateKeyPairDerand, hexp, Option.bind_eq_bind, Option.bind_some]
  simp [specBytes_append, heb, hpk]

/-- `EncapsulationKeyWith::from_bytes` runs FIPS 203 §7.2's check on ML-KEM-768's part, as §4
requires: it accepts exactly the keys that pass, and EncapsulateDerand fails on the rest. -/
theorem xwing_ek_from_bytes_spec {D : Type} (X : xwing.X25519 D)
    (bytes : Std.Array Std.U8 1216#usize)
    (hF : Fills (ekRho 3 (slice (specBytes bytes.val) 0 1184)) 3) :
    xwing.EncapsulationKeyWith.from_bytes X bytes ⦃ r => match r with
      | .Ok ek => XEkOk ek (specBytes bytes.val)
      | .Err _ => ∀ eseed, XWing.EncapsulateDerand (specBytes bytes.val) eseed = none ⦄ := by
  unfold xwing.EncapsulationKeyWith.from_bytes
  step*
  rw [o_post]
  simp only [core.option.Option.expect, Result.ofOption, bind_ok]
  have hsv : s.val = bytes.val := by rw [s_post]; simp
  have hbl : b.length = 32 := by simp [Slice.length, o_post2, hsv]
  step with try_from_shared_spec 32#usize b hbl as ⟨r, pkx, hr, hpkx⟩
  rw [hr]
  simp only [core.result.Result.expect, bind_ok]
  have ha : specBytes a.val = slice (specBytes bytes.val) 0 1184 := by
    rw [o_post1, hsv, specBytes_take, slice_zero]
  step with mlkem768_ek_from_bytes_spec a (by rw [ha]; exact hF) as ⟨r1, hr1⟩
  rcases r1 with e | err
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
    obtain ⟨hc, hb, hE⟩ := hr1
    dsimp only [XEkOk]
    refine ⟨by rw [← ha]; exact hc, by rw [hb, ha], hE, ?_⟩
    rw [hpkx, o_post2, hsv, specBytes_drop, slice_to_end _ _ _ (by simp [specBytes])]
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    intro eseed
    simp [XWing.EncapsulateDerand, Encaps, ← ha, hr1]

/-- §5.4.1's EncapsulateDerand, from the 64-byte `eseed`. -/
theorem xwing_encapsulate_derand_spec {D : Type} (X : xwing.X25519 D)
    (hX : X25519Ok X) (ek : xwing.EncapsulationKeyWith D) (pk : Bytes) (hE : XEkOk ek pk)
    (eseed : Std.Array Std.U8 64#usize) :
    xwing.EncapsulationKeyWith.encapsulate_derand X ek eseed ⦃ r =>
      XWing.EncapsulateDerand pk (specBytes eseed.val) = some (specBytes r.2.val, specBytes r.1.val) ⦄ := by
  unfold xwing.EncapsulationKeyWith.encapsulate_derand
  step*
  have hsl : s.length = 64 := by simp [Slice.length, s_post]
  step with as_chunks_64 s hsl as ⟨s1, rest, c0, c1, hs1, hc0, hc1⟩
  step with core.slice.Slice.split_at.spec s1 1#usize (by simp [Slice.length, hs1])
    as ⟨m, ekx, hm1, hm2, hm3, hm4⟩
  step with Slice.index_usize_spec ekx 0#usize (by simp [Slice.length, hm4, hs1]) as ⟨k, hk⟩
  have hk' : k = c1 := by simp [hk, hm4, hs1]
  subst hk'
  step with x25519_base_step hX k as ⟨ct_x, hctx⟩
  step with x25519_step hX k ek.pk_x as ⟨ss_x, hssx⟩
  step with Slice.index_usize_spec m 0#usize (by simp [Slice.length, hm3, hs1]) as ⟨a, ha⟩
  have ha' : a = c0 := by simp [ha, hm3, hs1]
  subst ha'
  step with mlkem768_encapsulate_derand_spec ek.mlkem hE.2.2.1 a as ⟨ct_m, ss_m, hkem⟩
  simp only [mlkem.SharedSecret.as_bytes, bind_ok]
  step with combiner_step ss_m ss_x ct_x ek.pk_x as ⟨ss, hss⟩
  step*
  · rw [out_m_post, s3_post, i_post, Slice.length, Std.Array.val_to_slice, ct_m.property]; rfl
  · have : s2.length = 1120 := by
      rw [Slice.length, s2_post, Std.Array.repeat_val, List.length_replicate]; rfl
    rw [out_m_post1, s4_post, i_post, this, Slice.length, Std.Array.val_to_slice, ct_x.property]
    rfl
  have hs2l : s2.length = 1120 := by
    rw [Slice.length, s2_post, Std.Array.repeat_val, List.length_replicate]; rfl
  have hb1 : out_m1.length = i.val := by
    rw [out_m1_post, s3_post, i_post, Slice.length, Std.Array.val_to_slice, ct_m.property]; rfl
  have hb2 : out_x1.length = s2.length - i.val := by
    rw [out_x1_post, s4_post, i_post, hs2l, Slice.length, Std.Array.val_to_slice, ct_x.property]
    rfl
  obtain ⟨hv, hl⟩ := out_m_post4 out_m1 out_x1 hb1 hb2
  rw [to_slice_mut_back_post, Std.Array.from_slice_val _ _
    (by simp only [Slice.length] at hl hs2l; rw [hl, hs2l]; rfl), hv, out_m1_post, out_x1_post,
    s3_post, s4_post, Std.Array.val_to_slice, Std.Array.val_to_slice, specBytes_append]
  have hsv : s.val = eseed.val := by rw [s_post]; simp
  have hek : slice (specBytes eseed.val) 32 64 = specBytes k.val := by
    rw [hc1, hsv, specBytes_drop, slice_to_end _ _ _ (by simp [specBytes])]
  have hm : slice (specBytes eseed.val) 0 32 = specBytes a.val := by
    rw [hc0, hsv, specBytes_take, slice_zero]
  obtain ⟨hchk, hb, -, hpx⟩ := hE
  rw [← hb] at hchk
  simp only [XWing.EncapsulateDerand, Encaps, hek, hm, ← hb, ← hpx, hchk, ite_true, hkem,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rw [hss, hctx, hssx]

/-- §5.5's Decapsulate. -/
theorem xwing_decapsulate_spec {D : Type} (X : xwing.X25519 D)
    (hX : X25519Ok X) (dk : xwing.DecapsulationKeyWith D) (sk : Bytes) (hD : XDkOk dk sk)
    (ct : Std.Array Std.U8 1120#usize) :
    xwing.DecapsulationKeyWith.decapsulate X dk ct ⦃ r =>
      XWing.Decapsulate (specBytes ct.val) sk = some (specBytes r.val) ⦄ := by
  obtain ⟨-, e, hexp, hDk, hskx, hpkx, -⟩ := hD
  unfold xwing.DecapsulationKeyWith.decapsulate
  step*
  rw [o_post]
  simp only [core.option.Option.expect, Result.ofOption, bind_ok]
  have hsv : s.val = ct.val := by rw [s_post]; simp
  have hbl : b.length = 32 := by simp [Slice.length, o_post2, hsv]
  step with try_from_shared_spec 32#usize b hbl as ⟨r, ctx, hr, hctx⟩
  rw [hr]
  simp only [core.result.Result.expect, bind_ok]
  step with mlkem768_decapsulate_spec dk.mlkem e.sk_M hDk a as ⟨ssm, hssm⟩
  step with x25519_step hX dk.sk_x ctx as ⟨ssx, hssx⟩
  simp only [mlkem.SharedSecret.as_bytes, bind_ok]
  step with combiner_step ssm ssx ctx dk.pk_x as ⟨ss, hss⟩
  step*
  have ha : specBytes a.val = slice (specBytes ct.val) 0 1088 := by
    rw [o_post1, hsv, specBytes_take, slice_zero]
  have hb : specBytes ctx.val = slice (specBytes ct.val) 1088 1120 := by
    rw [hctx, o_post2, hsv, specBytes_drop, slice_to_end _ _ _ (by simp [specBytes])]
  rw [ha] at hssm
  simp only [XWing.Decapsulate, hexp, Option.bind_eq_bind, Option.bind_some, hssm, ← hb]
  rw [hss, hssx, hskx, hpkx]
  rfl

/-! The crate's `xwing::DecapsulationKey` and `xwing::EncapsulationKey`, over the x25519 crate. -/

theorem xwing_first_party_from_seed (seed : Std.Array Std.U8 32#usize)
    (hF : Fills (G (slice (SHAKE256 (specBytes seed.val) 96) 0 32 ++ [byte 3])).1 3) :
    xwing.DecapsulationKeyWith.from_seed FirstParty seed ⦃ dk =>
      XDkOk dk (specBytes seed.val) ⦄ :=
  xwing_from_seed_spec FirstParty first_party_x25519_ok seed hF

theorem xwing_first_party_encapsulate_derand
    (ek : xwing.EncapsulationKeyWith xwing.FirstPartyX25519) (pk : Bytes) (hE : XEkOk ek pk)
    (eseed : Std.Array Std.U8 64#usize) :
    xwing.EncapsulationKeyWith.encapsulate_derand FirstParty ek eseed ⦃ r =>
      XWing.EncapsulateDerand pk (specBytes eseed.val) =
        some (specBytes r.2.val, specBytes r.1.val) ⦄ :=
  xwing_encapsulate_derand_spec FirstParty first_party_x25519_ok ek pk hE eseed

theorem xwing_first_party_decapsulate
    (dk : xwing.DecapsulationKeyWith xwing.FirstPartyX25519) (sk : Bytes) (hD : XDkOk dk sk)
    (ct : Std.Array Std.U8 1120#usize) :
    xwing.DecapsulationKeyWith.decapsulate FirstParty dk ct ⦃ r =>
      XWing.Decapsulate (specBytes ct.val) sk = some (specBytes r.val) ⦄ :=
  xwing_decapsulate_spec FirstParty first_party_x25519_ok dk sk hD ct

end XwingMlkemCrate
