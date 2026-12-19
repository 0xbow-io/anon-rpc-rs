/-
MLKEM1024-P384 end to end, against the CG framework of `draft-irtf-cfrg-hybrid-kems-12` §5.5 over
ML-KEM-1024 and the P-384 nominal group (`Hybrid.MLKEM1024_P384`, concrete draft §4.3):
`from_seed` is §5.1.1's `expandDecapsKeyG` and `encapsulation_key_bytes` is `DeriveKeyPair`'s
encapsulation key, `encapsulate_derand` is `EncapsDerand`, `decapsulate` is `Decaps`, and
`decapsulate_batch` is `Decaps` of each ciphertext. The code returns an error exactly where the
framework does, and none of its `expect`s fires: the group's `Exp` is defined on a valid element
for a scalar in `[1, n − 1]`, the only scalars `RandomScalar` returns (`ecc_p384.exp_ok`).
-/
import XwingMlkemCrate.Proofs.MlKem1024P384

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem
open xwing_mlkem ml_kem
open MlKemCrate

namespace XwingMlkemCrate

/-- The hybrid KEM of concrete draft §4.3. -/
abbrev CgP384 : Hybrid.GroupHybrid := Hybrid.MLKEM1024_P384

/-- `r` is the specification's result: `err` where it has none, and otherwise a value whose bytes
are the specification's. -/
def ResOk {A E B : Type} (r : core.result.Result A E) (err : E) (bytes : A → B) :
    Option B → Prop
  | none => r = .Err err
  | some b => ∃ a, r = .Ok a ∧ bytes a = b

theorem specBytes_octs {n : Std.Usize} (a : Std.Array Std.U8 n) :
    specBytes a.val = ecc_p384.octs a := by
  unfold specBytes ecc_p384.octs
  apply List.map_congr_left
  intro b _
  apply UInt8.toNat_inj.mp
  have := b.hBounds
  simp [specByte]

theorem specBytes_toBytes (s : Slice Std.U8) : specBytes s.val = ecc_field.toBytes s := by
  unfold specBytes ecc_field.toBytes
  apply List.map_congr_left
  intro b _
  apply UInt8.toNat_inj.mp
  have := b.hBounds
  simp [specByte]

/-! ## Scalars and elements -/

/-- A code scalar holds the scalar `b`, the 48 big-endian octets of an integer in `[1, n − 1]`. -/
def ScalarOk (k : ecc_field.element.Fe ecc_p384.field.ScalarField 6#usize) (b : Bytes) : Prop :=
  ∃ a : Ecc.Spec.P384.Fn, ecc_p384.ReprS k a ∧ 0 < a.val ∧ b = Ecc.Spec.integerToOctets a.val 48

theorem scalar_int (a : Ecc.Spec.P384.Fn) :
    Ecc.Spec.octetsToInteger (Ecc.Spec.integerToOctets a.val 48) = a.val := by
  have ha : a.val < Ecc.Spec.P384.n := a.isLt
  exact _root_.ecc_field.octetsToInteger_integerToOctets 48 a.val (lt_trans ha (by decide +kernel))

/-- A valid element: an uncompressed encoding of a point on the curve. -/
def ElemOk (e : Bytes) : Prop := ∃ P, ecc_p384.elementPoint e = some P

theorem elemOk_g : ElemOk CgP384.Group_T.g := ⟨_, ecc_p384.elementPoint_g⟩

theorem random_scalar_step (seed : Slice Std.U8) (hl : seed.length = 48) :
    ecc_p384.hybrid.random_scalar seed ⦃ r =>
      match CgP384.Group_T.RandomScalar (specBytes seed.val) with
      | none => r = .Err .RejectionSamplingFailed
      | some b => ∃ k, r = .Ok k ∧ ScalarOk k b ⦄ := by
  apply WP.spec_mono (ecc_p384.random_scalar_spec seed (by rw [hl]; scalar_tac))
  intro r hr
  have e : CgP384.Group_T.RandomScalar (specBytes seed.val) =
      (Ecc.Spec.P384.nominalGroup.randomScalar (specBytes seed.val)).map
        fun k => Ecc.Spec.integerToOctets k (Ecc.Spec.Fp.byteLen Ecc.Spec.P384.n) := rfl
  rw [e, ecc_p384.byteLen_n, specBytes_toBytes]
  cases hk : Ecc.Spec.P384.nominalGroup.randomScalar (ecc_field.toBytes seed) with
  | none => rw [hk] at hr; exact hr
  | some k =>
    rw [hk] at hr
    obtain ⟨s, a, rfl, ha, rfl⟩ := hr
    exact ⟨s, rfl, a, ha, ecc_p384.randomScalar_pos (by simpa [ecc_field.toBytes] using hl) hk, rfl⟩

/-- `exp` is the group's `Exp`. -/
theorem exp_step (el : Std.Array Std.U8 97#usize)
    {k : ecc_field.element.Fe ecc_p384.field.ScalarField 6#usize} {b : Bytes}
    (hk : ScalarOk k b) :
    ecc_p384.hybrid.exp el.to_slice k ⦃ r =>
      match CgP384.Group_T.Exp (specBytes el.val) b with
      | none => ∃ e, r = .Err e
      | some q => ∃ o : Std.Array Std.U8 97#usize, r = .Ok o ∧ specBytes o.val = q ⦄ := by
  obtain ⟨a, ha, -, rfl⟩ := hk
  apply WP.spec_mono (ecc_p384.exp_spec el.to_slice k a ha)
  intro r hr
  have e : CgP384.Group_T.Exp (specBytes el.val) (Ecc.Spec.integerToOctets a.val 48) =
      Ecc.Spec.P384.nominalGroup.exp (specBytes el.val)
        (Ecc.Spec.octetsToInteger (Ecc.Spec.integerToOctets a.val 48)) := rfl
  rw [e, scalar_int, show specBytes el.val = ecc_field.toBytes el.to_slice from by
    rw [← specBytes_toBytes, Std.Array.val_to_slice]]
  cases hq : Ecc.Spec.P384.nominalGroup.exp (ecc_field.toBytes el.to_slice) a.val with
  | none => rw [hq] at hr; exact hr
  | some q =>
    rw [hq] at hr
    obtain ⟨o, rfl, ho⟩ := hr
    exact ⟨o, rfl, by rw [specBytes_octs, ho]⟩

/-- The group's `Exp` on a valid element returns a valid element, whose shared secret is its
octets 1 to 48. -/
theorem group_exp_some {e b : Bytes} (he : ElemOk e)
    {k : ecc_field.element.Fe ecc_p384.field.ScalarField 6#usize} (hk : ScalarOk k b) :
    ∃ q, CgP384.Group_T.Exp e b = some q := by
  obtain ⟨P, hP⟩ := he
  obtain ⟨a, -, h0, rfl⟩ := hk
  obtain ⟨q, hq, -⟩ := ecc_p384.group_exp_isSome hP h0 a.isLt
  refine ⟨q, ?_⟩
  rw [← hq]
  conv_rhs => rw [← scalar_int a]
  rfl

theorem group_exp_elem {e b q : Bytes} (h : CgP384.Group_T.Exp e b = some q) :
    ElemOk q ∧ CgP384.Group_T.ElementToSharedSecret q = some ((q.drop 1).take 48) := by
  have h' : Ecc.Spec.P384.nominalGroup.exp e (Ecc.Spec.octetsToInteger b) = some q := h
  obtain ⟨h1, -, h3⟩ := ecc_p384.group_exp_element h'
  exact ⟨h1, h3⟩

/-- `exp` on a valid element returns the group's element. -/
theorem exp_ok_step (el : Std.Array Std.U8 97#usize) (he : ElemOk (specBytes el.val))
    {k : ecc_field.element.Fe ecc_p384.field.ScalarField 6#usize} {b : Bytes}
    (hk : ScalarOk k b) :
    ecc_p384.hybrid.exp el.to_slice k ⦃ r => ∃ o : Std.Array Std.U8 97#usize, r = .Ok o ∧
      CgP384.Group_T.Exp (specBytes el.val) b = some (specBytes o.val) ⦄ := by
  obtain ⟨q, hq⟩ := group_exp_some he hk
  apply WP.spec_mono (exp_step el hk)
  intro r hr
  rw [hq] at hr ⊢
  obtain ⟨o, rfl, ho⟩ := hr
  exact ⟨o, rfl, by rw [ho]⟩

theorem generator_step :
    ecc_p384.hybrid.GENERATOR ⦃ g => specBytes g.val = CgP384.Group_T.g ⦄ := by
  apply WP.spec_mono ecc_p384.generator_spec
  intro g hg
  rw [specBytes_octs, hg]; rfl

theorem wipe_scalar_spec (k : ecc_field.element.Fe ecc_p384.field.ScalarField 6#usize) :
    mlkem1024_p384.wipe_scalar k ⦃ _ => True ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := ecc_p384.scalar_modulus
  obtain ⟨z, hz, -⟩ := Sample.ok_of_spec (ecc_p384.zero_q _ m hm hv hp)
  have hz' : xwing_mlkem.ecc_field.element.Fe.ZERO
      xwing_mlkem.ecc_p384.field.ScalarField.Insts.Ecc_fieldElementFieldParams6 = ok z := hz
  unfold mlkem1024_p384.wipe_scalar
  rw [hz', bind_ok]
  simp [ct_wipe.barrier.barrier]

/-- `shared_point` on a valid element is `ElementToSharedSecret(Exp(element, scalar))`. -/
theorem shared_point_step (el : Std.Array Std.U8 97#usize) (he : ElemOk (specBytes el.val))
    {k : ecc_field.element.Fe ecc_p384.field.ScalarField 6#usize} {b : Bytes}
    (hk : ScalarOk k b) :
    mlkem1024_p384.shared_point el k ⦃ r => ∃ (o : Std.Array Std.U8 48#usize) (q : Bytes),
      r = .Ok o ∧ CgP384.Group_T.Exp (specBytes el.val) b = some q ∧
      CgP384.Group_T.ElementToSharedSecret q = some (specBytes o.val) ⦄ := by
  unfold mlkem1024_p384.shared_point
  simp only [lift, bind_ok]
  step with exp_ok_step el he hk as ⟨r, q, hr, hq⟩
  subst hr
  simp only [core.result.Result.map_err, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  step with x_coordinate_spec q as ⟨xc, hx⟩
  step*
  refine ⟨xc, specBytes q.val, rfl, hq, ?_⟩
  rw [(group_exp_elem hq).2, hx, specBytes_take, specBytes_drop]

/-! ## Keys -/

/-- An MLKEM1024-P384 encapsulation key holds `pk = ek_PQ ‖ ek_T`: the ML-KEM-1024 key is expanded
and `ek_T` is a valid element. -/
def PEkOk (ek : mlkem1024_p384.EncapsulationKey) (pk : Bytes) : Prop :=
  specBytes (ek.pq : mlkem.EncapsulationKey 4#usize 1568#usize 1568#usize).bytes.val ++
    specBytes ek.ek_t.val = pk ∧
  EkOk (ek.pq : mlkem.EncapsulationKey 4#usize 1568#usize 1568#usize) ∧
  ElemOk (specBytes ek.ek_t.val)

/-- An MLKEM1024-P384 decapsulation key holds the seed `sk` and §5.1.1's expansion of it. -/
def PDkOk (dk : mlkem1024_p384.DecapsulationKey) (sk : Bytes) : Prop :=
  specBytes dk.seed.val = sk ∧
  ∃ (e : Hybrid.GroupHybrid.Expanded) (dkB : Bytes),
    CgP384.expandDecapsKeyG sk = some e ∧ e.dk_PQ.length = 64 ∧
    KeyGen_internal MLKEM1024 (slice e.dk_PQ 0 32) (slice e.dk_PQ 32 64) = some (e.ek_PQ, dkB) ∧
    DkOk W1024 dk.pq dkB ∧ dkB.length = 3168 ∧
    (∃ ek, W1024.inner dk.pq.ek = ok ek ∧ specBytes ek.bytes.val = e.ek_PQ) ∧
    ScalarOk dk.dk_t e.dk_T ∧ specBytes dk.ek_t.val = e.ek_T ∧ ElemOk e.ek_T

theorem split_some {N1 N2 : Nat} {x : Bytes} (h : x.length = N1 + N2) :
    Hybrid.split N1 N2 x = some (x.take N1, x.drop N1) := by
  simp [Hybrid.split, h]

/-- §5.1.1's `expandDecapsKeyG` of a seed, once its ML-KEM-1024 key is known. -/
theorem expand_eq (sk ek dkB : Bytes)
    (hkg : KeyGen_internal MLKEM1024 (slice ((SHAKE256 sk 112).take 64) 0 32)
      (slice ((SHAKE256 sk 112).take 64) 32 64) = some (ek, dkB)) :
    CgP384.expandDecapsKeyG sk =
      (CgP384.Group_T.RandomScalar ((SHAKE256 sk 112).drop 64)).bind fun b =>
        (CgP384.Group_T.Exp CgP384.Group_T.g b).map fun q =>
          { ek_PQ := ek, ek_T := q, dk_PQ := (SHAKE256 sk 112).take 64, dk_T := b } := by
  have hs : Hybrid.split CgP384.KEM_PQ.Nseed CgP384.Group_T.Nseed (CgP384.PRG sk) =
      some ((SHAKE256 sk 112).take 64, (SHAKE256 sk 112).drop 64) :=
    split_some (N1 := 64) (N2 := 48) (Sample.SHAKE256_length sk 112)
  have hd : CgP384.KEM_PQ.DeriveKeyPair ((SHAKE256 sk 112).take 64) =
      some ((SHAKE256 sk 112).take 64, ek) := by
    show (do
      let (ek, _) ← KeyGen_internal MLKEM1024 _ _
      return (_, ek)) = _
    rw [hkg]; rfl
  unfold Hybrid.GroupHybrid.expandDecapsKeyG
  simp only [hs, hd, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  congr 1
  funext b
  cases CgP384.Group_T.Exp CgP384.Group_T.g b <;> rfl

/-- **`from_seed` is §5.1.1's `expandDecapsKeyG`**, and returns `RejectionSamplingFailed` exactly
where `RandomScalar` raises its exception. -/
theorem p384_from_seed_spec (seed : Std.Array Std.U8 32#usize)
    (hF : Fills (G (slice (SHAKE256 (specBytes seed.val) 112) 0 32 ++ [byte 4])).1 4) :
    mlkem1024_p384.DecapsulationKey.from_seed seed ⦃ r => match r with
      | .Ok dk => PDkOk dk (specBytes seed.val)
      | .Err e => e = .RejectionSamplingFailed ∧
          CgP384.expandDecapsKeyG (specBytes seed.val) = none ⦄ := by
  unfold mlkem1024_p384.DecapsulationKey.from_seed
  step*
  have hs : s.val = seed.val := by rw [s_post]; simp
  have hs1l : s1.length = 112 := by simp [Slice.length, s1_post]
  have hEl : (SHAKE256 (specBytes seed.val) 112).length = 112 := Sample.SHAKE256_length _ _
  have hs2v : s2.val = rustBytes (SHAKE256 (specBytes seed.val) 112) := by rw [s2_post, hs1l, hs]
  have hs3 : s3.val = rustBytes (SHAKE256 (specBytes seed.val) 112) := by
    rw [s3_post, Std.Array.val_to_slice, to_slice_mut_back_post,
      Std.Array.from_slice_val _ _ (by simp [hs2v, rustBytes, hEl]), hs2v]
  rw [o_post]
  simp only [core.option.Option.expect, Result.ofOption, bind_ok]
  have hbl : b.length = 48 := by simp [Slice.length, o_post2, hs3, rustBytes, hEl]
  have ha : specBytes a.val = (SHAKE256 (specBytes seed.val) 112).take 64 := by
    rw [o_post1, hs3, specBytes_take, specBytes_rustBytes]
  have hb : specBytes b.val = (SHAKE256 (specBytes seed.val) 112).drop 64 := by
    rw [o_post2, hs3, specBytes_drop, specBytes_rustBytes]
  step with random_scalar_step b hbl as ⟨sc, hsc⟩
  have hs0 : slice (specBytes a.val) 0 32 = slice (SHAKE256 (specBytes seed.val) 112) 0 32 := by
    rw [ha, slice_take_of_le _ _ _ _ (by omega)]
  step with mlkem1024_dk_from_seed_spec a (by rw [hs0]; exact hF) as
    ⟨pq, ek, dkB, hkg, hDk, hlen, ekc, hW, heb⟩
  have hx := expand_eq (specBytes seed.val) ek dkB (by rw [← ha]; exact hkg)
  rw [← ha, ← hb] at hx
  step*
  cases hR : CgP384.Group_T.RandomScalar (specBytes b.val) with
  | none =>
    rw [hR] at hsc hx
    subst hsc
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      mlkem1024_p384.DecapsulationKey.from_seed.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
    exact hx
  | some kb =>
    rw [hR] at hsc hx
    obtain ⟨k, rfl, hk⟩ := hsc
    simp only [core.result.Result.map_err, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    step with generator_step as ⟨g, hg⟩
    simp only [lift, bind_ok]
    step with exp_ok_step g (by rw [hg]; exact elemOk_g) hk as ⟨r1, q, hr1, hq⟩
    subst hr1
    simp only [core.result.Result.expect, bind_ok, WP.spec_ok]
    rw [hg] at hq
    rw [Option.bind_some, hq, Option.map_some] at hx
    exact ⟨rfl, _, dkB, hx, by simp [specBytes], hkg, hDk, hlen, ⟨ekc, hW, heb⟩, hk, rfl,
      (group_exp_elem hq).1⟩

theorem w1024_inner (e : mlkem.EncapsulationKey 4#usize 1568#usize 1568#usize) :
    W1024.inner e = ok e := rfl

@[step]
theorem ek1024_len_spec : mlkem1024.ENCAPSULATION_KEY_LEN ⦃ n => n.val = 1568 ⦄ := by
  unfold mlkem1024.ENCAPSULATION_KEY_LEN mlkem.encapsulation_key_len mlkem1024.K
  simp [mlkem.encode.POLY_BYTES]
  step*

@[step]
theorem ct1024_len_spec : mlkem1024.CIPHERTEXT_LEN ⦃ n => n.val = 1568 ⦄ := by
  unfold mlkem1024.CIPHERTEXT_LEN mlkem.ciphertext_len mlkem.poly_bytes_du mlkem.poly_bytes_dv
    mlkem1024.K
  simp [mlkem.encode.POLY_BYTES_11, mlkem.encode.POLY_BYTES_5]
  step*

/-- `to_bytes` writes `ek_PQ ‖ ek_T`. -/
theorem p384_ek_to_bytes_spec (ek : mlkem1024_p384.EncapsulationKey) :
    mlkem1024_p384.EncapsulationKey.to_bytes ek ⦃ out => specBytes out.val =
      specBytes (ek.pq : mlkem.EncapsulationKey 4#usize 1568#usize 1568#usize).bytes.val ++
        specBytes ek.ek_t.val ⦄ := by
  unfold mlkem1024_p384.EncapsulationKey.to_bytes
  simp only [mlkem1024.EncapsulationKey.as_bytes, mlkem.EncapsulationKey.as_bytes, bind_ok]
  step*
  have hsl : s.length = 1665 := by
    rw [Slice.length, s_post, Std.Array.repeat_val, List.length_replicate]; rfl
  have hb1 : ek_pq1.length = i.val := by
    rw [ek_pq1_post, s1_post, i_post]
    simp only [Slice.length, Std.Array.val_to_slice]
    exact (ek.pq : mlkem.EncapsulationKey 4#usize 1568#usize 1568#usize).bytes.property
  have hb2 : ek_t1.length = s.length - i.val := by
    rw [ek_t1_post, s2_post, hsl, i_post]
    simp only [Slice.length, Std.Array.val_to_slice]
    exact ek.ek_t.property
  obtain ⟨hv, hl⟩ := ek_pq_post4 ek_pq1 ek_t1 hb1 hb2
  rw [to_slice_mut_back_post, Std.Array.from_slice_val _ _
    (by simp only [Slice.length] at hl hsl; rw [hl, hsl]; rfl), hv, ek_pq1_post,
    ek_t1_post, s1_post, s2_post, Std.Array.val_to_slice, Std.Array.val_to_slice, specBytes_append]

/-- **`encapsulation_key_bytes` is `DeriveKeyPair`'s encapsulation key.** -/
theorem p384_encapsulation_key_bytes_spec (dk : mlkem1024_p384.DecapsulationKey) (sk : Bytes)
    (hD : PDkOk dk sk) :
    mlkem1024_p384.DecapsulationKey.encapsulation_key_bytes dk ⦃ out =>
      Hybrid.GroupHybrid.CG.DeriveKeyPair CgP384 sk = some (sk, specBytes out.val) ⦄ := by
  obtain ⟨-, e, dkB, hexp, -, -, -, -, ⟨ek, hW, heb⟩, -, hekT, -⟩ := hD
  rw [w1024_inner] at hW
  have hW := Result.ok_injective hW
  subst hW
  have he : mlkem1024_p384.DecapsulationKey.encapsulation_key_bytes dk =
      mlkem1024_p384.EncapsulationKey.to_bytes { pq := dk.pq.ek, ek_t := dk.ek_t } := by
    unfold mlkem1024_p384.DecapsulationKey.encapsulation_key_bytes
      mlkem1024_p384.EncapsulationKey.to_bytes
    simp only [mlkem1024.DecapsulationKey.encapsulation_key,
      mlkem.DecapsulationKey.encapsulation_key, bind_ok]
  rw [he]
  apply WP.spec_mono (p384_ek_to_bytes_spec _)
  intro out hout
  rw [hout]
  unfold Hybrid.GroupHybrid.CG.DeriveKeyPair
  rw [hexp, heb, hekT]
  rfl

theorem ek_clone_spec {K EK CT : Std.Usize} (e : mlkem.EncapsulationKey K EK CT) :
    mlkem.EncapsulationKey.Insts.CoreCloneClone.clone e ⦃ e' => e' = e ⦄ := by
  unfold mlkem.EncapsulationKey.Insts.CoreCloneClone.clone
  step with core.array.CloneArray.clone_spec core.clone.CloneU8 e.bytes
    (fun x _ => by simp) as ⟨a, ha⟩
  step with core.array.CloneArray.clone_spec mlkem.poly.Poly.Insts.CoreCloneClone e.t_hat
    (fun x _ => rfl) as ⟨a1, ha1⟩
  step with core.array.CloneArray.clone_spec
    (core.clone.CloneArray K mlkem.poly.Poly.Insts.CoreCloneClone) e.a_t (fun x _ => by
      obtain ⟨y, hy, hxy⟩ := Sample.ok_of_spec (core.array.CloneArray.clone_spec
        mlkem.poly.Poly.Insts.CoreCloneClone x (fun z _ => rfl))
      exact hy.trans (congrArg ok hxy.symm)) as ⟨a2, ha2⟩
  step with core.array.CloneArray.clone_spec core.clone.CloneU8 e.h
    (fun x _ => by simp) as ⟨a3, ha3⟩
  rw [← ha, ← ha1, ← ha2, ← ha3]

/-- **`encapsulation_key` is `DeriveKeyPair`'s encapsulation key**, expanded, so
`encapsulate_derand` takes it. -/
theorem p384_encapsulation_key_spec (dk : mlkem1024_p384.DecapsulationKey) (sk : Bytes)
    (hD : PDkOk dk sk) :
    mlkem1024_p384.DecapsulationKey.encapsulation_key dk ⦃ ek =>
      ∃ pk, Hybrid.GroupHybrid.CG.DeriveKeyPair CgP384 sk = some (sk, pk) ∧ PEkOk ek pk ⦄ := by
  obtain ⟨-, e, dkB, hexp, -, -, hDk, -, ⟨ek, hW, heb⟩, -, hekT, hel⟩ := hD
  unfold mlkem1024_p384.DecapsulationKey.encapsulation_key
    mlkem1024.EncapsulationKey.Insts.CoreCloneClone.clone
  simp only [mlkem1024.DecapsulationKey.encapsulation_key,
    mlkem.DecapsulationKey.encapsulation_key, bind_ok]
  step with ek_clone_spec dk.pq.ek as ⟨c, hc⟩
  subst hc
  refine ⟨e.ek_PQ ++ e.ek_T, ?_, ?_, ?_, ?_⟩
  · unfold Hybrid.GroupHybrid.CG.DeriveKeyPair
    rw [hexp]; rfl
  · rw [w1024_inner] at hW
    rw [← heb, ← hekT, ← Result.ok_injective hW]
  · obtain ⟨ek', hW', hE, -⟩ := hDk
    rw [w1024_inner] at hW'
    rw [← Result.ok_injective hW'] at hE
    exact hE
  · rw [hekT]; exact hel

theorem ekT_bytes (bytes : Std.Array Std.U8 1665#usize) :
    specBytes (ekT bytes).val = (specBytes bytes.val).drop 1568 := by
  rw [← specBytes_drop]; simp [ekT]

/-- **`from_bytes` accepts exactly the valid encapsulation keys**: FIPS 203 §7.2's check passes on
`ek_PQ` and `ek_T` has a shared secret, so it is an element. -/
theorem p384_from_bytes_spec (bytes : Std.Array Std.U8 1665#usize)
    (hF : Fills (ekRho 4 (slice (specBytes bytes.val) 0 1568)) 4) :
    mlkem1024_p384.EncapsulationKey.from_bytes bytes ⦃ r => match r with
      | .Ok ek => encapsKeyCheck MLKEM1024 ((specBytes bytes.val).take 1568) = true ∧
          PEkOk ek (specBytes bytes.val)
      | .Err e => e = .InvalidEncapsulationKey ∧
          (encapsKeyCheck MLKEM1024 ((specBytes bytes.val).take 1568) = false ∨
            CgP384.Group_T.ElementToSharedSecret ((specBytes bytes.val).drop 1568) = none) ⦄ := by
  obtain ⟨p, hp, hres⟩ := Sample.ok_of_spec
    (ecc_p384.element_to_shared_secret_spec (ekT bytes).to_slice)
  rw [← specBytes_toBytes, Std.Array.val_to_slice, ekT_bytes] at hres
  apply WP.spec_mono (p384_ek_from_bytes_spec bytes hF p hp)
  intro r hr
  rw [slice_zero] at hr
  have he : CgP384.Group_T.ElementToSharedSecret ((specBytes bytes.val).drop 1568) =
    Ecc.Spec.P384.nominalGroup.elementToSharedSecret ((specBytes bytes.val).drop 1568) := rfl
  cases hS : Ecc.Spec.P384.nominalGroup.elementToSharedSecret ((specBytes bytes.val).drop 1568) with
  | none =>
    rw [hS] at hres
    obtain ⟨e, rfl⟩ := hres
    dsimp only at hr
    subst hr
    exact ⟨rfl, Or.inr (he.trans hS)⟩
  | some z =>
    rw [hS] at hres
    obtain ⟨o, rfl, -⟩ := hres
    dsimp only at hr
    cases r with
    | Err e => exact ⟨hr.2, Or.inl hr.1⟩
    | Ok ek =>
      obtain ⟨h1, h2, h3, h4⟩ := hr
      refine ⟨h1, ?_, h3, ?_⟩
      · rw [h2, h4, ekT_bytes, List.take_append_drop]
      · rw [h4, ekT_bytes]
        unfold ElemOk
        rw [ecc_p384.group_ess_eq] at hS
        cases hP : ecc_p384.elementPoint ((specBytes bytes.val).drop 1568) with
        | none => rw [hP] at hS; cases hS
        | some P => exact ⟨P, rfl⟩

/-! ## Encapsulation -/

/-- **`encapsulate_derand` is the CG framework's `EncapsDerand`**, and returns
`RejectionSamplingFailed` exactly where `RandomScalar` raises its exception. -/
theorem p384_encapsulate_derand_spec (ek : mlkem1024_p384.EncapsulationKey) (pk : Bytes)
    (hE : PEkOk ek pk) (rand : Std.Array Std.U8 80#usize) :
    mlkem1024_p384.EncapsulationKey.encapsulate_derand ek rand ⦃ r => match r with
      | .Ok p => Hybrid.GroupHybrid.CG.EncapsDerand CgP384 pk (specBytes rand.val) =
          some (specBytes p.2.val, specBytes p.1.val)
      | .Err e => e = .RejectionSamplingFailed ∧
          Hybrid.GroupHybrid.CG.EncapsDerand CgP384 pk (specBytes rand.val) = none ⦄ := by
  obtain ⟨rfl, hEk, hT⟩ := hE
  set ekPQ := specBytes (ek.pq : mlkem.EncapsulationKey 4#usize 1568#usize 1568#usize).bytes.val
    with hekPQ
  have hl1 : ekPQ.length = 1568 := by simp [hekPQ, specBytes]
  have hl2 : (specBytes ek.ek_t.val).length = 97 := by simp [specBytes]
  have hspk : Hybrid.split CgP384.KEM_PQ.Nek CgP384.Group_T.Nelem (ekPQ ++ specBytes ek.ek_t.val) =
      some (ekPQ, specBytes ek.ek_t.val) := by
    rw [show Hybrid.split CgP384.KEM_PQ.Nek CgP384.Group_T.Nelem (ekPQ ++ specBytes ek.ek_t.val) =
      some ((ekPQ ++ specBytes ek.ek_t.val).take 1568, (ekPQ ++ specBytes ek.ek_t.val).drop 1568)
      from split_some (N1 := 1568) (N2 := 97) (by rw [List.length_append, hl1, hl2]),
      List.take_left' hl1, List.drop_left' hl1]
  have hsr : Hybrid.split CgP384.KEM_PQ.Nrandom CgP384.Group_T.Nseed (specBytes rand.val) =
      some ((specBytes rand.val).take 32, (specBytes rand.val).drop 32) :=
    split_some (N1 := 32) (N2 := 48) (by simp [specBytes])
  unfold mlkem1024_p384.EncapsulationKey.encapsulate_derand
  step*
  rw [o_post]
  simp only [core.option.Option.expect, Result.ofOption, bind_ok]
  have hsv : s.val = rand.val := by rw [s_post]; simp
  have hbl : b.length = 48 := by simp [Slice.length, o_post2, hsv]
  have ha : specBytes a.val = (specBytes rand.val).take 32 := by
    rw [o_post1, hsv, specBytes_take]
  have hb : specBytes b.val = (specBytes rand.val).drop 32 := by
    rw [o_post2, hsv, specBytes_drop]
  rw [← ha, ← hb] at hsr
  step with random_scalar_step b hbl as ⟨sc, hsc⟩
  unfold Hybrid.GroupHybrid.CG.EncapsDerand Hybrid.GroupHybrid.prepareEncapsGDerand
  simp only [hspk, hsr, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  cases hR : CgP384.Group_T.RandomScalar (specBytes b.val) with
  | none =>
    rw [hR] at hsc
    subst hsc
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      mlkem1024_p384.EncapsulationKey.encapsulate_derand.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
  | some kb =>
    rw [hR] at hsc
    obtain ⟨k, rfl, hk⟩ := hsc
    simp only [core.result.Result.map_err, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    step with generator_step as ⟨g, hg⟩
    rw [show lift g.to_slice = ok g.to_slice from rfl, bind_ok]
    step with exp_ok_step g (by rw [hg]; exact elemOk_g) hk as ⟨r1, ct_t, hr1, hct⟩
    subst hr1
    rw [hg] at hct
    simp only [core.result.Result.expect, bind_ok]
    step with shared_point_step ek.ek_t hT hk as ⟨r2, ss_t, q, hr2, hq, hss⟩
    subst hr2
    simp only [bind_ok]
    obtain ⟨z, hz, -⟩ := Sample.ok_of_spec (wipe_scalar_spec k)
    rw [hz, bind_ok]
    step with mlkem1024_encapsulate_derand_spec ek.pq hEk a as ⟨ct_pq, ss_pq, hkem⟩
    obtain ⟨ss, hss1, hss2⟩ := mlkem1024_p384_combiner_spec ss_pq ss_t ct_t ek.ek_t
    simp only [hss1, bind_ok]
    have hkem' : CgP384.KEM_PQ.EncapsDerand ekPQ (specBytes a.val) =
        some (specBytes ss_pq.val, specBytes ct_pq.val) := hkem
    simp only [hkem', hct, hq, hss, Option.bind_some]
    step*
    · rw [out_pq_post, s3_post, i_post, Slice.length, Std.Array.val_to_slice, ct_pq.property]; rfl
    · have : s2.length = 1665 := by
        rw [Slice.length, s2_post, Std.Array.repeat_val, List.length_replicate]; rfl
      rw [out_pq_post1, s4_post, i_post, this, Slice.length, Std.Array.val_to_slice, ct_t.property]
      rfl
    have hsl : s2.length = 1665 := by
      rw [Slice.length, s2_post, Std.Array.repeat_val, List.length_replicate]; rfl
    have hb1 : out_pq1.length = i.val := by
      rw [out_pq1_post, s3_post, i_post, Slice.length, Std.Array.val_to_slice, ct_pq.property]; rfl
    have hb2 : out_t1.length = s2.length - i.val := by
      rw [out_t1_post, s4_post, i_post, hsl, Slice.length, Std.Array.val_to_slice, ct_t.property]
      rfl
    obtain ⟨hv, hl⟩ := out_pq_post4 out_pq1 out_t1 hb1 hb2
    rw [to_slice_mut_back_post, Std.Array.from_slice_val _ _
      (by simp only [Slice.length] at hl hsl; rw [hl, hsl]; rfl), hv, out_pq1_post, out_t1_post,
      s3_post, s4_post, Std.Array.val_to_slice, Std.Array.val_to_slice, specBytes_append, hss2]

/-! ## Decapsulation -/

/-- ML-KEM-1024's `Decaps` from a 64-byte seed is `Decaps_internal` of the key it expands to: the
expanded key passes FIPS 203 §7.3's checks. -/
theorem kem_decaps_eq {seed ek dkB ct : Bytes} {dk : mlkem1024.DecapsulationKey}
    (hs : seed.length = 64) (hc : ct.length = 1568)
    (hkg : KeyGen_internal MLKEM1024 (slice seed 0 32) (slice seed 32 64) = some (ek, dkB))
    (hDk : DkOk W1024 dk dkB) (hlen : dkB.length = 3168) :
    CgP384.KEM_PQ.Decaps seed ct = Decaps_internal MLKEM1024 dkB ct := by
  have hchk : decapsInputCheck MLKEM1024 dkB ct = true := by
    obtain ⟨e, -, ⟨-, -, hh⟩, h1, h2, -⟩ := hDk
    have h1' : specBytes e.bytes.val = slice dkB 1536 3104 := h1
    have h2' : specBytes e.h.val = slice dkB 3104 3136 := h2
    have h3 : H (slice dkB 1536 3104) = slice dkB 3104 3136 := by rw [← h1', ← hh, h2']
    simp only [decapsInputCheck, decapsKeyCheck, Bool.and_eq_true, beq_iff_eq]
    exact ⟨hc, hlen, h3⟩
  show (do
    if seed.length != 64 then none
    let (_, dkExpanded) ← KeyGen_internal MLKEM1024 (slice seed 0 32) (slice seed 32 64)
    MlKem.Decaps MLKEM1024 dkExpanded ct) = _
  rw [hkg]
  simp [hs, MlKem.Decaps, hchk]

/-- **`decapsulate` is the CG framework's `Decaps`**, and returns `InvalidCiphertext` exactly where
the group rejects `ct_T`. -/
theorem p384_decapsulate_spec (dk : mlkem1024_p384.DecapsulationKey) (sk : Bytes)
    (hD : PDkOk dk sk) (ct : Std.Array Std.U8 1665#usize) :
    mlkem1024_p384.DecapsulationKey.decapsulate dk ct ⦃ r => match r with
      | .Ok ss => Hybrid.GroupHybrid.CG.Decaps CgP384 sk (specBytes ct.val) =
          some (specBytes ss.val)
      | .Err e => e = .InvalidCiphertext ∧
          Hybrid.GroupHybrid.CG.Decaps CgP384 sk (specBytes ct.val) = none ⦄ := by
  obtain ⟨-, e, dkB, hexp, hsl, hkg, hDk, hlen, -, hk, hekT, -⟩ := hD
  obtain ⟨p, hp, hres⟩ := Sample.ok_of_spec (exp_step (ctT ct) hk)
  have hT : specBytes (ctT ct).val = (specBytes ct.val).drop 1568 := by
    rw [← specBytes_drop]; simp [ctT]
  have hPQ : specBytes (ctPQ ct).val = (specBytes ct.val).take 1568 := by
    rw [← specBytes_take]; simp [ctPQ]
  have hsc : Hybrid.split CgP384.KEM_PQ.Nct CgP384.Group_T.Nelem (specBytes ct.val) =
      some (specBytes (ctPQ ct).val, specBytes (ctT ct).val) := by
    rw [hT, hPQ]
    exact split_some (N1 := 1568) (N2 := 97) (by simp [specBytes])
  have hdec := kem_decaps_eq (ct := specBytes (ctPQ ct).val) hsl (by simp [specBytes]) hkg hDk hlen
  apply WP.spec_mono (decapsulate_single dk dkB hDk ct p hp)
  intro r hr
  unfold Hybrid.GroupHybrid.CG.Decaps Hybrid.GroupHybrid.prepareDecapsG
  simp only [hsc, hexp, hdec, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  cases hE : CgP384.Group_T.Exp (specBytes (ctT ct).val) e.dk_T with
  | none =>
    rw [hE] at hres
    obtain ⟨err, rfl⟩ := hres
    have hr' : r = .Err .InvalidCiphertext := hr
    subst hr'
    refine ⟨rfl, ?_⟩
    cases Decaps_internal MLKEM1024 dkB (specBytes (ctPQ ct).val) <;> rfl
  | some q =>
    rw [hE] at hres
    obtain ⟨o, rfl, ho⟩ := hres
    obtain ⟨ss, sp, rfl, hsp, hss⟩ := hr
    have hz := (group_exp_elem hE).2
    simp only [hsp, hz, Option.bind_some]
    rw [hss, specBytes_take, specBytes_drop, ho, hekT]

/-- **`decapsulate_batch` is the CG framework's `Decaps` of each ciphertext**, for up to 256 of
them. -/
theorem p384_decapsulate_batch_spec {B : Std.Usize} (dk : mlkem1024_p384.DecapsulationKey)
    (sk : Bytes) (hD : PDkOk dk sk) (cts : Std.Array (Std.Array Std.U8 1665#usize) B)
    (hB : B.val ≤ 256) :
    mlkem1024_p384.DecapsulationKey.decapsulate_batch dk cts ⦃ out =>
      ∀ i < B.val, ∀ c r, cts.val[i]? = some c → out.val[i]? = some r → match r with
        | .Ok ss => Hybrid.GroupHybrid.CG.Decaps CgP384 sk (specBytes c.val) =
            some (specBytes ss.val)
        | .Err e => e = .InvalidCiphertext ∧
            Hybrid.GroupHybrid.CG.Decaps CgP384 sk (specBytes c.val) = none ⦄ := by
  have hD' := hD
  obtain ⟨-, e, dkB, -, -, -, hDk, -, -, ⟨a, ha, -⟩, -⟩ := hD'
  apply WP.spec_mono (decapsulate_batch_spec dk dkB hDk ha cts hB)
  intro out hout i hi c r hc hr
  obtain ⟨r1, h1, e1⟩ := Sample.ok_of_spec (hout i hi c r hc hr)
  obtain ⟨r2, h2, e2⟩ := Sample.ok_of_spec (p384_decapsulate_spec dk sk hD c)
  rw [h1] at h2
  obtain rfl := Result.ok_injective h2
  rw [← e1]
  exact e2

end XwingMlkemCrate
