/-
The `Drop` impls that wipe secrets (`src/handshake.rs`, `src/onion/ntor.rs`, `src/cgo.rs`): each
overwrites its secret fields with zero octets and keeps the others. The ntor, ntor3 and hs-ntor
clients wipe their ephemeral secret `x` (tor-spec section 5.1.4, proposal 332, rend-spec-v3
section 3.4.1), ntor3 also its `B·x` share, CREATE_FAST its `X` (tor-spec section 5.1.3), and a
CGO state its nonce and tag (proposal 359). A drop that missed a field would leave key material
in freed memory.
-/
import AnonRpcTor.Funs

open Aeneas Aeneas.Std Result anon_rpc_tor

namespace AnonRpcTor.Proofs.KeyWipe

theorem zeroed {N : Std.Usize} (a : Std.Array Std.U8 N) (s f : Slice Std.U8) (hs : s.val = a.val)
    (hf : f.val = List.replicate s.length 0#u8) :
    (Std.Array.from_slice a f).val = List.replicate N.val 0#u8 := by
  have hl : s.length = N.val := by simp [Slice.length, hs, a.property]
  rw [Std.Array.from_slice_val _ _ (by rw [hf]; simp [hl]), hf, hl]

theorem ntor_drop_spec (self : handshake.NtorClient) :
    handshake.NtorClient.Insts.CoreOpsDropDrop.drop self ⦃ r =>
      r.secret.val = List.replicate 32 0#u8 ∧ r.relay = self.relay ∧ r.public = self.public ⦄ := by
  unfold handshake.NtorClient.Insts.CoreOpsDropDrop.drop
  step with Std.Array.to_slice_mut_spec as ⟨s, back, hs, hb⟩
  step with core.slice.Slice.fill.spec core.clone.CloneU8 s 0#u8 (by simp) as ⟨f, _, hf⟩
  subst hb
  try simp only [WP.spec_ok]
  and_intros <;> first | rfl | exact zeroed _ _ _ hs hf

theorem hs_ntor_drop_spec (self : onion.ntor.HsNtorClient) :
    onion.ntor.HsNtorClient.Insts.CoreOpsDropDrop.drop self ⦃ r =>
      r.secret.val = List.replicate 32 0#u8 ∧ r.service = self.service ∧
        r.public = self.public ⦄ := by
  unfold onion.ntor.HsNtorClient.Insts.CoreOpsDropDrop.drop
  step with Std.Array.to_slice_mut_spec as ⟨s, back, hs, hb⟩
  step with core.slice.Slice.fill.spec core.clone.CloneU8 s 0#u8 (by simp) as ⟨f, _, hf⟩
  subst hb
  try simp only [WP.spec_ok]
  and_intros <;> first | rfl | exact zeroed _ _ _ hs hf

theorem fast_drop_spec (self : handshake.FastClient) :
    handshake.FastClient.Insts.CoreOpsDropDrop.drop self ⦃ r =>
      r.entropy.val = List.replicate 20 0#u8 ⦄ := by
  unfold handshake.FastClient.Insts.CoreOpsDropDrop.drop
  step with Std.Array.to_slice_mut_spec as ⟨s, back, hs, hb⟩
  step with core.slice.Slice.fill.spec core.clone.CloneU8 s 0#u8 (by simp) as ⟨f, _, hf⟩
  subst hb
  try simp only [WP.spec_ok]
  exact zeroed _ _ _ hs hf

theorem ntor3_drop_spec (self : handshake.Ntor3Client) :
    handshake.Ntor3Client.Insts.CoreOpsDropDrop.drop self ⦃ r =>
      r.secret.val = List.replicate 32 0#u8 ∧ r.shared_b.val = List.replicate 32 0#u8 ∧
        r.relay = self.relay ∧ r.public = self.public ∧ r.message_mac = self.message_mac ⦄ := by
  unfold handshake.Ntor3Client.Insts.CoreOpsDropDrop.drop
  step with Std.Array.to_slice_mut_spec as ⟨s, back, hs, hb⟩
  step with core.slice.Slice.fill.spec core.clone.CloneU8 s 0#u8 (by simp) as ⟨f, _, hf⟩
  step with Std.Array.to_slice_mut_spec as ⟨s2, back2, hs2, hb2⟩
  step with core.slice.Slice.fill.spec core.clone.CloneU8 s2 0#u8 (by simp) as ⟨f2, _, hf2⟩
  subst hb hb2
  try simp only [WP.spec_ok]
  and_intros <;> first | rfl | exact zeroed _ _ _ hs hf | exact zeroed _ _ _ hs2 hf2

/-- `ct_wipe`'s array wipe of octets: every octet becomes the default, zero. -/
theorem wipe_u8_spec {N : Std.Usize} (a : Std.Array Std.U8 N) :
    Array.Insts.Ct_wipeWipeWipe.wipe (ct_wipe.wipe.Wipe.Blanket U8.Insts.Ct_wipeWipePlain) a
      ⦃ r => r.val = List.replicate N.val 0#u8 ⦄ := by
  have hm : ∀ l : List Std.U8,
      l.mapM (ct_wipe.wipe.Wipe.Blanket U8.Insts.Ct_wipeWipePlain).wipe =
        ok (List.replicate l.length 0#u8) := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.mapM_cons, ih]
      simp only [ct_wipe.wipe.Wipe.Blanket.wipe, List.length_cons, List.replicate_succ]
      simp [Functor.map]
      rfl
  unfold Array.Insts.Ct_wipeWipeWipe.wipe
  rw [hm, bind_ok, dif_pos (by simp [a.property])]
  simp [WP.spec_ok, a.property]

theorem cgo_state_drop_spec {D : Type} (self : cgo.CgoState D) :
    cgo.CgoState.Insts.CoreOpsDropDrop.drop self ⦃ r =>
      r.nonce.val = List.replicate 16 0#u8 ∧ r.tag.val = List.replicate 16 0#u8 ∧
        r.uiv = self.uiv ⦄ := by
  unfold cgo.CgoState.Insts.CoreOpsDropDrop.drop
  step with wipe_u8_spec self.nonce as ⟨n, hn⟩
  step with wipe_u8_spec self.tag as ⟨t, ht⟩
  try simp only [WP.spec_ok]
  and_intros <;> first | rfl | exact hn | exact ht

end AnonRpcTor.Proofs.KeyWipe
