/-
SHAKE128's and SHAKE256's output lengths, and the prefix property FIPS 202 §6.2 remarks on: an
XOF's longer output extends its shorter one, because the sponge reads both from one stream
(`Keccak.SpongeBytes.hash`, through `Sponge.stream_eq`). The specification's `XOF` recomputes a
longer prefix as it squeezes, and the code squeezes whole blocks, so both rest on it.

The last lemmas show the `ct_wipe` calls on byte arrays return, so that `step` passes over them.
-/
import MlKemCrate.Proofs.Keccak

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem

namespace MlKemCrate.Sample

theorem hash_take (R : Nat) (hR : 0 < R) (d : UInt8) (M : Bytes) (ℓ ℓ' : Nat) (h : ℓ ≤ ℓ') :
    Keccak.SpongeBytes.hash R d M ℓ = (Keccak.SpongeBytes.hash R d M ℓ').take ℓ := by
  rw [keccak_kmac.Sponge.stream_eq R hR, keccak_kmac.Sponge.stream_eq R hR]
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp

theorem SHAKE128_hash (M : Bytes) (ℓ : Nat) :
    SHAKE128 M ℓ = Keccak.SpongeBytes.hash 168 0x1f M ℓ := Keccak.SpongeBytes.shake128_hash _ _

theorem SHAKE256_hash (M : Bytes) (ℓ : Nat) :
    SHAKE256 M ℓ = Keccak.SpongeBytes.hash 136 0x1f M ℓ := Keccak.SpongeBytes.shake256_hash _ _

theorem SHAKE128_prefix (M : Bytes) (ℓ ℓ' : Nat) (h : ℓ ≤ ℓ') :
    SHAKE128 M ℓ = (SHAKE128 M ℓ').take ℓ := by
  rw [SHAKE128_hash, SHAKE128_hash, ← hash_take 168 (by decide) _ _ _ _ h]

theorem SHAKE128_length (M : Bytes) (ℓ : Nat) : (SHAKE128 M ℓ).length = ℓ := by
  rw [SHAKE128_hash, keccak_kmac.Sponge.hash_len 168 (by decide)]

theorem SHAKE256_prefix (M : Bytes) (ℓ ℓ' : Nat) (h : ℓ ≤ ℓ') :
    SHAKE256 M ℓ = (SHAKE256 M ℓ').take ℓ := by
  rw [SHAKE256_hash, SHAKE256_hash, ← hash_take 136 (by decide) _ _ _ _ h]

theorem SHAKE256_length (M : Bytes) (ℓ : Nat) : (SHAKE256 M ℓ).length = ℓ := by
  rw [SHAKE256_hash, keccak_kmac.Sponge.hash_len 136 (by decide)]

theorem mapM_ok {α β : Type} (f : α → Result β) (h : ∀ x, ∃ y, f x = ok y) :
    ∀ l : List α, ∃ l', l.mapM f = ok l' ∧ l'.length = l.length
  | [] => ⟨[], rfl, rfl⟩
  | x :: l => by
    obtain ⟨y, hy⟩ := h x
    obtain ⟨l', hl', hlen⟩ := mapM_ok f h l
    refine ⟨y :: l', ?_, by simp [hlen]⟩
    rw [List.mapM_cons, hy, hl']
    simp only [bind_tc_ok]
    rfl

theorem wipe_array {T : Type} {N : Std.Usize} (W : ml_kem.ct_wipe.wipe.Wipe T)
    (hW : ∀ x, ∃ y, W.wipe x = ok y) (a : Std.Array T N) :
    ∃ b, Array.Insts.Ct_wipeWipeWipe.wipe W a = ok b := by
  unfold Array.Insts.Ct_wipeWipeWipe.wipe
  obtain ⟨l', hl', hlen⟩ := mapM_ok _ hW a.val
  rw [hl']
  have : l'.length = N.val := by rw [hlen]; exact a.property
  exact ⟨Array.from l' this, by simp [this]⟩

theorem wipe_u8_ok {N : Std.Usize} (a : Std.Array Std.U8 N) :
    ∃ b, Array.Insts.Ct_wipeWipeWipe.wipe
      (ml_kem.ct_wipe.wipe.Wipe.Blanket ml_kem.U8.Insts.Ct_wipeWipePlain) a = ok b :=
  wipe_array _ (fun _ => ⟨_, rfl⟩) a

@[step]
theorem wipe_u8_array {N : Std.Usize} (a : Std.Array Std.U8 N) :
    Array.Insts.Ct_wipeWipeWipe.wipe
      (ml_kem.ct_wipe.wipe.Wipe.Blanket ml_kem.U8.Insts.Ct_wipeWipePlain) a
      ⦃ _ => True ⦄ := by
  obtain ⟨b, hb⟩ := wipe_u8_ok a
  rw [hb]; simp

@[step]
theorem wipe_u8_array2 {N M : Std.Usize} (a : Std.Array (Std.Array Std.U8 M) N) :
    Array.Insts.Ct_wipeWipeWipe.wipe (ml_kem.Array.Insts.Ct_wipeWipeWipe M
      (ml_kem.ct_wipe.wipe.Wipe.Blanket ml_kem.U8.Insts.Ct_wipeWipePlain)) a
      ⦃ _ => True ⦄ := by
  obtain ⟨b, hb⟩ := wipe_array (ml_kem.Array.Insts.Ct_wipeWipeWipe M
    (ml_kem.ct_wipe.wipe.Wipe.Blanket ml_kem.U8.Insts.Ct_wipeWipePlain))
    (fun x => wipe_u8_ok x) a
  rw [hb]; simp

/-- A specification that holds of `m` makes `m` return. -/
theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ x => P x ⦄) :
    ∃ x, m = ok x ∧ P x := by
  cases m with
  | ret r => exact ⟨r, rfl, (WP.spec_ok r).mp h⟩
  | vis i k => exact absurd h (by simp [WP.spec_vis])
  | div => exact absurd h (by simp [WP.spec_div])

end MlKemCrate.Sample
