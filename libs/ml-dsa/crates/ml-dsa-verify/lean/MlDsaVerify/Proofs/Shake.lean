/-
SHAKE256 as `src/verify.rs` drives it through `Shake256::update` and `Squeezing::squeeze`:
updates over pieces absorb their concatenation, and the bytes squeezed first are FIPS 204's `H`
(§3.7) of it, from keccak-kmac's `absorb_api`, `finalize_api` and `squeeze_then`.
-/
import MlDsaVerify.Proofs.Keccak

open Aeneas Aeneas.Std Result
open MlDsa.Spec

namespace MlDsaVerify

theorem ok_of_bind {α β : Type} {m : Result α} {K : α → Result β} {r : β}
    (h : Std.bind m K = ok r) : ∃ p, m = ok p ∧ K p = ok r := by
  cases m with
  | ret p => exact ⟨p, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

/-- A `Shake256` that has absorbed the bytes `B`. -/
def HAbs (h : keccak_kmac.fips202.Shake256) (B : Bytes) : Prop :=
  keccak_kmac.Sponge.Absorbed (R := 136#usize) h B

/-- A SHAKE256 reader over `B` at its first output byte. -/
def HRead (q : keccak_kmac.sponge.Squeezing 136#usize) (B : Bytes) : Prop :=
  keccak_kmac.Sponge.Squeezed q (keccak_kmac.Multi.padded 136 0x1f B) 0

theorem h_new : keccak_kmac.fips202.Shake256.new ⦃ h => HAbs h [] ⦄ := by
  obtain ⟨a, ha, hA⟩ := keccak_kmac.Sponge.new_spec 136#usize (by decide)
    (keccak_kmac.Sponge.rate_valid _ (by decide) (by decide) (by decide))
  simp only [keccak_kmac.fips202.Shake256.new, ha, bind_ok, WP.spec_ok]
  exact hA

theorem h_update (h : keccak_kmac.fips202.Shake256) (B : Bytes) (hh : HAbs h B)
    (s : Slice Std.U8) :
    keccak_kmac.fips202.Shake256.update h s ⦃ h' => HAbs h' (B ++ bytesOf s.val) ⦄ := by
  obtain ⟨a, ha, hA⟩ := keccak_kmac.Sponge.absorb_api (R := 136#usize) h B s (by decide) hh
  simp only [keccak_kmac.fips202.Shake256.update, ha, bind_ok, WP.spec_ok]
  rw [HAbs, bytesOf_b8]
  exact hA

theorem h_finalize (h : keccak_kmac.fips202.Shake256) (B : Bytes) (hh : HAbs h B) :
    keccak_kmac.fips202.Shake256.finalize h ⦃ q => HRead q B ⦄ := by
  obtain ⟨q, hq, hQ⟩ := keccak_kmac.Sponge.finalize_api (R := 136#usize) h B
    keccak_kmac.sponge.Domain.SHAKE (by decide) hh
  simp only [keccak_kmac.fips202.Shake256.finalize, hq, WP.spec_ok]
  rw [keccak_kmac.Sponge.b8_shake] at hQ
  exact hQ

theorem H_length (B : Bytes) (n : Nat) : (H B n).length = n := by
  rw [H, SHAKE256, Keccak.SpongeBytes.shake256_hash]
  exact keccak_kmac.Sponge.hash_len 136 (by decide) _ _ _

/-- `squeeze` on a fresh reader writes `H(B, |out|)`. -/
theorem h_squeeze (q : keccak_kmac.sponge.Squeezing 136#usize) (B : Bytes) (hq : HRead q B)
    (out : Slice Std.U8) :
    keccak_kmac.sponge.Squeezing.squeeze q out ⦃ p =>
      p.2.val.length = out.val.length ∧ bytesOf p.2.val = H B out.val.length ⦄ := by
  classical
  let P : keccak_kmac.sponge.Squeezing 136#usize × Slice Std.U8 → Prop := fun p =>
    p.2.val.length = out.val.length ∧ bytesOf p.2.val = H B out.val.length
  have key := keccak_kmac.Sponge.squeeze_then q (keccak_kmac.Multi.padded 136 0x1f B) 0 out
    (fun p => if P p then ok () else fail .panic) (ok ()) (by decide) (by decide) hq
    (fun q' o' hl _ hb => ?_)
  · obtain ⟨p, hp, hK⟩ := ok_of_bind key
    rw [hp, WP.spec_ok]
    by_contra hn
    rw [ite_eq_right_of_eq_false _ _ (eq_false hn)] at hK
    simp at hK
  · rw [ite_eq_left_of_eq_true _ _ (eq_true _)]
    refine ⟨hl, ?_⟩
    have hj : ∀ j < out.val.length, (H B out.val.length)[j]! =
        keccak_kmac.Sponge.sqByte 136 (keccak_kmac.Multi.padded 136 0x1f B) 0 (0 + j) := by
      intro j hj
      have e := keccak_kmac.Multi.stream_shake256 (toByteArray B) out.val.length j hj
      rw [keccak_kmac.Sponge.b8_shake, toByteArray_toList] at e
      rw [Nat.zero_add]
      exact e
    show bytesOf o'.val = H B out.val.length
    have hlen := H_length B out.val.length
    rw [bytesOf_b8]
    apply List.ext_getElem (by rw [List.length_map, hl, hlen])
    intro j h1 h2
    rw [List.length_map, hl] at h1
    have hj1 : j < o'.val.length := by rw [hl]; exact h1
    rw [List.getElem_map, ← getElem!_pos o'.val j hj1, hb j h1,
      ← getElem!_pos (H B out.val.length) j h2, hj j h1]
    rfl

end MlDsaVerify
