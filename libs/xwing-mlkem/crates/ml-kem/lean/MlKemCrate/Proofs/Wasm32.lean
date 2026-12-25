/-
ML-KEM on wasm32 with `simd128`. The extraction covers the crate again over keccak-kmac's wasm32
build (`MlKemCrate.Wasm32.FunsExternal`). Two functions have a `#[cfg]`: `decompress10` runs the
fused form where the host runs the split one, and `opaque` returns its word where the host passes it
through ct-choice's barrier, which returns it too. Both forms of `decompress10` meet the same
specification, whose output fixes every coefficient, so the two are equal
(`decompress10_split_eq_fused`). keccak-kmac's package proves its wasm32 build equal to the host's,
so sha2-hmac's `carry` proves every function equal to the host's, and the host's theorems hold here.
-/
import MlKemCrate.Wasm32.Funs
import MlKemCrate.Proofs.MlKemApi
import KeccakKmac.Proofs.Targets
import Sha2Hmac.Carry

open Aeneas Aeneas.Std Result

namespace MlKemCrate

/-- A coefficient in `[0, q)` is fixed by its residue. -/
theorem coeff_inj {x y : Std.I16} (hx : 0 ≤ x.val ∧ x.val < 3329) (hy : 0 ≤ y.val ∧ y.val < 3329)
    (h : coeff x = coeff y) : x = y := by
  have h' := congrArg Fin.val h
  simp only [coeff, zq] at h'
  have ex : x.val % 3329 = x.val := Int.emod_eq_of_lt hx.1 hx.2
  have ey : y.val % 3329 = y.val := Int.emod_eq_of_lt hy.1 hy.2
  rw [ex, ey] at h'
  exact IScalar.eq_of_val_eq (by omega)

/-- A polynomial whose coefficients lie in `[0, q)` is fixed by the specification's polynomial. -/
theorem poly_eq_of_polyOf {p r : ml_kem.mlkem.poly.Poly}
    (hp : ∀ i < 256, 0 ≤ (p.val[i]!).val ∧ (p.val[i]!).val < 3329)
    (hr : ∀ i < 256, 0 ≤ (r.val[i]!).val ∧ (r.val[i]!).val < 3329)
    (h : polyOf p = polyOf r) : p = r := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem (by rw [p.property, r.property])
  intro i hi _
  have hi' : i < 256 := by rw [p.property] at hi; exact hi
  have hc : coeff (p.val[i]!) = coeff (r.val[i]!) := by
    have := congrArg (fun v => v[i]'hi') h
    simpa only [polyOf, Vector.getElem_ofFn] using this
  have e := coeff_inj (hp i hi') (hr i hi') hc
  rwa [getElem!_pos p.val i hi, getElem!_pos r.val i (by rw [r.property]; exact hi')] at e

/-- The split and the fused `decompress10` are the same function. -/
theorem decompress10_split_eq_fused :
    @ml_kem.mlkem.encode.decompress10_split = @ml_kem.mlkem.encode.decompress10_fused := by
  funext bytes
  obtain ⟨p, hp, hpP, hpR⟩ := eq_ok_of_spec (Encode.decompress10_split_spec bytes)
  obtain ⟨r, hr, hrP, hrR⟩ := eq_ok_of_spec (Encode.decompress10_fused_spec bytes)
  rw [hp, hr, poly_eq_of_polyOf hpR hrR (hpP.trans hrP.symm)]

end MlKemCrate

namespace ml_kem.wasm32

theorem keccak_kmac.fips202.Sha3_512.finalize.host_eq :
    @keccak_kmac.fips202.Sha3_512.finalize = @_root_.keccak_kmac.fips202.Sha3_512.finalize :=
  _root_.keccak_kmac.wasm32.fips202.Sha3_512.finalize.host_eq

theorem keccak_kmac.fips202.Sha3_512.new.host_eq :
    @keccak_kmac.fips202.Sha3_512.new = @_root_.keccak_kmac.fips202.Sha3_512.new :=
  _root_.keccak_kmac.wasm32.fips202.Sha3_512.new.host_eq

theorem keccak_kmac.fips202.Sha3_512.update.host_eq :
    @keccak_kmac.fips202.Sha3_512.update = @_root_.keccak_kmac.fips202.Sha3_512.update :=
  _root_.keccak_kmac.wasm32.fips202.Sha3_512.update.host_eq

theorem keccak_kmac.fips202.Shake128.finalize.host_eq :
    @keccak_kmac.fips202.Shake128.finalize = @_root_.keccak_kmac.fips202.Shake128.finalize :=
  _root_.keccak_kmac.wasm32.fips202.Shake128.finalize.host_eq

theorem keccak_kmac.fips202.Shake128.new.host_eq :
    @keccak_kmac.fips202.Shake128.new = @_root_.keccak_kmac.fips202.Shake128.new :=
  _root_.keccak_kmac.wasm32.fips202.Shake128.new.host_eq

theorem keccak_kmac.fips202.Shake128.update.host_eq :
    @keccak_kmac.fips202.Shake128.update = @_root_.keccak_kmac.fips202.Shake128.update :=
  _root_.keccak_kmac.wasm32.fips202.Shake128.update.host_eq

theorem keccak_kmac.fips202.Shake256.finalize.host_eq :
    @keccak_kmac.fips202.Shake256.finalize = @_root_.keccak_kmac.fips202.Shake256.finalize :=
  _root_.keccak_kmac.wasm32.fips202.Shake256.finalize.host_eq

theorem keccak_kmac.fips202.Shake256.new.host_eq :
    @keccak_kmac.fips202.Shake256.new = @_root_.keccak_kmac.fips202.Shake256.new :=
  _root_.keccak_kmac.wasm32.fips202.Shake256.new.host_eq

theorem keccak_kmac.fips202.Shake256.update.host_eq :
    @keccak_kmac.fips202.Shake256.update = @_root_.keccak_kmac.fips202.Shake256.update :=
  _root_.keccak_kmac.wasm32.fips202.Shake256.update.host_eq

theorem keccak_kmac.fips202.sha3_256.host_eq :
    @keccak_kmac.fips202.sha3_256 = @_root_.keccak_kmac.fips202.sha3_256 :=
  _root_.keccak_kmac.wasm32.fips202.sha3_256.host_eq

theorem keccak_kmac.sponge.Squeezing.squeeze.host_eq :
    @keccak_kmac.sponge.Squeezing.squeeze = @_root_.keccak_kmac.sponge.Squeezing.squeeze :=
  _root_.keccak_kmac.wasm32.sponge.Squeezing.squeeze.host_eq

theorem keccak_kmac.sponge.Squeezing.squeeze_block.host_eq :
    @keccak_kmac.sponge.Squeezing.squeeze_block = @_root_.keccak_kmac.sponge.Squeezing.squeeze_block :=
  _root_.keccak_kmac.wasm32.sponge.Squeezing.squeeze_block.host_eq

theorem keccak_kmac.x2.SpongeX2.absorb_final.host_eq :
    @keccak_kmac.x2.SpongeX2.absorb_final = @_root_.keccak_kmac.x2.SpongeX2.absorb_final :=
  _root_.keccak_kmac.wasm32.x2.SpongeX2.absorb_final.host_eq

theorem keccak_kmac.x2.SpongeX2.squeeze_blocks.host_eq :
    @keccak_kmac.x2.SpongeX2.squeeze_blocks = @_root_.keccak_kmac.x2.SpongeX2.squeeze_blocks :=
  _root_.keccak_kmac.wasm32.x2.SpongeX2.squeeze_blocks.host_eq

carry_def mlkem.encode.decompress10_fused from ml_kem

theorem mlkem.encode.decompress10.host_eq :
    @mlkem.encode.decompress10 = @ml_kem.mlkem.encode.decompress10 := by
  funext bytes
  unfold mlkem.encode.decompress10 ml_kem.mlkem.encode.decompress10
  rw [mlkem.encode.decompress10_fused.host_eq, MlKemCrate.decompress10_split_eq_fused]

theorem mlkem.opaque.host_eq : @mlkem.opaque = @ml_kem.mlkem.opaque := by
  funext word
  rfl

carry from ml_kem except

open MlKemCrate
open XwingMlkem.Spec XwingMlkem.Spec.MlKem

theorem mlkem768_ek_from_bytes_spec (bytes : Std.Array Std.U8 1184#usize)
    (hF : Fills (ekRho 3 (specBytes bytes.val)) 3) :
    mlkem768.EncapsulationKey.from_bytes bytes ⦃ r => match r with
      | .Ok e => encapsKeyCheck MLKEM768 (specBytes bytes.val) = true ∧
          (e : mlkem.EncapsulationKey 3#usize 1184#usize 1088#usize).bytes = bytes ∧ EkOk e
      | .Err _ => encapsKeyCheck MLKEM768 (specBytes bytes.val) = false ⦄ := by
  rw [mlkem768.EncapsulationKey.from_bytes.host_eq]
  exact MlKemCrate.mlkem768_ek_from_bytes_spec bytes hF

theorem mlkem768_encapsulate_derand_spec (self : mlkem768.EncapsulationKey)
    (hE : EkOk (self : mlkem.EncapsulationKey 3#usize 1184#usize 1088#usize))
    (m : Std.Array Std.U8 32#usize) :
    mlkem768.EncapsulationKey.encapsulate_derand self m ⦃ r =>
      Encaps_internal MLKEM768
        (specBytes (self : mlkem.EncapsulationKey 3#usize 1184#usize 1088#usize).bytes.val)
          (specBytes m.val) =
        some (specBytes r.2.val, specBytes r.1.val) ⦄ := by
  rw [mlkem768.EncapsulationKey.encapsulate_derand.host_eq]
  exact MlKemCrate.mlkem768_encapsulate_derand_spec self hE m

theorem mlkem768_dk_from_seed_spec (seed : Std.Array Std.U8 64#usize)
    (hF : Fills (G (slice (specBytes seed.val) 0 32 ++ [byte 3])).1 3) :
    mlkem768.DecapsulationKey.from_seed seed ⦃ dk =>
      ∃ ek dkB, KeyGen_internal MLKEM768 (slice (specBytes seed.val) 0 32)
          (slice (specBytes seed.val) 32 64) = some (ek, dkB) ∧
        DkOk W768 dk dkB ∧ ∃ e, W768.inner dk.ek = ok e ∧ specBytes e.bytes.val = ek ⦄ := by
  rw [mlkem768.DecapsulationKey.from_seed.host_eq]
  exact MlKemCrate.mlkem768_dk_from_seed_spec seed hF

theorem mlkem768_dk_from_bytes_spec (bytes : Std.Array Std.U8 2400#usize)
    (hF : Fills (ekRho 3 (slice (specBytes bytes.val) (384 * 3) (768 * 3 + 32))) 3) :
    mlkem768.DecapsulationKey.from_bytes bytes ⦃ r => match r with
      | .Ok dk => decapsKeyCheck MLKEM768 (specBytes bytes.val) = true ∧
          DkOk W768 dk (specBytes bytes.val)
      | .Err _ => decapsKeyCheck MLKEM768 (specBytes bytes.val) = false ⦄ := by
  rw [mlkem768.DecapsulationKey.from_bytes.host_eq]
  exact MlKemCrate.mlkem768_dk_from_bytes_spec bytes hF

theorem mlkem768_to_bytes_spec (self : mlkem768.DecapsulationKey) (dk : Bytes)
    (hdk : dk.length = 768 * 3 + 96) (hD : DkOk W768 self dk) :
    mlkem768.DecapsulationKey.to_bytes self ⦃ out =>
      specBytes out.val = ByteEncode12Vec (ByteDecode12Vec 3 (slice dk 0 (384 * 3))) ++
        slice dk (384 * 3) (768 * 3 + 96) ⦄ := by
  rw [mlkem768.DecapsulationKey.to_bytes.host_eq]
  exact MlKemCrate.mlkem768_to_bytes_spec self dk hdk hD

theorem mlkem768_decapsulate_spec (self : mlkem768.DecapsulationKey) (dk : Bytes)
    (hD : DkOk W768 self dk) (ct : Std.Array Std.U8 1088#usize) :
    mlkem768.DecapsulationKey.decapsulate self ct ⦃ r =>
      Decaps_internal MLKEM768 dk (specBytes ct.val) = some (specBytes r.val) ⦄ := by
  rw [mlkem768.DecapsulationKey.decapsulate.host_eq]
  exact MlKemCrate.mlkem768_decapsulate_spec self dk hD ct

theorem mlkem1024_ek_from_bytes_spec (bytes : Std.Array Std.U8 1568#usize)
    (hF : Fills (ekRho 4 (specBytes bytes.val)) 4) :
    mlkem1024.EncapsulationKey.from_bytes bytes ⦃ r => match r with
      | .Ok e => encapsKeyCheck MLKEM1024 (specBytes bytes.val) = true ∧
          (e : mlkem.EncapsulationKey 4#usize 1568#usize 1568#usize).bytes = bytes ∧ EkOk e
      | .Err _ => encapsKeyCheck MLKEM1024 (specBytes bytes.val) = false ⦄ := by
  rw [mlkem1024.EncapsulationKey.from_bytes.host_eq]
  exact MlKemCrate.mlkem1024_ek_from_bytes_spec bytes hF

theorem mlkem1024_encapsulate_derand_spec (self : mlkem1024.EncapsulationKey)
    (hE : EkOk (self : mlkem.EncapsulationKey 4#usize 1568#usize 1568#usize))
    (m : Std.Array Std.U8 32#usize) :
    mlkem1024.EncapsulationKey.encapsulate_derand self m ⦃ r =>
      Encaps_internal MLKEM1024
        (specBytes (self : mlkem.EncapsulationKey 4#usize 1568#usize 1568#usize).bytes.val)
          (specBytes m.val) =
        some (specBytes r.2.val, specBytes r.1.val) ⦄ := by
  rw [mlkem1024.EncapsulationKey.encapsulate_derand.host_eq]
  exact MlKemCrate.mlkem1024_encapsulate_derand_spec self hE m

theorem mlkem1024_dk_from_seed_spec (seed : Std.Array Std.U8 64#usize)
    (hF : Fills (G (slice (specBytes seed.val) 0 32 ++ [byte 4])).1 4) :
    mlkem1024.DecapsulationKey.from_seed seed ⦃ dk =>
      ∃ ek dkB, KeyGen_internal MLKEM1024 (slice (specBytes seed.val) 0 32)
          (slice (specBytes seed.val) 32 64) = some (ek, dkB) ∧
        DkOk W1024 dk dkB ∧ dkB.length = 3168 ∧
        ∃ e, W1024.inner dk.ek = ok e ∧ specBytes e.bytes.val = ek ⦄ := by
  rw [mlkem1024.DecapsulationKey.from_seed.host_eq]
  exact MlKemCrate.mlkem1024_dk_from_seed_spec seed hF

theorem mlkem1024_dk_from_bytes_spec (bytes : Std.Array Std.U8 3168#usize)
    (hF : Fills (ekRho 4 (slice (specBytes bytes.val) (384 * 4) (768 * 4 + 32))) 4) :
    mlkem1024.DecapsulationKey.from_bytes bytes ⦃ r => match r with
      | .Ok dk => decapsKeyCheck MLKEM1024 (specBytes bytes.val) = true ∧
          DkOk W1024 dk (specBytes bytes.val)
      | .Err _ => decapsKeyCheck MLKEM1024 (specBytes bytes.val) = false ⦄ := by
  rw [mlkem1024.DecapsulationKey.from_bytes.host_eq]
  exact MlKemCrate.mlkem1024_dk_from_bytes_spec bytes hF

theorem mlkem1024_to_bytes_spec (self : mlkem1024.DecapsulationKey) (dk : Bytes)
    (hdk : dk.length = 768 * 4 + 96) (hD : DkOk W1024 self dk) :
    mlkem1024.DecapsulationKey.to_bytes self ⦃ out =>
      specBytes out.val = ByteEncode12Vec (ByteDecode12Vec 4 (slice dk 0 (384 * 4))) ++
        slice dk (384 * 4) (768 * 4 + 96) ⦄ := by
  rw [mlkem1024.DecapsulationKey.to_bytes.host_eq]
  exact MlKemCrate.mlkem1024_to_bytes_spec self dk hdk hD

theorem mlkem1024_decapsulate_spec (self : mlkem1024.DecapsulationKey)
    (dk : Bytes)
    (hD : DkOk W1024 self dk) (ct : Std.Array Std.U8 1568#usize) :
    mlkem1024.DecapsulationKey.decapsulate self ct ⦃ r =>
      Decaps_internal MLKEM1024 dk (specBytes ct.val) = some (specBytes r.val) ⦄ := by
  rw [mlkem1024.DecapsulationKey.decapsulate.host_eq]
  exact MlKemCrate.mlkem1024_decapsulate_spec self dk hD ct

end ml_kem.wasm32
