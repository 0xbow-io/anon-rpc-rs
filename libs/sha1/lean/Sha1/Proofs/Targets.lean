/-
The crate on the other release targets: x86_64, i686, armv7 and wasm32.

Only `compress` has a `#[cfg]`: on aarch64 it runs the FEAT_SHA1 kernel when the CPU has it, and
elsewhere the portable code alone. Both are section 6.1.2 over the blocks (`Sha1.compress_spec`),
so the host's `compress` with either flag and every target's are the same function
(`compress.host_eq`). sha2-hmac's `carry` (`Sha2Hmac.Carry`) then proves every other function of
each target equal to the host's, so each of the host's theorems holds of the target's code after
one rewrite; `carry_sha1` restates the public ones in each target's namespace.
-/
import Sha1.Proofs.Hash
import Sha1.X86.Funs
import Sha1.I686.Funs
import Sha1.Armv7.Funs
import Sha1.Wasm32.Funs
import Sha2Hmac.Carry

open Aeneas Aeneas.Std Result
open Sha2.Spec

namespace Sha1.Targets

/-- A state is determined by its hash value. -/
theorem hv_injective : Function.Injective hv := by
  intro a b h
  have ha : a.val.length = 5 := a.property
  have hb : b.val.length = 5 := b.property
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem (by omega)
  intro i hi _
  have hi' : i < 5 := by omega
  have := congrArg (fun v : Spec.HashValue => v[i]) h
  simp only [hv, Vector.getElem_ofFn, w32, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i < a.val.length by omega),
    List.getElem?_eq_getElem (show i < b.val.length by omega), Option.getD_some] at this
  have e := congrArg UInt32.toBitVec this
  exact UScalar.eq_of_val_eq (congrArg BitVec.toNat e)

/-- Two computations that both return a state with hash value `H` are the same computation. -/
theorem eq_of_spec {f g : Result (Array Std.U32 5#usize)} {H : Spec.HashValue}
    (hf : f ⦃ r => hv r = H ⦄) (hg : g ⦃ r => hv r = H ⦄) : f = g := by
  obtain ⟨x, rfl, hx⟩ := Kernel.ok_of_spec hf
  obtain ⟨y, rfl, hy⟩ := Kernel.ok_of_spec hg
  rw [hv_injective (hx.trans hy.symm)]

/-- The host's `compress` computes the same with the kernel allowed or not. -/
theorem compress_portable_eq (state : Array Std.U32 5#usize)
    (blocks : Slice (Array Std.U8 64#usize)) (kernel : Bool) :
    sha1.compress state blocks kernel = sha1.compress state blocks false :=
  eq_of_spec (compress_spec state blocks kernel) (compress_spec state blocks false)

end Sha1.Targets

set_option hygiene false in
/-- In a target's namespace: `compress` and every other function are the host's, and the host's
public theorems hold of the target's functions. -/
macro "carry_sha1" : command => `(
  carry_def portable from sha1
  theorem compress_loop_eq : @compress_loop = @_root_.sha1.compress_loop0 := by
    have hb : @compress_loop.body = @_root_.sha1.compress_loop0.body := by
      funext it st
      unfold compress_loop.body _root_.sha1.compress_loop0.body
      rw [portable.host_eq]
      rfl
    funext it st
    unfold compress_loop _root_.sha1.compress_loop0
    rw [hb]
  theorem compress.host_eq : @compress = @_root_.sha1.compress := by
    funext state blocks kernel
    rw [_root_.Sha1.Targets.compress_portable_eq state blocks kernel]
    unfold compress _root_.sha1.compress
    simp only [Bool.false_eq_true, ite_false, _root_.Sha1.compress_loop1_eq, compress_loop_eq]
  carry from sha1 except
  /-- `compress`: section 6.1.2 over every block, in order. -/
  theorem compress_spec (state : Array Std.U32 5#usize) (blocks : Slice (Array Std.U8 64#usize))
      (kernel : Bool) :
      compress state blocks kernel ⦃ r =>
        _root_.Sha1.hv r =
          (_root_.Sha1.blocksOf blocks.val).foldl _root_.Sha1.Spec.compress
            (_root_.Sha1.hv state) ⦄ := by
    rw [compress.host_eq]
    exact _root_.Sha1.compress_spec state blocks kernel
  /-- `new` starts a hasher that has absorbed nothing. -/
  theorem new_spec : Sha1.new ⦃ h => _root_.Sha1.Absorbed [] h ⦄ := by
    rw [Sha1.new.host_eq]
    exact _root_.Sha1.new_spec
  /-- A clone is the hasher itself. -/
  theorem clone_spec (h : _root_.sha1.Sha1) : Sha1.Insts.CoreCloneClone.clone h ⦃ h' => h' = h ⦄ := by
    rw [Sha1.Insts.CoreCloneClone.clone.host_eq]
    exact _root_.Sha1.clone_spec h
  /-- `update` absorbs the data after what the hasher has absorbed. -/
  theorem update_spec (m : List Std.U8) (h : _root_.sha1.Sha1) (data : Slice Std.U8)
      (hA : _root_.Sha1.Absorbed m h) :
      Sha1.update h data ⦃ h' => _root_.Sha1.Absorbed (m ++ data.val) h' ⦄ := by
    rw [Sha1.update.host_eq]
    exact _root_.Sha1.update_spec m h data hA
  /-- `finalize` writes the SHA-1 digest of what the hasher has absorbed. -/
  theorem finalize_spec (m : List Std.U8) (h : _root_.sha1.Sha1)
      (hA : _root_.Sha1.Absorbed m h) :
      Sha1.finalize h ⦃ out =>
        out.val.map _root_.Sha1.w8 =
          _root_.Sha1.SpecBytes.digest (_root_.Sha1.SpecBytes.hash (m.map _root_.Sha1.w8)) ⦄ := by
    rw [Sha1.finalize.host_eq]
    exact _root_.Sha1.finalize_spec m h hA
  /-- `update` then `finalize` give the SHA-1 digest of the whole message. -/
  theorem update_finalize_spec (m : List Std.U8) (h : _root_.sha1.Sha1)
      (hA : _root_.Sha1.Absorbed m h) (data : Slice Std.U8) :
      (do let h1 ← Sha1.update h data; Sha1.finalize h1) ⦃ out =>
        Sha2Hmac.Model.bytes (out.val.map _root_.Sha1.w8) =
          _root_.Sha1.Spec.Bytes.sha1
            (Sha2Hmac.Model.bytes ((m ++ data.val).map _root_.Sha1.w8)) ⦄ := by
    rw [Sha1.update.host_eq, Sha1.finalize.host_eq]
    exact _root_.Sha1.update_finalize_spec m h hA data
  /-- `sha1` is FIPS 180-4's SHA-1 of its input. -/
  theorem sha1_spec (data : Slice Std.U8) :
      sha1 data ⦃ out =>
        Sha2Hmac.Model.bytes (out.val.map _root_.Sha1.w8) =
          _root_.Sha1.Spec.Bytes.sha1 (Sha2Hmac.Model.bytes (data.val.map _root_.Sha1.w8)) ⦄ := by
    rw [sha1.host_eq]
    exact _root_.Sha1.sha1_spec data)

namespace sha1.x86
carry_sha1
end sha1.x86

namespace sha1.i686
carry_sha1
end sha1.i686

namespace sha1.armv7
carry_sha1
end sha1.armv7

namespace sha1.wasm32
carry_sha1
end sha1.wasm32
