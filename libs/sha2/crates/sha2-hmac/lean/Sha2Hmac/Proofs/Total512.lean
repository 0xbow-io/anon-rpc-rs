import Sha2Hmac.Proofs.Counter512
import Sha2Hmac.Proofs.Exec

/-!
# SHA-512's compressions as functions of every input

`compress_spec` and `compress_pair_spec` say what the dispatched compressions return for whole
blocks. On any other input each fails, whatever the CPU has, so each is one function: the portable
compression, and the portable compression of one block after the other. The other targets' builds
compute the same functions, which is what their proofs rest on.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec sha2_hmac

namespace Sha2Hmac.C512

theorem hv_injective : Function.Injective hv := by
  intro a b h
  have ha : a.val.length = 8 := a.property
  have hb : b.val.length = 8 := b.property
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem (by omega)
  intro i hi _
  have hi' : i < 8 := by omega
  have := congrArg (fun v : Sha512.HashValue => v[i]) h
  simp only [hv, Vector.getElem_ofFn, w64, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i < a.val.length by omega),
    List.getElem?_eq_getElem (show i < b.val.length by omega), Option.getD_some] at this
  have e := congrArg UInt64.toBitVec this
  exact UScalar.eq_of_val_eq (congrArg BitVec.toNat e)

/-- Two programs that return the same hash value are the same program. -/
theorem eq_of_spec {f g : Result (Array Std.U64 8#usize)} {H : Sha512.HashValue}
    (hf : f ⦃ r => hv r = H ⦄) (hg : g ⦃ r => hv r = H ⦄) : f = g := by
  obtain ⟨x, rfl, hx⟩ := ok_of_spec hf
  obtain ⟨y, rfl, hy⟩ := ok_of_spec hg
  rw [hv_injective (hx.trans hy.symm)]

theorem not_whole (data : Slice Std.U8) (hn : data.length % 128 ≠ 0) :
    core.num.Usize.is_multiple_of data.len sha512.SHA512_BLOCK_LEN = ok false := by
  have hL : sha512.SHA512_BLOCK_LEN.val = 128 := by simp [sha512.SHA512_BLOCK_LEN]
  apply eq_ok
  step as ⟨b, hb⟩
  rw [← Bool.not_eq_true, hb, hL]
  exact hn

theorem compress_portable_partial (state : Array Std.U64 8#usize) (data : Slice Std.U8)
    (hn : data.length % 128 ≠ 0) :
    sha512.compress_portable state data = fail .assertionFailure := by
  unfold sha512.compress_portable
  dsimp only
  rw [not_whole data hn]
  simp only [bind_ok, massert, Bool.false_eq_true, ite_false, bind_fail]

theorem compress_eq : sha512.compress = sha512.compress_portable := by
  funext state data
  by_cases hn : data.length % 128 = 0
  · exact eq_of_spec (compress_spec state data hn) (compress_portable_spec state data hn)
  · rw [compress_portable_partial state data hn]
    unfold sha512.compress
    simp only [hw.aarch64.sha512_available, bind_ok, bind_wipe_frames]
    cases hc : cpuHasSha512
    · simp [compress_portable_partial state data hn]
    · simp [hw.aarch64.sha512_compress, hw.aarch64.sha512_available, hc, not_whole data hn, massert]

theorem compress_pair_eq (sa : Array Std.U64 8#usize) (ba : Slice Std.U8)
    (sb : Array Std.U64 8#usize) (bb : Slice Std.U8) :
    sha512.compress_pair sa ba sb bb = (do
      massert (ba.len = sha512.SHA512_BLOCK_LEN)
      massert (bb.len = sha512.SHA512_BLOCK_LEN)
      let x ← sha512.compress sa ba
      let y ← sha512.compress sb bb
      ok (x, y)) := by
  have hL : sha512.SHA512_BLOCK_LEN.val = 128 := by simp [sha512.SHA512_BLOCK_LEN]
  by_cases h1 : ba.len = sha512.SHA512_BLOCK_LEN
  · by_cases h2 : bb.len = sha512.SHA512_BLOCK_LEN
    · have ha : ba.length = 128 := by scalar_tac
      have hb : bb.length = 128 := by scalar_tac
      have hp := compress_pair_spec sa ba sb bb ha hb
      have hx := compress_spec sa ba (by omega)
      have hy := compress_spec sb bb (by omega)
      obtain ⟨x, ex, hx⟩ := ok_of_spec hx
      obtain ⟨y, ey, hy⟩ := ok_of_spec hy
      obtain ⟨⟨u, v⟩, ep, hu, hv'⟩ := ok_of_spec hp
      have hu : u = x := hv_injective (hu.trans hx.symm)
      have hv' : v = y := hv_injective (hv'.trans hy.symm)
      simp [h1, h2, massert, ex, ey, ep, hu, hv']
    · simp [sha512.compress_pair, h1, h2, massert]
  · simp [sha512.compress_pair, h1, massert]

end Sha2Hmac.C512
