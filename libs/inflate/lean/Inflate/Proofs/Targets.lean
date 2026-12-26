/-
# The crate on wasm32 with simd128

The browser worker ships the crate for wasm32 with `simd128`. There `arch::adler32` is the simd128
kernel and `arch::crc32` declines, so `crc32` runs the portable code alone; every other function
has no `#[cfg]`. `run_sums_eq` shows the simd128 kernel's sums on a run equal the NEON kernel's,
and the two kernels' loops are then the same (`arch.adler32.host_eq`). The host's `crc32`, kernel
or portable, is RFC 1952's register after the bytes from any check, so it equals the portable code
alone (`crc32.crc32.host_eq`). sha2-hmac's `carry` (`Sha2Hmac.Carry`) then proves every other
function of the target equal to the host's, and the host's end theorems hold of the target's code
after one rewrite. On wasm32 `usize::MAX` is `2^32 - 1` and `isize::MAX` is `2^31 - 1`, so the
premises bounded by `isize::MAX` hold only for a stream and a buffer below 2 GiB.
-/
import Inflate.Proofs.Adler32Wasm
import Inflate.Proofs.Stream
import Sha2Hmac.Carry
open Aeneas Aeneas.Std Result ControlFlow
set_option linter.dupNamespace false

namespace inflate_decoder.wasm32

/-- On a run of at most 173 blocks the simd128 kernel's sums are the NEON kernel's. -/
theorem run_sums_eq (run : Slice (Std.Array Std.U8 32#usize)) (hn : run.length ≤ 173) :
    arch.wasm32.run_sums run = _root_.inflate_decoder.arch.aarch64.adler32_run run := by
  obtain ⟨x, hx, hx1, hx2⟩ := ok_of_spec (wrun_spec run hn)
  obtain ⟨y, hy, hy1, hy2⟩ := ok_of_spec (_root_.inflate_decoder.run_spec run hn)
  rw [hx, hy]
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only at hx1 hx2 hy1 hy2
  have e1 : x1 = y1 := UScalar.eq_of_val_eq (hx1.trans hy1.symm)
  have e2 : x2 = y2 := UScalar.eq_of_val_eq (hx2.trans hy2.symm)
  rw [e1, e2]

theorem blocks_body_eq :
    @arch.wasm32.blocks_sums_loop.body =
      @_root_.inflate_decoder.arch.aarch64.adler32_blocks_loop.body := by
  funext modulus low high rest
  unfold arch.wasm32.blocks_sums_loop.body _root_.inflate_decoder.arch.aarch64.adler32_blocks_loop.body
  rw [wrun_blocks_ok, _root_.inflate_decoder.run_blocks_ok]
  simp only [bind_ok, lift]
  congr 1; funext b
  split
  · rfl
  · unfold core.slice.Slice.split_at
    split
    · rename_i h
      simp only [bind_ok, uncurry]
      rw [run_sums_eq _ (by simp [Slice.length])]
      unfold arch.wasm32.BLOCK_BYTES _root_.inflate_decoder.arch.aarch64.BLOCK_BYTES
      rfl
    · simp only [bind_fail]

theorem blocks_sums_eq :
    @arch.wasm32.blocks_sums = @_root_.inflate_decoder.arch.aarch64.adler32_blocks := by
  funext check blocks
  unfold arch.wasm32.blocks_sums _root_.inflate_decoder.arch.aarch64.adler32_blocks
    arch.wasm32.blocks_sums_loop _root_.inflate_decoder.arch.aarch64.adler32_blocks_loop
  rw [blocks_body_eq]
  unfold adler32.MODULUS _root_.inflate_decoder.adler32.MODULUS
  rfl

/-- The simd128 Adler-32 kernel returns what the NEON one does. -/
theorem arch.adler32.host_eq : @arch.adler32 = @_root_.inflate_decoder.arch.adler32 := by
  funext check bytes
  unfold arch.adler32 _root_.inflate_decoder.arch.adler32 arch.wasm32.adler32
    _root_.inflate_decoder.arch.aarch64.adler32 _root_.inflate_decoder.arch.aarch64.adler32_kernel
  rw [blocks_sums_eq]
  unfold arch.wasm32.BLOCK_BYTES _root_.inflate_decoder.arch.aarch64.BLOCK_BYTES
  rfl

/-- The host's `crc32` from any check: the kernel's register or the portable one, RFC 1952's
register after the bytes either way. -/
theorem host_crc32_bv (check : Std.U32) (bytes : Slice Std.U8) :
    _root_.inflate_decoder.crc32.crc32 check bytes ⦃ r =>
      r.bv = crcL (~~~check).bv (bvs bytes.val) ^^^ BitVec.allOnes 32 ⦄ := by
  unfold _root_.inflate_decoder.crc32.crc32 _root_.inflate_decoder.arch.crc32
  simp only [lift, bind_ok]
  obtain ⟨v, hv, hk, hd⟩ := ok_of_spec (crc32_kernel (~~~check) bytes)
  rw [hv, bind_ok]
  obtain ⟨b, crc1⟩ := v
  simp only [uncurry]
  simp only at hk hd
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    have h1 : crc1 = ~~~check := hd rfl
    subst h1
    apply WP.spec_bind (crc_portable_spec (~~~check) bytes)
    intro crc2 h2
    rw [WP.spec_ok, not_bv, h2]
  · simp only [ite_true, bind_ok, WP.spec_ok]
    have := hk rfl
    rw [crcRegister_eq, bv_ofNat] at this
    have hb : crc1.bv = crcL (~~~check).bv (bvs bytes.val) := BitVec.eq_of_toNat_eq this
    rw [not_bv, hb]

carry_def crc32.portable from inflate_decoder

/-- wasm32's `crc32` runs the portable code alone, which computes what the host's does with or
without its kernel. -/
theorem crc32.crc32.host_eq : @crc32.crc32 = @_root_.inflate_decoder.crc32.crc32 := by
  funext check bytes
  obtain ⟨y, hy, hyb⟩ := ok_of_spec (host_crc32_bv check bytes)
  rw [hy]
  unfold crc32.crc32 arch.crc32
  simp only [lift, bind_ok, crc32.portable.host_eq, uncurry, Bool.false_eq_true, ite_false]
  obtain ⟨c2, hc2, hc2b⟩ := ok_of_spec (crc_portable_spec (~~~check) bytes)
  rw [hc2, bind_ok]
  congr 1
  apply UScalar.eq_of_val_eq
  show (~~~c2).bv.toNat = y.bv.toNat
  rw [not_bv, hc2b, hyb]

carry from inflate_decoder except arch.crc32

open Inflate.Spec

/-- `adler32` on wasm32, its simd128 kernel included, continues RFC 1950's check. -/
theorem adler32_rfc1950 (prev : List Std.U8) (check : Std.U32)
    (hc : check.val = Inflate.Spec.adler32 (bytesOf prev)) (bytes : Slice Std.U8) :
    adler32.adler32 check bytes ⦃ r =>
      r.val = Inflate.Spec.adler32 (bytesOf (prev ++ bytes.val)) ⦄ := by
  rw [adler32.adler32.host_eq]
  exact _root_.inflate_decoder.adler32_rfc1950 prev check hc bytes

/-- `crc32` on wasm32, the portable code, continues RFC 1952's check. -/
theorem crc32_rfc1952 (prev : List Std.U8) (check : Std.U32)
    (hc : check.val = Inflate.Spec.crc32 (bytesOf prev)) (bytes : Slice Std.U8) :
    crc32.crc32 check bytes ⦃ r =>
      r.val = Inflate.Spec.crc32 (bytesOf (prev ++ bytes.val)) ⦄ := by
  rw [crc32.crc32.host_eq]
  exact _root_.inflate_decoder.crc32_rfc1952 prev check hc bytes

/-- `Inflate::new` on wasm32 meets the relation at the stream's start. -/
theorem new_live (w : inflate_decoder.Wrapper) (I : ByteArray) (ocap : Option Nat) :
    inflate.Inflate.new w ⦃ σ =>
      Live I ocap w (Tm0 I ocap w) σ 0 ByteArray.empty (alloc.vec.Vec.new Std.U8) ∧
        σ.produced.val = 0 ⦄ := by
  rw [inflate.Inflate.new.host_eq]
  exact _root_.inflate_decoder.new_live w I ocap

/-- One call of `inflate` on wasm32 keeps `Live`. There `usize::MAX` is `2^32 - 1` and
`isize::MAX` is `2^31 - 1`: `hmax` holds only for a stream `I` below 4 GiB, and `hres` for a
buffer below 2 GiB. -/
theorem inflate_live {ocap : Option Nat} (I : ByteArray) (w : inflate_decoder.Wrapper) (Tm : TmT)
    (σ : inflate.Inflate) (P : Nat) (O : ByteArray) (v : alloc.vec.Vec Std.U8)
    (hL : Live I ocap w Tm σ P O v) (inp : Slice Std.U8) (C : Nat) (room : Std.Usize)
    (hC : P + inp.length = C) (hCI : C ≤ I.size)
    (hb : ∀ j < inp.length, (inp.val[j]!).val = (I.get! (P + j)).toNat)
    (hmax : I.size + 16 ≤ Usize.max) (hres : (v.length : Int) + room.val ≤ Isize.max)
    (hcp : ∀ k, ocap = some k → O.size + room.val ≤ k + 1) (hpr : O.size + room.val < 2 ^ 63) :
    inflate.Inflate.inflate σ inp v room ⦃ r => InfR I ocap w Tm C O v room r ⦄ := by
  rw [inflate.Inflate.inflate.host_eq]
  exact _root_.inflate_decoder.inflate_live I w Tm σ P O v hL inp C room hC hCI hb hmax hres hcp hpr

/-- One call of `inflate` on wasm32 from a `Live` state agrees with the spec. There `usize::MAX`
is `2^32 - 1` and `isize::MAX` is `2^31 - 1`: `hmax` holds only for a stream `I` below 4 GiB, and
`hres` for a buffer below 2 GiB. -/
theorem inflate_agrees (w : inflate_decoder.Wrapper) (I : ByteArray) (ocap : Option Nat)
    (hmax : I.size + 16 ≤ Usize.max) (σ : inflate.Inflate) (P : Nat) (O : ByteArray)
    (v : alloc.vec.Vec Std.U8) (hL : Live I ocap w (Tm0 I ocap w) σ P O v) (inp : Slice Std.U8)
    (C : Nat) (room : Std.Usize) (hC : P + inp.length = C) (hCI : C ≤ I.size)
    (hb : ∀ j < inp.length, (inp.val[j]!).val = (I.get! (P + j)).toNat)
    (hres : (v.length : Int) + room.val ≤ Isize.max)
    (hcp : ∀ k, ocap = some k → O.size + room.val ≤ k + 1) (hpr : O.size + room.val < 2 ^ 63) :
    inflate.Inflate.inflate σ inp v room ⦃ r => Agrees w I ocap C O v room r ⦄ := by
  rw [inflate.Inflate.inflate.host_eq]
  exact _root_.inflate_decoder.inflate_agrees w I ocap hmax σ P O v hL inp C room hC hCI hb hres
    hcp hpr

/-- `inflate` on wasm32 as a caller that feeds it sees it, as on the host: each call agrees with
the spec over the whole stream. On wasm32 `isize::MAX` is `2^31 - 1`, so `hI` holds only for a
stream `I` below 2 GiB, and `hres` for a buffer below 2 GiB. -/
theorem inflate_fed (w : inflate_decoder.Wrapper) (I : ByteArray) (ocap : Option Nat)
    (hI : (I.size : Int) ≤ Isize.max) (σ : inflate.Inflate) (P : Nat) (O : ByteArray)
    (v : alloc.vec.Vec Std.U8) (hF : Fed w I ocap σ P O v) (inp : Slice Std.U8) (C : Nat)
    (room : Std.Usize) (hC : P + inp.length = C) (hCI : C ≤ I.size)
    (hb : ∀ j < inp.length, (inp.val[j]!).val = (I.get! (P + j)).toNat)
    (hres : (v.length : Int) + room.val ≤ Isize.max)
    (hcp : ∀ k, ocap = some k → O.size + room.val ≤ k + 1) (hpr : O.size + room.val < 2 ^ 63) :
    inflate.Inflate.inflate σ inp v room ⦃ r => Agrees w I ocap C O v room r ⦄ := by
  rw [inflate.Inflate.inflate.host_eq]
  exact _root_.inflate_decoder.inflate_fed w I ocap hI σ P O v hF inp C room hC hCI hb hres hcp hpr

/-- Under that contract `inflate` on wasm32 returns: it never panics. On wasm32 the stream `I` is
below 2 GiB (`hI`, with `isize::MAX = 2^31 - 1`). -/
theorem inflate_fed_ok (w : inflate_decoder.Wrapper) (I : ByteArray) (ocap : Option Nat)
    (hI : (I.size : Int) ≤ Isize.max) (σ : inflate.Inflate) (P : Nat) (O : ByteArray)
    (v : alloc.vec.Vec Std.U8) (hF : Fed w I ocap σ P O v) (inp : Slice Std.U8) (C : Nat)
    (room : Std.Usize) (hC : P + inp.length = C) (hCI : C ≤ I.size)
    (hb : ∀ j < inp.length, (inp.val[j]!).val = (I.get! (P + j)).toNat)
    (hres : (v.length : Int) + room.val ≤ Isize.max)
    (hcp : ∀ k, ocap = some k → O.size + room.val ≤ k + 1) (hpr : O.size + room.val < 2 ^ 63) :
    ∃ r, inflate.Inflate.inflate σ inp v room = ok r := by
  rw [inflate.Inflate.inflate.host_eq]
  exact _root_.inflate_decoder.inflate_fed_ok w I ocap hI σ P O v hF inp C room hC hCI hb hres hcp
    hpr

/-- On wasm32 a call of `inflate` whose room would take the buffer past `isize::MAX` bytes,
`2^31 - 1` there, panics in `reserve_exact` before it reads a byte. -/
theorem inflate_panic {ocap : Option Nat} (I : ByteArray) (w : inflate_decoder.Wrapper) (Tm : TmT)
    (σ : inflate.Inflate) (P : Nat) (O : ByteArray) (v : alloc.vec.Vec Std.U8)
    (hL : Live I ocap w Tm σ P O v) (inp : Slice Std.U8) (room : Std.Usize)
    (hres : ¬ (v.length : Int) + room.val ≤ Isize.max) :
    inflate.Inflate.inflate σ inp v room = fail .panic := by
  rw [inflate.Inflate.inflate.host_eq]
  exact _root_.inflate_decoder.inflate_panic I w Tm σ P O v hL inp room hres

/-- The same for a decoder that `Inflate::new` made and earlier calls fed, on wasm32, whose
stream `I` is below 2 GiB (`hI`). -/
theorem inflate_fed_panic (w : inflate_decoder.Wrapper) (I : ByteArray) (ocap : Option Nat)
    (hI : (I.size : Int) ≤ Isize.max) (σ : inflate.Inflate) (P : Nat) (O : ByteArray)
    (v : alloc.vec.Vec Std.U8) (hF : Fed w I ocap σ P O v) (inp : Slice Std.U8) (room : Std.Usize)
    (hres : ¬ (v.length : Int) + room.val ≤ Isize.max) :
    inflate.Inflate.inflate σ inp v room = fail .panic := by
  rw [inflate.Inflate.inflate.host_eq]
  exact _root_.inflate_decoder.inflate_fed_panic w I ocap hI σ P O v hF inp room hres

/-- `decompress` on wasm32 returns what the spec's `decompress` does over the same bytes with the
same cap. On wasm32 `isize::MAX` is `2^31 - 1`: every slice, so the input, is below 2 GiB, and
`cap_bytes` is below `2^31 - 1`. -/
theorem decompress_spec (w : inflate_decoder.Wrapper) (input : Slice Std.U8) (cap : Std.Usize)
    (hin : (input.length : Int) ≤ Isize.max) (hcap : (cap.val : Int) < Isize.max) :
    decompress w input cap ⦃ y => DecR w (bytesOf input.val) cap.val y ⦄ := by
  rw [decompress.host_eq]
  exact _root_.inflate_decoder.decompress_spec w input cap hin hcap

/-- `produced_bytes` on wasm32 counts the bytes the stream has produced so far. There the stream
`I` is below 2 GiB (`hI`). -/
theorem produced_bytes_fed (w : inflate_decoder.Wrapper) (I : ByteArray) (ocap : Option Nat)
    (hI : (I.size : Int) ≤ Isize.max) (σ : inflate.Inflate) (P : Nat) (O : ByteArray)
    (v : alloc.vec.Vec Std.U8) (hF : Fed w I ocap σ P O v) :
    inflate.Inflate.produced_bytes σ ⦃ n => n.val = O.size ⦄ := by
  rw [inflate.Inflate.produced_bytes.host_eq]
  exact _root_.inflate_decoder.produced_bytes_fed w I ocap hI σ P O v hF

end inflate_decoder.wasm32
