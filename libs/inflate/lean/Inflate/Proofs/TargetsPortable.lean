/-
# The crate on x86_64, i686 and armv7

The other release targets ship the portable code alone: there `arch::adler32` consumes nothing and
`arch::crc32` declines, and every other function has no `#[cfg]`. The host's `adler32` equals the
portable code from every check (`adler32_eq_portable`), and its `crc32` equals the portable code
from every check as on wasm32 (`wasm32.host_crc32_bv`), so each target's `adler32` and `crc32` are
the host's. sha2-hmac's `carry` then proves every other function of each target equal to the
host's, and the host's end theorems hold of the target's code after one rewrite. On x86_64 the
integer widths are the host's; on i686 and armv7 `usize::MAX` is `2^32 - 1` and `isize::MAX` is
`2^31 - 1`, so the premises bounded by `isize::MAX` hold only for a stream and a buffer below
2 GiB.
-/
import Inflate.Proofs.Adler32Any
import Inflate.Proofs.Targets
import Inflate.X86.Funs
import Inflate.I686.Funs
import Inflate.Armv7.Funs
open Aeneas Aeneas.Std Result ControlFlow
set_option linter.dupNamespace false

namespace inflate_decoder.x86

carry_def adler32.portable from inflate_decoder

/-- x86_64's `adler32` runs the portable code alone, which computes what the host's does with or
without its kernel. -/
theorem adler32.adler32.host_eq : @adler32.adler32 = @_root_.inflate_decoder.adler32.adler32 := by
  rw [_root_.inflate_decoder.adler32_eq_portable, ← adler32.portable.host_eq]
  funext check bytes
  unfold adler32.adler32 arch.adler32
  have h0 : (0#usize : Std.Usize) ≤ Usize.ofNatCore bytes.val.length (by scalar_tac) := by
    scalar_tac
  have hd : bytes.drop 0#usize = bytes := by apply Slice.ext; simp [Slice.drop]
  simp only [bind_ok, uncurry, Slice.len, massert, h0, ite_true, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  simp [hd, core.option.Option.unwrap_or_default]

carry_def crc32.portable from inflate_decoder

/-- x86_64's `crc32` runs the portable code alone, which computes what the host's does with or
without its kernel. -/
theorem crc32.crc32.host_eq : @crc32.crc32 = @_root_.inflate_decoder.crc32.crc32 := by
  funext check bytes
  obtain ⟨y, hy, hyb⟩ := ok_of_spec (_root_.inflate_decoder.wasm32.host_crc32_bv check bytes)
  rw [hy]
  unfold crc32.crc32 arch.crc32
  simp only [lift, bind_ok, crc32.portable.host_eq, uncurry, Bool.false_eq_true, ite_false]
  obtain ⟨c2, hc2, hc2b⟩ := ok_of_spec (crc_portable_spec (~~~check) bytes)
  rw [hc2, bind_ok]
  congr 1
  apply UScalar.eq_of_val_eq
  show (~~~c2).bv.toNat = y.bv.toNat
  rw [not_bv, hc2b, hyb]

carry from inflate_decoder except arch.adler32, arch.crc32

open Inflate.Spec

/-- `adler32` on x86_64, the portable code alone, continues RFC 1950's check. -/
theorem adler32_rfc1950 (prev : List Std.U8) (check : Std.U32)
    (hc : check.val = Inflate.Spec.adler32 (bytesOf prev)) (bytes : Slice Std.U8) :
    adler32.adler32 check bytes ⦃ r =>
      r.val = Inflate.Spec.adler32 (bytesOf (prev ++ bytes.val)) ⦄ := by
  rw [adler32.adler32.host_eq]
  exact _root_.inflate_decoder.adler32_rfc1950 prev check hc bytes

/-- `crc32` on x86_64, the portable code alone, continues RFC 1952's check. -/
theorem crc32_rfc1952 (prev : List Std.U8) (check : Std.U32)
    (hc : check.val = Inflate.Spec.crc32 (bytesOf prev)) (bytes : Slice Std.U8) :
    crc32.crc32 check bytes ⦃ r =>
      r.val = Inflate.Spec.crc32 (bytesOf (prev ++ bytes.val)) ⦄ := by
  rw [crc32.crc32.host_eq]
  exact _root_.inflate_decoder.crc32_rfc1952 prev check hc bytes

/-- `Inflate::new` on x86_64 meets the relation at the stream's start. -/
theorem new_live (w : inflate_decoder.Wrapper) (I : ByteArray) (ocap : Option Nat) :
    inflate.Inflate.new w ⦃ σ =>
      Live I ocap w (Tm0 I ocap w) σ 0 ByteArray.empty (alloc.vec.Vec.new Std.U8) ∧
        σ.produced.val = 0 ⦄ := by
  rw [inflate.Inflate.new.host_eq]
  exact _root_.inflate_decoder.new_live w I ocap

/-- One call of `inflate` on x86_64 keeps `Live`. -/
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

/-- One call of `inflate` on x86_64 from a `Live` state agrees with the spec. -/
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

/-- `inflate` on x86_64 as a caller that feeds it sees it, as on the host: each call agrees with the
spec over the whole stream. -/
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

/-- Under that contract `inflate` on x86_64 returns: it never panics. -/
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

/-- On x86_64 a call of `inflate` whose room would take the buffer past `isize::MAX` bytes panics in
`reserve_exact` before it reads a byte. -/
theorem inflate_panic {ocap : Option Nat} (I : ByteArray) (w : inflate_decoder.Wrapper) (Tm : TmT)
    (σ : inflate.Inflate) (P : Nat) (O : ByteArray) (v : alloc.vec.Vec Std.U8)
    (hL : Live I ocap w Tm σ P O v) (inp : Slice Std.U8) (room : Std.Usize)
    (hres : ¬ (v.length : Int) + room.val ≤ Isize.max) :
    inflate.Inflate.inflate σ inp v room = fail .panic := by
  rw [inflate.Inflate.inflate.host_eq]
  exact _root_.inflate_decoder.inflate_panic I w Tm σ P O v hL inp room hres

/-- The same for a decoder that `Inflate::new` made and earlier calls fed, on x86_64. -/
theorem inflate_fed_panic (w : inflate_decoder.Wrapper) (I : ByteArray) (ocap : Option Nat)
    (hI : (I.size : Int) ≤ Isize.max) (σ : inflate.Inflate) (P : Nat) (O : ByteArray)
    (v : alloc.vec.Vec Std.U8) (hF : Fed w I ocap σ P O v) (inp : Slice Std.U8) (room : Std.Usize)
    (hres : ¬ (v.length : Int) + room.val ≤ Isize.max) :
    inflate.Inflate.inflate σ inp v room = fail .panic := by
  rw [inflate.Inflate.inflate.host_eq]
  exact _root_.inflate_decoder.inflate_fed_panic w I ocap hI σ P O v hF inp room hres

/-- `decompress` on x86_64 returns what the spec's `decompress` does over the same bytes with the
same cap. -/
theorem decompress_spec (w : inflate_decoder.Wrapper) (input : Slice Std.U8) (cap : Std.Usize)
    (hin : (input.length : Int) ≤ Isize.max) (hcap : (cap.val : Int) < Isize.max) :
    decompress w input cap ⦃ y => DecR w (bytesOf input.val) cap.val y ⦄ := by
  rw [decompress.host_eq]
  exact _root_.inflate_decoder.decompress_spec w input cap hin hcap

/-- `produced_bytes` on x86_64 counts the bytes the stream has produced so far. -/
theorem produced_bytes_fed (w : inflate_decoder.Wrapper) (I : ByteArray) (ocap : Option Nat)
    (hI : (I.size : Int) ≤ Isize.max) (σ : inflate.Inflate) (P : Nat) (O : ByteArray)
    (v : alloc.vec.Vec Std.U8) (hF : Fed w I ocap σ P O v) :
    inflate.Inflate.produced_bytes σ ⦃ n => n.val = O.size ⦄ := by
  rw [inflate.Inflate.produced_bytes.host_eq]
  exact _root_.inflate_decoder.produced_bytes_fed w I ocap hI σ P O v hF

end inflate_decoder.x86

namespace inflate_decoder.i686

carry_def adler32.portable from inflate_decoder

/-- Android's i686's `adler32` runs the portable code alone, which computes what the host's does with or
without its kernel. -/
theorem adler32.adler32.host_eq : @adler32.adler32 = @_root_.inflate_decoder.adler32.adler32 := by
  rw [_root_.inflate_decoder.adler32_eq_portable, ← adler32.portable.host_eq]
  funext check bytes
  unfold adler32.adler32 arch.adler32
  have h0 : (0#usize : Std.Usize) ≤ Usize.ofNatCore bytes.val.length (by scalar_tac) := by
    scalar_tac
  have hd : bytes.drop 0#usize = bytes := by apply Slice.ext; simp [Slice.drop]
  simp only [bind_ok, uncurry, Slice.len, massert, h0, ite_true, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  simp [hd, core.option.Option.unwrap_or_default]

carry_def crc32.portable from inflate_decoder

/-- Android's i686's `crc32` runs the portable code alone, which computes what the host's does with or
without its kernel. -/
theorem crc32.crc32.host_eq : @crc32.crc32 = @_root_.inflate_decoder.crc32.crc32 := by
  funext check bytes
  obtain ⟨y, hy, hyb⟩ := ok_of_spec (_root_.inflate_decoder.wasm32.host_crc32_bv check bytes)
  rw [hy]
  unfold crc32.crc32 arch.crc32
  simp only [lift, bind_ok, crc32.portable.host_eq, uncurry, Bool.false_eq_true, ite_false]
  obtain ⟨c2, hc2, hc2b⟩ := ok_of_spec (crc_portable_spec (~~~check) bytes)
  rw [hc2, bind_ok]
  congr 1
  apply UScalar.eq_of_val_eq
  show (~~~c2).bv.toNat = y.bv.toNat
  rw [not_bv, hc2b, hyb]

carry from inflate_decoder except arch.adler32, arch.crc32

open Inflate.Spec

/-- `adler32` on Android's i686, the portable code alone, continues RFC 1950's check. -/
theorem adler32_rfc1950 (prev : List Std.U8) (check : Std.U32)
    (hc : check.val = Inflate.Spec.adler32 (bytesOf prev)) (bytes : Slice Std.U8) :
    adler32.adler32 check bytes ⦃ r =>
      r.val = Inflate.Spec.adler32 (bytesOf (prev ++ bytes.val)) ⦄ := by
  rw [adler32.adler32.host_eq]
  exact _root_.inflate_decoder.adler32_rfc1950 prev check hc bytes

/-- `crc32` on Android's i686, the portable code alone, continues RFC 1952's check. -/
theorem crc32_rfc1952 (prev : List Std.U8) (check : Std.U32)
    (hc : check.val = Inflate.Spec.crc32 (bytesOf prev)) (bytes : Slice Std.U8) :
    crc32.crc32 check bytes ⦃ r =>
      r.val = Inflate.Spec.crc32 (bytesOf (prev ++ bytes.val)) ⦄ := by
  rw [crc32.crc32.host_eq]
  exact _root_.inflate_decoder.crc32_rfc1952 prev check hc bytes

/-- `Inflate::new` on Android's i686 meets the relation at the stream's start. -/
theorem new_live (w : inflate_decoder.Wrapper) (I : ByteArray) (ocap : Option Nat) :
    inflate.Inflate.new w ⦃ σ =>
      Live I ocap w (Tm0 I ocap w) σ 0 ByteArray.empty (alloc.vec.Vec.new Std.U8) ∧
        σ.produced.val = 0 ⦄ := by
  rw [inflate.Inflate.new.host_eq]
  exact _root_.inflate_decoder.new_live w I ocap

/-- One call of `inflate` on Android's i686 keeps `Live`. There `usize::MAX` is `2^32 - 1` and
`isize::MAX` is `2^31 - 1`: `hmax` holds only for a stream `I` below 4 GiB, and `hres` for a buffer
below 2 GiB. -/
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

/-- One call of `inflate` on Android's i686 from a `Live` state agrees with the spec. There
`usize::MAX` is `2^32 - 1` and `isize::MAX` is `2^31 - 1`: `hmax` holds only for a stream `I` below
4 GiB, and `hres` for a buffer below 2 GiB. -/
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

/-- `inflate` on Android's i686 as a caller that feeds it sees it, as on the host: each call agrees
with the spec over the whole stream. There `isize::MAX` is `2^31 - 1`, so `hI` holds only for a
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

/-- Under that contract `inflate` on Android's i686 returns: it never panics. There the stream `I`
is below 2 GiB (`hI`, with `isize::MAX = 2^31 - 1`). -/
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

/-- On Android's i686 a call of `inflate` whose room would take the buffer past `isize::MAX` bytes
panics in `reserve_exact` before it reads a byte. There `isize::MAX` is `2^31 - 1`. -/
theorem inflate_panic {ocap : Option Nat} (I : ByteArray) (w : inflate_decoder.Wrapper) (Tm : TmT)
    (σ : inflate.Inflate) (P : Nat) (O : ByteArray) (v : alloc.vec.Vec Std.U8)
    (hL : Live I ocap w Tm σ P O v) (inp : Slice Std.U8) (room : Std.Usize)
    (hres : ¬ (v.length : Int) + room.val ≤ Isize.max) :
    inflate.Inflate.inflate σ inp v room = fail .panic := by
  rw [inflate.Inflate.inflate.host_eq]
  exact _root_.inflate_decoder.inflate_panic I w Tm σ P O v hL inp room hres

/-- The same for a decoder that `Inflate::new` made and earlier calls fed, on Android's i686. There
the stream `I` is below 2 GiB (`hI`). -/
theorem inflate_fed_panic (w : inflate_decoder.Wrapper) (I : ByteArray) (ocap : Option Nat)
    (hI : (I.size : Int) ≤ Isize.max) (σ : inflate.Inflate) (P : Nat) (O : ByteArray)
    (v : alloc.vec.Vec Std.U8) (hF : Fed w I ocap σ P O v) (inp : Slice Std.U8) (room : Std.Usize)
    (hres : ¬ (v.length : Int) + room.val ≤ Isize.max) :
    inflate.Inflate.inflate σ inp v room = fail .panic := by
  rw [inflate.Inflate.inflate.host_eq]
  exact _root_.inflate_decoder.inflate_fed_panic w I ocap hI σ P O v hF inp room hres

/-- `decompress` on Android's i686 returns what the spec's `decompress` does over the same bytes
with the same cap. There `isize::MAX` is `2^31 - 1`: every slice, so the input, is below 2 GiB, and
`cap_bytes` is below `2^31 - 1`. -/
theorem decompress_spec (w : inflate_decoder.Wrapper) (input : Slice Std.U8) (cap : Std.Usize)
    (hin : (input.length : Int) ≤ Isize.max) (hcap : (cap.val : Int) < Isize.max) :
    decompress w input cap ⦃ y => DecR w (bytesOf input.val) cap.val y ⦄ := by
  rw [decompress.host_eq]
  exact _root_.inflate_decoder.decompress_spec w input cap hin hcap

/-- `produced_bytes` on Android's i686 counts the bytes the stream has produced so far. There the
stream `I` is below 2 GiB (`hI`). -/
theorem produced_bytes_fed (w : inflate_decoder.Wrapper) (I : ByteArray) (ocap : Option Nat)
    (hI : (I.size : Int) ≤ Isize.max) (σ : inflate.Inflate) (P : Nat) (O : ByteArray)
    (v : alloc.vec.Vec Std.U8) (hF : Fed w I ocap σ P O v) :
    inflate.Inflate.produced_bytes σ ⦃ n => n.val = O.size ⦄ := by
  rw [inflate.Inflate.produced_bytes.host_eq]
  exact _root_.inflate_decoder.produced_bytes_fed w I ocap hI σ P O v hF

end inflate_decoder.i686

namespace inflate_decoder.armv7

carry_def adler32.portable from inflate_decoder

/-- Android's 32-bit ARM's `adler32` runs the portable code alone, which computes what the host's does with or
without its kernel. -/
theorem adler32.adler32.host_eq : @adler32.adler32 = @_root_.inflate_decoder.adler32.adler32 := by
  rw [_root_.inflate_decoder.adler32_eq_portable, ← adler32.portable.host_eq]
  funext check bytes
  unfold adler32.adler32 arch.adler32
  have h0 : (0#usize : Std.Usize) ≤ Usize.ofNatCore bytes.val.length (by scalar_tac) := by
    scalar_tac
  have hd : bytes.drop 0#usize = bytes := by apply Slice.ext; simp [Slice.drop]
  simp only [bind_ok, uncurry, Slice.len, massert, h0, ite_true, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  simp [hd, core.option.Option.unwrap_or_default]

carry_def crc32.portable from inflate_decoder

/-- Android's 32-bit ARM's `crc32` runs the portable code alone, which computes what the host's does with or
without its kernel. -/
theorem crc32.crc32.host_eq : @crc32.crc32 = @_root_.inflate_decoder.crc32.crc32 := by
  funext check bytes
  obtain ⟨y, hy, hyb⟩ := ok_of_spec (_root_.inflate_decoder.wasm32.host_crc32_bv check bytes)
  rw [hy]
  unfold crc32.crc32 arch.crc32
  simp only [lift, bind_ok, crc32.portable.host_eq, uncurry, Bool.false_eq_true, ite_false]
  obtain ⟨c2, hc2, hc2b⟩ := ok_of_spec (crc_portable_spec (~~~check) bytes)
  rw [hc2, bind_ok]
  congr 1
  apply UScalar.eq_of_val_eq
  show (~~~c2).bv.toNat = y.bv.toNat
  rw [not_bv, hc2b, hyb]

carry from inflate_decoder except arch.adler32, arch.crc32

open Inflate.Spec

/-- `adler32` on Android's 32-bit ARM, the portable code alone, continues RFC 1950's check. -/
theorem adler32_rfc1950 (prev : List Std.U8) (check : Std.U32)
    (hc : check.val = Inflate.Spec.adler32 (bytesOf prev)) (bytes : Slice Std.U8) :
    adler32.adler32 check bytes ⦃ r =>
      r.val = Inflate.Spec.adler32 (bytesOf (prev ++ bytes.val)) ⦄ := by
  rw [adler32.adler32.host_eq]
  exact _root_.inflate_decoder.adler32_rfc1950 prev check hc bytes

/-- `crc32` on Android's 32-bit ARM, the portable code alone, continues RFC 1952's check. -/
theorem crc32_rfc1952 (prev : List Std.U8) (check : Std.U32)
    (hc : check.val = Inflate.Spec.crc32 (bytesOf prev)) (bytes : Slice Std.U8) :
    crc32.crc32 check bytes ⦃ r =>
      r.val = Inflate.Spec.crc32 (bytesOf (prev ++ bytes.val)) ⦄ := by
  rw [crc32.crc32.host_eq]
  exact _root_.inflate_decoder.crc32_rfc1952 prev check hc bytes

/-- `Inflate::new` on Android's 32-bit ARM meets the relation at the stream's start. -/
theorem new_live (w : inflate_decoder.Wrapper) (I : ByteArray) (ocap : Option Nat) :
    inflate.Inflate.new w ⦃ σ =>
      Live I ocap w (Tm0 I ocap w) σ 0 ByteArray.empty (alloc.vec.Vec.new Std.U8) ∧
        σ.produced.val = 0 ⦄ := by
  rw [inflate.Inflate.new.host_eq]
  exact _root_.inflate_decoder.new_live w I ocap

/-- One call of `inflate` on Android's 32-bit ARM keeps `Live`. There `usize::MAX` is `2^32 - 1` and
`isize::MAX` is `2^31 - 1`: `hmax` holds only for a stream `I` below 4 GiB, and `hres` for a buffer
below 2 GiB. -/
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

/-- One call of `inflate` on Android's 32-bit ARM from a `Live` state agrees with the spec. There
`usize::MAX` is `2^32 - 1` and `isize::MAX` is `2^31 - 1`: `hmax` holds only for a stream `I` below
4 GiB, and `hres` for a buffer below 2 GiB. -/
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

/-- `inflate` on Android's 32-bit ARM as a caller that feeds it sees it, as on the host: each call
agrees with the spec over the whole stream. There `isize::MAX` is `2^31 - 1`, so `hI` holds only for
a stream `I` below 2 GiB, and `hres` for a buffer below 2 GiB. -/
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

/-- Under that contract `inflate` on Android's 32-bit ARM returns: it never panics. There the stream
`I` is below 2 GiB (`hI`, with `isize::MAX = 2^31 - 1`). -/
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

/-- On Android's 32-bit ARM a call of `inflate` whose room would take the buffer past `isize::MAX`
bytes panics in `reserve_exact` before it reads a byte. There `isize::MAX` is `2^31 - 1`. -/
theorem inflate_panic {ocap : Option Nat} (I : ByteArray) (w : inflate_decoder.Wrapper) (Tm : TmT)
    (σ : inflate.Inflate) (P : Nat) (O : ByteArray) (v : alloc.vec.Vec Std.U8)
    (hL : Live I ocap w Tm σ P O v) (inp : Slice Std.U8) (room : Std.Usize)
    (hres : ¬ (v.length : Int) + room.val ≤ Isize.max) :
    inflate.Inflate.inflate σ inp v room = fail .panic := by
  rw [inflate.Inflate.inflate.host_eq]
  exact _root_.inflate_decoder.inflate_panic I w Tm σ P O v hL inp room hres

/-- The same for a decoder that `Inflate::new` made and earlier calls fed, on Android's 32-bit ARM.
There the stream `I` is below 2 GiB (`hI`). -/
theorem inflate_fed_panic (w : inflate_decoder.Wrapper) (I : ByteArray) (ocap : Option Nat)
    (hI : (I.size : Int) ≤ Isize.max) (σ : inflate.Inflate) (P : Nat) (O : ByteArray)
    (v : alloc.vec.Vec Std.U8) (hF : Fed w I ocap σ P O v) (inp : Slice Std.U8) (room : Std.Usize)
    (hres : ¬ (v.length : Int) + room.val ≤ Isize.max) :
    inflate.Inflate.inflate σ inp v room = fail .panic := by
  rw [inflate.Inflate.inflate.host_eq]
  exact _root_.inflate_decoder.inflate_fed_panic w I ocap hI σ P O v hF inp room hres

/-- `decompress` on Android's 32-bit ARM returns what the spec's `decompress` does over the same
bytes with the same cap. There `isize::MAX` is `2^31 - 1`: every slice, so the input, is below 2
GiB, and `cap_bytes` is below `2^31 - 1`. -/
theorem decompress_spec (w : inflate_decoder.Wrapper) (input : Slice Std.U8) (cap : Std.Usize)
    (hin : (input.length : Int) ≤ Isize.max) (hcap : (cap.val : Int) < Isize.max) :
    decompress w input cap ⦃ y => DecR w (bytesOf input.val) cap.val y ⦄ := by
  rw [decompress.host_eq]
  exact _root_.inflate_decoder.decompress_spec w input cap hin hcap

/-- `produced_bytes` on Android's 32-bit ARM counts the bytes the stream has produced so far. There
the stream `I` is below 2 GiB (`hI`). -/
theorem produced_bytes_fed (w : inflate_decoder.Wrapper) (I : ByteArray) (ocap : Option Nat)
    (hI : (I.size : Int) ≤ Isize.max) (σ : inflate.Inflate) (P : Nat) (O : ByteArray)
    (v : alloc.vec.Vec Std.U8) (hF : Fed w I ocap σ P O v) :
    inflate.Inflate.produced_bytes σ ⦃ n => n.val = O.size ⦄ := by
  rw [inflate.Inflate.produced_bytes.host_eq]
  exact _root_.inflate_decoder.produced_bytes_fed w I ocap hI σ P O v hF

end inflate_decoder.armv7
