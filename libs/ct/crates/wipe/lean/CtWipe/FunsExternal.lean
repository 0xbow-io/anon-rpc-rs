/-
The functions the extraction reaches and does not define, written by hand. `check.sh` fails when
it needs any other.

ct-wipe's own:

- `fill::volatile_each` writes `value` to every item with `write_volatile`. Here it returns the
  items with every one replaced. The Kani proofs (`src/proofs.rs`) check the stores behind it.
- `barrier::barrier` is an empty inline-assembly block, or `core::hint::black_box` on the targets
  without one. It changes no memory, so here it returns.
- `barrier::ASSEMBLY` says whether the target has that block. It is opaque, so every theorem holds
  for the plain fill and for the volatile one.

The proofs are about what memory holds after a wipe. That the compiled code keeps the stores is a
property of the compiler's output, which no theorem about the source gives: `scripts/ct_asm.sh`
and the `residue` runs check it.

The standard library's, as Rust documents them:

- `size_of` is an opaque function of the type. All that is assumed of it, through the subtype it
  returns, is that a type of no octets has one value.
- `as_chunks_mut::<N>` views a slice as arrays of `N` items and the fewer than `N` after them, and
  `as_flattened_mut` views a slice of arrays as the slice of their items, and panics when their
  number overflows `usize`. `as_chunks_mut` doesn't compile for `N = 0`, where this one fails.
- `slice::from_mut` views a value as a slice of one, and `&mut [T]`'s `into_iter` is `iter_mut`.
- `str::as_bytes_mut` views a string as its octets. A `Str` is its octets in Aeneas's model.
- `compiler_fence` changes no memory. A `char` copies as it is, and its default is `'\0'`.
-/
module
public import Aeneas
public import CtWipe.Types
@[expose] public section
open Aeneas Aeneas.Std Result

namespace ct_wipe

def fill.volatile_each {T : Type _} (_ : core.marker.Copy T) (items : Slice T) (value : T) :
    Result (Slice T) :=
  ok (Slice.from (List.replicate items.val.length value) (by
    rw [List.length_replicate]; exact items.property))

set_option linter.dupNamespace false in
def barrier.barrier {T : Type _} (_ : T) : Result Unit := ok ()

/-- Whether the target has the assembly barrier: fixed for a build, unknown to the proofs. -/
opaque assembly : Bool

def barrier.ASSEMBLY : Result Bool := ok assembly

/-- A type's size in octets, of which only this is known: a type of no octets has one value. -/
opaque sizeOf (T : Type u) : { n : Std.Usize // n.val = 0 → ∀ x y : T, x = y } :=
  ⟨1#usize, fun h => absurd h (by simp)⟩

@[rust_fun "core::mem::size_of"]
def core.mem.size_of (T : Type _) : Result Std.Usize := ok (sizeOf T).val

/-- Item `i` of the arrays of `n` items that `l` is. -/
def chunk {T : Type _} (n : Nat) (l : List T) (i : Nat) : List T := (l.drop (i * n)).take n

@[rust_fun "core::slice::{[@T]}::as_chunks_mut"]
def core.slice.Slice.as_chunks_mut {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result (((Slice (Array T N)) × (Slice T)) × (((Slice (Array T N)) × (Slice T)) → Slice T)) :=
  if hN : N.val = 0 then fail .panic
  else
    let whole := s.val.length / N.val
    have hle : whole * N.val ≤ s.val.length := Nat.div_mul_le_self _ _
    have hmax : s.val.length ≤ Usize.max := s.property
    let chunks : List (Array T N) := (List.finRange whole).map fun (i : Fin whole) =>
      Array.from (chunk N.val s.val i) (by
        have h : (i.val + 1) * N.val ≤ whole * N.val := Nat.mul_le_mul_right _ i.isLt
        rw [Nat.add_mul, Nat.one_mul] at h
        simp only [chunk, List.length_take, List.length_drop]
        omega)
    let back (r : Slice (Array T N) × Slice T) : Slice T :=
      let l := (r.1.val.map (·.val)).flatten ++ r.2.val
      if h : l.length ≤ Usize.max then Slice.from l h else s
    ok ((Slice.from chunks (by
        simp only [chunks, List.length_map, List.length_finRange]
        exact le_trans (Nat.div_le_self _ _) hmax),
      Slice.from (s.val.drop (whole * N.val)) (by rw [List.length_drop]; omega)), back)

@[rust_fun "core::slice::{[[@T; @N]]}::as_flattened_mut"]
def core.slice.SliceArray.as_flattened_mut {T : Type _} {N : Std.Usize} (s : Slice (Array T N)) :
    Result ((Slice T) × (Slice T → Slice (Array T N))) :=
  let l := (s.val.map (·.val)).flatten
  if h : l.length ≤ Usize.max then
    let back (r : Slice T) : Slice (Array T N) :=
      if hr : r.val.length = s.val.length * N.val then
        Slice.from ((List.finRange s.val.length).map fun (i : Fin s.val.length) =>
          Array.from (chunk N.val r.val i) (by
            have h : (i.val + 1) * N.val ≤ s.val.length * N.val := Nat.mul_le_mul_right _ i.isLt
            rw [Nat.add_mul, Nat.one_mul] at h
            simp only [chunk, List.length_take, List.length_drop]
            omega)) (by
              simp only [List.length_map, List.length_finRange]; exact s.property)
      else s
    ok (Slice.from l h, back)
  else fail .panic

@[rust_fun "core::slice::raw::from_mut"]
def core.slice.raw.from_mut {T : Type _} (x : T) : Result ((Slice T) × (Slice T → T)) :=
  ok (Slice.from [x] (by simp; scalar_tac), fun s => s.val.headD x)

@[rust_fun
  "core::slice::iter::{core::iter::traits::collect::IntoIterator<&'a mut [@T], &'a mut @T, core::slice::iter::IterMut<'a, @T>>}::into_iter"]
def MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter {T : Type _}
    (s : Slice T) :
    Result ((_root_.Aeneas.Std.core.slice.iter.IterMut T) ×
      (_root_.Aeneas.Std.core.slice.iter.IterMut T → Slice T)) :=
  _root_.Aeneas.Std.core.slice.Slice.iter_mut s

@[rust_fun "core::str::{str}::as_bytes_mut"]
def core.str.Str.as_bytes_mut (s : Str) : Result ((Slice Std.U8) × (Slice Std.U8 → Str)) :=
  ok (s, fun octets => octets)

@[rust_fun "core::clone::impls::{core::clone::Clone<char>}::clone"]
def Char.Insts.CoreCloneClone.clone (c : Char) : Result Char := ok c

@[rust_fun "core::char::{core::default::Default<char>}::default"]
def Char.Insts.CoreDefaultDefault.default : Result Char := ok (Char.ofNat 0)

@[rust_fun "core::sync::atomic::compiler_fence"]
def core.sync.atomic.compiler_fence (_ : core.sync.atomic.Ordering) : Result Unit := ok ()

end ct_wipe
