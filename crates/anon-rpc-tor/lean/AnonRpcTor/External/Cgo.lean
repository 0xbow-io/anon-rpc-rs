/-
The external functions the cgo group's functions reach. Each `opaque` is the Aeneas template's placeholder,
to be replaced by a definition that matches the Rust documentation or binds to the proved crate's
own extraction: a placeholder says nothing about the code, so no theorem may rest on one.
-/
module
public import Aeneas
public import AnonRpcTor.Types
public import Ct.Funs
public import AesGcm.Funs
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

namespace anon_rpc_tor

/-- [ct_wipe::wipe::{impl ct_wipe::wipe::Wipe for [T; N]}::wipe]:
    Source: 'libs/ct/crates/wipe/src/wipe.rs', lines 69:4-69:22
    Name pattern: [ct_wipe::wipe::{ct_wipe::wipe::Wipe<[@T; @N]>}::wipe]
    Visibility: public -/
@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<[@T; @N]>}::wipe"]
def Array.Insts.Ct_wipeWipeWipe.wipe {T : Type _} {N : Std.Usize} (WipeInst : ct_wipe.wipe.Wipe T)
    (a : Array T N) : Result (Array T N) := do
  let l ← a.val.mapM WipeInst.wipe
  if h : l.length = N.val then ok (.from l (by scalar_tac)) else fail .panic

/-- `<[T]>::first_chunk::<N>`: the first `N` elements as an array, or `None` when the slice is
shorter. -/
@[rust_fun "core::slice::{[@T]}::first_chunk"]
def core.slice.Slice.first_chunk {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result (Option (Array T N)) :=
  if h : N.val ≤ s.length then
    ok (some (Array.make N (s.val.take N.val) (by simp only [List.length_take]; scalar_tac)))
  else ok none

/-- `<[T]>::first_chunk_mut::<N>`: the first `N` elements, which the caller may overwrite, or
`None` when the slice is shorter. Writing back an array replaces those elements. -/
@[rust_fun "core::slice::{[@T]}::first_chunk_mut"]
def core.slice.Slice.first_chunk_mut {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result ((Option (Array T N)) × (Option (Array T N) → Slice T)) :=
  if h : N.val ≤ s.length then
    ok (some (Array.make N (s.val.take N.val) (by simp only [List.length_take]; scalar_tac)),
      fun o => match o with
        | some a => .from (a.val ++ s.val.drop N.val) (by simp; scalar_tac)
        | none => s)
  else ok (none, fun _ => s)

/-- `<[T]>::last_mut`: the last element, which the caller may overwrite, or `None` for an empty
slice. -/
@[rust_fun "core::slice::{[@T]}::last_mut"]
def core.slice.Slice.last_mut {T : Type _} (s : Slice T) :
    Result ((Option T) × (Option T → Slice T)) :=
  if h : 0 < s.length then
    ok (some (s.val[s.length - 1]'(by scalar_tac)),
      fun o => match o with
        | some x => .from (s.val.set (s.length - 1) x) (by simp)
        | none => s)
  else ok (none, fun _ => s)

/-- `<[T]>::split_first_chunk_mut::<N>`: the first `N` elements as an array and the rest, both of
which the caller may overwrite, or `None` when the slice is shorter. Writing back a rest of
another length, which Rust's borrows rule out, leaves the slice as it was. -/
@[rust_fun "core::slice::{[@T]}::split_first_chunk_mut"]
def core.slice.Slice.split_first_chunk_mut {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result ((Option ((Array T N) × (Slice T))) × (Option ((Array T N) × (Slice T)) → Slice T)) :=
  if h : N.val ≤ s.length then
    ok (some (Array.make N (s.val.take N.val) (by simp only [List.length_take]; scalar_tac),
        .from (s.val.drop N.val) (by simp; scalar_tac)),
      fun o => match o with
        | some (a, r) =>
          if hr : r.length = s.length - N.val then .from (a.val ++ r.val) (by simp; scalar_tac)
          else s
        | none => s)
  else ok (none, fun _ => s)

/-- `<[T]>::split_first_mut`: the first element and the rest, both of which the caller may
overwrite, or `None` for an empty slice. Writing back a rest of another length, which Rust's
borrows rule out, leaves the slice as it was. -/
@[rust_fun "core::slice::{[@T]}::split_first_mut"]
def core.slice.Slice.split_first_mut {T : Type _} (s : Slice T) :
    Result ((Option (T × (Slice T))) × (Option (T × (Slice T)) → Slice T)) :=
  if h : 0 < s.length then
    ok (some (s.val[0]'(by scalar_tac), .from (s.val.drop 1) (by simp; scalar_tac)),
      fun o => match o with
        | some (x, r) =>
          if hr : r.length = s.length - 1 then .from (x :: r.val) (by simp; scalar_tac)
          else s
        | none => s)
  else ok (none, fun _ => s)

end anon_rpc_tor
