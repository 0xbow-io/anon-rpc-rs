/-
The external types the flow group's functions reach, written from the Rust documentation.
- `VecDeque<T, A>` is a growable ring buffer; its contents front to back are a list, and like
  Aeneas's `Vec` the model keeps the length within `usize`, since no allocation holds more. The
  allocator `A` holds no element state, so the model drops it.
-/
module
public import Aeneas
public import Ct.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

namespace anon_rpc_tor

/-- [alloc::collections::vec_deque::VecDeque]: the queue's elements, front first. -/
@[rust_type "alloc::collections::vec_deque::VecDeque"]
def alloc.collections.vec_deque.VecDeque (T : Type u) (_A : Type v) : Type u :=
  { l : List T // l.length ≤ Std.Usize.max }

end anon_rpc_tor
