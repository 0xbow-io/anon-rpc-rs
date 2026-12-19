/-
The type the x86_64 extraction leaves external: the SSE register `__m128i`, 128 bits, as the
instruction models in `lean/x86-64` (`X86_64`) take it. It is declared inside this extraction's
namespace, since aes-gcm's extraction declares the same Rust name at the root.
-/
module
public import Aeneas
public import Sha2Hmac.Types
@[expose] public section
open Aeneas Aeneas.Std Result

-- The type keeps Rust's path inside the extraction's namespace, which repeats a name.
set_option linter.dupNamespace false

namespace sha2_hmac.x86

@[rust_type "core::core_arch::x86::__m128i"]
abbrev core.core_arch.x86.__m128i : Type := BitVec 128

end sha2_hmac.x86
