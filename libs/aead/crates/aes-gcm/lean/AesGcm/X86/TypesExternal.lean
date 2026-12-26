/-
The types the x86_64 extraction leaves external. `check.sh` fails when the extraction needs any
other.

- `__m128i` is one 128-bit register, as the Intel instruction models in `lean/x86-64` (`X86_64`)
  take it.
- The soft GHASH key has no `#[cfg]` that x86_64 and the host extraction tell apart, so inside the
  namespace `aes_gcm.x86` its name resolves to the host extraction's definition (`AesGcm.Types`).
-/
module
public import Aeneas
public import AesGcm.Types
@[expose] public section

@[rust_type "core::core_arch::x86::__m128i"]
abbrev core.core_arch.x86.__m128i : Type := BitVec 128
