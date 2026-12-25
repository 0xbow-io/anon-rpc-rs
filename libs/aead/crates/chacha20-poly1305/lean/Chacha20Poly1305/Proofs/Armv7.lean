import Chacha20Poly1305.Proofs.X86
import Chacha20Poly1305.Armv7.Funs

/-!
# The Android armv7 extraction: the keystream

On armv7 `xor_keystream` and `first_half_block` pick the portable code (`Chacha20Poly1305.Armv7`).
Both match the NEON proofs' statements, so every caller's proof holds on armv7 too: the portable
keystream through `xor_keystream_portable_spec`, and the portable first half block through
`X86.first_half_block_portable_spec`.
-/

open Aeneas Aeneas.Std Result
open chacha20_poly1305
open Chacha20Poly1305.ChaCha20 Chacha20Poly1305.Keystream

namespace Chacha20Poly1305.Armv7

/-- `xor_keystream` on armv7: the portable keystream. -/
@[step] theorem xor_keystream_spec (key : Array Std.U32 8#usize) (counter : Std.U32)
    (nonce : Array Std.U32 3#usize) (buf : Slice Std.U8)
    (hfit : counter.val + (buf.length + 63) / 64 ≤ 2 ^ 32) :
    armv7.chacha20.xor_keystream key counter nonce buf ⦃ r =>
      r.length = buf.length ∧
        ∀ k < buf.length, r.val[k]! = buf.val[k]! ^^^ ks key counter nonce k ⦄ := by
  unfold armv7.chacha20.xor_keystream
  step as ⟨b, hb⟩
  have hl : (Slice.len buf).val = buf.length := by simp
  rw [hb, hl, decide_eq_true hfit]
  step
  exact xor_keystream_portable_spec key counter nonce buf hfit

/-- `first_half_block` on armv7: the portable first half block. -/
@[step] theorem first_half_block_spec (key : Array Std.U32 8#usize) (counter : Std.U32)
    (nonce : Array Std.U32 3#usize) :
    armv7.chacha20.first_half_block key counter nonce ⦃ out =>
      ∀ i < 32, out.val[i]! = serS (blockW key counter nonce) i ⦄ := by
  unfold armv7.chacha20.first_half_block
  exact X86.first_half_block_portable_spec key counter nonce

end Chacha20Poly1305.Armv7
