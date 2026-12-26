/-
FIPS 204's NTT and NTT⁻¹ (`MlDsa.Spec.Ntt`) as nested folds over their butterflies, the form the
proofs of `src/ntt.rs` follow loop by loop.
-/
import MlDsa.Spec.Ntt

open MlDsa.Spec

namespace MlDsaVerify

/-- One Cooley-Tukey butterfly of Algorithm 41, lines 9 to 11, on entries `j` and `j + len`. -/
def bfly (z : Zq) (len : Nat) (b : Poly) (j : Nat) : Poly :=
  (b.set! (j + len) (b[j]! - z * b[j + len]!)).set! j
    ((b.set! (j + len) (b[j]! - z * b[j + len]!))[j]! + z * b[j + len]!)

/-- One block of Algorithm 41, lines 5 to 12: the butterflies from `start = 2 len s`, with the
next twiddle. -/
def nttBlock (len : Nat) (st : Poly × Nat) (s : Nat) : Poly × Nat :=
  ((List.range' (2 * len * s) len).foldl (bfly (zetas (st.2 + 1)) len) st.1, st.2 + 1)

/-- One layer of Algorithm 41, with `len = 128 / 2^l`. -/
def nttLayer (st : Poly × Nat) (l : Nat) : Poly × Nat :=
  (List.range' 0 (256 / (2 * (128 / 2 ^ l)))).foldl (nttBlock (128 / 2 ^ l)) st

theorem NTT_eq (w : Poly) : NTT w = ((List.range' 0 8).foldl nttLayer (w, 0)).1 := by
  simp only [NTT, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Nat.sub_zero,
    Nat.add_sub_cancel_left, Nat.div_one, Nat.add_sub_cancel]
  rfl

/-- One Gentleman-Sande butterfly of Algorithm 42, lines 9 to 12, on entries `j` and `j + len`. -/
def gs (z : Zq) (len : Nat) (b : Poly) (j : Nat) : Poly :=
  let b1 := b.set! j (b[j]! + b[j + len]!)
  let b2 := b1.set! (j + len) (b[j]! - b1[j + len]!)
  b2.set! (j + len) (z * b2[j + len]!)

/-- One block of Algorithm 42, lines 5 to 13: the butterflies from `start = 2 len s`, with the
previous twiddle. -/
def invBlock (len : Nat) (st : Poly × Nat) (s : Nat) : Poly × Nat :=
  ((List.range' (2 * len * s) len).foldl (gs (0 - zetas (st.2 - 1)) len) st.1, st.2 - 1)

/-- One layer of Algorithm 42, with `len = 2^l`. -/
def invLayer (st : Poly × Nat) (l : Nat) : Poly × Nat :=
  (List.range' 0 (256 / (2 * 2 ^ l))).foldl (invBlock (2 ^ l)) st

theorem NTTInv_eq (w : Poly) :
    NTTInv w = ((List.range' 0 8).foldl invLayer (w, 256)).1.map ((8347681 : Zq) * ·) := by
  simp only [NTTInv, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Nat.sub_zero,
    Nat.add_sub_cancel_left, Nat.div_one, Nat.add_sub_cancel]
  rfl
