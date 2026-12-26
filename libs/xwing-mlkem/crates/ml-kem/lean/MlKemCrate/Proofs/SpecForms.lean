/-
Closed forms of FIPS 203's K-PKE.KeyGen and K-PKE.Encrypt (Algorithms 13 and 14). The
specification builds Â, ŝ, ê, ŷ, e₁ and e₂ in loops in the `Option` monad; these lemmas state each
result as a list map, given the matrix entries SampleNTT returns, so the Rust's loops can be matched
entry by entry.
-/
import MlKemCrate.Proofs.Common
import MlKemCrate.Proofs.EncodeSpec
open XwingMlkem.Spec XwingMlkem.Spec.MlKem
namespace MlKemCrate

def rowOf (k : Nat) (f : Nat → Poly) : Array Poly := ((List.range k).map f).toArray
def matOf (k : Nat) (M : Nat → Nat → Poly) : PolyMat :=
  ((List.range k).map fun i => rowOf k (M i)).toArray

theorem forIn_row (ρ : Bytes) (i : Nat) (M : Nat → Poly) :
    ∀ (n s : Nat) (acc : Array Poly), (∀ j, s ≤ j → j < s + n →
      SampleNTT XOF (ρ ++ [byte j, byte i]) = some (M j)) →
    (forIn (List.range' s n) acc fun j (t : Array Poly) => do
      let x ← SampleNTT XOF (ρ ++ [byte j, byte i])
      pure (ForInStep.yield (t.push x))) = some (acc ++ ((List.range' s n).map M).toArray)
  | 0, s, acc, _ => by simp
  | n + 1, s, acc, h => by
    rw [List.range'_succ, List.forIn_cons, h s (le_refl _) (by omega)]
    have := forIn_row ρ i M n (s + 1) (acc.push (M s)) (fun j h1 h2 => h j (by omega) (by omega))
    simp only [Option.bind_eq_bind, Option.pure_def] at this
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_some, this]
    simp

theorem forIn_mat (ρ : Bytes) (k : Nat) (M : Nat → Nat → Poly)
    (h : ∀ i < k, ∀ j < k, SampleNTT XOF (ρ ++ [byte j, byte i]) = some (M i j)) :
    ∀ (n s : Nat) (acc : PolyMat), s + n ≤ k →
    (forIn (List.range' s n) acc fun i (t : PolyMat) => do
      let r ← forIn (List.range' 0 k) (#[] : Array Poly) fun j (t : Array Poly) => do
        let x ← SampleNTT XOF (ρ ++ [byte j, byte i])
        pure (ForInStep.yield (t.push x))
      pure (ForInStep.yield (t.push r))) =
      some (acc ++ ((List.range' s n).map fun i => rowOf k (M i)).toArray)
  | 0, s, acc, _ => by simp
  | n + 1, s, acc, hs => by
    rw [List.range'_succ, List.forIn_cons,
      forIn_row ρ s (M s) k 0 #[] (fun j _ h2 => h s (by omega) j (by omega))]
    have hr : (#[] : Array Poly) ++ ((List.range' 0 k).map (M s)).toArray = rowOf k (M s) := by
      simp [rowOf, List.range_eq_range']
    have := forIn_mat ρ k M h n (s + 1) (acc.push (rowOf k (M s))) (by omega)
    simp only [Option.bind_eq_bind, Option.pure_def] at this
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_some, hr, this]
    simp

theorem forIn_noise (η : Nat) (σ : Bytes) :
    ∀ (l : List Nat) (n0 : Nat) (acc : Array Poly),
    (forIn l (n0, acc) fun _ (s : Nat × Array Poly) =>
      some (ForInStep.yield (s.1 + 1, s.2.push (SamplePolyCBD η (PRF η σ (byte s.1)))))) =
      some (n0 + l.length, acc ++ ((List.range' n0 l.length).map fun t =>
        SamplePolyCBD η (PRF η σ (byte t))).toArray)
  | [], n0, acc => by simp
  | x :: l, n0, acc => by
    rw [List.forIn_cons]
    have := forIn_noise η σ l (n0 + 1) (acc.push (SamplePolyCBD η (PRF η σ (byte n0))))
    show Option.bind _ _ = _
    simp only [Option.bind_some]
    rw [this]
    simp [List.range'_succ]
    omega


theorem range_size (k : Nat) : [:k].size = k := by simp [Std.Legacy.Range.size]

theorem noise_row (η : Nat) (σ : Bytes) (n0 k : Nat) :
    (#[] : Array Poly) ++ ((List.range' n0 k).map fun t => SamplePolyCBD η (PRF η σ (byte t))).toArray =
      rowOf k fun t => SamplePolyCBD η (PRF η σ (byte (n0 + t))) := by
  simp [rowOf, List.range'_eq_map_range]

/-- K-PKE.Encrypt (FIPS 203 Algorithm 14) with its loops evaluated, given `Â[i, j] = M i j`. -/
theorem kpkeEncrypt_eq (P : ParamSet) (ek m r : Bytes) (M : Nat → Nat → Poly)
    (hM : ∀ i < P.k, ∀ j < P.k,
      SampleNTT XOF (slice ek (384 * P.k) (384 * P.k + 32) ++ [byte j, byte i]) = some (M i j)) :
    KPKE.Encrypt P ek m r = some (
      let y := (rowOf P.k fun t => SamplePolyCBD P.η₁ (PRF P.η₁ r (byte t))).map NTT
      let e₁ := rowOf P.k fun t => SamplePolyCBD P.η₂ (PRF P.η₂ r (byte (P.k + t)))
      let e₂ := SamplePolyCBD P.η₂ (PRF P.η₂ r (byte (P.k + P.k)))
      let u := vecAdd ((matTMulVec P.k (matOf P.k M) y).map NTTInv) e₁
      let μ := (ByteDecode 1 m).map (Decompress 1)
      let v := polyAdd (polyAdd (NTTInv (dot P.k (ByteDecode12Vec P.k (slice ek 0 (384 * P.k)))
        y)) e₂) μ
      u.toList.flatMap (fun uᵢ => ByteEncode P.du (uᵢ.map (Compress P.du))) ++
        ByteEncode P.dv (v.map (Compress P.dv))) := by
  unfold KPKE.Encrypt
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', range_size]
  rw [forIn_mat _ P.k M hM P.k 0 #[] (by omega)]
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_some, forIn_noise,
    List.length_range', Nat.zero_add, noise_row]
  simp [matOf, List.range_eq_range']

/-- K-PKE.KeyGen (FIPS 203 Algorithm 13) with its loops evaluated, given `Â[i, j] = M i j`. -/
theorem kpkeKeyGen_eq (P : ParamSet) (d : Bytes) (M : Nat → Nat → Poly)
    (hM : ∀ i < P.k, ∀ j < P.k,
      SampleNTT XOF ((G (d ++ [byte P.k])).1 ++ [byte j, byte i]) = some (M i j)) :
    KPKE.KeyGen P d = some (
      let σ := (G (d ++ [byte P.k])).2
      let s := (rowOf P.k fun t => SamplePolyCBD P.η₁ (PRF P.η₁ σ (byte t))).map NTT
      let e := (rowOf P.k fun t => SamplePolyCBD P.η₁ (PRF P.η₁ σ (byte (P.k + t)))).map NTT
      (ByteEncode12Vec (vecAdd (matMulVec P.k (matOf P.k M) s) e) ++ (G (d ++ [byte P.k])).1,
        ByteEncode12Vec s)) := by
  unfold KPKE.KeyGen
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', range_size]
  rw [forIn_mat _ P.k M hM P.k 0 #[] (by omega)]
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_some, forIn_noise,
    List.length_range', Nat.zero_add, noise_row]
  simp [matOf, List.range_eq_range']

theorem byteEncode12_length (F : Poly) : (ByteEncode 12 F).length = 384 := by
  rw [Encode.byteEncode_spec 12 (by omega)]; exact List.length_ofFn

/-- ByteDecode₁₂ undoes ByteEncode₁₂ on `ℤ_q` coefficients, which are below `2^12`. -/
theorem byteDecode12_byteEncode12 (F : Poly) : ByteDecode12 (ByteEncode 12 F) = F := by
  apply Vector.ext
  intro i hi
  apply Fin.ext
  rw [ByteDecode12, Encode.byteDecodeMod_get 12 q _ (byteEncode12_length F) i hi]
  have hF : F[i].val < 2 ^ 12 := by
    have := F[i].isLt; have hq : (q : Nat) = 3329 := rfl; omega
  have key : ∀ j < 12, ((ByteEncode 12 F)[(i * 12 + j) / 8]!).toNat.testBit ((i * 12 + j) % 8) =
      F[i].val.testBit j := by
    intro j hj
    have hk : (i * 12 + j) / 8 < 384 := by omega
    rw [Encode.byteEncode_spec 12 (by omega), getElem!_pos _ _ (by rw [List.length_ofFn]; omega),
      List.getElem_ofFn, byte, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Encode.bitsVal_lt _ 8),
      Encode.bitsVal_testBit]
    have e : 8 * ((i * 12 + j) / 8) + (i * 12 + j) % 8 = i * 12 + j := by omega
    simp only [Nat.mod_lt _ (by omega : 0 < 8), decide_true, Bool.true_and, e]
    have e1 : (i * 12 + j) / 12 = i := by omega
    have e2 : (i * 12 + j) % 12 = j := by omega
    simp [e1, e2, Encode.vf, hi]
  rw [Encode.bitsVal_congr _ (fun j => F[i].val.testBit j) 12 key,
    ← Encode.eq_bitsVal _ 12 _ hF (fun _ _ => rfl)]
  exact Nat.mod_eq_of_lt F[i].isLt
