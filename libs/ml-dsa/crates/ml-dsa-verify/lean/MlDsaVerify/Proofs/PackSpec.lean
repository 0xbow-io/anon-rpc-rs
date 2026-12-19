/-
FIPS 204's bit packing in closed form: SimpleBitPack(w, b) is the `32·c` bytes, little-endian, of
the integer `Σ w[i]·2^(c·i)`, `c = bitlen b`, when every coefficient lies in `[0, 2^c)`. The
proof of `pack_bits` in `src/encode.rs` meets the specification here.
-/
import MlDsaVerify.Proofs.EncodeSpec

open MlDsa.Spec

namespace MlDsaVerify

/-- Coefficients `0` to `n - 1` of `w`, `c` bits each, lowest first, as one integer. -/
def packNat (w : Nat → Nat) (c : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => packNat w c n + w n * 2^(c * n)

theorem packNat_congr (f g : Nat → Nat) (c n : Nat) (h : ∀ i < n, f i = g i) :
    packNat f c n = packNat g c n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [packNat]; rw [ih fun i hi => h i (by omega), h n (by omega)]

theorem packNat_lt (w : Nat → Nat) (c n : Nat) (hw : ∀ j < n, w j < 2^c) :
    packNat w c n < 2^(c * n) := by
  induction n with
  | zero => simp [packNat]
  | succ n ih =>
    simp only [packNat]
    have h1 := ih (fun j hj => hw j (by omega))
    have h2 : w n + 1 ≤ 2^c := hw n (by omega)
    calc packNat w c n + w n * 2^(c * n) < 2^(c * n) + w n * 2^(c * n) := by omega
      _ = (w n + 1) * 2^(c * n) := by ring
      _ ≤ 2^c * 2^(c * n) := Nat.mul_le_mul_right _ h2
      _ = 2^(c * (n + 1)) := by rw [← Nat.pow_add]; ring_nf

/-- `packNat` up to `m` is `packNat` up to `n ≤ m` plus a multiple of `2^(c·n)`. -/
theorem packNat_split (w : Nat → Nat) (c n m : Nat) (h : n ≤ m) :
    ∃ R, packNat w c m = packNat w c n + 2^(c * n) * R := by
  induction m with
  | zero => exact ⟨0, by rw [show n = 0 by omega]; simp⟩
  | succ m ih =>
    by_cases hn : n = m + 1
    · exact ⟨0, by rw [hn]; simp⟩
    · obtain ⟨R, hR⟩ := ih (by omega)
      refine ⟨R + w m * 2^(c * (m - n)), ?_⟩
      simp only [packNat]
      rw [hR, show c * m = c * n + c * (m - n) by rw [← Nat.mul_add]; congr 1; omega, Nat.pow_add]
      ring

theorem packNat_testBit (w : Nat → Nat) (c n t : Nat) (hw : ∀ j < n, w j < 2^c) :
    (packNat w c (n + 1)).testBit t =
      if t < c * n then (packNat w c n).testBit t else (w n).testBit (t - c * n) := by
  simp only [packNat]
  rw [Nat.add_comm, Nat.mul_comm (w n), Nat.testBit_two_pow_mul_add _ (packNat_lt w c n hw)]

theorem arr_get!_pos {α : Type} [Inhabited α] (a : Array α) (i : Nat) (h : i < a.size) :
    a[i]! = a[i] := by
  simp [h]

theorem arr_append_get!_left {α : Type} [Inhabited α] (a b : Array α) (t : Nat) (h : t < a.size) :
    (a ++ b)[t]! = a[t]! := by
  rw [arr_get!_pos _ _ (by simp; omega), arr_get!_pos _ _ h, Array.getElem_append_left h]

theorem arr_append_get!_right {α : Type} [Inhabited α] (a b : Array α) (t : Nat)
    (h1 : a.size ≤ t) (h2 : t < a.size + b.size) : (a ++ b)[t]! = b[t - a.size]! := by
  rw [arr_get!_pos _ _ (by simp; omega), arr_get!_pos _ _ (by omega),
    Array.getElem_append_right h1]

theorem arr_modify_get! {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (f : α → α)
    (hj : j < a.size) : (a.modify i f)[j]! = if i = j then f a[j]! else a[j]! := by
  rw [arr_get!_pos _ _ (by simpa using hj), Array.getElem_modify, arr_get!_pos _ _ hj]

/-- FIPS 204 Algorithm 9 IntegerToBits(x, α) is the low `α` bits of `x`. -/
theorem integerToBits_get (x α : Nat) :
    (IntegerToBits x α).size = α ∧ ∀ t < α, (IntegerToBits x α)[t]! = x.testBit t := by
  have key : ∀ n, n ≤ α →
      let p := (List.range' 0 n).foldl (fun (b : Nat × Bits) i => (b.1 / 2, b.2.set! i (b.1 % 2 == 1)))
        (x, Array.replicate α false)
      p.1 = x / 2^n ∧ p.2.size = α ∧ ∀ t < n, p.2[t]! = x.testBit t := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      rw [List.range'_concat, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.one_mul] at h1 h2 h3 ⊢
      refine ⟨by rw [h1, Nat.div_div_eq_div_mul, ← Nat.pow_succ], by rw [Array.size_set!]; exact h2, ?_⟩
      intro t ht
      rw [arr_set!_get _ _ _ _ (by omega)]
      split
      · rename_i h; subst h
        rw [h1, Nat.testBit_eq_decide_div_mod_eq, beq_nat_decide]
      · exact h3 t (by omega)
  obtain ⟨_, h2, h3⟩ := key α (le_refl _)
  simp only [IntegerToBits, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  exact ⟨h2, h3⟩

/-- `bitsNat` grows by one bit at the top. -/
theorem bitsNat_snoc (y : Bits) (s n : Nat) :
    bitsNat y s (n + 1) = bitsNat y s n + (y[s + n]!).toNat * 2^n := by
  induction n generalizing s with
  | zero => simp [bitsNat]
  | succ n ih =>
    rw [bitsNat, ih (s + 1), bitsNat, show s + 1 + n = s + (n + 1) by omega, Nat.pow_succ]
    ring

/-- FIPS 204 Algorithm 12 BitsToBytes(y) on `8m` bits that are the low bits of `N`: byte `k` is
byte `k` of `N`. -/
theorem bitsToBytes_get (y : Bits) (m N : Nat) (hy : y.size = 8 * m)
    (hb : ∀ t < 8 * m, y[t]! = N.testBit t) :
    (BitsToBytes y).length = m ∧
      ∀ k < m, (BitsToBytes y)[k]! = UInt8.ofNat (N / 2^(8 * k) % 256) := by
  have hsz : (8 * m + 7) / 8 = m := by omega
  have key : ∀ i, i ≤ 8 * m →
      let z := (List.range' 0 i).foldl (fun (z : Array Nat) j => z.modify (j / 8)
        (· + (y[j]!).toNat * 2^(j % 8))) (Array.replicate m 0)
      z.size = m ∧ ∀ k < m, z[k]! = bitsNat y (8 * k) (min 8 (i - 8 * k)) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨by simp, fun k hk => ?_⟩
      rw [arr_get!_pos _ _ (by simpa using hk)]; simp [bitsNat]
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [List.range'_concat, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.one_mul] at h1 h2 ⊢
      refine ⟨by simp [h1], ?_⟩
      intro k hk
      rw [arr_modify_get! _ _ _ _ (by omega)]
      split
      · rename_i h; subst h
        rw [h2 _ hk, show min 8 (i + 1 - 8 * (i / 8)) = min 8 (i - 8 * (i / 8)) + 1 by omega,
          bitsNat_snoc, show 8 * (i / 8) + min 8 (i - 8 * (i / 8)) = i by omega,
          show min 8 (i - 8 * (i / 8)) = i % 8 by omega]
      · rw [h2 _ hk]
        congr 1
        omega
  obtain ⟨h1, h2⟩ := key (8 * m) (le_refl _)
  simp only [BitsToBytes, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, pure_bind,
    Id.run_pure, hy, hsz]
  refine ⟨by simp only [List.length_map, Array.length_toList]; exact h1, ?_⟩
  intro k hk
  rw [show (List.map UInt8.ofNat _)[k]! = UInt8.ofNat _ from by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList,
      Array.getElem?_eq_getElem (by omega)]
    simp only [Option.map_some, Option.getD_some]
    rw [← arr_get!_pos _ _ (by omega)]]
  rw [h2 k hk, show min 8 (8 * m - 8 * k) = 8 by omega,
    bitsNat_of_testBit y N (8 * k) (8 * k) 8 (fun t ht => hb _ (by omega))]
  rfl

/-- FIPS 204 Algorithm 16 SimpleBitPack(w, b), for coefficients in `[0, 2^c)`, `c = bitlen b`:
`32·c` bytes, byte `k` being byte `k` of `Σ w[i]·2^(c·i)`. -/
theorem simpleBitPack_get (w : IntPoly) (b : Nat)
    (hw : ∀ i : Nat, i < 256 → 0 ≤ w[i]! ∧ w[i]!.toNat < 2^(bitlen b)) :
    (SimpleBitPack w b).length = 32 * bitlen b ∧ ∀ k < 32 * bitlen b,
      (SimpleBitPack w b)[k]! =
        UInt8.ofNat (packNat (fun i : Nat => w[i]!.toNat) (bitlen b) 256 / 2^(8 * k) % 256) := by
  set c := bitlen b
  set W : Nat → Nat := fun i : Nat => w[i]!.toNat
  have key : ∀ n, n ≤ 256 →
      let z := (List.range' 0 n).foldl (fun (z : Bits) (i : Nat) => z ++ IntegerToBits w[i]!.toNat c) #[]
      z.size = c * n ∧ ∀ t < c * n, z[t]! = (packNat W c n).testBit t := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨g1, g2⟩ := integerToBits_get (w[n]!.toNat) c
      rw [List.range'_concat, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.one_mul] at h1 h2 ⊢
      refine ⟨by simp [h1, g1, Nat.mul_succ], ?_⟩
      intro t ht
      rw [packNat_testBit W c n t (fun j hj => (hw j (by omega)).2)]
      split
      · rename_i h
        rw [arr_append_get!_left _ _ _ (by omega), h2 t h]
      · rename_i h
        rw [arr_append_get!_right _ _ _ (by omega) (by rw [g1, h1]; rw [Nat.mul_succ] at ht; omega),
          h1, g2 _ (by rw [Nat.mul_succ] at ht; omega)]
  obtain ⟨h1, h2⟩ := key 256 (le_refl _)
  have hrw : SimpleBitPack w b = BitsToBytes
      ((List.range' 0 256).foldl (fun (z : Bits) (i : Nat) => z ++ IntegerToBits w[i]!.toNat c) #[]) := by
    simp only [SimpleBitPack, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      List.forIn_pure_yield_eq_foldl, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, pure_bind,
      Id.run_pure]
    rfl
  rw [hrw]
  exact bitsToBytes_get _ (32 * c) _ (by rw [h1]; ring) (fun t ht => h2 t (by omega))

end MlDsaVerify
