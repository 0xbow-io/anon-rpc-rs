/-
The FIPS 203 §7.2 modulus check as `EncapsulationKey::check` computes it: `is_reduced12` accepts
exactly the keys whose 12-bit words are all below `q`, which is when re-encoding the decoded t̂
gives the key's bytes back.
-/
import MlKemCrate.Proofs.KeyExpand
import MlKemCrate.Proofs.SpecForms

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem
open ml_kem

namespace MlKemCrate
open Encode

/-- The 12-bit word `i` of `B`, unreduced. -/
def raw12 (B : Bytes) (i : Nat) : Nat :=
  bitsVal (fun j => (B[(i * 12 + j) / 8]!).toNat.testBit ((i * 12 + j) % 8)) 12

theorem raw12_encode (F : Poly) (i : Nat) (hi : i < 256) : raw12 (ByteEncode 12 F) i = F[i].val := by
  have hF : F[i].val < 2 ^ 12 := by
    have := F[i].isLt; have hq : (q : Nat) = 3329 := rfl; omega
  have key : ∀ j < 12, ((ByteEncode 12 F)[(i * 12 + j) / 8]!).toNat.testBit ((i * 12 + j) % 8) =
      F[i].val.testBit j := by
    intro j hj
    have hk : (i * 12 + j) / 8 < 384 := by omega
    rw [byteEncode_spec 12 (by omega), getElem!_pos _ _ (by rw [List.length_ofFn]; omega),
      List.getElem_ofFn, byte, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (bitsVal_lt _ 8),
      bitsVal_testBit]
    have e : 8 * ((i * 12 + j) / 8) + (i * 12 + j) % 8 = i * 12 + j := by omega
    simp only [Nat.mod_lt _ (by omega : 0 < 8), decide_true, Bool.true_and, e]
    have e1 : (i * 12 + j) / 12 = i := by omega
    have e2 : (i * 12 + j) % 12 = j := by omega
    simp [e1, e2, vf, hi]
  rw [raw12, bitsVal_congr _ (fun j => F[i].val.testBit j) 12 key,
    ← eq_bitsVal _ 12 _ hF (fun _ _ => rfl)]

theorem decode12_raw (B : Bytes) (hB : B.length = 384) (i : Nat) (hi : i < 256) :
    (ByteDecode12 B)[i].val = raw12 B i % 3329 := by
  rw [ByteDecode12, byteDecodeMod_get 12 q B hB i hi]
  rfl

/-- FIPS 203 (7.1) on one polynomial: re-encoding the decoded bytes gives them back exactly when
every 12-bit word is below `q`. -/
theorem encode_decode12 (B : Bytes) (hB : B.length = 384) :
    ByteEncode 12 (ByteDecode12 B) = B ↔ ∀ i < 256, raw12 B i < 3329 := by
  constructor
  · intro h i hi
    have e := raw12_encode (ByteDecode12 B) i hi
    rw [h] at e
    rw [e]
    have := (ByteDecode12 B)[i].isLt
    have hq : (q : Nat) = 3329 := rfl
    omega
  · intro h
    have hr := specBytes_rustBytes B
    have hs := specBytes_eq_byteEncode 12 (by omega) (ByteDecode12 B) (rustBytes B)
      (by simp [rustBytes, hB]) ?_
    · rw [hr] at hs; exact hs.symm
    intro k hk j hj
    have hk' : k < B.length := by omega
    have hi : (8 * k + j) / 12 < 256 := by omega
    have hlt := h _ hi
    rw [vf, dite_eq_left hi, decode12_raw B hB _ hi, Nat.mod_eq_of_lt hlt, raw12, bitsVal_testBit]
    have e : (8 * k + j) / 12 * 12 + (8 * k + j) % 12 = 8 * k + j := by omega
    simp only [Nat.mod_lt _ (by omega : 0 < 12), decide_true, Bool.true_and, e]
    have e1 : (8 * k + j) / 8 = k := by omega
    have e2 : (8 * k + j) % 8 = j := by omega
    rw [e1, e2, getElem!_pos _ k (by simp [rustBytes]; omega), getElem!_pos B k hk']
    simp [rustBytes, rustByte]
    rfl

theorem slice_chunks (B : Bytes) (m : Nat) :
    ∀ n, m * n ≤ B.length → slice B 0 (m * n) = (List.range n).flatMap fun i => slice B (m * i) (m * (i + 1))
  | 0, _ => by simp [slice]
  | n + 1, h => by
    rw [List.range_succ, List.flatMap_append, ← slice_chunks B m n (by rw [Nat.mul_succ] at h; omega)]
    simp only [slice, List.drop_zero, Nat.sub_zero, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [Nat.mul_succ, List.take_add]
    congr 2
    omega

theorem flatMap_range_eq_iff (n m : Nat) (f g : Nat → Bytes) (hf : ∀ i < n, (f i).length = m)
    (hg : ∀ i < n, (g i).length = m) :
    (List.range n).flatMap f = (List.range n).flatMap g ↔ ∀ i < n, f i = g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    constructor
    · intro h
      have hl : (f n).length = (g n).length := by rw [hf n (by omega), hg n (by omega)]
      obtain ⟨h1, h2⟩ := List.append_inj' h hl
      have := (ih (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega))).1 h1
      intro i hi
      by_cases e : i < n
      · exact this i e
      · rw [show i = n by omega]; exact h2
    · intro h
      rw [(ih (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega))).2
        (fun i hi => h i (by omega)), h n (by omega)]

theorem slice_length (B : Bytes) (a b : Nat) (h : b ≤ B.length) (hab : a ≤ b) :
    (slice B a b).length = b - a := by
  simp [slice]; omega

theorem slice_get! (B : Bytes) (a b n : Nat) (hn : n < b - a) (h : b ≤ B.length) :
    (slice B a b)[n]! = B[a + n]! := by
  rw [getElem!_pos _ _ (by rw [slice_length B a b h (by omega)]; exact hn),
    getElem!_pos _ _ (by omega)]
  simp [slice]

theorem flatMap_range_congr (n : Nat) (f g : Nat → Bytes) (h : ∀ i < n, f i = g i) :
    (List.range n).flatMap f = (List.range n).flatMap g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_append,
      ih (fun i hi => h i (by omega))]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [h n (by omega)]

/-- FIPS 203 §7.2's modulus check on a key of rank `k`: all `256 k` words below `q`. -/
theorem encapsKeyCheck_iff (P : ParamSet) (ek : Bytes) (hl : ek.length = P.ekLen) :
    encapsKeyCheck P ek = true ↔
      ∀ i < P.k, ∀ t < 256, raw12 (slice ek (384 * i) (384 * i + 384)) t < 3329 := by
  have hk : 384 * P.k ≤ ek.length := by rw [hl, ParamSet.ekLen]; omega
  have hc : ∀ i < P.k, (slice ek (384 * i) (384 * i + 384)).length = 384 := fun i hi => by
    rw [slice_length _ _ _ (by omega) (by omega)]; omega
  simp only [encapsKeyCheck, hl, beq_self_eq_true, Bool.true_and, beq_iff_eq]
  rw [ByteEncode12Vec, ByteDecode12Vec, Array.toList_map, Array.toList_range, List.flatMap_map,
    flatMap_range_congr P.k _ (fun i => ByteEncode 12 (ByteDecode12 (slice ek (384 * i) (384 * i + 384))))
      (fun i hi => by
        rw [slice_slice ek (384 * P.k) (384 * i) (384 * (i + 1)) (by omega) (by omega), Nat.mul_succ]),
    slice_chunks ek 384 P.k hk,
    flatMap_range_eq_iff P.k 384 _ _ (fun i hi => byteEncode12_length _)
      (fun i hi => by rw [Nat.mul_succ]; exact hc i hi)]
  constructor
  · intro h i hi
    exact (encode_decode12 _ (hc i hi)).1 (by rw [h i hi, Nat.mul_succ])
  · intro h i hi
    rw [Nat.mul_succ]
    exact (encode_decode12 _ (hc i hi)).2 (h i hi)

/-- The word the Rust's `is_reduced12` reads is the word of the key's chunk. -/
theorem dv12_chunk (bytes : List Std.U8) (K i t : Nat) (hi : i < K) (ht : t < 256)
    (hl : 384 * K ≤ bytes.length) :
    Encode.dv 12 bytes (256 * i + t) = raw12 (slice (specBytes bytes) (384 * i) (384 * i + 384)) t := by
  unfold Encode.dv raw12
  apply bitsVal_congr
  intro j hj
  have hb : (specBytes bytes).length = bytes.length := specBytes_length _
  rw [slice_get! _ _ _ _ (by omega) (by omega)]
  have e1 : (384 * i + (t * 12 + j) / 8) = ((256 * i + t) * 12 + j) / 8 := by omega
  have e2 : (t * 12 + j) % 8 = ((256 * i + t) * 12 + j) % 8 := by omega
  rw [e1, e2, specBytes_get!]

/-- `check` is FIPS 203 §7.2's encapsulation key check: it accepts exactly the keys that pass
`encapsKeyCheck`. -/
theorem check_spec {K EK CT : Std.Usize} (hP : Params K EK CT) (bytes : Std.Array Std.U8 EK)
    (P : ParamSet) (hPk : P.k = K.val) :
    mlkem.EncapsulationKey.check K CT bytes ⦃ r =>
      r = core.result.Result.Ok () ↔ encapsKeyCheck P (specBytes bytes.val) = true ⦄ := by
  have hK4 := hP.k
  have hE := hP.ek
  have hl : bytes.val.length = EK.val := bytes.property
  unfold mlkem.EncapsulationKey.check
  step with assert_parameters_spec hP
  have hm : K.val * mlkem.encode.POLY_BYTES.val ≤ 4 * 384 := by
    simp only [mlkem.encode.POLY_BYTES]; simp; omega
  step as ⟨n, hn⟩
  have hn' : n.val = 384 * K.val := by rw [hn]; simp [mlkem.encode.POLY_BYTES]; ring
  step with Encode.is_reduced12_spec bytes n (by omega) (by omega) as ⟨b, hb⟩
  rw [encapsKeyCheck_iff P _ (by rw [specBytes_length, hl, hE, ParamSet.ekLen, hPk])]
  have key : (∀ k < 2 * (n.val / 3), Encode.dv 12 bytes.val k < 3329) ↔
      ∀ i < P.k, ∀ t < 256, raw12 (slice (specBytes bytes.val) (384 * i) (384 * i + 384)) t < 3329 := by
    rw [hn', hPk]
    constructor
    · intro h i hi t ht
      rw [← dv12_chunk bytes.val K.val i t hi ht (by omega)]
      exact h _ (by omega)
    · intro h k hk
      have e : k = 256 * (k / 256) + k % 256 := by omega
      rw [e, dv12_chunk bytes.val K.val _ _ (by omega) (by omega) (by omega)]
      exact h _ (by omega) _ (by omega)
  split
  · rename_i hbt
    simp only [WP.spec_ok, true_iff]
    exact key.1 (hb.1 hbt)
  · rename_i hbf
    simp only [WP.spec_ok, reduceCtorEq, false_iff]
    intro h
    exact hbf (hb.2 (key.2 h))
