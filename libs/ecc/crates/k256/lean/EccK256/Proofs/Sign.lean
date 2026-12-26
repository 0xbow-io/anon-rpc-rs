/-
`src/ecdsa.rs`'s signing against the specification. `sign_prehash` is Ethereum's recoverable
signing (`Ecc.Spec.Evm.signRecoverable`): FIPS 186-5 §6.4.1 under RFC 6979's nonce over
HMAC-SHA-256, then the low-`s` form with its recovery identifier. `sign_prehash_unnormalized` is
the same signature before the low-`s` step. The check before release accepts both, and the only
error is the one at the candidate bound.

`drawState` is RFC 6979 §3.2 step h's sequence of states for a 256-bit order, and `State` says where in
it the code's generator is: the code rejects a candidate when it asks for the next one, so between
two calls it holds the state before the rejection.
-/
import EccK256.Proofs.LowS
import EccK256.Proofs.Negate
import EccK256.Proofs.SecretKey
import EccEcdsa.Proofs.Nonces

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccK256.Group EccK256.Curve
open ecc_ecdsa.Rfc (hmacSha256 oct)

namespace ecc_k256

/-! ## One signature -/

/-- A recovery identifier as the specification's number: the parity of `R`'s `y`, plus `2` where
`x_R ≥ n`. -/
def recNat (v : ecdsa.RecoveryId) : Nat := v.y_odd.toNat + 2 * v.x_reduced.toNat

/-- The recovery identifier of the point `(x, y)`. -/
def pointId (x y : Secp256k1.curve.F) : Nat := y.val % 2 + (if x.val ≥ Secp256k1.n then 2 else 0)

/-- A signature and its recovery identifier, as the code and the specification give them. -/
def SigIdOf (p : ecdsa.Signature × ecdsa.RecoveryId) (q : Ecdsa.Signature × Nat) : Prop :=
  SigOf p.1 q.1 ∧ recNat p.2 = q.2

/-- The code's result for an optional signature of the specification. -/
def OptSig : Option (ecdsa.Signature × ecdsa.RecoveryId) → Option (Ecdsa.Signature × Nat) → Prop
  | none, none => True
  | some p, some q => SigIdOf p q
  | _, _ => False

/-- FIPS 186-5 §6.4.1 with the nonce `k`, and the recovery identifier of its `R = k G`. -/
def signWithId (d : Nat) (H : Bytes) (k : Nat) : Option (Ecdsa.Signature × Nat) :=
  (Ecdsa.signDigestWith Secp256k1.curve d k H).map fun σ => (σ, Evm.recoveryId k)

/-- The lowest bit of four limbs' integer. -/
theorem val_mod_two (v : Array Std.U64 4#usize) (w : Std.U64) (h : v.val[0]? = some w) :
    _root_.ecc_field.val v % 2 = w.val % 2 := by
  have hv : _root_.ecc_field.val v = (v.val.getD 0 0#u64).val +
      2 * (2 ^ 63 * ((v.val.getD 1 0#u64).val + 2 ^ 64 * (v.val.getD 2 0#u64).val +
        2 ^ 128 * (v.val.getD 3 0#u64).val)) := by
    show _root_.ecc_field.limbSum v.val 4 = _
    simp only [_root_.ecc_field.limbSum, Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have h0 : v.val.getD 0 0#u64 = w := by rw [List.getD_eq_getElem?_getD, h]; rfl
  rw [hv, h0, Nat.add_mul_mod_self_left]

theorem recNat_named (x y : Secp256k1.curve.F) (v : ecdsa.RecoveryId)
    (hy : v.y_odd = decide (y.val % 2 = 1)) (hx : v.x_reduced = decide (x.val ≥ Secp256k1.n)) :
    recNat v = pointId x y := by
  unfold recNat pointId
  rw [hy, hx]
  rcases Nat.mod_two_eq_zero_or_one y.val with h | h <;>
    by_cases h' : x.val ≥ Secp256k1.n <;> simp [h, h']

/-- The scalar `r = x mod n` differs from `x` exactly for `x ≥ n`. -/
theorem reduced_iff (x : Secp256k1.curve.F) :
    ¬ x.val % Secp256k1.n = x.val ↔ x.val ≥ Secp256k1.n := by
  have : 0 < Secp256k1.n := by decide
  constructor
  · intro h; by_contra h'; exact h (Nat.mod_eq_of_lt (by omega))
  · intro h h'; have := Nat.mod_lt x.val this; omega

/-- **`sign_with` is FIPS 186-5 §6.4.1 from step 4 on**: `None` exactly where `r = 0` or
`s = 0`. -/
theorem sign_with_spec (secret nonce hash : FeS) (d k : Secp256k1.Fn) (H : Bytes)
    (hd : ReprS secret d) (hk : ReprS nonce k) (hd0 : d ≠ 0) (hk0 : k ≠ 0)
    (hh : ReprS hash (Fp.ofNat (Ecdsa.bitsToInt Secp256k1.curve.n H))) :
    ecdsa.sign_with secret nonce hash ⦃ o =>
      OptSig o (signWithId d.val H k.val) ⦄ := by
  unfold ecdsa.sign_with field.order
  have hd0' := val_ne_zero.mp hd0
  have hk0' := val_ne_zero.mp hk0
  have hdn := d.isLt
  have hkn := k.isLt
  have hR := smul_ne_infinity onC_g EccK256.Order.g_ne_infinity (Nat.pos_of_ne_zero hk0') hkn
  step with mul_base_spec nonce k hk as ⟨pp, hpp⟩
  have hspec : Ecdsa.signDigestWith Secp256k1.curve d.val k.val H =
      match Secp256k1.curve.smul k.val Secp256k1.curve.g with
      | .infinity => none
      | .affine xR _ =>
        let r := xR.toInteger % Secp256k1.n
        let s := Ecdsa.invMod Secp256k1.n k.val *
          (Ecdsa.bitsToInt Secp256k1.curve.n H + r * d.val) % Secp256k1.n
        if r = 0 ∨ s = 0 then none else some ⟨r, s⟩ := by
    unfold Ecdsa.signDigestWith
    rw [ite_eq_right (show ¬ (d.val = 0 ∨ d.val ≥ Secp256k1.curve.n ∨ k.val = 0 ∨
      k.val ≥ Secp256k1.curve.n) by
        change ¬ (d.val = 0 ∨ d.val ≥ Secp256k1.n ∨ k.val = 0 ∨ k.val ≥ Secp256k1.n); omega)]
    cases Secp256k1.curve.smul k.val Secp256k1.curve.g <;> rfl
  unfold signWithId Evm.recoveryId
  rw [hspec]
  cases hP : Secp256k1.curve.smul k.val Secp256k1.curve.g with
  | infinity => exact absurd hP hR
  | affine xR yR =>
  rw [hP] at hpp
  apply spec_bind (to_affine_spec hpp)
  rintro ⟨x_r, y_r, idm⟩ ⟨_, h0, hx, hy⟩
  simp only at h0 hx hy ⊢
  step with to_bool_spec' idm as ⟨b, hb⟩
  have hbf : b = false := by rw [hb, h0]; rfl
  subst hbf
  simp only [massert, not_false_eq_true, ↓reduceIte, Bool.false_eq_true, bind_ok]
  step with to_canonicalB x_r xR hx as ⟨v, hv⟩
  step with reduce_n_spec v as ⟨a1, ha1⟩
  have hlt : _root_.ecc_field.val a1 < Secp256k1.n := by rw [ha1]; exact Nat.mod_lt _ (by decide)
  step with from_canonicalS a1 as ⟨r, below, hm, hbi, hr⟩
  step with to_bool_spec' below as ⟨b1, hb1⟩
  have hb1t : b1 = true := by rw [hb1]; simpa using hbi.mpr hlt
  subst hb1t
  simp only [↓reduceIte, bind_ok]
  rw [ite_eq_left hlt, ha1, hv] at hr
  set rr : Secp256k1.Fn := Fp.ofNat (xR.val % Secp256k1.n) with hrr
  have hrv : rr.val = xR.toInteger % Secp256k1.n := ofNat_val (Nat.mod_lt _ (by decide))
  step with mulS r secret _ _ hr hd as ⟨rd, hrd⟩
  step with addS hash rd _ _ hh hrd as ⟨sum, hsum⟩
  step with invertS nonce k hk as ⟨ki, hki⟩
  step with mulS ki sum _ _ hki hsum as ⟨s, hs⟩
  step with wipeS
  step with wipeS
  step with wipeS
  step with wipeS
  set ss : Secp256k1.Fn := Fp.inv k * (Fp.ofNat (Ecdsa.bitsToInt Secp256k1.curve.n H) + rr * d) with hss
  have hsv : ss.val = Ecdsa.invMod Secp256k1.n k.val *
      (Ecdsa.bitsToInt Secp256k1.curve.n H + xR.toInteger % Secp256k1.n * d.val) % Secp256k1.n := by
    rw [hss, invMod_val, _root_.ecc_field.fp_mul_val, _root_.ecc_field.fp_add_val,
      _root_.ecc_field.fp_mul_val, hrv]
    show (Fp.inv k).val * ((Ecdsa.bitsToInt Secp256k1.curve.n H % Secp256k1.n + _) % Secp256k1.n) % Secp256k1.n = _
    simp only [Nat.mul_mod, Nat.add_mod, Nat.mod_mod]
  step with is_zeroS r rr hr as ⟨c, hc, hci⟩
  step with is_zeroS s ss hs as ⟨c1, hc1, hc1i⟩
  step with _root_.ecc_field.choice_or_spec c c1 hc hc1 as ⟨c2, hc2, hc2i⟩
  step with to_bool_spec' c2 as ⟨b2, hb2⟩
  rw [← hrv] at hsv ⊢
  rw [← hsv]
  by_cases h : c2.val ≠ 0
  · rw [ite_eq_left (by rw [hb2]; simpa using h), WP.spec_ok,
      ite_eq_left (show rr.val = 0 ∨ ss.val = 0 from (hc2i.mp h).imp
        (fun h' => congrArg (fun z : Secp256k1.Fn => z.val) (hci.mp h'))
        (fun h' => congrArg (fun z : Secp256k1.Fn => z.val) (hc1i.mp h')))]
    trivial
  · rw [ite_eq_right (by rw [hb2]; simpa using h)]
    have h' := fun x => h (hc2i.mpr x)
    have hr0 : rr ≠ 0 := fun e => h' (.inl (hci.mpr e))
    have hs0 : ss ≠ 0 := fun e => h' (.inr (hc1i.mpr e))
    rw [ite_eq_right (show ¬ (rr.val = 0 ∨ ss.val = 0) by
      rintro (h1 | h1)
      · exact val_ne_zero.mp hr0 h1
      · exact val_ne_zero.mp hs0 h1)]
    step with to_canonicalB y_r yR hy as ⟨yv, hyv⟩
    step as ⟨y0, hy0⟩
    step as ⟨bit, hbit⟩
    step with differs_spec r rr hr v as ⟨c3, hc3, hc3i⟩
    step with to_bool_spec' c3 as ⟨b3, hb3⟩
    unfold ecdsa.RecoveryId.new
    simp only [bind_ok]
    rw [WP.spec_ok]
    refine ⟨⟨rr, ss, hr, hs, hr0, hs0, rfl⟩, recNat_named xR yR _ ?_ ?_⟩
    · have hm := val_mod_two yv y0 (by rw [hy0]; simp)
      rw [hyv] at hm
      rw [hm]
      have : bit.val = y0.val % 2 := by
        rw [hbit]; simp [UScalar.val_and, Nat.and_one_is_mod]
      rw [← this]
      by_cases hone : bit = 1#u64
      · simp [hone]
      · have : ¬ bit.val = 1 := fun h => hone (by scalar_tac)
        simp [hone, this]
    · show b3 = _
      rw [hb3, hv, hrv] at *
      rw [decide_eq_decide, Ne, hc3i]
      exact reduced_iff xR

/-! ## The nonces -/

/-- RFC 6979 §3.2 step h's state `(K, V)` before candidate `j`, from the state step g leaves. -/
def drawState (K V : Bytes) : Nat → Bytes × Bytes
  | 0 => (K, V)
  | j + 1 =>
    let (K, V) := drawState K V j
    let T := hmacSha256 K V
    let K := hmacSha256 K (T ++ [0x00])
    (K, hmacSha256 K T)

/-- Candidate `j`'s octets. -/
def drawOctets (K V : Bytes) (j : Nat) : Bytes :=
  hmacSha256 (drawState K V j).1 (drawState K V j).2

/-- Candidate `j`. -/
def draw (K V : Bytes) (j : Nat) : Nat := octetsToInteger (drawOctets K V j)

/-- The generator before the code asks for candidate `j`. -/
def State (K V : Bytes) (ns : ecc_ecdsa.rfc6979.Nonces) : Nat → Prop
  | 0 => oct ns.key = K ∧ oct ns.value = V
  | j + 1 => oct ns.key = (drawState K V j).1 ∧ oct ns.value = drawOctets K V j

theorem toBytes_oct (a : Array Std.U8 32#usize) :
    _root_.ecc_field.toBytes (Array.to_slice a) = oct a := toBytes_to_slice a

/-- The scalar the code keeps for a candidate: its value, or zero at or above `n`. -/
def drawScalar (K V : Bytes) (j : Nat) : Secp256k1.Fn :=
  if draw K V j < Secp256k1.n then Fp.ofNat (draw K V j) else 0

/-- **`candidate` gives candidate `j` and whether it is in `[1, n − 1]`.** -/
theorem candidate_spec (K V : Bytes) (ns : ecc_ecdsa.rfc6979.Nonces) (index : Std.Usize)
    (hns : State K V ns index.val) :
    ecdsa.candidate ns index ⦃ r => State K V r.2 (index.val + 1) ∧
      (r.1.2 = true ↔ 1 ≤ draw K V index.val ∧ draw K V index.val < Secp256k1.n) ∧
      ReprS r.1.1 (drawScalar K V index.val) ⦄ := by
  unfold ecdsa.candidate
  have hfirst : (if index > 0#usize then ecc_ecdsa.rfc6979.Nonces.reject ns else ok ns)
      ⦃ ns1 => oct ns1.key = (drawState K V index.val).1 ∧
        oct ns1.value = (drawState K V index.val).2 ⦄ := by
    by_cases h : index > 0#usize
    · rw [ite_eq_left h]
      obtain ⟨j, hj⟩ : ∃ j, index.val = j + 1 := ⟨index.val - 1, by scalar_tac⟩
      rw [hj] at hns ⊢
      obtain ⟨hk, hv⟩ := hns
      apply spec_mono (ecc_ecdsa.Rfc.reject_spec ns)
      rintro ns' ⟨h1, h2⟩
      rw [hk, hv] at h1
      rw [h1, hv] at h2
      exact ⟨h1, h2⟩
    · rw [ite_eq_right h, WP.spec_ok]
      have h0 : index.val = 0 := by scalar_tac
      rw [h0] at hns ⊢
      exact hns
  step with hfirst as ⟨ns1, hk1, hv1⟩
  step with ecc_ecdsa.Rfc.candidate_spec ns1 as ⟨a, ns2, ha, hk2, hv2⟩
  rw [hk1, hv1] at ha
  step as ⟨s, hs⟩
  step with from_be_bytesS s (by rw [hs]; simp [Array.to_slice]) as ⟨k, below, hbm, hbi, hk⟩
  have hoct : octetsToInteger (_root_.ecc_field.toBytes s) = draw K V index.val := by
    rw [hs, toBytes_oct, ha]; rfl
  rw [hoct] at hbi hk
  step with is_zeroS k _ hk as ⟨c, hc, hci⟩
  step with _root_.ecc_field.choice_complement_spec c hc as ⟨c1, hc1, hc1i⟩
  step with _root_.ecc_field.choice_and_spec below c1 hbm hc1 as ⟨c2, hc2, hc2i⟩
  step with to_bool_spec' c2 as ⟨b, hb⟩
  refine ⟨⟨by rw [hk2]; exact hk1, by rw [hv2]; exact ha⟩, ?_, hk⟩
  have hnz : c1.val ≠ 0 ↔ c.val = 0 := by
    rw [← not_iff_not, not_not, hc1i]
  rw [hb, decide_eq_true_iff, hc2i, hbi, hnz]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨Nat.one_le_iff_ne_zero.mpr fun h0 => hci.mpr ?_ h2, h1⟩
    rw [ite_eq_left h1, h0]; rfl
  · rintro ⟨h1, h2⟩
    refine ⟨h2, not_not.mp fun h => ?_⟩
    have h0 := hci.mp h
    rw [ite_eq_left h2] at h0
    have := ofNat_val h2
    rw [h0] at this
    change 0 = _ at this
    omega

/-- Writing a scalar over a zeroed array gives its 32 octets. -/
theorem written (s1 : Slice Std.U8) (v : Nat)
    (h : _root_.ecc_field.toBytes s1 = integerToOctets v 32) :
    oct ((Array.repeat 32#usize 0#u8).from_slice s1) = integerToOctets v 32 := by
  have hlen : s1.val.length = 32 := by
    have := congrArg List.length h
    simpa [_root_.ecc_field.toBytes, integerToOctets] using this
  unfold oct
  rw [Array.from_slice_val _ _ (by simpa using hlen)]
  exact h

theorem bitLen_n' : Ecdsa.bitLen Secp256k1.n = 256 := by decide +kernel

/-- **`nonces` is RFC 6979 §3.2 steps b to g** for the private key and the hash. -/
theorem nonces_spec (key : keys.SecretKey) (d : Secp256k1.Fn) (e : FeS) (H : Bytes)
    (hk : ReprS key.scalar d)
    (he : ReprS e (Fp.ofNat (Ecdsa.bitsToInt Secp256k1.curve.n H))) :
    ecdsa.nonces key e ⦃ ns =>
      State (ecc_ecdsa.Rfc.start Secp256k1.n d.val H).1 (ecc_ecdsa.Rfc.start Secp256k1.n d.val H).2 ns 0 ⦄ := by
  unfold ecdsa.nonces keys.SecretKey.impl.scalar
  step as ⟨s, back, hs, hback⟩
  step with write_be_bytesS key.scalar d hk s (by rw [hs]; simp) as ⟨s1, hs1⟩
  step as ⟨s2, back1, hs2, hback1⟩
  step with write_be_bytesS e _ he s2 (by rw [hs2]; simp) as ⟨s3, hs3⟩
  have hq : (Ecdsa.bitLen Secp256k1.n + 7) / 8 = 32 := octetLen_n
  step with ecc_ecdsa.Rfc.new_spec (back s1) (back1 s3) Secp256k1.n d.val H
    (by rw [hback, written s1 _ hs1]; unfold Rfc6979.int2octets; rw [hq])
    (by
      rw [hback1, written s3 _ hs3]
      unfold Rfc6979.bits2octets Rfc6979.int2octets
      rw [hq]; rfl) as ⟨ns, hns1, hns2⟩
  step with bytes_wipe_spec
  exact ⟨hns1, hns2⟩

/-! ## The candidates -/

/-- One candidate of the specification's step h, as `candidate` draws them. -/
theorem candidates_draw {α : Type} (K V : Bytes) (use : Nat → Option α) (fuel j : Nat) :
    Rfc6979.candidates hmacSha256 32 Secp256k1.n use (fuel + 1) (drawState K V j).1
        (drawState K V j).2 =
      match (if 1 ≤ draw K V j ∧ draw K V j < Secp256k1.n then use (draw K V j) else none) with
      | some a => some a
      | none => Rfc6979.candidates hmacSha256 32 Secp256k1.n use fuel (drawState K V (j + 1)).1
          (drawState K V (j + 1)).2 :=
  ecc_ecdsa.Rfc.candidates_succ Secp256k1.n bitLen_n' use fuel _ _

/-- `sign_unchecked`'s result for an optional signature of the specification: the signature with
its recovery identifier, and the candidate it came from with its number. -/
def Unchecked (K V : Bytes)
    (r : core.result.Result (ecdsa.Signature × ecdsa.RecoveryId × Std.Usize × FeS) Error) :
    Option (Ecdsa.Signature × Nat) → Prop
  | none => r = .Err Error.NonceExhausted
  | some q => ∃ sig v index k, r = .Ok (sig, v, index, k) ∧ SigIdOf (sig, v) q ∧
      index.val < Rfc6979.maxCandidates ∧ ReprS k (drawScalar K V index.val)

theorem max_eq : ecc_ecdsa.rfc6979.MAX_CANDIDATES = ok 64#usize := by
  unfold ecc_ecdsa.rfc6979.MAX_CANDIDATES _root_.ecc_ecdsa.rfc6979.MAX_CANDIDATES
  rfl

theorem sign_unchecked_loop_spec (key : keys.SecretKey) (d : Secp256k1.Fn) (e : FeS) (H : Bytes)
    (hk : ReprS key.scalar d) (hd0 : d ≠ 0)
    (he : ReprS e (Fp.ofNat (Ecdsa.bitsToInt Secp256k1.curve.n H))) (K V : Bytes)
    (ns : ecc_ecdsa.rfc6979.Nonces) (hns : State K V ns 0) :
    ecdsa.sign_unchecked_loop key e ns 0#usize ⦃ r => Unchecked K V r
      (Rfc6979.candidates hmacSha256 32 Secp256k1.n (signWithId d.val H)
        Rfc6979.maxCandidates K V) ⦄ := by
  set use := signWithId d.val H with huse
  set G := Rfc6979.candidates hmacSha256 32 Secp256k1.n use Rfc6979.maxCandidates K V with hG
  unfold ecdsa.sign_unchecked_loop
  apply loop.spec_decr_nat
    (fun (x : ecc_ecdsa.rfc6979.Nonces × Std.Usize) => 64 - x.2.val)
    (fun x => x.2.val ≤ 64 ∧ State K V x.1 x.2.val ∧
      Rfc6979.candidates hmacSha256 32 Secp256k1.n use (64 - x.2.val) (drawState K V x.2.val).1
        (drawState K V x.2.val).2 = G)
  · rintro ⟨ns, i⟩ ⟨hi, hst, hinv⟩
    simp only at hi hst hinv ⊢
    unfold ecdsa.sign_unchecked_loop.body keys.SecretKey.impl.scalar
    rw [max_eq]
    simp only [bind_ok]
    split
    · have hlt : i.val < 64 := by scalar_tac
      step with candidate_spec K V ns i hst as ⟨k, valid, ns1, hst1, hvalid, hkr⟩
      step as ⟨i1, hi1⟩
      rw [show 64 - i.val = (63 - i.val) + 1 by omega, candidates_draw] at hinv
      by_cases hv : 1 ≤ draw K V i.val ∧ draw K V i.val < Secp256k1.n
      · rw [ite_eq_left (hvalid.mpr hv)]
        rw [ite_eq_left hv] at hinv
        have hds : drawScalar K V i.val = Fp.ofNat (draw K V i.val) := by
          unfold drawScalar; rw [ite_eq_left hv.2]
        have hdv : (drawScalar K V i.val).val = draw K V i.val := by
          rw [hds, ofNat_val hv.2]
        step with sign_with_spec key.scalar k e d _ H hk hkr hd0
          (val_ne_zero.mpr (by rw [hdv]; omega)) he as ⟨o, ho⟩
        rw [hdv] at ho
        change OptSig o (use (draw K V i.val)) at ho
        cases ho1 : use (draw K V i.val) with
        | none =>
          rw [ho1] at ho hinv
          cases o with
          | some sig => exact absurd ho id
          | none =>
            simp only
            rw [WP.spec_ok]
            refine ⟨by simp only; omega, by rw [hi1]; exact hst1, ?_, by simp only; omega⟩
            simp only [hi1]
            rw [show 64 - (i.val + 1) = 63 - i.val by omega]
            exact hinv
        | some σ =>
          rw [ho1] at ho hinv
          cases o with
          | none => exact absurd ho id
          | some p =>
            obtain ⟨sig, v⟩ := p
            simp only
            step as ⟨i2, hi2⟩
            rw [← hinv]
            have : i2.val = i.val := by omega
            exact ⟨sig, v, i2, k, rfl, ho, by rw [this]; exact hlt, by rw [this]; exact hkr⟩
      · rw [ite_eq_right (fun h => hv (hvalid.mp h)), WP.spec_ok]
        rw [ite_eq_right hv] at hinv
        refine ⟨by simp only; omega, by rw [hi1]; exact hst1, ?_, by simp only; omega⟩
        simp only [hi1]
        rw [show 64 - (i.val + 1) = 63 - i.val by omega]
        exact hinv
    · have hi64 : i.val = 64 := by scalar_tac
      rw [hi64, Nat.sub_self] at hinv
      rw [WP.spec_ok]
      show Unchecked K V _ G
      rw [← hinv]
      rfl
  · exact ⟨by simp, hns, rfl⟩

/-- The signature of the hash `H` under the private key `d` by RFC 6979 §3.2 over HMAC-SHA-256,
with the recovery identifier of its `R`, before the low-`s` step. -/
def specSign (d : Nat) (H : Bytes) : Option (Ecdsa.Signature × Nat) :=
  Rfc6979.generate hmacSha256 32 Secp256k1.n d H (signWithId d H)

theorem candidates_map {α β : Type} (hmac : Bytes → Bytes → Bytes) (hlen q : Nat)
    (use : Nat → Option α) (f : α → β) (fuel : Nat) (K V : Bytes) :
    Rfc6979.candidates hmac hlen q (fun k => (use k).map f) fuel K V =
      (Rfc6979.candidates hmac hlen q use fuel K V).map f := by
  induction fuel generalizing K V with
  | zero => rfl
  | succ fuel ih =>
    rw [Rfc6979.candidates, Rfc6979.candidates]
    dsimp only
    rw [ih]
    by_cases h : 1 ≤ Ecdsa.bitsToInt q (Rfc6979.fillT hmac K
        ((Ecdsa.bitLen q + 8 * hlen - 1) / (8 * hlen)) V []).2 ∧ Ecdsa.bitsToInt q
          (Rfc6979.fillT hmac K ((Ecdsa.bitLen q + 8 * hlen - 1) / (8 * hlen)) V []).2 < q
    · simp only [ite_eq_left h]
      cases use _ <;> rfl
    · simp only [ite_eq_right h]

/-- `specSign`'s signature is the specification's deterministic ECDSA. -/
theorem specSign_signature (hash : Bytes → Bytes) (d : Nat) (hd0 : d ≠ 0) (hd : d < Secp256k1.n)
    (M : Bytes) :
    Ecdsa.signDeterministic Secp256k1.curve hash hmacSha256 32 d M =
      (specSign d (hash M)).map Prod.fst := by
  unfold Ecdsa.signDeterministic
  rw [ite_eq_right (show ¬ (d = 0 ∨ d ≥ Secp256k1.curve.n) by
    change ¬ (d = 0 ∨ d ≥ Secp256k1.n); omega)]
  change Rfc6979.generate hmacSha256 32 Secp256k1.n d (hash M) _ = _
  unfold specSign
  rw [ecc_ecdsa.Rfc.generate_eq, ecc_ecdsa.Rfc.generate_eq, ← candidates_map]
  congr 1
  funext k
  unfold signWithId
  rw [Option.map_map]
  exact by simp [Function.comp_def]

/-- **The low-`s` form of `specSign` is Ethereum's recoverable signing.** -/
theorem specSign_lowS (d : Nat) (hd0 : d ≠ 0) (hd : d < Secp256k1.n) (H : Bytes) :
    Evm.signRecoverable hmacSha256 32 d H =
      (specSign d H).map fun q => Evm.normalizeS q.1 q.2 := by
  unfold Evm.signRecoverable specSign
  rw [ite_eq_right (by omega), ecc_ecdsa.Rfc.generate_eq, ecc_ecdsa.Rfc.generate_eq,
    ← candidates_map]
  congr 1
  funext k
  unfold signWithId
  rw [Option.map_map]
  rfl

/-- The first state of step h for the key and the digest. -/
abbrev startK (d : Secp256k1.Fn) (digest : Array Std.U8 32#usize) : Bytes :=
  (ecc_ecdsa.Rfc.start Secp256k1.n d.val (octs digest)).1

/-- The first state of step h for the key and the digest. -/
abbrev startV (d : Secp256k1.Fn) (digest : Array Std.U8 32#usize) : Bytes :=
  (ecc_ecdsa.Rfc.start Secp256k1.n d.val (octs digest)).2

/-- **`sign_unchecked` is the signature under RFC 6979's nonce**, with the candidate it came
from. -/
theorem sign_unchecked_spec (key : keys.SecretKey) (d : Secp256k1.Fn) (digest : Array Std.U8 32#usize)
    (hk : ReprS key.scalar d) (hd0 : d ≠ 0) :
    ecdsa.sign_unchecked key digest ⦃ r =>
      Unchecked (startK d digest) (startV d digest) r
        (specSign d.val (octs digest)) ⦄ := by
  unfold ecdsa.sign_unchecked
  step with digest_scalar_spec digest as ⟨e, he⟩
  step with nonces_spec key d e _ hk he as ⟨ns, hns⟩
  apply spec_mono (sign_unchecked_loop_spec key d e _ hk hd0 he _ _ ns hns)
  intro r hr
  unfold specSign
  rw [ecc_ecdsa.Rfc.generate_eq]
  exact hr

/-! ## The check before release -/

/-- A generated signature came from some candidate. -/
theorem candidates_some {α : Type} (hmac : Bytes → Bytes → Bytes) (hlen q : Nat)
    (use : Nat → Option α) (fuel : Nat) (K V : Bytes) (a : α) :
    Rfc6979.candidates hmac hlen q use fuel K V = some a → ∃ k, use k = some a := by
  induction fuel generalizing K V with
  | zero => intro h; cases h
  | succ fuel ih =>
    intro h
    rw [Rfc6979.candidates] at h
    dsimp only at h
    split at h
    · rename_i b hb
      cases h
      split at hb
      · exact ⟨_, hb⟩
      · cases hb
    · exact ih _ _ h

/-- The second derivation: after candidates 0 to `index`, the loop holds candidate `index`. -/
theorem check_loop_spec (K V : Bytes) (ns : ecc_ecdsa.rfc6979.Nonces) (hns : State K V ns 0)
    (index : Std.Usize) (hindex : index.val < 64) (k : FeS) :
    ecdsa.check_loop index ns k 0#usize ⦃ r => ReprS r (drawScalar K V index.val) ⦄ := by
  unfold ecdsa.check_loop
  apply loop.spec_decr_nat
    (fun (x : ecc_ecdsa.rfc6979.Nonces × FeS × Std.Usize) => 64 - x.2.2.val)
    (fun x => x.2.2.val ≤ index.val + 1 ∧ State K V x.1 x.2.2.val ∧
      (x.2.2.val = index.val + 1 → ReprS x.2.1 (drawScalar K V index.val)))
  · rintro ⟨ns, k, i⟩ ⟨hi, hst, hinv⟩
    simp only at hi hst hinv ⊢
    unfold ecdsa.check_loop.body
    rw [max_eq]
    simp only [bind_ok]
    by_cases hle : i ≤ index
    · rw [ite_eq_left hle, ite_eq_left (by scalar_tac)]
      have hle' : i.val ≤ index.val := by scalar_tac
      step with candidate_spec K V ns i hst as ⟨k1, valid, ns1, hst1, _, hkr⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, by rw [hi1]; exact hst1, ?_, by omega⟩
      simp only [hi1]
      intro h
      rw [show index.val = i.val by omega]
      exact hkr
    · rw [ite_eq_right hle, WP.spec_ok]
      exact hinv (by scalar_tac)
  · exact ⟨by simp, hns, by simp⟩

/-- The coordinates are field elements for `O` too. -/
theorem to_affine_repr {p : point.ProjectivePoint} {P : Point Secp256k1.curve.F}
    (hp : PointRepr p P) :
    point.ProjectivePoint.to_affine_coordinates p ⦃ r => ∃ X Y, ReprB r.1 X ∧ ReprB r.2.1 Y ⦄ := by
  have hid := is_identity_spec hp
  obtain ⟨e, ⟨hx, hy, hz⟩, he⟩ := hp
  unfold point.ProjectivePoint.to_affine_coordinates
  step with invert_spec _ _ hz as ⟨zi, hzi⟩
  step with mul_spec _ _ _ _ hx hzi as ⟨ax, hax⟩
  step with mul_spec _ _ _ _ hy hzi as ⟨ay, hay⟩
  apply spec_bind hid
  rintro c _
  exact (spec_ok _).mpr ⟨_, _, hax, hay⟩

theorem spec_both {α : Type} {m : Result α} {p q : α → Prop} (hp : m ⦃ r => p r ⦄)
    (hq : m ⦃ r => q r ⦄) : m ⦃ r => p r ∧ q r ⦄ := by
  obtain ⟨v, hv, pv⟩ := eq_ok_of_spec hp
  rw [hv, WP.spec_ok] at hq ⊢
  exact ⟨pv, hq⟩

theorem reprB_inj {x : FeB} {a b : Secp256k1.curve.F} (ha : ReprB x a) (hb : ReprB x b) :
    a = b := _root_.ecc_field.fp_ext (ha.mod_eq.symm.trans hb.mod_eq)

/-- **`verifies_with_recovery` accepts exactly a signature that verifies with the recovery
identifier of the point `R` verification computes.** -/
theorem verifies_with_recovery_spec (key : keys.PublicKey) (digest : Array Std.U8 32#usize)
    (sig : ecdsa.Signature) (v : ecdsa.RecoveryId) (Q : Point Secp256k1.curve.F)
    (σ : Ecdsa.Signature) (hkey : AffRepr key.point Q) (hQ : OnC Q) (hsig : SigOf sig σ) :
    ecdsa.verifies_with_recovery key digest sig v ⦃ b => b = true ↔ ∃ x y,
      rPoint Q (octs digest) σ = .affine x y ∧ σ.r = x.val % Secp256k1.n ∧
        v.y_odd = decide (y.val % 2 = 1) ∧ v.x_reduced = decide (x.val ≥ Secp256k1.n) ⦄ := by
  obtain ⟨r, s, hr, hs, hr0, hs0, rfl⟩ := hsig
  cases Q with
  | infinity => exact absurd hkey (by simp [AffRepr])
  | affine qx qy =>
  unfold ecdsa.verifies_with_recovery keys.PublicKey.impl.point sec1.AffinePoint.projective
  set e := Ecdsa.bitsToInt Secp256k1.curve.n (octs digest) with he
  step with invertS sig.s s hs as ⟨s_inv, hsi⟩
  step with digest_scalar_spec digest as ⟨f, hf⟩
  step with mulS f s_inv _ _ hf hsi as ⟨u1, hu1⟩
  step with mulS sig.r s_inv _ _ hr hsi as ⟨u2, hu2⟩
  step with mul_base_spec u1 _ hu1 as ⟨p1, hp1⟩
  step with from_affine_spec hkey.1 hkey.2 as ⟨pp, hpp⟩
  step with mul_variable_spec hpp hQ u2 _ hu2 as ⟨p2, hp2⟩
  step with add_spec hp1 hp2 (onC_smul onC_g _) (onC_smul hQ _) as ⟨p3, hp3⟩
  have hu : (Fp.ofNat e * Fp.inv s : Secp256k1.Fn).val =
      e * Ecdsa.invMod Secp256k1.n s.val % Secp256k1.n := by
    rw [invMod_val]
    show (e % Secp256k1.n) * (Fp.inv s).val % Secp256k1.n = _
    rw [Nat.mod_mul_mod]
  have hv : (r * Fp.inv s : Secp256k1.Fn).val =
      r.val * Ecdsa.invMod Secp256k1.n s.val % Secp256k1.n := by
    rw [invMod_val]; rfl
  rw [hu, hv] at hp3
  change PointRepr p3 (rPoint (.affine qx qy) (octs digest) ⟨r.val, s.val⟩) at hp3
  generalize rPoint (.affine qx qy) (octs digest) ⟨r.val, s.val⟩ = R at hp3 ⊢
  apply spec_bind (spec_both (to_affine_spec hp3) (to_affine_repr hp3))
  rintro ⟨ax, ay, idm⟩ ⟨⟨hidm, hmatch⟩, X, Y, hX, hY⟩
  simp only at hidm hmatch hX hY ⊢
  step with to_canonicalB ax X hX as ⟨a, ha⟩
  unfold field.order
  simp only [bind_ok]
  step with reduce_n_spec a as ⟨x_mod_n, hx⟩
  step with is_oddB ay Y hY as ⟨c, hc, hci⟩
  step with to_bool_spec' c as ⟨b, hb⟩
  step with differs_spec sig.r r hr a as ⟨c1, hc1, hc1i⟩
  step with to_bool_spec' c1 as ⟨b1, hb1⟩
  unfold ecdsa.RecoveryId.new
  simp only [bind_ok]
  step with _root_.ecc_field.choice_complement_spec idm hidm as ⟨c2, hc2, hc2i⟩
  step with differs_spec sig.r r hr x_mod_n as ⟨c3, hc3, hc3i⟩
  step with _root_.ecc_field.choice_complement_spec c3 hc3 as ⟨c4, hc4, hc4i⟩
  step with _root_.ecc_field.choice_and_spec c2 c4 hc2 hc4 as ⟨c5, hc5, hc5i⟩
  step with to_bool_spec' c5 as ⟨equal, hequal⟩
  rw [hx, ha] at hc3i
  rw [ha] at hc1i
  have heq : equal = true ↔ idm.val = 0 ∧ r.val = X.val % Secp256k1.n := by
    rw [hequal, decide_eq_true_iff, hc5i, ← hc3i]
    refine and_congr ?_ ?_
    · rw [← not_iff_not, not_not, hc2i]
    · rw [← not_iff_not, not_not, hc4i]
  cases R with
  | infinity =>
    rw [ite_eq_right (fun h => hmatch (heq.mp h).1), WP.spec_ok]
    simp
  | affine x y =>
  obtain ⟨h0, hx', hy'⟩ := hmatch
  obtain rfl := reprB_inj hX hx'
  obtain rfl := reprB_inj hY hy'
  by_cases hrx : r.val = X.val % Secp256k1.n
  · rw [ite_eq_left (heq.mpr ⟨h0, hrx⟩)]
    have hb' : b = decide (Y.val % 2 = 1) := by rw [hb, decide_eq_decide]; exact hci
    have hb1' : b1 = decide (X.val ≥ Secp256k1.n) := by
      rw [hb1, decide_eq_decide, Ne, hc1i, hrx]; exact reduced_iff X
    unfold ecdsa.RecoveryId.Insts.CoreCmpPartialEqRecoveryId.eq
    rw [hb', hb1']
    have hiff : (∃ x y, Point.affine X Y = Point.affine x y ∧ r.val = x.val % Secp256k1.n ∧
        v.y_odd = decide (y.val % 2 = 1) ∧ v.x_reduced = decide (x.val ≥ Secp256k1.n)) ↔
        decide (Y.val % 2 = 1) = v.y_odd ∧ decide (X.val ≥ Secp256k1.n) = v.x_reduced := by
      constructor
      · rintro ⟨x, y, he, _, h1, h2⟩
        cases he
        exact ⟨h1.symm, h2.symm⟩
      · rintro ⟨h1, h2⟩
        exact ⟨X, Y, rfl, hrx, h1.symm, h2.symm⟩
    simp only
    by_cases h1 : decide (Y.val % 2 = 1) = v.y_odd
    · rw [ite_eq_left h1, WP.spec_ok, decide_eq_true_iff]
      refine Iff.trans ?_ hiff.symm
      exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩
    · rw [ite_eq_right h1, WP.spec_ok]
      refine Iff.trans ?_ hiff.symm
      exact ⟨fun h => (by cases h), fun h => absurd h.1 h1⟩
  · rw [ite_eq_right (fun h => hrx (heq.mp h).2), WP.spec_ok]
    constructor
    · intro h; cases h
    · rintro ⟨x, y, he, h, _⟩
      cases he
      exact absurd h hrx

/-- A signature and its identifier that verification gives back: `R` has the identifier, and `r`
is its `x` modulo `n`. -/
def Confirmed (Q : Point Secp256k1.curve.F) (H : Bytes) (q : Ecdsa.Signature × Nat) : Prop :=
  ∃ x y, rPoint Q H q.1 = .affine x y ∧ q.1.r = x.val % Secp256k1.n ∧ q.2 = pointId x y

/-- The identifier's two flags from its number. -/
theorem recNat_flags {v : ecdsa.RecoveryId} {x y : Secp256k1.curve.F}
    (h : recNat v = pointId x y) :
    v.y_odd = decide (y.val % 2 = 1) ∧ v.x_reduced = decide (x.val ≥ Secp256k1.n) := by
  obtain ⟨a, b⟩ := v
  unfold recNat pointId at h
  simp only at h ⊢
  rcases Nat.mod_two_eq_zero_or_one y.val with hy | hy <;>
    by_cases hx : x.val ≥ Secp256k1.n <;> cases a <;> cases b <;>
    simp [hy, hx] at h ⊢

/-- A signature of the specification is confirmed under the signer's key. -/
theorem confirmed_sign {d k : Nat} {H : Bytes} {q : Ecdsa.Signature × Nat}
    (h : signWithId d H k = some q) :
    Confirmed (Secp256k1.curve.smul d Secp256k1.curve.g) H q := by
  unfold signWithId at h
  obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_, x, y, hk, hr, hR⟩ := rPoint_sign hσ
  refine ⟨x, y, hR, hr, ?_⟩
  show Evm.recoveryId k = _
  unfold Evm.recoveryId
  rw [show Evm.C.smul k Evm.C.g = .affine x y from hk]
  rfl

/-- So is its low-`s` form with its identifier. -/
theorem confirmed_normalize {Q : Point Secp256k1.curve.F} (hQ : OnC Q) {H : Bytes}
    {q : Ecdsa.Signature × Nat} (hs0 : q.1.s ≠ 0) (hsn : q.1.s < Secp256k1.n)
    (h : Confirmed Q H q) : Confirmed Q H (Evm.normalizeS q.1 q.2) := by
  obtain ⟨⟨r, s⟩, v⟩ := q
  simp only at hs0 hsn
  unfold Evm.normalizeS
  simp only
  split
  · obtain ⟨x, y, hR, hr, hv⟩ := h
    simp only at hR hr hv
    have hon : OnC (.affine x y) := hR ▸ onC_rPoint hQ H ⟨r, s⟩
    refine ⟨x, -y, ?_, hr, ?_⟩
    · show rPoint Q H ⟨r, Secp256k1.n - s⟩ = _
      rw [rPoint_neg hQ H hs0 hsn, hR]
      rfl
    · simp only
      rw [hv]
      unfold pointId
      rw [neg_parity hon]
      rcases Nat.mod_two_eq_zero_or_one y.val with hy | hy <;>
        by_cases hx : x.val ≥ Secp256k1.n <;> simp [hy, hx]
  · exact h

/-- **The check before release accepts every signature that verification confirms.** -/
theorem check_spec (key : keys.SecretKey) (d : Secp256k1.Fn) (digest : Array Std.U8 32#usize)
    (hkey : KeyOf key d) (sig : ecdsa.Signature) (v : ecdsa.RecoveryId)
    (q : Ecdsa.Signature × Nat) (hsig : SigIdOf (sig, v) q)
    (index : Std.Usize) (hindex : index.val < 64) (k : FeS)
    (hk : ReprS k (drawScalar (startK d digest) (startV d digest) index.val))
    (hver : Confirmed (Secp256k1.curve.smul d.val Secp256k1.curve.g) (octs digest) q) :
    ecdsa.check key digest sig v index k ⦃ r => r.1 = .Ok () ∧ r.2.1 = sig ⦄ := by
  unfold ecdsa.check keys.SecretKey.public_key
  step with digest_scalar_spec digest as ⟨e, he⟩
  step with nonces_spec key d e _ hkey.scalar he as ⟨ns, hst⟩
  step with zeroS as ⟨z, hz⟩
  step with check_loop_spec _ _ ns hst index hindex z as ⟨k1, hk1⟩
  step with ct_eqS k1 k _ _ hk1 hk as ⟨c, hc, hci⟩
  step with to_bool_spec' c as ⟨same, hsame⟩
  have hs1 : same = true := by rw [hsame]; simpa using hci
  subst hs1
  step with wipeS
  step with wipeS
  simp only [↓reduceIte]
  apply spec_bind (verifies_with_recovery_spec key.public digest sig v _ _ hkey.public
    (onC_smul onC_g _) hsig.1)
  intro b hb
  obtain ⟨x, y, hR, hr, hid⟩ := hver
  obtain ⟨h1, h2⟩ := recNat_flags (hsig.2.trans hid)
  have hb1 : b = true := hb.mpr ⟨x, y, hR, hr, h1, h2⟩
  subst hb1
  simp only [↓reduceIte]
  rw [WP.spec_ok]
  exact ⟨rfl, rfl⟩

theorem recNat_flip (a b : Bool) : recNat ⟨a ^^ true, b⟩ = recNat ⟨a, b⟩ ^^^ 1 := by
  cases a <;> cases b <;> rfl

/-- **`low_s` is EIP-2's low-`s` form with the identifier of its `R`.** -/
theorem low_s_spec (sig : ecdsa.Signature) (v : ecdsa.RecoveryId) (q : Ecdsa.Signature × Nat)
    (h : SigIdOf (sig, v) q) :
    ecdsa.low_s sig v ⦃ r => SigIdOf r (Evm.normalizeS q.1 q.2) ⦄ := by
  obtain ⟨σ, w⟩ := q
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  unfold ecdsa.low_s
  step with is_low_s_eq sig σ h1 as ⟨b, hb⟩
  step with normalize_s_spec sig σ w h1 as ⟨s, hs, _⟩
  unfold ecdsa.RecoveryId.new
  simp only [bind_ok]
  rw [WP.spec_ok]
  refine ⟨hs, ?_⟩
  show recNat _ = _
  subst hb
  unfold Evm.isLowS Evm.normalizeS
  simp only
  by_cases hh : σ.s > Evm.halfN
  · have : ¬ σ.s ≤ Evm.halfN := by omega
    simp only [this, decide_false, Bool.not_false, hh, ite_true]
    refine (recNat_flip v.y_odd v.x_reduced).trans ?_
    rw [← h2]
  · have : σ.s ≤ Evm.halfN := by omega
    simp only [this, decide_true, Bool.not_true, hh, ite_false, Bool.xor_false]
    simpa using h2

/-! ## The released signature -/

/-- What `specSign` gives is confirmed, and its low-`s` form too. -/
theorem confirmed_specSign {d : Nat} {H : Bytes} {q : Ecdsa.Signature × Nat}
    (h : specSign d H = some q) :
    Confirmed (Secp256k1.curve.smul d Secp256k1.curve.g) H q ∧
      Confirmed (Secp256k1.curve.smul d Secp256k1.curve.g) H (Evm.normalizeS q.1 q.2) := by
  unfold specSign at h
  rw [ecc_ecdsa.Rfc.generate_eq] at h
  obtain ⟨k, hk⟩ := candidates_some _ _ _ _ _ _ _ _ h
  have hc := confirmed_sign hk
  unfold signWithId at hk
  obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp hk
  obtain ⟨⟨_, _, hs0, hsn⟩, _⟩ := rPoint_sign hσ
  exact ⟨hc, confirmed_normalize (onC_smul onC_g _) hs0 hsn hc⟩

/-- **`sign_prehash` is Ethereum's recoverable signing** (FIPS 186-5 §6.4.1 under RFC 6979's
nonce, EIP-2's low-`s` form and its recovery identifier) for every key and every digest. Its only
error is `NonceExhausted`, where the specification's generation passes its candidate bound; the
check before release rejects nothing. -/
theorem sign_prehash_spec (key : keys.SecretKey) (d : Secp256k1.Fn)
    (digest : Array Std.U8 32#usize) (hkey : KeyOf key d) :
    ecdsa.sign_prehash key digest ⦃ r =>
      match Evm.signRecoverable hmacSha256 32 d.val (octs digest) with
      | some q => ∃ p, r = .Ok p ∧ SigIdOf p q
      | none => r = .Err Error.NonceExhausted ⦄ := by
  rw [specSign_lowS d.val (val_ne_zero.mp hkey.ne_zero) d.isLt]
  unfold ecdsa.sign_prehash
  apply spec_bind guard_set_spec
  intro _ _
  apply spec_bind (sign_unchecked_spec key d digest hkey.scalar hkey.ne_zero)
  intro r hr
  cases hσ : specSign d.val (octs digest) with
  | none =>
    rw [hσ] at hr
    obtain rfl : r = _ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    rw [WP.spec_ok]
    rfl
  | some q =>
    rw [hσ] at hr
    obtain ⟨sig, v, index, k, rfl, hsig, hindex, hk⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply spec_bind (low_s_spec sig v q hsig)
    rintro ⟨sig1, v1⟩ h1
    step with check_spec key d digest hkey sig1 v1 _ h1 index hindex k hk
      (confirmed_specSign hσ).2 as ⟨r1, sig2, k', h2, h3⟩
    subst h2 h3
    simp only [bind_ok]
    rw [WP.spec_ok]
    exact ⟨_, rfl, h1⟩

/-- **`sign_prehash_unhardened` returns the same signature** without the check. -/
theorem sign_prehash_unhardened_spec (key : keys.SecretKey) (d : Secp256k1.Fn)
    (digest : Array Std.U8 32#usize) (hk : ReprS key.scalar d) (hd0 : d ≠ 0) :
    ecdsa.sign_prehash_unhardened key digest ⦃ r =>
      match Evm.signRecoverable hmacSha256 32 d.val (octs digest) with
      | some q => ∃ p, r = .Ok p ∧ SigIdOf p q
      | none => r = .Err Error.NonceExhausted ⦄ := by
  rw [specSign_lowS d.val (val_ne_zero.mp hd0) d.isLt]
  unfold ecdsa.sign_prehash_unhardened
  apply spec_bind guard_set_spec
  intro _ _
  apply spec_bind (sign_unchecked_spec key d digest hk hd0)
  intro r hr
  cases hσ : specSign d.val (octs digest) with
  | none =>
    rw [hσ] at hr
    obtain rfl : r = _ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    rw [WP.spec_ok]
    rfl
  | some q =>
    rw [hσ] at hr
    obtain ⟨sig, v, index, k, rfl, hsig, _, _⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply spec_bind (low_s_spec sig v q hsig)
    intro p hp
    exact (WP.spec_ok _).mpr ⟨_, rfl, hp⟩

/-- **`sign_prehash_unnormalized` returns the signature of FIPS 186-5 §6.4.1 under RFC 6979's
nonce**, with the recovery identifier of its `R`, whichever half `s` is in. -/
theorem sign_prehash_unnormalized_spec (key : keys.SecretKey) (d : Secp256k1.Fn)
    (digest : Array Std.U8 32#usize) (hkey : KeyOf key d) :
    ecdsa.sign_prehash_unnormalized key digest ⦃ r =>
      match specSign d.val (octs digest) with
      | some q => ∃ p, r = .Ok p ∧ SigIdOf p q
      | none => r = .Err Error.NonceExhausted ⦄ := by
  unfold ecdsa.sign_prehash_unnormalized
  apply spec_bind guard_set_spec
  intro _ _
  apply spec_bind (sign_unchecked_spec key d digest hkey.scalar hkey.ne_zero)
  intro r hr
  cases hσ : specSign d.val (octs digest) with
  | none =>
    rw [hσ] at hr
    obtain rfl : r = _ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    rw [WP.spec_ok]
  | some q =>
    rw [hσ] at hr
    obtain ⟨sig, v, index, k, rfl, hsig, hindex, hk⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with check_spec key d digest hkey sig v _ hsig index hindex k hk
      (confirmed_specSign hσ).1 as ⟨r1, sig2, k', h2, h3⟩
    subst h2 h3
    simp only [bind_ok]
    rw [WP.spec_ok]
    exact ⟨_, rfl, hsig⟩

end ecc_k256
