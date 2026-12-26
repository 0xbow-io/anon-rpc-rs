/-
`src/ecdsa.rs`'s signing against the specification: `sign_prehash` returns the signature of
FIPS 186-5 §6.4.1 under RFC 6979's nonce (`Ecc.Spec.Rfc6979.generate` over HMAC-SHA-256, with
`Ecc.Spec.Ecdsa.signDigestWith` as the use of each candidate), and the check before release
accepts it. The only error is the one at the candidate bound.

`Draws` is RFC 6979 §3.2 step h's sequence of states for a 256-bit order, and `State` says where in
it the code's generator is: the code rejects a candidate when it asks for the next one, so between
two calls it holds the state before the rejection.
-/
import EccP256.Proofs.Verify
import EccP256.Proofs.Correct
import EccP256.Proofs.SecretKey
import EccEcdsa.Proofs.Nonces

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccP384.Group EccP256.Curve
open ecc_ecdsa.Rfc (hmacSha256 oct)

namespace ecc_p256

/-! ## One signature -/

/-- The code's result for an optional signature of the specification. -/
def OptSig : Option ecdsa.Signature → Option Ecdsa.Signature → Prop
  | none, none => True
  | some sig, some σ => SigOf sig σ
  | _, _ => False

/-- **`sign_with` is FIPS 186-5 §6.4.1 from step 4 on**: `None` exactly where `r = 0` or
`s = 0`. -/
theorem sign_with_spec (secret nonce hash : FeS) (d k : P256.Fn) (H : Bytes)
    (hd : ReprS secret d) (hk : ReprS nonce k) (hd0 : d ≠ 0) (hk0 : k ≠ 0)
    (hh : ReprS hash (Fp.ofNat (Ecdsa.bitsToInt P256.curve.n H))) :
    ecdsa.sign_with secret nonce hash ⦃ o =>
      OptSig o (Ecdsa.signDigestWith P256.curve d.val k.val H) ⦄ := by
  unfold ecdsa.sign_with field.order
  have hd0' := val_ne_zero.mp hd0
  have hk0' := val_ne_zero.mp hk0
  have hdn := d.isLt
  have hkn := k.isLt
  have hR := smul_ne_infinity onC_g EccP256.Order.g_ne_infinity (Nat.pos_of_ne_zero hk0') hkn
  step with mul_base_spec nonce k hk as ⟨pp, hpp⟩
  have hspec : Ecdsa.signDigestWith P256.curve d.val k.val H =
      match P256.curve.smul k.val P256.curve.g with
      | .infinity => none
      | .affine xR _ =>
        let r := xR.toInteger % P256.n
        let s := Ecdsa.invMod P256.n k.val *
          (Ecdsa.bitsToInt P256.curve.n H + r * d.val) % P256.n
        if r = 0 ∨ s = 0 then none else some ⟨r, s⟩ := by
    unfold Ecdsa.signDigestWith
    rw [ite_eq_right (show ¬ (d.val = 0 ∨ d.val ≥ P256.curve.n ∨ k.val = 0 ∨
      k.val ≥ P256.curve.n) by
        change ¬ (d.val = 0 ∨ d.val ≥ P256.n ∨ k.val = 0 ∨ k.val ≥ P256.n); omega)]
    cases P256.curve.smul k.val P256.curve.g <;> rfl
  rw [hspec]
  cases hP : P256.curve.smul k.val P256.curve.g with
  | infinity => exact absurd hP hR
  | affine xR yR =>
  rw [hP] at hpp
  apply spec_bind (to_affine_spec hpp)
  rintro ⟨x_r, y_r, idm⟩ ⟨_, h0, hx, _⟩
  simp only at h0 hx ⊢
  step with to_bool_spec' idm as ⟨b, hb⟩
  have hbf : b = false := by rw [hb, h0]; rfl
  subst hbf
  simp only [massert, not_false_eq_true, ↓reduceIte, Bool.false_eq_true, bind_ok]
  step with to_canonicalB x_r xR hx as ⟨v, hv⟩
  step with reduce_n_spec v as ⟨a1, ha1⟩
  have hlt : _root_.ecc_field.val a1 < P256.n := by rw [ha1]; exact Nat.mod_lt _ (by decide)
  step with from_canonicalS a1 as ⟨r, below, hm, hbi, hr⟩
  step with to_bool_spec' below as ⟨b1, hb1⟩
  have hb1t : b1 = true := by rw [hb1]; simpa using hbi.mpr hlt
  subst hb1t
  simp only [↓reduceIte, bind_ok]
  rw [ite_eq_left hlt, ha1, hv] at hr
  set rr : P256.Fn := Fp.ofNat (xR.val % P256.n) with hrr
  have hrv : rr.val = xR.toInteger % P256.n := ofNat_val (Nat.mod_lt _ (by decide))
  step with mulS r secret _ _ hr hd as ⟨rd, hrd⟩
  step with addS hash rd _ _ hh hrd as ⟨sum, hsum⟩
  step with invertS nonce k hk as ⟨ki, hki⟩
  step with mulS ki sum _ _ hki hsum as ⟨s, hs⟩
  step with wipeS
  step with wipeS
  step with wipeS
  step with wipeS
  set ss : P256.Fn := Fp.inv k * (Fp.ofNat (Ecdsa.bitsToInt P256.curve.n H) + rr * d) with hss
  have hsv : ss.val = Ecdsa.invMod P256.n k.val *
      (Ecdsa.bitsToInt P256.curve.n H + xR.toInteger % P256.n * d.val) % P256.n := by
    rw [hss, invMod_val, _root_.ecc_field.fp_mul_val, _root_.ecc_field.fp_add_val,
      _root_.ecc_field.fp_mul_val, hrv]
    show (Fp.inv k).val * ((Ecdsa.bitsToInt P256.curve.n H % P256.n + _) % P256.n) % P256.n = _
    simp only [Nat.mul_mod, Nat.add_mod, Nat.mod_mod]
  step with is_zeroS r rr hr as ⟨c, hc, hci⟩
  step with is_zeroS s ss hs as ⟨c1, hc1, hc1i⟩
  step with _root_.ecc_field.choice_or_spec c c1 hc hc1 as ⟨c2, hc2, hc2i⟩
  step with to_bool_spec' c2 as ⟨b2, hb2⟩
  rw [← hrv] at hsv ⊢
  rw [← hsv]
  by_cases h : c2.val ≠ 0
  · rw [ite_eq_left (by rw [hb2]; simpa using h), WP.spec_ok, ite_eq_left]
    · trivial
    · rcases hc2i.mp h with h' | h'
      · exact .inl (congrArg (fun z : P256.Fn => z.val) (hci.mp h'))
      · exact .inr (congrArg (fun z : P256.Fn => z.val) (hc1i.mp h'))
  · rw [ite_eq_right (by rw [hb2]; simpa using h), WP.spec_ok]
    have h' := fun x => h (hc2i.mpr x)
    have hr0 : rr ≠ 0 := fun e => h' (.inl (hci.mpr e))
    have hs0 : ss ≠ 0 := fun e => h' (.inr (hc1i.mpr e))
    rw [ite_eq_right (by
      rintro (h1 | h1)
      · exact val_ne_zero.mp hr0 h1
      · exact val_ne_zero.mp hs0 h1)]
    exact ⟨rr, ss, hr, hs, hr0, hs0, rfl⟩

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
def drawScalar (K V : Bytes) (j : Nat) : P256.Fn :=
  if draw K V j < P256.n then Fp.ofNat (draw K V j) else 0

/-- **`candidate` gives candidate `j` and whether it is in `[1, n − 1]`.** -/
theorem candidate_spec (K V : Bytes) (ns : ecc_ecdsa.rfc6979.Nonces) (index : Std.Usize)
    (hns : State K V ns index.val) :
    ecdsa.candidate ns index ⦃ r => State K V r.2 (index.val + 1) ∧
      (r.1.2 = true ↔ 1 ≤ draw K V index.val ∧ draw K V index.val < P256.n) ∧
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

theorem bitLen_n' : Ecdsa.bitLen P256.n = 256 := by decide +kernel

/-- **`nonces` is RFC 6979 §3.2 steps b to g** for the private key and the hash. -/
theorem nonces_spec (key : keys.SecretKey) (d : P256.Fn) (e : FeS) (H : Bytes)
    (hk : ReprS key.scalar d)
    (he : ReprS e (Fp.ofNat (Ecdsa.bitsToInt P256.curve.n H))) :
    ecdsa.nonces key e ⦃ ns =>
      State (ecc_ecdsa.Rfc.start P256.n d.val H).1 (ecc_ecdsa.Rfc.start P256.n d.val H).2 ns 0 ⦄ := by
  unfold ecdsa.nonces keys.SecretKey.impl.scalar
  step as ⟨s, back, hs, hback⟩
  step with write_be_bytesS key.scalar d hk s (by rw [hs]; simp) as ⟨s1, hs1⟩
  step as ⟨s2, back1, hs2, hback1⟩
  step with write_be_bytesS e _ he s2 (by rw [hs2]; simp) as ⟨s3, hs3⟩
  have hq : (Ecdsa.bitLen P256.n + 7) / 8 = 32 := octetLen_n
  step with ecc_ecdsa.Rfc.new_spec (back s1) (back1 s3) P256.n d.val H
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
    Rfc6979.candidates hmacSha256 32 P256.n use (fuel + 1) (drawState K V j).1
        (drawState K V j).2 =
      match (if 1 ≤ draw K V j ∧ draw K V j < P256.n then use (draw K V j) else none) with
      | some a => some a
      | none => Rfc6979.candidates hmacSha256 32 P256.n use fuel (drawState K V (j + 1)).1
          (drawState K V (j + 1)).2 :=
  ecc_ecdsa.Rfc.candidates_succ P256.n bitLen_n' use fuel _ _

/-- `sign_unchecked`'s result for an optional signature of the specification: the signature, and
the candidate it came from with its number. -/
def Unchecked (K V : Bytes)
    (r : core.result.Result (ecdsa.Signature × Std.Usize × FeS) Error) :
    Option Ecdsa.Signature → Prop
  | none => r = .Err Error.NonceExhausted
  | some σ => ∃ sig index k, r = .Ok (sig, index, k) ∧ SigOf sig σ ∧
      index.val < Rfc6979.maxCandidates ∧ ReprS k (drawScalar K V index.val)

theorem max_eq : ecc_ecdsa.rfc6979.MAX_CANDIDATES = ok 64#usize := by
  unfold ecc_ecdsa.rfc6979.MAX_CANDIDATES _root_.ecc_ecdsa.rfc6979.MAX_CANDIDATES
  rfl

theorem sign_unchecked_loop_spec (key : keys.SecretKey) (d : P256.Fn) (e : FeS) (H : Bytes)
    (hk : ReprS key.scalar d) (hd0 : d ≠ 0)
    (he : ReprS e (Fp.ofNat (Ecdsa.bitsToInt P256.curve.n H))) (K V : Bytes)
    (ns : ecc_ecdsa.rfc6979.Nonces) (hns : State K V ns 0) :
    ecdsa.sign_unchecked_loop key e ns 0#usize ⦃ r => Unchecked K V r
      (Rfc6979.candidates hmacSha256 32 P256.n (Ecdsa.signDigestWith P256.curve d.val · H)
        Rfc6979.maxCandidates K V) ⦄ := by
  set use := (Ecdsa.signDigestWith P256.curve d.val · H) with huse
  set G := Rfc6979.candidates hmacSha256 32 P256.n use Rfc6979.maxCandidates K V with hG
  unfold ecdsa.sign_unchecked_loop
  apply loop.spec_decr_nat
    (fun (x : ecc_ecdsa.rfc6979.Nonces × Std.Usize) => 64 - x.2.val)
    (fun x => x.2.val ≤ 64 ∧ State K V x.1 x.2.val ∧
      Rfc6979.candidates hmacSha256 32 P256.n use (64 - x.2.val) (drawState K V x.2.val).1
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
      by_cases hv : 1 ≤ draw K V i.val ∧ draw K V i.val < P256.n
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
          | some sig =>
            simp only
            step as ⟨i2, hi2⟩
            rw [← hinv]
            have : i2.val = i.val := by omega
            exact ⟨sig, i2, k, rfl, ho, by rw [this]; exact hlt, by rw [this]; exact hkr⟩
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

/-- The signature of the hash `H` under the private key `d` by RFC 6979 §3.2 over HMAC-SHA-256:
the specification's `signDeterministic` from its step 2 on, for a hash of any length. -/
def specSign (d : Nat) (H : Bytes) : Option Ecdsa.Signature :=
  Rfc6979.generate hmacSha256 32 P256.n d H (Ecdsa.signDigestWith P256.curve d · H)

/-- `specSign` of a message's hash is the specification's deterministic ECDSA. -/
theorem signDeterministic_eq (hash : Bytes → Bytes) (d : Nat) (hd0 : d ≠ 0) (hd : d < P256.n)
    (M : Bytes) :
    Ecdsa.signDeterministic P256.curve hash hmacSha256 32 d M = specSign d (hash M) := by
  unfold Ecdsa.signDeterministic
  rw [ite_eq_right (show ¬ (d = 0 ∨ d ≥ P256.curve.n) by change ¬ (d = 0 ∨ d ≥ P256.n); omega)]
  rfl

/-- The first state of step h for the key and the digest. -/
abbrev startK (d : P256.Fn) (digest : Slice Std.U8) : Bytes :=
  (ecc_ecdsa.Rfc.start P256.n d.val (_root_.ecc_field.toBytes digest)).1

/-- The first state of step h for the key and the digest. -/
abbrev startV (d : P256.Fn) (digest : Slice Std.U8) : Bytes :=
  (ecc_ecdsa.Rfc.start P256.n d.val (_root_.ecc_field.toBytes digest)).2

/-- **`sign_unchecked` is the signature under RFC 6979's nonce**, with the candidate it came
from. -/
theorem sign_unchecked_spec (key : keys.SecretKey) (d : P256.Fn) (digest : Slice Std.U8)
    (hk : ReprS key.scalar d) (hd0 : d ≠ 0) :
    ecdsa.sign_unchecked key digest ⦃ r =>
      Unchecked (startK d digest) (startV d digest) r
        (specSign d.val (_root_.ecc_field.toBytes digest)) ⦄ := by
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

/-- **The check before release accepts every signature `sign_unchecked` gives.** -/
theorem check_spec (key : keys.SecretKey) (d : P256.Fn) (digest : Slice Std.U8)
    (hkey : KeyOf key d) (sig : ecdsa.Signature) (σ : Ecdsa.Signature) (hsig : SigOf sig σ)
    (index : Std.Usize) (hindex : index.val < 64) (k : FeS)
    (hk : ReprS k (drawScalar (startK d digest) (startV d digest) index.val))
    (hver : Ecdsa.verifyDigest P256.curve (P256.curve.smul d.val P256.curve.g)
      (_root_.ecc_field.toBytes digest) σ = true) :
    ecdsa.check key digest sig index k ⦃ r => r.1 = .Ok () ∧ r.2.1 = sig ⦄ := by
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
  step with verify_prehash_spec key.public digest sig _ σ hkey.public (onC_smul onC_g _) hsig
    as ⟨r, hr⟩
  rw [hver, ite_eq_left rfl] at hr
  subst hr
  simp only [core.result.Result.is_ok, ↓reduceIte, bind_ok]
  rw [WP.spec_ok]
  exact ⟨rfl, rfl⟩

/-- **`sign_prehash` returns the signature of FIPS 186-5 §6.4.1 under RFC 6979's nonce**, for
every key and every digest. Its only error is `NonceExhausted`, where the specification's
generation passes its candidate bound; the check before release rejects nothing. -/
theorem sign_prehash_spec (key : keys.SecretKey) (d : P256.Fn) (digest : Slice Std.U8)
    (hkey : KeyOf key d) :
    ecdsa.sign_prehash key digest ⦃ r =>
      match specSign d.val (_root_.ecc_field.toBytes digest) with
      | some σ => ∃ sig, r = .Ok sig ∧ SigOf sig σ
      | none => r = .Err Error.NonceExhausted ⦄ := by
  unfold ecdsa.sign_prehash
  apply spec_bind guard_set_spec
  intro _ _
  apply spec_bind (sign_unchecked_spec key d digest hkey.scalar hkey.ne_zero)
  intro r hr
  cases hσ : specSign d.val (_root_.ecc_field.toBytes digest) with
  | none =>
    rw [hσ] at hr
    obtain rfl : r = _ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    rw [WP.spec_ok]
  | some σ =>
    rw [hσ] at hr
    obtain ⟨sig, index, k, rfl, hsig, hindex, hk⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hver : Ecdsa.verifyDigest P256.curve (P256.curve.smul d.val P256.curve.g)
        (_root_.ecc_field.toBytes digest) σ = true := by
      unfold specSign at hσ
      rw [ecc_ecdsa.Rfc.generate_eq] at hσ
      obtain ⟨n, hn⟩ := candidates_some _ _ _ _ _ _ _ _ hσ
      exact verify_sign hn
    step with check_spec key d digest hkey sig σ hsig index hindex k hk hver as
      ⟨r1, sig1, k', h1, h2⟩
    subst h1 h2
    simp only [bind_ok]
    rw [WP.spec_ok]
    exact ⟨_, rfl, hsig⟩

/-- **`sign_prehash_unhardened` returns the same signature** without the check. -/
theorem sign_prehash_unhardened_spec (key : keys.SecretKey) (d : P256.Fn) (digest : Slice Std.U8)
    (hk : ReprS key.scalar d) (hd0 : d ≠ 0) :
    ecdsa.sign_prehash_unhardened key digest ⦃ r =>
      match specSign d.val (_root_.ecc_field.toBytes digest) with
      | some σ => ∃ sig, r = .Ok sig ∧ SigOf sig σ
      | none => r = .Err Error.NonceExhausted ⦄ := by
  unfold ecdsa.sign_prehash_unhardened
  apply spec_bind guard_set_spec
  intro _ _
  apply spec_bind (sign_unchecked_spec key d digest hk hd0)
  intro r hr
  cases hσ : specSign d.val (_root_.ecc_field.toBytes digest) with
  | none =>
    rw [hσ] at hr
    obtain rfl : r = _ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    rw [WP.spec_ok]
  | some σ =>
    rw [hσ] at hr
    obtain ⟨sig, index, k, rfl, hsig, _, _⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact (WP.spec_ok _).mpr ⟨_, rfl, hsig⟩

end ecc_p256
