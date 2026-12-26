/-
`dir::consensus::Consensus` (`src/dir/consensus.rs`) against `Spec.Dir`:
- `check_lifetime_spec`: `check_lifetime` returns `NotYetValid`, `Expired` or `Ok` exactly as
  `Spec.Dir.lifetime` places the time against the consensus's window, for every consensus and
  every time.
-/
import AnonRpcTor.Proofs.Relay
import AnonRpcTor.Proofs.DirClient
import AnonRpcTor.Spec.DirVerify
import Sha1.Proofs.Hash
import Sha2Hmac.Proofs.Hash256
import RsaVerify.Proofs.Verify

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.Dir

open AnonRpcTor.Spec.Dir
open AnonRpcTor.Proofs (slice_get_usize array_u8_eq)

theorem i64_bounds (x : Std.I64) : i64Min ≤ x.val ∧ x.val ≤ i64Max := by
  have h1 := x.hmin; have h2 := x.hmax
  simp only [i64Min, i64Max]
  constructor <;> scalar_tac

theorem ofInt_val (x : Int) (h1 : i64Min ≤ x) (h2 : x ≤ i64Max) :
    (IScalar.mk (ty := .I64) (BitVec.ofInt IScalarTy.I64.numBits x)).val = x := by
  simp only [IScalar.val]
  simp only [i64Min, i64Max] at h1 h2
  apply BitVec.toInt_ofInt_eq_self <;> simp [IScalarTy.numBits] <;> omega

theorem clamp_bounds (x : Int) : i64Min ≤ clampI64 x ∧ clampI64 x ≤ i64Max := by
  simp only [clampI64, i64Min, i64Max]; omega

theorem sat_sub_val (x y : Std.I64) :
    (core.num.I64.saturating_sub x y).val = clampI64 (x.val - y.val) := by
  simp only [core.num.I64.saturating_sub, IScalar.saturating_sub]
  have hmin : IScalar.min .I64 = i64Min := by simp [i64Min, I64.min, I64.numBits]
  have hmax : IScalar.max .I64 = i64Max := by simp [i64Max, I64.max, I64.numBits]
  rw [hmin, hmax]
  exact ofInt_val _ (clamp_bounds _).1 (clamp_bounds _).2

theorem sat_add_val (x y : Std.I64) :
    (core.num.I64.saturating_add x y).val = clampI64 (x.val + y.val) := by
  simp only [core.num.I64.saturating_add, IScalar.saturating_add]
  have hmin : IScalar.min .I64 = i64Min := by simp [i64Min, I64.min, I64.numBits]
  have hmax : IScalar.max .I64 = i64Max := by simp [i64Max, I64.max, I64.numBits]
  rw [hmin, hmax]
  exact ofInt_val _ (clamp_bounds _).1 (clamp_bounds _).2

theorem hcast_val {ty : UScalarTy} (x : UScalar ty) (h : x.val ≤ i64Max) :
    (UScalar.hcast .I64 x).val = x.val := by
  have := UScalar.hcast_inBounds_spec .I64 x (by simp [i64Max, I64.max, I64.numBits] at h ⊢; omega)
  simpa [lift, WP.spec_ok] using this

theorem start_val (va : Std.I64) (dd : Std.U32) :
    (core.num.I64.saturating_sub (core.num.I64.saturating_sub va (UScalar.hcast .I64 dd))
      86400#i64).val = liveStart va.val dd.val := by
  have hd := dd.hBounds
  have hdd : (UScalar.hcast .I64 dd).val = dd.val :=
    hcast_val dd (by simp [i64Max]; scalar_tac)
  have hv := i64_bounds va
  rw [sat_sub_val, sat_sub_val, hdd]
  have : (86400#i64 : Std.I64).val = 86400 := by rfl
  rw [this]
  simp only [liveStart, clampI64, preTolerance, i64Min, i64Max] at hv ⊢
  simp only [UScalarTy.numBits] at hd
  omega

theorem end_val (vu : Std.I64) :
    (core.num.I64.saturating_add vu 259200#i64).val = liveEnd vu.val := by
  rw [sat_add_val]
  have : (259200#i64 : Std.I64).val = 259200 := by rfl
  rw [this]; rfl

/-- `check_lifetime` places `now` as `Spec.Dir.lifetime` does, with the three days after
`valid-until` that the crate takes from Arti's `DirTolerance`; dir-spec §5.1 gives 24 hours. -/
theorem check_lifetime_spec (c : dir.consensus.Consensus) (now : Std.U64) :
    c.check_lifetime now = ok (match lifetime c.valid_after_s.val c.dist_delay_s.val
        c.valid_until_s.val now.val with
      | .notYetValid => .Err .NotYetValid
      | .expired => .Err .Expired
      | .live => .Ok ()) := by
  unfold dir.consensus.Consensus.check_lifetime
  simp only [I64.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
    I64.Insts.CoreConvertFromU32.from, dir.POST_VALID_TOLERANCE_S, dir.PRE_VALID_TOLERANCE_S]
  have hmul : (3#i64 * 86400#i64 : Result Std.I64) = ok 259200#i64 := by rfl
  simp only [lift, bind_ok, hmul]
  have hs := start_val c.valid_after_s c.dist_delay_s
  have he := end_val c.valid_until_s
  generalize core.num.I64.saturating_sub (core.num.I64.saturating_sub c.valid_after_s
    (UScalar.hcast .I64 c.dist_delay_s)) 86400#i64 = s at hs ⊢
  generalize core.num.I64.saturating_add c.valid_until_s 259200#i64 = e at he ⊢
  have hsb := clamp_bounds (c.valid_after_s.val - c.dist_delay_s.val - preTolerance)
  have heb := clamp_bounds (c.valid_until_s.val + postTolerance)
  have hmaxv : (core.num.I64.MAX).val = i64Max := by rfl
  split
  · rename_i hnow
    have hn : (UScalar.hcast .I64 now).val = now.val := hcast_val now (by simpa [i64Max, I64.max, I64.numBits] using hnow)
    have ht : min (now.val : Int) i64Max = now.val := by
      simp [i64Max, I64.max, I64.numBits] at hnow ⊢; omega
    simp only [bind_ok]
    unfold lifetime
    simp only [ht, liveStart, liveEnd] at *
    by_cases h1 : (now.val : Int) < clampI64 (c.valid_after_s.val - c.dist_delay_s.val - preTolerance)
    · have : UScalar.hcast .I64 now < s := by
        show (UScalar.hcast .I64 now).val < s.val; rw [hn, hs]; exact h1
      simp [this, h1]
    · have : ¬ UScalar.hcast .I64 now < s := by
        show ¬ (UScalar.hcast .I64 now).val < s.val; rw [hn, hs]; exact h1
      simp only [this, h1, ite_false]
      by_cases h2 : clampI64 (c.valid_until_s.val + postTolerance) < now.val
      · have : UScalar.hcast .I64 now > e := by
          show e.val < (UScalar.hcast .I64 now).val; rw [hn, he]; exact h2
        simp [this, h2]
      · have : ¬ UScalar.hcast .I64 now > e := by
          show ¬ e.val < (UScalar.hcast .I64 now).val; rw [hn, he]; exact h2
        simp [this, h2]
  · rename_i hnow
    have ht : min (now.val : Int) i64Max = i64Max := by
      simp [i64Max, I64.max, I64.numBits] at hnow ⊢; omega
    simp only [bind_ok]
    unfold lifetime
    simp only [ht, liveStart, liveEnd] at *
    by_cases h1 : i64Max < clampI64 (c.valid_after_s.val - c.dist_delay_s.val - preTolerance)
    · have : core.num.I64.MAX < s := by
        show (core.num.I64.MAX).val < s.val; rw [hmaxv, hs]; exact h1
      simp [this, h1]
    · have : ¬ core.num.I64.MAX < s := by
        show ¬ (core.num.I64.MAX).val < s.val; rw [hmaxv, hs]; exact h1
      simp only [this, h1, ite_false]
      by_cases h2 : clampI64 (c.valid_until_s.val + postTolerance) < i64Max
      · have : core.num.I64.MAX > e := by
          show e.val < (core.num.I64.MAX).val; rw [hmaxv, he]; exact h2
        simp [this, h2]
      · have : ¬ core.num.I64.MAX > e := by
          show ¬ e.val < (core.num.I64.MAX).val; rw [hmaxv, he]; exact h2
        simp [this, h2]

/-! ## Signatures -/

/-- What a first-match search over the positions below `len` finds: the least position `p` holds
for, or none when it holds for none. -/
def FirstHit (p : Nat → Prop) (len : Nat) : Option Nat → Prop
  | none => ∀ j < len, ¬ p j
  | some k => k < len ∧ p k ∧ ∀ j < k, ¬ p j

/-- `first_hit` with a probe that answers `p` at every position below `len` finds `p`'s first. -/
theorem first_hit_spec {P : Type} (inst : dir.args.Probe P) (probe : P) (len : Std.Usize)
    (p : Nat → Prop) [DecidablePred p]
    (hp : ∀ i : Std.Usize, i.val < len.val → inst.hit probe i = ok (decide (p i.val))) :
    dir.args.first_hit inst probe len ⦃ o => FirstHit p len.val (o.map (·.val)) ⦄ := by
  unfold dir.args.first_hit dir.args.first_hit_loop
  apply loop.spec_decr_nat (fun (s : Option Std.Usize × Std.Usize) => len.val - s.2.val)
    (fun s => s.2.val ≤ len.val ∧ match s.1 with
      | none => ∀ j < s.2.val, ¬ p j
      | some k => k.val < s.2.val ∧ p k.val ∧ ∀ j < k.val, ¬ p j)
  · rintro ⟨found, index⟩ ⟨hle, hinv⟩
    dsimp only at hle hinv ⊢
    unfold dir.args.first_hit_loop.body
    cases found with
    | some k =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ite_false,
        WP.spec_ok]
      obtain ⟨hk, hpk, hlt⟩ := hinv
      simp only [Option.map_some, FirstHit]
      exact ⟨by omega, hpk, hlt⟩
    | none =>
      simp only at hinv
      simp only [core.option.Option.is_none, Option.isNone_none, ite_true]
      by_cases hi : index < len
      · have hiv : index.val < len.val := hi
        simp only [hi, ite_true, hp index hiv, bind_ok]
        by_cases hpi : p index.val
        · simp only [hpi, decide_true, ite_true, bind_ok]
          step as ⟨i1, hi1⟩
          exact ⟨by omega, by omega, hpi, hinv, by omega⟩
        · simp only [hpi, decide_false, Bool.false_eq_true, ite_false, bind_ok]
          step as ⟨i1, hi1⟩
          refine ⟨by omega, fun j hj => ?_, by omega⟩
          by_cases hj' : j < index.val
          · exact hinv j hj'
          · have : j = index.val := by omega
            subst this; exact hpi
      · simp only [hi, ite_false, WP.spec_ok]
        have : index.val = len.val := by
          have : ¬ index.val < len.val := hi
          omega
        intro j hj; exact hinv j (by omega)
  · exact ⟨by simp, fun j hj => by simp at hj⟩

/-- An outcome of `x >>= f` is an outcome of `f` at an outcome of `x`. -/
theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {y : β} :
    (x >>= f) = ok y → ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => intro h; exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp
  | div => simp

/-- A computation with a total specification returns a value that satisfies it. -/
theorem spec_ok_exists {α : Type} {x : Result α} {P : α → Prop} (h : x ⦃ P ⦄) :
    ∃ a, x = ok a ∧ P a := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa [WP.spec_ok] using h⟩
  | vis i k => exact ((WP.spec_vis _ _).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

/-- An outcome of a computation with a total specification satisfies it. -/
theorem spec_of_eq {α : Type} {x : Result α} {P : α → Prop} {a : α} (h : x ⦃ P ⦄) (hx : x = ok a) :
    P a := by
  subst hx; simpa [WP.spec_ok] using h

/-- Partial correctness of a loop: every value it returns satisfies `post`, when every pass that
returns keeps `inv` and lowers `measure`, or ends with `post`. -/
theorem loop_ok {α β : Type} (measure : α → Nat) (inv : α → Prop) (post : β → Prop)
    (body : α → Result (ControlFlow α β))
    (hBody : ∀ x, inv x → ∀ r, body x = ok r → match r with
      | .done y => post y
      | .cont x' => inv x' ∧ measure x' < measure x) :
    ∀ x, inv x → ∀ y, loop body x = ok y → post y := by
  intro x
  induction hm : measure x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro hinv y hy
    unfold loop at hy
    obtain ⟨r, hr, hy⟩ := bind_eq_ok hy
    have hb := hBody x hinv r hr
    cases r with
    | done z => simp only [ok.injEq] at hy; subst hy; exact hb
    | cont x' => exact ih (measure x') (by omega) x' rfl hb.1 y hy

/-- `authority_index` finds the first position of `identity` in the list. -/
theorem authority_index_spec (A : Slice (Array Std.U8 20#usize)) (identity : Array Std.U8 20#usize) :
    dir.consensus.authority_index A identity ⦃ o =>
      FirstHit (fun j => A.val[j]? = some identity) A.length (o.map (·.val)) ⦄ := by
  unfold dir.consensus.authority_index dir.consensus.authority_index_loop
  apply loop.spec_decr_nat (fun (s : Option Std.Usize × Std.Usize) => A.length - s.2.val)
    (fun s => s.2.val ≤ A.length ∧ match s.1 with
      | none => ∀ j < s.2.val, ¬ A.val[j]? = some identity
      | some k => k.val < s.2.val ∧ A.val[k.val]? = some identity ∧
          ∀ j < k.val, ¬ A.val[j]? = some identity)
  · rintro ⟨found, index⟩ ⟨hle, hinv⟩
    dsimp only at hle hinv ⊢
    unfold dir.consensus.authority_index_loop.body
    cases found with
    | some k =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ite_false,
        WP.spec_ok]
      obtain ⟨hk, hpk, hlt⟩ := hinv
      simp only [Option.map_some, FirstHit]
      exact ⟨by omega, hpk, hlt⟩
    | none =>
      simp only at hinv
      simp only [core.option.Option.is_none, Option.isNone_none, ite_true]
      by_cases hi : index < Slice.len A
      · have hiv : index.val < A.length := by simpa using hi
        have hget : A.val[index.val]? = some (A.val[index.val]'hiv) := by simp
        simp only [hi, ite_true, slice_get_usize, bind_ok]
        rw [hget]
        simp only [bind_ok, array_u8_eq]
        by_cases hpi : A.val[index.val]'hiv = identity
        · have hv : (A.val[index.val]'hiv).val = identity.val := by rw [hpi]
          simp only [hv, decide_true, ite_true, bind_ok]
          step as ⟨i1, hi1⟩
          exact ⟨by omega, by omega, by rw [hget, hpi], hinv, by omega⟩
        · have hv : ¬ (A.val[index.val]'hiv).val = identity.val := fun e => hpi (Std.Array.ext _ _ e)
          simp only [hv, decide_false, Bool.false_eq_true, ite_false, bind_ok]
          step as ⟨i1, hi1⟩
          refine ⟨by omega, fun j hj => ?_, by omega⟩
          by_cases hj' : j < index.val
          · exact hinv j hj'
          · have : j = index.val := by omega
            subst this; rw [hget]; simpa using hpi
      · simp only [hi, ite_false, WP.spec_ok]
        have : index.val = A.length := by
          have : ¬ index.val < A.length := by simpa using hi
          omega
        intro j hj; exact hinv j (by omega)
  · exact ⟨by simp, fun j hj => by simp at hj⟩

/-- A `true` after `set_opt` was `true` before or is at the position set. -/
theorem set_opt_true (l : List Bool) (i j : Nat) (x : Option Bool)
    (h : (l.set_opt i x)[j]? = some true) : l[j]? = some true ∨ j = i := by
  induction l generalizing i j with
  | nil => simp at h
  | cons hd tl ih =>
    cases i with
    | zero =>
      cases j with
      | zero => right; rfl
      | succ j => left; simpa using h
    | succ i =>
      rw [List.set_opt_cons_nzero' _ _ _ _ (by omega)] at h
      cases j with
      | zero => left; simpa using h
      | succ j =>
        simp only [List.getElem?_cons_succ, Nat.add_sub_cancel] at h ⊢
        rcases ih i j h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (by omega)

theorem is_unsigned_eq (signed : Array Bool 64#usize) (index : Std.Usize) :
    dir.consensus.is_unsigned signed index = ok (decide (signed.val[index.val]? = some false)) := by
  unfold dir.consensus.is_unsigned
  simp only [lift, bind_ok, slice_get_usize, Array.val_to_slice]
  cases h : signed.val[index.val]? with
  | none => simp
  | some b => cases b <;> simp

/-- A certificate of `certs` at position `j` for the identity and signing key digest. -/
def CertAt (certs : Slice dir.authcert.VerifiedAuthCert) (identity skd : Array Std.U8 20#usize)
    (j : Nat) : Prop :=
  ∃ v, certs.val[j]? = some v ∧ v.cert.fingerprint = identity ∧ v.signing_key_digest = skd

instance (certs : Slice dir.authcert.VerifiedAuthCert) (identity skd : Array Std.U8 20#usize) :
    DecidablePred (CertAt certs identity skd) := fun j => by
  unfold CertAt
  cases h : certs.val[j]? with
  | none => exact isFalse (by simp)
  | some v =>
    exact if h1 : v.cert.fingerprint = identity ∧ v.signing_key_digest = skd then
      isTrue ⟨v, rfl, h1.1, h1.2⟩ else isFalse (by simp only [Option.some.injEq]; rintro ⟨w, rfl, h2, h3⟩; exact h1 ⟨h2, h3⟩)

theorem array_u8_eq' {N : Std.Usize} (a b : Array Std.U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  rw [array_u8_eq]
  congr 1
  simp only [decide_eq_decide]
  exact ⟨fun h => Std.Array.ext _ _ h, fun h => h ▸ rfl⟩

theorem cert_probe_hit (pr : dir.consensus.CertProbe) (i : Std.Usize) :
    dir.consensus.CertProbe.Insts.Anon_rpc_torDirArgsProbe.hit pr i =
      ok (decide (CertAt pr.certs pr.identity pr.signing_key_digest i.val)) := by
  unfold dir.consensus.CertProbe.Insts.Anon_rpc_torDirArgsProbe.hit
  simp only [slice_get_usize, bind_ok]
  cases h : pr.certs.val[i.val]? with
  | none => simp [CertAt, h]
  | some v =>
    simp only [dir.authcert.VerifiedAuthCert.identity, dir.authcert.VerifiedAuthCert.impl.signing_key_digest,
      bind_ok, array_u8_eq']
    by_cases h1 : v.cert.fingerprint = pr.identity
    · by_cases h2 : v.signing_key_digest = pr.signing_key_digest
      · simp [h1, h2, CertAt, h]
      · simp [h1, h2, CertAt, h]
    · simp [h1, CertAt, h]

/-- `signed_count` counts the slots that are set. -/
theorem signed_count_spec (signed : Array Bool 64#usize) :
    dir.consensus.signed_count signed ⦃ v => v.val = signed.val.count true ⦄ := by
  unfold dir.consensus.signed_count dir.consensus.signed_count_loop
  apply loop.spec_decr_nat (fun (s : Std.Usize × Std.Usize) => 64 - s.2.val)
    (fun s => s.2.val ≤ 64 ∧ s.1.val = (signed.val.take s.2.val).count true)
  · rintro ⟨valid, slot⟩ ⟨hle, hinv⟩
    dsimp only at hle hinv ⊢
    unfold dir.consensus.signed_count_loop.body
    simp only [dir.AUTHORITY_ENTRIES_MAX]
    have hlen : signed.val.length = 64 := by simp
    by_cases hs : slot < 64#usize
    · have hsv : slot.val < 64 := by simpa using hs
      have hget : signed.val[slot.val]? = some (signed.val[slot.val]'(by omega)) := by simp
      simp only [hs, ite_true, lift, bind_ok, slice_get_usize, Array.val_to_slice]
      rw [hget]
      have htake : signed.val.take (slot.val + 1) =
          signed.val.take slot.val ++ [signed.val[slot.val]'(by omega)] := by
        rw [List.take_add_one, hget]; rfl
      have hcnt : (signed.val.take slot.val).count true ≤ slot.val := by
        have := List.count_le_length (a := true) (l := signed.val.take slot.val)
        simp at this; omega
      cases hb : signed.val[slot.val]'(by omega) with
      | true =>
        simp only [ite_true]
        step as ⟨v1, hv1⟩
        step as ⟨s1, hs1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hs1, htake, hb, List.count_append]; simp; omega
      | false =>
        simp only [Bool.false_eq_true, ite_false, bind_ok]
        step as ⟨s1, hs1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hs1, htake, hb, List.count_append]; simp; omega
    · simp only [hs, ite_false, WP.spec_ok]
      have : slot.val = 64 := by
        have : ¬ slot.val < 64 := by simpa using hs
        omega
      rw [hinv, this, List.take_of_length_le (by omega)]
  · exact ⟨by simp, by simp⟩

/-- A signature that checks out: its algorithm has a digest, a certificate of `certs` has its
identity and signing key digest, and the signature verifies under that certificate's signing key
over the digest. -/
def SignatureValid (certs : Slice dir.authcert.VerifiedAuthCert) (digests : dir.consensus.Digests)
    (sig : dir.consensus.Signature) : Prop :=
  ∃ D, dir.consensus.Digests.get digests sig.algorithm = ok (some D) ∧
    ∃ v ∈ certs.val, v.cert.fingerprint = sig.identity ∧
      v.signing_key_digest = sig.signing_key_digest ∧
      dir.consensus.signature_verifies v D sig.data = ok true

/-- Position `i` of the trusted list may be counted: the first of its identity, with a valid
signature among `sigs`. -/
def Counted (A : Slice (Array Std.U8 20#usize)) (certs : Slice dir.authcert.VerifiedAuthCert)
    (digests : dir.consensus.Digests) (sigs : List dir.consensus.Signature) (i : Nat) : Prop :=
  FirstOf A.val i ∧ ∃ h : i < A.val.length, ∃ sig ∈ sigs, sig.identity = A.val[i] ∧
    SignatureValid certs digests sig

theorem firstOf_of_hit (A : Slice (Array Std.U8 20#usize)) (identity : Array Std.U8 20#usize) (k : Nat)
    (h : FirstHit (fun j => A.val[j]? = some identity) A.length (some k)) :
    FirstOf A.val k ∧ ∃ hk : k < A.val.length, A.val[k] = identity := by
  obtain ⟨hk, hid, hlt⟩ := h
  have hk' : k < A.val.length := hk
  have hAk : A.val[k] = identity := by
    rw [List.getElem?_eq_getElem hk'] at hid; simpa using hid
  refine ⟨⟨hk', fun j hj e => hlt j hj ?_⟩, hk', hAk⟩
  show A.val[j]? = some identity
  rw [List.getElem?_eq_getElem (by omega), e, hAk]

/-- `Counter::count` changes only the slots, and sets only a slot that may be counted. -/
theorem count_ok (c : dir.consensus.Counter) (sig : dir.consensus.Signature)
    (sigs : List dir.consensus.Signature) (hsig : sig ∈ sigs) (c' : dir.consensus.Counter)
    (h : dir.consensus.Counter.count c sig = ok c') :
    c'.authorities = c.authorities ∧ c'.certs = c.certs ∧ c'.digests = c.digests ∧
      c'.signatures = c.signatures ∧ ∀ i, c'.signed.val[i]? = some true →
        c.signed.val[i]? = some true ∨ Counted c.authorities c.certs c.digests sigs i := by
  have same : ∀ c', ok c = ok c' → c'.authorities = c.authorities ∧ c'.certs = c.certs ∧
      c'.digests = c.digests ∧ c'.signatures = c.signatures ∧ ∀ i, c'.signed.val[i]? = some true →
        c.signed.val[i]? = some true ∨ Counted c.authorities c.certs c.digests sigs i := by
    intro c' e
    simp only [ok.injEq] at e; subst e
    exact ⟨rfl, rfl, rfl, rfl, fun i hi => Or.inl hi⟩
  unfold dir.consensus.Counter.count at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hfo := spec_of_eq (authority_index_spec _ _) ho
  cases o with
  | none => exact same c' h
  | some index =>
    simp only at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    rw [is_unsigned_eq] at hb
    split at h
    · obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
      cases o1 with
      | none => exact same c' h
      | some D =>
        simp only at h
        obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
        have hf2 := spec_of_eq (first_hit_spec _ _ _
          (CertAt c.certs sig.identity sig.signing_key_digest) (fun i _ => cert_probe_hit _ i)) ho2
        cases o2 with
        | none => exact same c' h
        | some cert_at =>
          simp only at h
          obtain ⟨o3, ho3, h⟩ := bind_eq_ok h
          rw [slice_get_usize] at ho3
          cases o3 with
          | none => exact same c' h
          | some vac =>
            simp only at h
            obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
            split at h
            · rename_i hb1t
              have hcount : Counted c.authorities c.certs c.digests sigs index.val := by
                obtain ⟨hfirst, hk, hAk⟩ := firstOf_of_hit _ _ _ hfo
                refine ⟨hfirst, hk, sig, hsig, hAk.symm, D, ho1, vac, ?_, ?_⟩
                · simp only [ok.injEq] at ho3
                  exact List.mem_of_getElem? ho3
                · simp only [Option.map_some, FirstHit] at hf2
                  obtain ⟨_, ⟨v, hv, hv1, hv2⟩, _⟩ := hf2
                  simp only [ok.injEq] at ho3
                  rw [ho3] at hv
                  simp only [Option.some.injEq] at hv
                  subst hv
                  exact ⟨hv1, hv2, by rw [hb1, hb1t]⟩
              simp only [lift, bind_ok, core.slice.Slice.get_mut, core.slice.index.Usize.get_mut,
                Array.to_slice_mut] at h
              have key : ∀ x : Option Bool, ∀ i,
                  (Array.from_slice c.signed (c.signed.to_slice.set_opt index x)).val[i]? = some true →
                  c.signed.val[i]? = some true ∨ i = index.val := by
                intro x i hi
                rw [Array.from_slice_val _ _ (by simp [Slice.set_opt_val_eq, List.length_set_opt]),
                  Slice.set_opt_val_eq, Array.val_to_slice] at hi
                exact set_opt_true _ _ _ _ hi
              simp only [Std.uncurry_apply_pair] at h
              cases hget : (c.signed.to_slice)[index]? <;> simp only [hget] at h <;>
              · simp only [ok.injEq] at h; subst h
                refine ⟨rfl, rfl, rfl, rfl, fun i hi => ?_⟩
                rcases key _ i hi with h' | h'
                · exact Or.inl h'
                · subst h'; exact Or.inr hcount
            · exact same c' h
    · exact same c' h

/-- What the signature count keeps while it visits the signatures: the counter's lists, and only
slots that may be counted set. -/
def CountInv (c0 c : dir.consensus.Counter) : Prop :=
  c.authorities = c0.authorities ∧ c.certs = c0.certs ∧ c.digests = c0.digests ∧
    c.signatures = c0.signatures ∧ ∀ i, c.signed.val[i]? = some true →
      Counted c0.authorities c0.certs c0.digests c0.signatures.val i

theorem visit_ok (c0 c : dir.consensus.Counter) (hc : CountInv c0 c) (index : Std.Usize)
    (c' : dir.consensus.Counter)
    (h : dir.consensus.Counter.Insts.Anon_rpc_torDirArgsVisit.visit c index = ok c') :
    CountInv c0 c' := by
  unfold dir.consensus.Counter.Insts.Anon_rpc_torDirArgsVisit.visit at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  rw [slice_get_usize] at ho
  simp only [ok.injEq] at ho
  cases o with
  | none => simp only [ok.injEq] at h; subst h; exact hc
  | some sig =>
    simp only at h
    obtain ⟨ha, hce, hd, hs, hset⟩ := hc
    have hmem : sig ∈ c0.signatures.val := by rw [← hs]; exact List.mem_of_getElem? ho
    obtain ⟨ha', hce', hd', hs', hset'⟩ := count_ok c sig c0.signatures.val hmem c' h
    refine ⟨ha'.trans ha, hce'.trans hce, hd'.trans hd, hs'.trans hs, fun i hi => ?_⟩
    rcases hset' i hi with h1 | h1
    · exact hset i h1
    · rw [ha, hce, hd] at h1; exact h1

theorem visit_all_ok (c0 : dir.consensus.Counter) (len : Std.Usize) (c' : dir.consensus.Counter)
    (h0 : ∀ i, c0.signed.val[i]? = some true →
      Counted c0.authorities c0.certs c0.digests c0.signatures.val i)
    (h : dir.args.visit_all dir.consensus.Counter.Insts.Anon_rpc_torDirArgsVisit c0 len = ok c') :
    CountInv c0 c' := by
  unfold dir.args.visit_all dir.args.visit_all_loop at h
  refine loop_ok (fun (s : dir.consensus.Counter × Std.Usize) => len.val - s.2.val)
    (fun s => CountInv c0 s.1 ∧ s.2.val ≤ len.val) (CountInv c0) _ ?_ (c0, 0#usize)
    ⟨⟨rfl, rfl, rfl, rfl, h0⟩, by simp⟩ c' h
  rintro ⟨v, index⟩ ⟨hinv, hle⟩ r hr
  dsimp only at hinv hle hr
  unfold dir.args.visit_all_loop.body at hr
  by_cases hi : index < len
  · simp only [hi, ite_true] at hr
    obtain ⟨v1, hv1, hr⟩ := bind_eq_ok hr
    obtain ⟨i1, hi1, hr⟩ := bind_eq_ok hr
    have hi1' := spec_of_eq (Usize.add_spec (by scalar_tac)) hi1
    simp only [ok.injEq] at hr; subst hr
    exact ⟨⟨visit_ok c0 v hinv index v1 hv1, by scalar_tac⟩, by scalar_tac⟩
  · simp only [hi, ite_false, ok.injEq] at hr; subst hr; exact hinv

/-- The set positions of a list of flags, as many as it holds `true`. -/
theorem set_positions_length (l : List Bool) :
    ((List.range l.length).filter (fun i => decide (l[i]? = some true))).length = l.count true := by
  induction l with
  | nil => simp
  | cons b t ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    have hf : ((fun i => decide ((b :: t)[i]? = some true)) ∘ Nat.succ) =
        fun i => decide (t[i]? = some true) := by
      funext i; simp
    rw [hf, List.count_cons]
    cases b <;> simp [ih]

/-- `verify_signatures_by` accepts a consensus only when more than half of the trusted
authorities, each counted once, have a valid signature on it (dir-spec §1.3, §3.4.1): it returns
`Ok` only when the digests of the signed text are computed and `Spec.Dir.MajoritySigned` holds for
the trusted list with `SignatureValid` signatures. -/
theorem verify_signatures_by_sound (c : dir.consensus.Consensus)
    (certs : Slice dir.authcert.VerifiedAuthCert) (A : Slice (Array Std.U8 20#usize))
    (h : dir.consensus.Consensus.verify_signatures_by c certs A = ok (.Ok ())) :
    ∃ digests, dir.consensus.Digests.new c = ok digests ∧
      MajoritySigned A.val (fun id => ∃ sig ∈ c.signatures.val, sig.identity = id ∧
        SignatureValid certs digests sig) := by
  unfold dir.consensus.Consensus.verify_signatures_by at h
  simp only [core.slice.Slice.is_empty, bind_ok] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i hne hle
      obtain ⟨digests, hdig, h⟩ := bind_eq_ok h
      obtain ⟨cnt, hcnt, h⟩ := bind_eq_ok h
      have hinv := visit_all_ok _ _ cnt (fun i hi => by
        exfalso; have hm := List.mem_of_getElem? hi; simp [Array.repeat] at hm) hcnt
      obtain ⟨valid, hvalid, h⟩ := bind_eq_ok h
      have hv := spec_of_eq (signed_count_spec _) hvalid
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
      obtain ⟨needed, hneeded, h⟩ := bind_eq_ok h
      have hi3' := spec_of_eq (Usize.div_spec _ (by simp)) hi3
      have hneeded' := spec_of_eq (Usize.add_spec (by scalar_tac)) hneeded
      split at h
      · rename_i hge
        refine ⟨digests, hdig, ?_⟩
        obtain ⟨ha, hce, hd, hs, hset⟩ := hinv
        simp only at ha hce hd hs hset
        refine ⟨(List.range cnt.signed.val.length).filter (fun i => decide (cnt.signed.val[i]? = some true)),
          (List.nodup_range).filter _, ?_, ?_⟩
        · rw [set_positions_length, ← hv, majority_iff]
          have : needed.val ≤ valid.val := hge
          simp only [Slice.len, Usize.ofNat] at hi3'
          scalar_tac
        · intro i hi
          simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
          obtain ⟨hfirst, hlt, sig, hsig, hid, hval⟩ := hset i hi.2
          refine ⟨hfirst, hlt, sig, ?_, hid, hval⟩
          simpa [alloc.vec.Vec.deref] using hsig
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        simp at h

/-- `verify_signatures_by` refuses an empty trusted list, or one longer than
`AUTHORITY_ENTRIES_MAX`, with `UntrustedAuthority`, before it reads a signature. -/
theorem verify_signatures_by_untrusted (c : dir.consensus.Consensus)
    (certs : Slice dir.authcert.VerifiedAuthCert) (A : Slice (Array Std.U8 20#usize))
    (h : A.length = 0 ∨ 64 < A.length) :
    dir.consensus.Consensus.verify_signatures_by c certs A =
      ok (.Err dir.VerifyError.UntrustedAuthority) := by
  unfold dir.consensus.Consensus.verify_signatures_by
  simp only [core.slice.Slice.is_empty, bind_ok]
  rcases h with h | h
  · simp [h]
  · have h1 : ¬ A.length = 0 := by omega
    have h2 : Slice.len A > dir.AUTHORITY_ENTRIES_MAX := by
      simp only [dir.AUTHORITY_ENTRIES_MAX, gt_iff_lt]; scalar_tac
    simp [h1, h2]

/-- `Consensus::verify` accepts a consensus only when more than half of the nine trusted
authorities (`dir::authority::v3idents`), each counted once, have a valid signature over its signed
text (dir-spec §1.3, §3.4.1, §3.8), and it is live at `now` within the tolerances
(client-operation §5.1). -/
theorem verify_sound (c : dir.consensus.Consensus) (certs : Slice dir.authcert.VerifiedAuthCert)
    (now : Std.U64) (h : dir.consensus.Consensus.verify c certs now = ok (.Ok ())) :
    ∃ ids, dir.authority.v3idents = ok ids ∧ ∃ digests, dir.consensus.Digests.new c = ok digests ∧
      MajoritySigned ids.val (fun id => ∃ sig ∈ c.signatures.val, sig.identity = id ∧
        SignatureValid certs digests sig) ∧
      lifetime c.valid_after_s.val c.dist_delay_s.val c.valid_until_s.val now.val = .live := by
  unfold dir.consensus.Consensus.verify dir.consensus.Consensus.verify_signatures at h
  obtain ⟨r, hr0, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  obtain ⟨ids, hids, hr⟩ := bind_eq_ok hr0
  simp only [lift, bind_ok] at hr
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, bind_ok] at h
    simp at h
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    simp only at h
    rw [check_lifetime_spec] at h
    obtain ⟨digests, hd, hm⟩ := verify_signatures_by_sound c certs _ hr
    refine ⟨ids, hids, digests, hd, by simpa [Array.to_slice] using hm, ?_⟩
    revert h
    cases lifetime c.valid_after_s.val c.dist_delay_s.val c.valid_until_s.val now.val <;> simp

/-- The code `algorithm_code` gives a digest algorithm: 1 for sha1, 2 for sha256, else 0. -/
def algCode : dir.consensus.DigestAlgorithm → Nat
  | .Sha1 => 1
  | .Sha256 => 2
  | .Unknown _ => 0

/-- Signature `j` of `sigs` uses the algorithm with code `code`. -/
def HasAlg (sigs : List dir.consensus.Signature) (code : Nat) (j : Nat) : Prop :=
  ∃ s, sigs[j]? = some s ∧ algCode s.algorithm = code

instance (sigs : List dir.consensus.Signature) (code : Nat) : DecidablePred (HasAlg sigs code) :=
  fun j => by
    unfold HasAlg
    cases h : sigs[j]? with
    | none => exact isFalse (by simp)
    | some s =>
      exact if h1 : algCode s.algorithm = code then isTrue ⟨s, rfl, h1⟩
        else isFalse (by simp only [Option.some.injEq]; rintro ⟨w, rfl, h2⟩; exact h1 h2)

theorem algorithm_probe_hit (pr : dir.consensus.AlgorithmProbe) (i : Std.Usize) :
    dir.consensus.AlgorithmProbe.Insts.Anon_rpc_torDirArgsProbe.hit pr i =
      ok (decide (HasAlg pr.signatures.val pr.algorithm.val i.val)) := by
  unfold dir.consensus.AlgorithmProbe.Insts.Anon_rpc_torDirArgsProbe.hit
  simp only [slice_get_usize, bind_ok]
  cases h : pr.signatures.val[i.val]? with
  | none => simp [HasAlg, h]
  | some sg =>
    simp only [bind_ok]
    cases ha : sg.algorithm <;>
    · simp only [dir.consensus.algorithm_code, bind_ok, HasAlg, h, Option.some.injEq,
        exists_eq_left', ha, algCode]
      congr 1
      simp only [decide_eq_decide]
      constructor
      · intro e; rw [← e]; rfl
      · intro e; exact UScalar.eq_of_val_eq (by simpa using e.symm)

theorem as_bytes_bind {β : Type} (s : Str) (f : Slice Std.U8 → Result β) :
    Std.bind (_root_.core.str.Str.as_bytes s) f = f s := by
  simp only [_root_.core.str.Str.as_bytes]; exact bind_ok _ _

theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref, Slice.from_val]

/-- `signed_tail` finds the first signature with the algorithm's code. -/
theorem signed_tail_spec (c : dir.consensus.Consensus) (code : Std.U8) :
    dir.consensus.signed_tail c code ⦃ o =>
      FirstHit (HasAlg c.signatures.val code.val) c.signatures.val.length (o.map (·.val)) ⦄ := by
  unfold dir.consensus.signed_tail
  have := first_hit_spec dir.consensus.AlgorithmProbe.Insts.Anon_rpc_torDirArgsProbe
    { signatures := alloc.vec.Vec.deref c.signatures, algorithm := code }
    (alloc.vec.Vec.len c.signatures) (HasAlg c.signatures.val code.val)
    (fun i _ => by
      have := algorithm_probe_hit
        { signatures := alloc.vec.Vec.deref c.signatures, algorithm := code } i
      rw [deref_val] at this; exact this)
  simpa [deref_val] using this

/-- Rust bytes as a FIPS 180-4 / RFC 8017 octet string (`RsaVerify.oct`). -/
abbrev octs (l : List Std.U8) : ByteArray := Sha2Hmac.Model.bytes (l.map Sha2Hmac.w8)

theorem sha1_w8 : Sha1.w8 = Sha2Hmac.w8 := by funext x; rfl

/-- The text signature `s` covers: the consensus's signed text followed by the signature's
`directory-signature` keyword and separator (dir-spec §3.4.1). -/
def signedText (c : dir.consensus.Consensus) (s : dir.consensus.Signature) : List Std.U8 :=
  c.signed.val ++ s.keyword_and_separator.val

/-- `sha1_of` is the SHA-1 (FIPS 180-4, through sha1's `finalize_spec`) of the text signature `at`
covers. -/
theorem sha1_of_spec (c : dir.consensus.Consensus) (k : Std.Usize) :
    dir.consensus.sha1_of c k ⦃ o => ∀ D, o = some D → ∃ s, c.signatures.val[k.val]? = some s ∧
      octs D.val = Sha1.Spec.Bytes.sha1 (octs (signedText c s)) ⦄ := by
  unfold dir.consensus.sha1_of
  simp only [slice_get_usize, bind_ok, deref_val]
  cases hs : c.signatures.val[k.val]? with
  | none => simp [WP.spec_ok]
  | some s =>
    simp only
    apply WP.spec_bind Sha1.new_spec
    intro h0 hA0
    rw [as_bytes_bind]
    apply WP.spec_bind (Sha1.update_spec [] h0 _ hA0)
    intro h1 hA1
    rw [as_bytes_bind]
    apply WP.spec_bind (Sha1.update_spec _ h1 _ hA1)
    intro h2 hA2
    apply WP.spec_bind (Sha1.finalize_spec _ h2 hA2)
    intro out hout
    simp only [WP.spec_ok, Option.some.injEq]
    rintro D rfl
    refine ⟨s, rfl, ?_⟩
    simp only [octs, signedText, ← sha1_w8]
    rw [hout, Sha1.SpecBytes.sha1_eq, List.nil_append]

/-- `sha256_of` is the SHA-256 (FIPS 180-4, through sha2-hmac's streaming `Sha256` specs) of the
text signature `at` covers, for a text shorter than `2^64` bytes (the hasher counts the length in
64 bits). -/
theorem sha256_of_ok (c : dir.consensus.Consensus) (k : Std.Usize) (o : Option (Array Std.U8 32#usize))
    (ho : dir.consensus.sha256_of c k = ok o) :
    ∀ D, o = some D → ∃ s, c.signatures.val[k.val]? = some s ∧
      ((signedText c s).length < 2 ^ 64 →
        octs D.val = Sha2.Spec.Bytes.sha256 (octs (signedText c s))) := by
  intro D hD
  subst hD
  unfold dir.consensus.sha256_of at ho
  obtain ⟨g, hg, ho⟩ := bind_eq_ok ho
  rw [slice_get_usize] at hg
  simp only [ok.injEq, deref_val] at hg
  cases g with
  | none => simp at ho
  | some s =>
    obtain ⟨h0, hh0, ho⟩ := bind_eq_ok ho
    rw [as_bytes_bind] at ho
    obtain ⟨h1, hh1, ho⟩ := bind_eq_ok ho
    rw [as_bytes_bind] at ho
    obtain ⟨h2, hh2, ho⟩ := bind_eq_ok ho
    obtain ⟨a, ha, ho⟩ := bind_eq_ok ho
    simp only [ok.injEq, Option.some.injEq] at ho
    subst ho
    refine ⟨s, hg, fun hb => ?_⟩
    simp only [signedText, List.length_append] at hb
    have l1 : c.signed.length = c.signed.val.length := rfl
    have l2 : s.keyword_and_separator.length = s.keyword_and_separator.val.length := rfl
    have A0 := spec_of_eq Sha2Hmac.C256.sha256_new_spec hh0
    have A1 := spec_of_eq (Sha2Hmac.C256.sha256_update_spec _ [] h0 c.signed A0
      (by simp only [List.length_nil]; omega)) hh1
    have A2 := spec_of_eq (Sha2Hmac.C256.sha256_update_spec _ _ h1 s.keyword_and_separator A1
      (by simp only [List.nil_append]; omega)) hh2
    have := spec_of_eq (Sha2Hmac.C256.sha256_finalize_spec _ h2 A2
      (by simp only [List.nil_append, List.length_append]; omega)) ha
    simpa [octs, signedText] using this

/-- The digests `Digests::new` computes are FIPS 180-4's: the SHA-1 digest is of the text the
first sha1 signature covers, and the SHA-256 digest of the text the first sha256 signature covers
(when shorter than `2^64` bytes). -/
theorem digests_new_ok (c : dir.consensus.Consensus) (d : dir.consensus.Digests)
    (h : dir.consensus.Digests.new c = ok d) :
    (∀ D, d.sha1 = some D → ∃ k, FirstHit (HasAlg c.signatures.val 1) c.signatures.val.length
        (some k) ∧ ∃ s, c.signatures.val[k]? = some s ∧
        octs D.val = Sha1.Spec.Bytes.sha1 (octs (signedText c s))) ∧
    (∀ D, d.sha256 = some D → ∃ k, FirstHit (HasAlg c.signatures.val 2) c.signatures.val.length
        (some k) ∧ ∃ s, c.signatures.val[k]? = some s ∧
        ((signedText c s).length < 2 ^ 64 →
          octs D.val = Sha2.Spec.Bytes.sha256 (octs (signedText c s)))) := by
  have s256 := sha256_of_ok c
  have s1 : ∀ (k : Std.Usize) o, dir.consensus.sha1_of c k = ok o → ∀ D, o = some D →
      ∃ s, c.signatures.val[k.val]? = some s ∧
        octs D.val = Sha1.Spec.Bytes.sha1 (octs (signedText c s)) :=
    fun k o ho => spec_of_eq (sha1_of_spec c k) ho
  unfold dir.consensus.Digests.new at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have ft1 := spec_of_eq (signed_tail_spec c 1#u8) ho
  cases o with
  | none =>
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    have ft2 := spec_of_eq (signed_tail_spec c 2#u8) ho1
    cases o1 with
    | none =>
      simp only [ok.injEq] at h; subst h
      exact ⟨by simp, by simp⟩
    | some k2 =>
      obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
      simp only [ok.injEq] at h; subst h
      refine ⟨by simp, fun D hD => ?_⟩
      exact ⟨k2.val, ft2, s256 k2 o2 ho2 D hD⟩
  | some k1 =>
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
    have ft2 := spec_of_eq (signed_tail_spec c 2#u8) ho2
    refine ?_
    cases o2 with
    | none =>
      simp only [ok.injEq] at h; subst h
      exact ⟨fun D hD => ⟨k1.val, ft1, s1 k1 o1 ho1 D hD⟩, by simp⟩
    | some k2 =>
      obtain ⟨o3, ho3, h⟩ := bind_eq_ok h
      simp only [ok.injEq] at h; subst h
      exact ⟨fun D hD => ⟨k1.val, ft1, s1 k1 o1 ho1 D hD⟩,
        fun D hD => ⟨k2.val, ft2, s256 k2 o3 ho3 D hD⟩⟩

/-- An RSA check that passes is RFC 8017's RSASSA-PKCS1-V1_5-VERIFY with the unprefixed encoding
(dir-spec netdoc §1.3: PKCS#1 v1.5 padding with no algorithm identifier) accepting the signature
over the data, under the key of the modulus and the exponent 65537 (rsa-verify's
`verify_pkcs1v15_unprefixed_correct`). -/
theorem rsa_verify_true (key : dir.der.RsaPublicKey) (data sig : Slice Std.U8)
    (hdata : data.length + 11 ≤ Usize.max)
    (h : dir.der.RsaPublicKey.verify key data sig = ok true) :
    ∃ m, dir.der.RsaPublicKey.modulus key = ok m ∧
      Rsa.Spec.rsassaPkcs1v15VerifyUnprefixed (RsaVerify.octKey m (Array.to_slice dir.der.EXPONENT))
        (RsaVerify.oct data.val) (RsaVerify.oct sig.val) = .ok () := by
  unfold dir.der.RsaPublicKey.verify at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  have hk := spec_of_eq (RsaVerify.verify_pkcs1v15_unprefixed_correct m _) hr
  cases r with
  | Err _ => simp at h
  | Ok pk =>
    simp only at h hk
    obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
    have hv := spec_of_eq (hk data sig hdata) hr1
    cases r1 with
    | Err _ => simp [core.result.Result.is_ok] at h
    | Ok u =>
      refine ⟨m, hm, ?_⟩
      split at hv
      · simp at hv
      · cases u
        simp only [RsaVerify.resultOf, Option.some.injEq] at hv
        exact hv.symm

/-- `object_bytes` writes into `out` in place: what it returns is as long as `out`. -/
theorem object_bytes_len (data : Str) (out : Slice Std.U8) (o : Option Std.Usize)
    (s1 : Slice Std.U8) (h : dir.args.object_bytes data out = ok (o, s1)) :
    s1.val.length = out.val.length := by
  unfold dir.args.object_bytes at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨cf, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨copied, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨o1, back⟩, hgm, h⟩ := bind_eq_ok h
    obtain ⟨out1, hout1, h⟩ := bind_eq_ok h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice,
      core.slice.index.SliceIndexRangeToUsizeSlice.get_mut] at hgm
    split at hgm
    · simp only [ok.injEq, Prod.mk.injEq] at hgm
      obtain ⟨rfl, rfl⟩ := hgm
      simp only at hout1
      obtain ⟨o2, -, hout1⟩ := bind_eq_ok hout1
      split at hout1
      · simp only [ok.injEq] at hout1; subst hout1
        split <;> simp [List.length_setSlice!]
      · obtain ⟨sl, hsl, hout1⟩ := bind_eq_ok hout1
        simp only [ok.injEq] at hout1; subst hout1
        split <;> simp [List.length_setSlice!]
    · simp only [ok.injEq, Prod.mk.injEq] at hgm
      obtain ⟨rfl, rfl⟩ := hgm
      split at hout1 <;> (try obtain ⟨_, _, hout1⟩ := bind_eq_ok hout1) <;>
        (try split at hout1) <;> (try obtain ⟨_, _, hout1⟩ := bind_eq_ok hout1) <;>
        simp only [ok.injEq] at hout1 <;> rw [← hout1]
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    simp only [ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]

/-- A signature that verifies is the decoded signature object, checked under the certificate's
signing key over the digest. -/
theorem signature_verifies_true (v : dir.authcert.VerifiedAuthCert) (D : Slice Std.U8) (data : Str)
    (h : dir.consensus.signature_verifies v D data = ok true) :
    ∃ len s1, dir.args.object_bytes data (Array.to_slice (Array.repeat 512#usize 0#u8)) =
        ok (some len, s1) ∧ ∃ sg : Slice Std.U8, sg.val = s1.val.take len.val ∧
      dir.der.RsaPublicKey.verify v.cert.signing_key D sg = ok true := by
  unfold dir.consensus.signature_verifies at h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  obtain ⟨p2, hp2, h⟩ := bind_eq_ok h
  simp only [lift, Array.to_slice_mut, ok.injEq] at hp
  subst hp
  obtain ⟨o, s1⟩ := p2
  cases o with
  | none => simp at h
  | some len =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
      simp only [lift, ok.injEq] at hs3
      subst hs3
      obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
      cases o1 with
      | none => simp at h
      | some sg =>
        simp only [dir.authcert.VerifiedAuthCert.signing_key_verifies] at h
        have hsg : sg.val = s1.val.take len.val := by
          have hp2' : dir.args.object_bytes data (Array.to_slice (Array.repeat 512#usize 0#u8)) =
              ok (some len, s1) := by simpa [lift, Array.to_slice_mut] using hp2
          generalize Array.repeat 512#usize 0#u8 = A at hp2' ho1
          have hl := object_bytes_len _ _ _ _ hp2'
          have hl' : s1.val.length = (512#usize).val := by
            rw [hl]; simp only [Array.to_slice, Slice.from_val]; exact A.property
          simp only [core.slice.Slice.get,
            core.slice.index.SliceIndexRangeToUsizeSlice.get] at ho1
          split at ho1
          · simp only [ok.injEq, Option.some.injEq] at ho1
            rw [← ho1]
            simp [Array.to_slice, Array.from_slice_val _ _ hl', List.slice]
          · simp at ho1
        exact ⟨len, s1, by simpa [lift, Array.to_slice_mut] using hp2, sg, hsg, h⟩

/-- Signature `sig` of consensus `c` is correct under `certs`: a certificate there has the
signature's identity and signing-key digest, and RSASSA-PKCS1-V1_5-VERIFY with the unprefixed
encoding (dir-spec netdoc §1.3) accepts a signature under that certificate's signing key over the
digest `D`; `D` is the SHA-1 or SHA-256 (per the signature's algorithm) of the text covered by the
first signature using that algorithm (§3.4.1), the SHA-256 one for a text shorter than `2^64`
bytes. -/
def SignatureCorrect (c : dir.consensus.Consensus) (certs : Slice dir.authcert.VerifiedAuthCert)
    (sig : dir.consensus.Signature) : Prop :=
  ∃ D : List Std.U8, ∃ k s, FirstHit (HasAlg c.signatures.val (algCode sig.algorithm))
      c.signatures.val.length (some k) ∧ c.signatures.val[k]? = some s ∧
    ((sig.algorithm = .Sha1 ∧ octs D = Sha1.Spec.Bytes.sha1 (octs (signedText c s))) ∨
      (sig.algorithm = .Sha256 ∧ ((signedText c s).length < 2 ^ 64 →
        octs D = Sha2.Spec.Bytes.sha256 (octs (signedText c s))))) ∧
    ∃ v ∈ certs.val, v.cert.fingerprint = sig.identity ∧
      v.signing_key_digest = sig.signing_key_digest ∧
      ∃ m, dir.der.RsaPublicKey.modulus v.cert.signing_key = ok m ∧
      ∃ len s1, dir.args.object_bytes sig.data (Array.to_slice (Array.repeat 512#usize 0#u8)) =
        ok (some len, s1) ∧ ∃ sg : Slice Std.U8, sg.val = s1.val.take len.val ∧
        Rsa.Spec.rsassaPkcs1v15VerifyUnprefixed
          (RsaVerify.octKey m (Array.to_slice dir.der.EXPONENT)) (RsaVerify.oct D)
          (RsaVerify.oct sg.val) = .ok ()

theorem small_digest (n : Nat) (h : n ≤ 32) : n + 11 ≤ Usize.max := by
  have : Usize.max ≥ 2 ^ 32 - 1 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h]
  omega

/-- A signature `SignatureValid` under the digests `Digests::new` computes is correct. -/
theorem signature_valid_correct (c : dir.consensus.Consensus)
    (certs : Slice dir.authcert.VerifiedAuthCert) (d : dir.consensus.Digests)
    (hd : dir.consensus.Digests.new c = ok d) (sig : dir.consensus.Signature)
    (hv : SignatureValid certs d sig) : SignatureCorrect c certs sig := by
  obtain ⟨Ds, hget, v, hvm, hfp, hsk, hver⟩ := hv
  obtain ⟨len, s1, hob, sg, hsg, hrsa⟩ := signature_verifies_true v Ds sig.data hver
  obtain ⟨h1, h2⟩ := digests_new_ok c d hd
  unfold dir.consensus.Digests.get at hget
  cases halg : sig.algorithm with
  | Unknown _ => rw [halg] at hget; simp at hget
  | Sha1 =>
    rw [halg] at hget
    cases hs : d.sha1 with
    | none => rw [hs] at hget; simp at hget
    | some D =>
      rw [hs] at hget
      simp only [lift, bind_ok, ok.injEq, Option.some.injEq] at hget
      subst hget
      obtain ⟨k, hk, s, hs', hD⟩ := h1 D hs
      obtain ⟨m, hm, hr⟩ := rsa_verify_true _ _ _
        (small_digest _ (by simp [Array.to_slice])) hrsa
      exact ⟨D.val, k, s, by rw [halg]; exact hk, hs', Or.inl ⟨halg, hD⟩, v, hvm, hfp, hsk, m, hm, len, s1, hob,
        sg, hsg, by simpa [Array.to_slice] using hr⟩
  | Sha256 =>
    rw [halg] at hget
    cases hs : d.sha256 with
    | none => rw [hs] at hget; simp at hget
    | some D =>
      rw [hs] at hget
      simp only [lift, bind_ok, ok.injEq, Option.some.injEq] at hget
      subst hget
      obtain ⟨k, hk, s, hs', hD⟩ := h2 D hs
      obtain ⟨m, hm, hr⟩ := rsa_verify_true _ _ _
        (small_digest _ (by simp [Array.to_slice])) hrsa
      exact ⟨D.val, k, s, by rw [halg]; exact hk, hs', Or.inr ⟨halg, hD⟩, v, hvm, hfp, hsk, m, hm, len, s1, hob,
        sg, hsg, by simpa [Array.to_slice] using hr⟩

theorem majoritySigned_mono {α : Type} (A : List α) (P Q : α → Prop) (h : ∀ a, P a → Q a)
    (hp : MajoritySigned A P) : MajoritySigned A Q := by
  obtain ⟨S, hn, hm, hS⟩ := hp
  exact ⟨S, hn, hm, fun i hi => by
    obtain ⟨hf, hl, hpi⟩ := hS i hi
    exact ⟨hf, hl, h _ hpi⟩⟩

/-- `Consensus::verify` accepts a consensus only when more than half of the nine trusted
authorities, each counted once, have a correct signature on it: RSASSA-PKCS1-v1_5 (unprefixed)
under a certificate's signing key over the SHA-1 or SHA-256 of the signed text (dir-spec §1.3,
§3.4.1, §3.8), and it is live at `now` within the tolerances (client-operation §5.1). -/
theorem verify_correct (c : dir.consensus.Consensus) (certs : Slice dir.authcert.VerifiedAuthCert)
    (now : Std.U64) (h : dir.consensus.Consensus.verify c certs now = ok (.Ok ())) :
    ∃ ids, dir.authority.v3idents = ok ids ∧
      MajoritySigned ids.val (fun id => ∃ sig ∈ c.signatures.val, sig.identity = id ∧
        SignatureCorrect c certs sig) ∧
      lifetime c.valid_after_s.val c.dist_delay_s.val c.valid_until_s.val now.val = .live := by
  obtain ⟨ids, hids, d, hd, hm, hl⟩ := verify_sound c certs now h
  refine ⟨ids, hids, majoritySigned_mono _ _ _ (fun id ⟨sig, hs, hid, hv⟩ =>
    ⟨sig, hs, hid, signature_valid_correct c certs d hd sig hv⟩) hm, hl⟩

/-! ## Authority key certificates -/

/-- An RSA identity digest. (Naming the type keeps `∈` over a list of them elaborating.) -/
abbrev Id20 := Array Std.U8 20#usize

/-- `is_trusted` says whether the fingerprint is in the list. -/
theorem is_trusted_spec (A : Slice Id20) (fp : Id20) :
    dir.authcert.is_trusted A fp ⦃ b => (b = true ↔ fp ∈ A.val) ⦄ := by
  unfold dir.authcert.is_trusted dir.authcert.is_trusted_loop
  apply loop.spec_decr_nat
    (fun (s : Bool × Std.Usize) => A.length + 1 - s.2.val - (if s.1 then 1 else 0))
    (fun s => s.2.val ≤ A.length ∧ (s.1 = true → fp ∈ A.val) ∧
      (s.1 = false → ∀ j, j < s.2.val → ∀ hj : j < A.val.length, A.val[j] ≠ fp))
  · rintro ⟨found, index⟩ ⟨hle, hT, hF⟩
    dsimp only at hle hT hF ⊢
    unfold dir.authcert.is_trusted_loop.body
    cases found with
    | true =>
      simp only [ite_true, WP.spec_ok]
      simp [hT rfl]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      by_cases hi : index < Slice.len A
      · have hiv : index.val < A.length := by simpa using hi
        have hget : A.val[index.val]? = some (A.val[index.val]'hiv) := by simp
        simp only [hi, ite_true, slice_get_usize, bind_ok]
        rw [hget]
        simp only [bind_ok, array_u8_eq']
        step as ⟨i1, hi1⟩
        have hLL : A.length = A.val.length := by first | rfl | simp
        by_cases he : A.val[index.val]'hiv = fp
        · have hd : decide (A.val[index.val]'hiv = fp) = true := by simp [he]
          rw [hd]
          refine ⟨by omega, ?_, ?_, ?_⟩
          · first | exact (he ▸ List.getElem_mem hiv) | exact fun _ => he ▸ List.getElem_mem hiv
          · first | trivial | exact fun h => by simp at h
          · simp <;> omega
        · have hd : decide (A.val[index.val]'hiv = fp) = false := by simp [he]
          rw [hd]
          refine ⟨by omega, ?_, ?_, ?_⟩
          · first | trivial | exact fun h => by simp at h
          · intro _ j hj hjl
            by_cases hj' : j < index.val
            · exact hF rfl j hj' hjl
            · have : j = index.val := by omega
              subst this; exact he
          · simp <;> omega
      · simp only [hi, ite_false, WP.spec_ok]
        have hfull : index.val = A.val.length := by
          have : ¬ index.val < A.val.length := by simpa using hi
          have : index.val ≤ A.val.length := hle
          omega
        refine ⟨fun h => by simp at h, fun hm => ?_⟩
        obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hm
        exact (hF rfl j (by omega) hj hjv).elim
  · exact ⟨by simp, fun h => by simp at h, fun _ j hj => by simp at hj⟩

theorem now_clamp (now : Std.U64) (r : core.result.Result Std.I64 core.num.error.TryFromIntError)
    (hr : I64.Insts.CoreConvertTryFromU64TryFromIntError.try_from now = ok r) :
    (match r with | .Ok n => n | .Err _ => core.num.I64.MAX).val = min (now.val : Int) i64Max := by
  simp only [I64.Insts.CoreConvertTryFromU64TryFromIntError.try_from] at hr
  split at hr
  · rename_i hnow
    simp only [ok.injEq] at hr; subst hr
    show (UScalar.hcast .I64 now).val = _
    rw [hcast_val now (by simpa [i64Max, I64.max, I64.numBits] using hnow)]
    simp [i64Max, I64.max, I64.numBits] at hnow ⊢; omega
  · rename_i hnow
    simp only [ok.injEq] at hr; subst hr
    have : (core.num.I64.MAX).val = i64Max := by rfl
    show (core.num.I64.MAX).val = _
    rw [this]
    simp [i64Max, I64.max, I64.numBits] at hnow ⊢; omega

/-- `verify_trusted` accepts a certificate only when its fingerprint is the SHA-1 of the identity
key's DER, the cross-certificate verifies under the signing key over the fingerprint, the
certification verifies under the identity key over the signed digest, and it is within its
validity window; the result is the certificate with the SHA-1 of its signing key's DER
(creating-key-certificates.md, items `fingerprint`, `dir-key-crosscert`, `dir-key-certification`,
`dir-key-published`, `dir-key-expires`). -/
theorem verify_trusted_sound (c : dir.authcert.AuthCert) (now : Std.U64)
    (v : dir.authcert.VerifiedAuthCert)
    (h : dir.authcert.AuthCert.verify_trusted c now = ok (.Ok v)) :
    v.cert = c ∧
    dir.der.RsaPublicKey.identity c.identity_key = ok c.fingerprint ∧
    dir.authcert.object_verifies c.signing_key (Array.to_slice c.fingerprint) c.crosscert = ok true ∧
    dir.authcert.object_verifies c.identity_key (Array.to_slice c.signed_digest) c.certification =
      ok true ∧
    certLifetime c.published_s.val c.expires_s.val now.val = .live ∧
    dir.der.RsaPublicKey.identity c.signing_key = ok v.signing_key_digest := by
  unfold dir.authcert.AuthCert.verify_trusted at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  simp only [core.array.equality.PartialEqArray.ne, array_u8_eq', bind_tc_ok, ok.injEq] at hb
  subst hb
  by_cases hfa : a = c.fingerprint
  · subst hfa
    simp only [decide_true, Bool.not_true, Bool.false_eq_true, ite_false, lift, bind_ok] at h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    cases b1 with
    | false => simp at h
    | true =>
      simp only [ite_true, bind_ok] at h
      obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
      cases b2 with
      | false => simp at h
      | true =>
        simp only [ite_true] at h
        obtain ⟨r, hr, h⟩ := bind_eq_ok h
        obtain ⟨t, ht, h⟩ := bind_eq_ok h
        have htv : t.val = min (now.val : Int) i64Max := by
          have := now_clamp now r hr
          cases r with
          | Ok n => simp only [ok.injEq] at ht; subst ht; exact this
          | Err e => simp only [ok.injEq] at ht; subst ht; exact this
        simp only [dir.PRE_VALID_TOLERANCE_S, dir.POST_VALID_TOLERANCE_S] at h
        have hmul : (3#i64 * 86400#i64 : Result Std.I64) = ok 259200#i64 := by rfl
        simp only [hmul, bind_ok] at h
        have hs := sat_sub_val c.published_s 86400#i64
        have he := sat_add_val c.expires_s 259200#i64
        generalize core.num.I64.saturating_sub c.published_s 86400#i64 = s at hs h
        generalize core.num.I64.saturating_add c.expires_s 259200#i64 = e at he h
        by_cases h1 : t < s
        · simp [h1] at h
        · simp only [h1, ite_false] at h
          by_cases h2 : t > e
          · simp [h2] at h
          · simp only [h2, ite_false] at h
            obtain ⟨skd, hskd, h⟩ := bind_eq_ok h
            simp only [ok.injEq, core.result.Result.Ok.injEq] at h
            subst h
            refine ⟨rfl, ha, hb1, hb2, ?_, hskd⟩
            have h1' : ¬ t.val < s.val := h1
            have h2' : ¬ e.val < t.val := h2
            unfold certLifetime
            have e1 : (s.val : Int) = clampI64 (c.published_s.val - preTolerance) := by
              rw [hs]; rfl
            have e2 : (e.val : Int) = clampI64 (c.expires_s.val + postTolerance) := by
              rw [he]; rfl
            simp only [← htv, ← e1, ← e2, h1', h2', ite_false]
  · simp only [hfa, decide_false, Bool.not_false, ite_true] at h
    simp at h

/-- `verify_by` refuses a certificate whose fingerprint is not in the trusted list with
`UntrustedAuthority`. -/
theorem verify_by_untrusted (c : dir.authcert.AuthCert) (now : Std.U64)
    (A : Slice Id20) (hm : c.fingerprint ∉ A.val) :
    dir.authcert.AuthCert.verify_by c now A = ok (.Err dir.VerifyError.UntrustedAuthority) := by
  unfold dir.authcert.AuthCert.verify_by
  obtain ⟨b, hb, hbv⟩ := spec_ok_exists (is_trusted_spec A c.fingerprint)
  rw [hb, bind_ok]
  cases b with
  | true => exact (hm (hbv.mp rfl)).elim
  | false => rfl

/-- `verify_by` checks a certificate whose fingerprint is in the trusted list with
`verify_trusted`. -/
theorem verify_by_trusted (c : dir.authcert.AuthCert) (now : Std.U64)
    (A : Slice Id20) (hm : c.fingerprint ∈ A.val) :
    dir.authcert.AuthCert.verify_by c now A = dir.authcert.AuthCert.verify_trusted c now := by
  unfold dir.authcert.AuthCert.verify_by
  obtain ⟨b, hb, hbv⟩ := spec_ok_exists (is_trusted_spec A c.fingerprint)
  rw [hb, bind_ok, hbv.mpr hm]
  rfl

/-- `AuthCert::verify` accepts a certificate only from one of the nine trusted authorities, with
the checks of `verify_trusted_sound`. -/
theorem authcert_verify_sound (c : dir.authcert.AuthCert) (now : Std.U64)
    (v : dir.authcert.VerifiedAuthCert)
    (h : dir.authcert.AuthCert.verify c now = ok (.Ok v)) :
    ∃ ids, dir.authority.v3idents = ok ids ∧ c.fingerprint ∈ ids.val ∧
    v.cert = c ∧
    dir.der.RsaPublicKey.identity c.identity_key = ok c.fingerprint ∧
    dir.authcert.object_verifies c.signing_key (Array.to_slice c.fingerprint) c.crosscert = ok true ∧
    dir.authcert.object_verifies c.identity_key (Array.to_slice c.signed_digest) c.certification =
      ok true ∧
    certLifetime c.published_s.val c.expires_s.val now.val = .live ∧
    dir.der.RsaPublicKey.identity c.signing_key = ok v.signing_key_digest := by
  unfold dir.authcert.AuthCert.verify at h
  obtain ⟨ids, hids, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at h
  by_cases hm : c.fingerprint ∈ (Array.to_slice ids).val
  · rw [verify_by_trusted _ _ _ hm] at h
    exact ⟨ids, hids, by simpa [Array.to_slice] using hm, verify_trusted_sound c now v h⟩
  · rw [verify_by_untrusted _ _ _ hm] at h
    simp at h

/-- An RSA identity is the SHA-1 (FIPS 180-4, through sha1's `sha1_spec`) of the key's DER
encoding (dir-spec creating-key-certificates, item `fingerprint`). -/
theorem identity_ok (key : dir.der.RsaPublicKey) (d : Array Std.U8 20#usize)
    (h : dir.der.RsaPublicKey.identity key = ok d) :
    ∃ der, dir.der.RsaPublicKey.impl.der key = ok der ∧
      octs d.val = Sha1.Spec.Bytes.sha1 (octs der.val) := by
  unfold dir.der.RsaPublicKey.identity at h
  obtain ⟨der, hder, h⟩ := bind_eq_ok h
  have := spec_of_eq (Sha1.sha1_spec der) h
  exact ⟨der, hder, by simpa [octs, ← sha1_w8] using this⟩

/-- An object that verifies is a decoded signature object accepted by RSASSA-PKCS1-V1_5-VERIFY
(unprefixed) under the key over the data: the signature is the first `len` octets `object_bytes`
decoded from the object. -/
theorem object_verifies_true (key : dir.der.RsaPublicKey) (data : Slice Std.U8) (obj : Str)
    (hdata : data.length + 11 ≤ Usize.max)
    (h : dir.authcert.object_verifies key data obj = ok true) :
    ∃ len s1, dir.args.object_bytes obj (Array.to_slice (Array.repeat 512#usize 0#u8)) =
        ok (some len, s1) ∧ ∃ sg : Slice Std.U8, sg.val = s1.val.take len.val ∧
      ∃ m, dir.der.RsaPublicKey.modulus key = ok m ∧
      Rsa.Spec.rsassaPkcs1v15VerifyUnprefixed (RsaVerify.octKey m (Array.to_slice dir.der.EXPONENT))
        (RsaVerify.oct data.val) (RsaVerify.oct sg.val) = .ok () := by
  unfold dir.authcert.object_verifies at h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  simp only [lift, Array.to_slice_mut, ok.injEq] at hp
  subst hp
  obtain ⟨p2, hp2, h⟩ := bind_eq_ok h
  obtain ⟨o, s1⟩ := p2
  cases o with
  | none => simp at h
  | some len =>
    simp only [lift, bind_ok] at h
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    cases o1 with
    | none => simp at h
    | some sg =>
      obtain ⟨m, hm, hr⟩ := rsa_verify_true key data sg hdata h
      have hsg : sg.val = s1.val.take len.val := by
        have hp2' : dir.args.object_bytes obj (Array.to_slice (Array.repeat 512#usize 0#u8)) =
            ok (some len, s1) := by simpa [lift, Array.to_slice_mut] using hp2
        generalize Array.repeat 512#usize 0#u8 = A at hp2' ho1
        have hl := object_bytes_len _ _ _ _ hp2'
        have hl' : s1.val.length = (512#usize).val := by rw [hl]; simp only [Array.to_slice, Slice.from_val]; exact A.property
        simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get] at ho1
        split at ho1
        · simp only [ok.injEq, Option.some.injEq] at ho1
          rw [← ho1]
          simp [Array.to_slice, Array.from_slice_val _ _ hl', List.slice]
        · simp at ho1
      exact ⟨len, s1, by simpa [lift, Array.to_slice_mut] using hp2, sg, hsg, m, hm, hr⟩

/-- `AuthCert::verify` accepts a certificate only from one of the nine trusted authorities whose
fingerprint is the SHA-1 of its identity key's DER encoding (item `fingerprint`), whose
cross-certificate is a signature by the signing key over that fingerprint (`dir-key-crosscert`),
whose certification is a signature by the identity key over the certificate's signed digest
(`dir-key-certification`), both RSASSA-PKCS1-v1_5 with the unprefixed encoding (netdoc §1.3), and
that is live at `now` within the tolerances (`dir-key-published`, `dir-key-expires`); the
verified certificate carries the SHA-1 of the signing key's DER encoding. -/
theorem authcert_verify_correct (c : dir.authcert.AuthCert) (now : Std.U64)
    (v : dir.authcert.VerifiedAuthCert)
    (h : dir.authcert.AuthCert.verify c now = ok (.Ok v)) :
    ∃ ids, dir.authority.v3idents = ok ids ∧ c.fingerprint ∈ ids.val ∧ v.cert = c ∧
    (∃ der, dir.der.RsaPublicKey.impl.der c.identity_key = ok der ∧
      octs c.fingerprint.val = Sha1.Spec.Bytes.sha1 (octs der.val)) ∧
    (∃ len s1, dir.args.object_bytes c.crosscert (Array.to_slice (Array.repeat 512#usize 0#u8)) =
        ok (some len, s1) ∧ ∃ sg : Slice Std.U8, sg.val = s1.val.take len.val ∧
      ∃ m, dir.der.RsaPublicKey.modulus c.signing_key = ok m ∧
      Rsa.Spec.rsassaPkcs1v15VerifyUnprefixed
        (RsaVerify.octKey m (Array.to_slice dir.der.EXPONENT))
        (RsaVerify.oct c.fingerprint.val) (RsaVerify.oct sg.val) = .ok ()) ∧
    (∃ len s1, dir.args.object_bytes c.certification
        (Array.to_slice (Array.repeat 512#usize 0#u8)) = ok (some len, s1) ∧
      ∃ sg : Slice Std.U8, sg.val = s1.val.take len.val ∧
      ∃ m, dir.der.RsaPublicKey.modulus c.identity_key = ok m ∧
      Rsa.Spec.rsassaPkcs1v15VerifyUnprefixed
        (RsaVerify.octKey m (Array.to_slice dir.der.EXPONENT))
        (RsaVerify.oct c.signed_digest.val) (RsaVerify.oct sg.val) = .ok ()) ∧
    certLifetime c.published_s.val c.expires_s.val now.val = .live ∧
    (∃ der, dir.der.RsaPublicKey.impl.der c.signing_key = ok der ∧
      octs v.signing_key_digest.val = Sha1.Spec.Bytes.sha1 (octs der.val)) := by
  obtain ⟨ids, hids, hm, hc, hid, hx, hcert, hl, hsk⟩ := authcert_verify_sound c now v h
  obtain ⟨l1, t1, ho1, sg1, hs1, m1, hm1, hr1⟩ :=
    object_verifies_true _ _ _ (small_digest _ (by simp [Array.to_slice])) hx
  obtain ⟨l2, t2, ho2, sg2, hs2, m2, hm2, hr2⟩ :=
    object_verifies_true _ _ _ (small_digest _ (by simp [Array.to_slice])) hcert
  exact ⟨ids, hids, hm, hc, identity_ok _ _ hid,
    ⟨l1, t1, ho1, sg1, hs1, m1, hm1, by simpa [Array.to_slice] using hr1⟩,
    ⟨l2, t2, ho2, sg2, hs2, m2, hm2, by simpa [Array.to_slice] using hr2⟩, hl, identity_ok _ _ hsk⟩

end AnonRpcTor.Proofs.Dir
