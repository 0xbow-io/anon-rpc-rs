import TlsClient.Proofs.Hkdf
import Ct.Proofs.Collections

/-!
# The key schedule

Each `schedule` function against its `Tls.Spec.KeySchedule` definition (RFC 9846 sections 7.1 to
7.3 and 7.5, 4.4.4), for every provider whose HMAC keeps `HmacLaw` and whose transcript hash keeps
`HashLaw`. A `Secret` holds its octets in the first `len` bytes of a 48-byte array; `sec` reads
them as the specification's byte string.
-/

open Aeneas Aeneas.Std Result
open tls_client Sha2.Spec

namespace TlsClient.ScheduleP

open SuiteP HkdfP LabelP

/-- A secret's octets. -/
def sec (s : schedule.Secret) : ByteArray := bs (s.bytes.val.take s.len.val)

/-- A well-formed secret: at most one hash long. -/
def Wf (s : schedule.Secret) : Prop := s.len.val ≤ 48

/-- What the key schedule needs of the provider's transcript hash: a fresh hash has absorbed
nothing, `update` appends, and `current` writes the hash of everything absorbed in the first
`Hash.length` octets and returns that length. `Abs alg m h` says `h` is `alg`'s running hash
of `m`. The bound is what both hashes of FIPS 180-4 allow. -/
structure HashLaw {P H K E M : Type} (inst : provider.Provider P H K E M) (p : P)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) : Prop where
  new : ∀ alg, inst.hash p alg ⦃ h => Abs alg [] h ⦄
  update : ∀ alg m h data, Abs alg m h → m.length + data.length < 2 ^ 64 →
    inst.TranscriptHashInst.update h data ⦃ h' => Abs alg (m ++ data.val) h' ⦄
  current : ∀ alg m h out, Abs alg m h → inst.TranscriptHashInst.current h out ⦃ r =>
    r.1.val = (specHash alg).L ∧
      bs (r.2.val.take (specHash alg).L) = (specHash alg).hash (bs m) ⦄

theorem slice_lt (s : Slice Std.U8) : s.length < 2 ^ 64 := by
  have := s.property
  have : Usize.max < 2 ^ 64 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h]
  scalar_tac

theorem zeros_bs (n : Nat) : bs (List.replicate n 0#u8) = Tls.Spec.zeros n := by
  apply ByteArray.ext
  simp [bs, Tls.Spec.zeros, List.map_replicate]
  right; rfl

theorem zero_spec (alg : suite.HashAlg) :
    schedule.Secret.zero alg ⦃ s => Wf s ∧ s.len.val = (specHash alg).L ∧
      sec s = Tls.Spec.zeros (specHash alg).L ∧ s.bytes.val = List.replicate 48 0#u8 ⦄ := by
  have := (specHash_L alg).1
  unfold schedule.Secret.zero
  step with len_spec alg as ⟨i, hi⟩
  simp only [WP.spec_ok, Wf, sec, Array.repeat_val]
  refine ⟨by omega, hi, ?_, rfl⟩
  rw [hi, List.take_replicate, Nat.min_eq_left (by simp; omega)]
  exact zeros_bs _


theorem as_bytes_spec (s : schedule.Secret) (h : Wf s) :
    schedule.Secret.as_bytes s ⦃ b => b.val = s.bytes.val.take s.len.val ∧ b.length = s.len.val ⦄ := by
  unfold schedule.Secret.as_bytes
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    { «end» := s.len } s.bytes.to_slice (by simp [Slice.length, Array.to_slice]; exact h)
    as ⟨b, hb, hbl⟩
  refine ⟨?_, hbl⟩
  rw [hb]; simp [List.slice, Array.to_slice]

theorem from_slice_spec (b : Slice Std.U8) (h : b.length ≤ 48) :
    schedule.Secret.from_slice b ⦃ s => Wf s ∧ sec s = bs b.val ∧ s.len.val = b.length ⦄ := by
  unfold schedule.Secret.from_slice
  step
  · simp [suite.MAX_HASH_LEN, Slice.len]; simpa [Slice.length] using h
  step with Array.index_mut_SliceIndexRangeToUsizeSlice (Array.repeat 48#usize 0#u8)
    { «end» := Slice.len b } (by simp [Slice.len]; simpa [Slice.length] using h)
    as ⟨s, back, hs, hsl, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s b (by rw [hsl]; simp [Slice.length])
    as ⟨s1, hs1⟩
  simp only [WP.spec_ok, Wf, sec]
  have hbl : b.val.length ≤ 48 := by simpa [Slice.length] using h
  refine ⟨by simp; omega, ?_, by simp [Slice.length]⟩
  rw [hback, hs1]
  congr 1
  have := take_setSlice (Array.repeat 48#usize 0#u8).val b.val 0 [] (by simp) (by simp; omega)
  simpa using this

/-- `extract`: section 7.1's `HKDF-Extract(Salt, IKM)`, HMAC of the IKM keyed with the salt. -/
theorem extract_spec {P H K E M : Type} {inst : provider.Provider P H K E M} {p : P}
    (law : HmacLaw inst p) (alg : suite.HashAlg) (salt ikm : Slice Std.U8)
    (hI : ikm.length < 2 ^ 32) :
    schedule.extract inst p alg salt ikm ⦃ s => Wf s ∧ s.len.val = (specHash alg).L ∧
      sec s = Tls.Spec.extract (specHash alg) (bs salt.val) (bs ikm.val) ⦄ := by
  have hL := (specHash_L alg).1
  unfold schedule.extract
  have hh := law.hmac alg salt
  step as ⟨e1, he1⟩
  step as ⟨e2, he2⟩
  generalize hparts : Array.make 3#usize [ikm, e1, e2] = parts
  have hfl : parts.val.flatMap (fun x => x.val) = ikm.val := by
    rw [← hparts]; simp [he1, he2, Array.to_slice, Array.make, Std.Array.empty]
  have hshort : (parts.val.flatMap (fun x => x.val)).length < 2 ^ 63 := by
    have hI : ikm.val.length < 2 ^ 32 := hI
    rw [hfl]; omega
  step with hh as ⟨out1, hout1⟩
  step with len_spec alg as ⟨i, hi⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    { «end» := i } out1.to_slice (by simp [Slice.length, Array.to_slice]; omega) as ⟨s1, hs1, hs1l⟩
  step with from_slice_spec s1 (by rw [hs1l]; omega) as ⟨s2, hw, hs2, hs2l⟩
  step as ⟨_w, _hw⟩
  refine ⟨hw, by rw [hs2l, hs1l]; simp [hi], ?_⟩
  rw [hs2, Tls.Spec.extract, Hkdf.extract, Option.getD_some, bs_eq_B, bs_eq_B]
  rw [hfl] at hout1
  have hv : s1.val = out1.val.take (specHash alg).L := by
    rw [hs1]; simp [List.slice, Array.to_slice, hi]
  rw [hv, hout1, hm, B_toList, bs_eq_B]
/-- Section 7.1's `HKDF-Expand-Label` over the label's octets: `Tls.Spec.expandLabel` takes the
label as a string, and the exporter's label is the caller's octets. -/
def expandLabelB (Hs : HashFunction) (secret label context : ByteArray) (n : Nat) :
    Option ByteArray :=
  match Tls.Spec.hkdfLabel n label context with
  | .ok info => Hkdf.expand Hs secret info n
  | .error _ => none

theorem expandLabelB_ne_none (Hs : HashFunction) (secret label context info : ByteArray) (n : Nat)
    (h : Tls.Spec.hkdfLabel n label context = .ok info) (hn : n ≤ 255 * Hs.L) :
    expandLabelB Hs secret label context n ≠ none := by
  simp only [expandLabelB, h, Hkdf.expand]
  rw [if_neg (by omega)]
  exact Option.some_ne_none _

/-- `expand_label`: section 7.1's `HKDF-Expand-Label`, refusing exactly the lengths, labels and
contexts it has no output for. -/
theorem expand_label_spec {P H K E M : Type} {inst : provider.Provider P H K E M} {p : P}
    (law : HmacLaw inst p) (alg : suite.HashAlg) (secret label context out : Slice Std.U8)
    (hl : label.length + 6 ≤ Usize.max) :
    schedule.expand_label inst p alg secret label context out ⦃ r out' =>
      match r with
      | .Ok _ => out'.length = out.length ∧
        expandLabelB (specHash alg) (bs secret.val) (bs label.val) (bs context.val) out.length =
          some (bs out'.val)
      | .Err _ => out' = out ∧
        expandLabelB (specHash alg) (bs secret.val) (bs label.val) (bs context.val) out.length =
          none ⦄ := by
  have hL48 := (specHash_L alg).1
  unfold schedule.expand_label
  apply WP.spec_bind (hkdf_label_spec (Slice.len out) label context _ hl)
  rintro ⟨r, info1⟩ hr
  have hlen : (Slice.len out).val = out.length := by simp [Slice.len, Slice.length]
  rw [hlen] at hr
  cases r with
  | Ok n =>
    obtain ⟨hn, hspec⟩ := hr
    step as ⟨cf, hcf⟩
    rw [hcf]
    simp only [schedule.MAX_HKDF_BLOCKS]
    step with len_spec alg as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    split
    · rename_i hgt
      simp only [WP.spec_ok]
      refine ⟨rfl, ?_⟩
      have : out.length > 255 * (specHash alg).L := by
        rw [← hlen]; scalar_tac
      simp only [expandLabelB, hspec, Hkdf.expand]
      simp [this]
    · rename_i hle
      have hLo : out.length ≤ 255 * (specHash alg).L := by
        rw [← hlen]; scalar_tac
      step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := n } info1.to_slice (by simp [Slice.length, Array.to_slice]; omega)
        as ⟨s, hs, hsl⟩
      step with HkdfP.expand_spec law alg secret s out hLo (by rw [hsl]; scalar_tac) as ⟨out1, hol, hexp⟩
      refine ⟨hol, ?_⟩
      have hsv : bs s.val = bs (info1.val.take n.val) := by
        rw [hs]; simp [List.slice, Array.to_slice]
      simp only [expandLabelB, hspec, ← hsv]
      exact hexp
  | Err e =>
    obtain ⟨e', he'⟩ := hr
    step as ⟨cf, hcf⟩
    rw [hcf]
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, expandLabelB, he']

/-- A label of the schedule: its octets are `ascii lab`, and the HkdfLabel has room for it. -/
structure Label (label : Slice Std.U8) (lab : String) : Prop where
  ascii : Tls.Spec.ascii lab = bs label.val
  floor : 1 ≤ label.length
  ceiling : label.length ≤ 249

theorem expandLabel_eq (Hs : HashFunction) (secret context : ByteArray) (label : Slice Std.U8)
    (lab : String) (hlab : Label label lab) (n : Nat) :
    Tls.Spec.expandLabel Hs secret lab context n =
      expandLabelB Hs secret (bs label.val) context n := by
  unfold Tls.Spec.expandLabel expandLabelB
  rw [hlab.ascii]
  cases Tls.Spec.hkdfLabel n (bs label.val) context <;> rfl

/-- `expand_label_secret`: `HKDF-Expand-Label(Secret, Label, Context, Hash.length)` as a secret. -/
theorem expand_label_secret_spec {P H K E M : Type} {inst : provider.Provider P H K E M} {p : P}
    (law : HmacLaw inst p) (alg : suite.HashAlg) (secret : schedule.Secret)
    (label context : Slice Std.U8) (lab : String) (hlab : Label label lab) (hw : Wf secret)
    (hctx : context.length ≤ 255) :
    schedule.expand_label_secret inst p alg secret label context ⦃ s' => Wf s' ∧
      s'.len.val = (specHash alg).L ∧
      Tls.Spec.expandLabel (specHash alg) (sec secret) lab (bs context.val) (specHash alg).L =
        some (sec s') ⦄ := by
  obtain ⟨hL48, hL0⟩ := specHash_L alg
  have hlf := hlab.floor
  have hlc := hlab.ceiling
  unfold schedule.expand_label_secret
  step with zero_spec alg as ⟨z, hzw, hzl, _, hzb⟩
  step with as_bytes_spec secret hw as ⟨sb, hsb, _⟩
  step with Array.index_mut_SliceIndexRangeToUsizeSlice z.bytes { «end» := z.len }
    (by simp; exact hzw) as ⟨s1, back, hs1, hs1l, hback⟩
  have hs1len : s1.length = (specHash alg).L := by rw [hs1l, hzl]
  apply WP.spec_bind (expand_label_spec law alg sb label context s1
    (by simp only [Slice.length] at hlc ⊢; scalar_tac))
  rintro ⟨r, s2⟩ hr
  have hok := hkdfLabel_ok (specHash alg).L (bs label.val) (bs context.val) (by omega)
    (by simp [Slice.length] at hlf ⊢; omega) (by simp [Slice.length] at hlc ⊢; omega)
    (by simp [Slice.length] at hctx ⊢; omega)
  rw [hs1len] at hr
  cases r with
  | Err e =>
    exact absurd hr.2 (expandLabelB_ne_none _ _ _ _ _ _ hok (by omega))
  | Ok u =>
    obtain ⟨hs2l, hexp⟩ := hr
    simp only [core.result.Result.is_ok, bind_ok]
    step
    refine ⟨hzw, hzl, ?_⟩
    rw [expandLabel_eq _ _ _ label lab hlab]
    have hsbv : sec secret = bs sb.val := by rw [hsb]; rfl
    rw [hsbv, hexp, sec, hzl]
    congr 1
    rw [hback]
    have hs2v : s2.val.length = (specHash alg).L := by
      have : s2.length = (specHash alg).L := by rw [hs2l]
      simpa [Slice.length] using this
    have := take_setSlice z.bytes.val s2.val 0 [] (by simp) (by rw [hs2v]; simp; omega)
    rw [hs2v] at this
    simp at this
    rw [this]

/-- `derive_secret_from_hash`: section 7.1's `Derive-Secret` with the transcript hash given. -/
theorem derive_secret_from_hash_spec {P H K E M : Type} {inst : provider.Provider P H K E M}
    {p : P} (law : HmacLaw inst p) (alg : suite.HashAlg) (secret : schedule.Secret)
    (label th : Slice Std.U8) (lab : String) (hlab : Label label lab) (hw : Wf secret)
    (hth : th.length ≤ 255) :
    schedule.derive_secret_from_hash inst p alg secret label th ⦃ s' => Wf s' ∧
      s'.len.val = (specHash alg).L ∧
      Tls.Spec.deriveSecretFromHash (specHash alg) (sec secret) lab (bs th.val) = some (sec s') ⦄ :=
  expand_label_secret_spec law alg secret label th lab hlab hw hth

/-- `empty_hash`: `Transcript-Hash("")`, the hash of no messages. -/
theorem empty_hash_spec {P H K E M : Type} {inst : provider.Provider P H K E M} {p : P}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} (hlaw : HashLaw inst p Abs)
    (alg : suite.HashAlg) :
    schedule.empty_hash inst p alg ⦃ r => r.2.val = (specHash alg).L ∧
      bs (r.1.val.take r.2.val) = Tls.Spec.transcriptHash (specHash alg) [] ⦄ := by
  unfold schedule.empty_hash
  have hn := hlaw.new alg
  step with hn as ⟨h, hh⟩
  have hc := hlaw.current alg [] h (Array.repeat 48#usize 0#u8) hh
  apply WP.spec_bind hc
  rintro ⟨n, out1⟩ ⟨hn1, hout⟩
  simp only at hn1 hout
  show ok (out1, n) ⦃ _ ⦄
  rw [WP.spec_ok]
  refine ⟨hn1, ?_⟩
  rw [hn1, hout]
  rfl

theorem label_derived :
    Label (Array.to_slice (Array.make 7#usize [100#u8, 101#u8, 114#u8, 105#u8, 118#u8, 101#u8,
      100#u8])) "derived" :=
  ⟨by decide, by simp [Slice.length, Array.to_slice, Array.make],
    by simp [Slice.length, Array.to_slice, Array.make]⟩

/-- `derived_secret`: section 7.1's `Derive-Secret(., "derived", "")`. -/
theorem derived_secret_spec {P H K E M : Type} {inst : provider.Provider P H K E M} {p : P}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} (law : HmacLaw inst p)
    (hlaw : HashLaw inst p Abs) (alg : suite.HashAlg) (secret : schedule.Secret) (hw : Wf secret) :
    schedule.derived_secret inst p alg secret ⦃ s' => Wf s' ∧ s'.len.val = (specHash alg).L ∧
      Tls.Spec.derivedSecret (specHash alg) (sec secret) = some (sec s') ⦄ := by
  have hL48 := (specHash_L alg).1
  unfold schedule.derived_secret
  apply WP.spec_bind (empty_hash_spec hlaw alg)
  rintro ⟨h, n⟩ ⟨hn, hh⟩
  simp only at hn hh ⊢
  step as ⟨s, hs⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    { «end» := n } h.to_slice (by simp [Slice.length, Array.to_slice]; omega) as ⟨s1, hs1, hs1l⟩
  rw [hs]
  apply WP.spec_mono (derive_secret_from_hash_spec law alg secret _ s1 "derived" label_derived hw
    (by rw [hs1l]; omega))
  rintro s' ⟨hw', hl', hd⟩
  refine ⟨hw', hl', ?_⟩
  rw [← hd, Tls.Spec.derivedSecret, Tls.Spec.deriveSecret]
  congr 1
  rw [← hh, hs1]
  simp [List.slice, Array.to_slice]

theorem sec_as_bytes (s : schedule.Secret) (b : Slice Std.U8)
    (h : b.val = s.bytes.val.take s.len.val) : bs b.val = sec s := by
  rw [h]; rfl

/-- `early_secret`: section 7.1's `Early Secret = HKDF-Extract(0, PSK)`, with the 0-value
without a PSK. -/
theorem early_secret_spec {P H K E M : Type} {inst : provider.Provider P H K E M} {p : P}
    (law : HmacLaw inst p) (alg : suite.HashAlg) (psk : Option (Slice Std.U8))
    (hI : ∀ k, psk = some k → k.length < 2 ^ 32) :
    schedule.early_secret inst p alg psk ⦃ s => Wf s ∧ s.len.val = (specHash alg).L ∧
      sec s = Tls.Spec.earlySecret (specHash alg) (psk.map fun k => bs k.val) ⦄ := by
  unfold schedule.early_secret
  step with zero_spec alg as ⟨z, hzw, hzl, hzs, _⟩
  cases psk with
  | none =>
    simp only
    step with as_bytes_spec z hzw as ⟨b, hb, _⟩
    apply WP.spec_mono (extract_spec law alg b b (by scalar_tac))
    rintro s ⟨hw, hl, he⟩
    refine ⟨hw, hl, ?_⟩
    rw [he, sec_as_bytes z b hb, hzs]
    rfl
  | some k =>
    simp only
    step with as_bytes_spec z hzw as ⟨b, hb, _⟩
    apply WP.spec_mono (extract_spec law alg b k (hI k rfl))
    rintro s ⟨hw, hl, he⟩
    refine ⟨hw, hl, ?_⟩
    rw [he, sec_as_bytes z b hb, hzs]
    rfl

/-- `handshake_secret`: section 7.1's `Handshake Secret = HKDF-Extract(Derive-Secret(Early
Secret, "derived", ""), (EC)DHE)`. -/
theorem handshake_secret_spec {P H K E M : Type} {inst : provider.Provider P H K E M} {p : P}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} (law : HmacLaw inst p)
    (hlaw : HashLaw inst p Abs) (alg : suite.HashAlg) (early : schedule.Secret) (hw : Wf early)
    (ecdhe : Slice Std.U8) (hI : ecdhe.length < 2 ^ 32) :
    schedule.handshake_secret inst p alg early ecdhe ⦃ s => Wf s ∧ s.len.val = (specHash alg).L ∧
      Tls.Spec.handshakeSecret (specHash alg) (sec early) (some (bs ecdhe.val)) = some (sec s) ⦄ := by
  unfold schedule.handshake_secret
  step with derived_secret_spec law hlaw alg early hw as ⟨salt, hsw, _, hsalt⟩
  step with as_bytes_spec salt hsw as ⟨b, hb, _⟩
  apply WP.spec_mono (extract_spec law alg b ecdhe hI)
  rintro s ⟨hw', hl, he⟩
  refine ⟨hw', hl, ?_⟩
  rw [Tls.Spec.handshakeSecret, hsalt, he, sec_as_bytes salt b hb]
  rfl

/-- `master_secret`: section 7.1's `Master Secret = HKDF-Extract(Derive-Secret(Handshake Secret,
"derived", ""), 0)`. -/
theorem master_secret_spec {P H K E M : Type} {inst : provider.Provider P H K E M} {p : P}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} (law : HmacLaw inst p)
    (hlaw : HashLaw inst p Abs) (alg : suite.HashAlg) (hs : schedule.Secret) (hw : Wf hs) :
    schedule.master_secret inst p alg hs ⦃ s => Wf s ∧ s.len.val = (specHash alg).L ∧
      Tls.Spec.masterSecret (specHash alg) (sec hs) = some (sec s) ⦄ := by
  unfold schedule.master_secret
  step with derived_secret_spec law hlaw alg hs hw as ⟨salt, hsw, _, hsalt⟩
  step with zero_spec alg as ⟨z, hzw, _, hzs, _⟩
  step with as_bytes_spec salt hsw as ⟨b, hb, _⟩
  step with as_bytes_spec z hzw as ⟨b1, hb1, _⟩
  apply WP.spec_mono (extract_spec law alg b b1 (by scalar_tac))
  rintro s ⟨hw', hl, he⟩
  refine ⟨hw', hl, ?_⟩
  rw [Tls.Spec.masterSecret, hsalt, he, sec_as_bytes salt b hb, sec_as_bytes z b1 hb1, hzs]
  rfl

theorem label_traffic_upd :
    Label (Array.to_slice (Array.make 11#usize [116#u8, 114#u8, 97#u8, 102#u8, 102#u8, 105#u8,
      99#u8, 32#u8, 117#u8, 112#u8, 100#u8])) "traffic upd" :=
  ⟨by decide, by simp [Slice.length, Array.to_slice, Array.make],
    by simp [Slice.length, Array.to_slice, Array.make]⟩

theorem label_finished :
    Label (Array.to_slice (Array.make 8#usize [102#u8, 105#u8, 110#u8, 105#u8, 115#u8, 104#u8,
      101#u8, 100#u8])) "finished" :=
  ⟨by decide, by simp [Slice.length, Array.to_slice, Array.make],
    by simp [Slice.length, Array.to_slice, Array.make]⟩

theorem empty_slice : bs (Array.to_slice (Std.Array.empty Std.U8)).val = ByteArray.empty := rfl

/-- `next_application_traffic_secret`: section 7.2's `application_traffic_secret_N+1`. -/
theorem next_application_traffic_secret_spec {P H K E M : Type}
    {inst : provider.Provider P H K E M} {p : P} (law : HmacLaw inst p) (alg : suite.HashAlg)
    (secret : schedule.Secret) (hw : Wf secret) :
    schedule.next_application_traffic_secret inst p alg secret ⦃ s => Wf s ∧
      s.len.val = (specHash alg).L ∧
      Tls.Spec.nextApplicationTrafficSecret (specHash alg) (sec secret) = some (sec s) ⦄ := by
  unfold schedule.next_application_traffic_secret
  step as ⟨l, hl⟩
  step as ⟨c, hc⟩
  rw [hl, hc]
  apply WP.spec_mono (expand_label_secret_spec law alg secret _ _ "traffic upd" label_traffic_upd hw
    (by simp [Slice.length, Array.to_slice]))
  rintro s ⟨hw', hl', he⟩
  exact ⟨hw', hl', he⟩

/-- `finished_key`: section 4.5.3's `finished_key`. -/
theorem finished_key_spec {P H K E M : Type} {inst : provider.Provider P H K E M} {p : P}
    (law : HmacLaw inst p) (alg : suite.HashAlg) (base : schedule.Secret) (hw : Wf base) :
    schedule.finished_key inst p alg base ⦃ s => Wf s ∧ s.len.val = (specHash alg).L ∧
      Tls.Spec.finishedKey (specHash alg) (sec base) = some (sec s) ⦄ := by
  unfold schedule.finished_key
  step as ⟨l, hl⟩
  step as ⟨c, hc⟩
  rw [hl, hc]
  apply WP.spec_mono (expand_label_secret_spec law alg base _ _ "finished" label_finished hw
    (by simp [Slice.length, Array.to_slice]))
  rintro s ⟨hw', hl', he⟩
  exact ⟨hw', hl', he⟩

/-- `verify_data_from_hash`: section 4.5.3's `verify_data`, HMAC of the transcript hash keyed
with the finished key. -/
theorem verify_data_from_hash_spec {P H K E M : Type} {inst : provider.Provider P H K E M}
    {p : P} (law : HmacLaw inst p) (alg : suite.HashAlg) (base : schedule.Secret) (hw : Wf base)
    (th : Slice Std.U8) (hI : th.length < 2 ^ 32) :
    schedule.verify_data_from_hash inst p alg base th ⦃ s => Wf s ∧
      s.len.val = (specHash alg).L ∧
      Tls.Spec.verifyDataFromHash (specHash alg) (sec base) (bs th.val) = some (sec s) ⦄ := by
  have hL := (specHash_L alg).1
  unfold schedule.verify_data_from_hash
  step with finished_key_spec law alg base hw as ⟨fk, hfw, _, hfk⟩
  step with as_bytes_spec fk hfw as ⟨b, hb, _⟩
  step as ⟨e1, he1⟩
  step as ⟨e2, he2⟩
  generalize hparts : Array.make 3#usize [th, e1, e2] = parts
  have hfl : parts.val.flatMap (fun x => x.val) = th.val := by
    rw [← hparts]; simp [he1, he2, Array.to_slice, Array.make, Std.Array.empty]
  have hshort : (parts.val.flatMap (fun x => x.val)).length < 2 ^ 63 := by
    have hI : th.val.length < 2 ^ 32 := hI
    rw [hfl]; omega
  have hh := law.hmac alg b parts
  step with hh as ⟨out1, hout1⟩
  step with len_spec alg as ⟨i, hi⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    { «end» := i } out1.to_slice (by simp [Slice.length, Array.to_slice]; omega) as ⟨s1, hs1, hs1l⟩
  step with from_slice_spec s1 (by rw [hs1l]; omega) as ⟨s2, hw2, hs2, hs2l⟩
  step as ⟨_w, _hw⟩
  refine ⟨hw2, by rw [hs2l, hs1l, hi], ?_⟩
  rw [Tls.Spec.verifyDataFromHash, hfk]
  show some (hmac (specHash alg) (sec fk) (bs th.val)) = some (sec s2)
  rw [hs2]
  congr 1
  rw [hfl] at hout1
  have hv : s1.val = out1.val.take (specHash alg).L := by
    rw [hs1]; simp [List.slice, Array.to_slice, hi]
  rw [hv, show bs (List.take (specHash alg).L out1.val) =
    B ((List.take (specHash alg).L out1.val).map w8) from rfl, hout1, hm, B_toList,
    ← sec_as_bytes fk b hb]
  rfl

theorem label_key : Label (Array.to_slice (Array.make 3#usize [107#u8, 101#u8, 121#u8])) "key" :=
  ⟨by decide, by simp [Slice.length, Array.to_slice, Array.make],
    by simp [Slice.length, Array.to_slice, Array.make]⟩

theorem label_iv : Label (Array.to_slice (Array.make 2#usize [105#u8, 118#u8])) "iv" :=
  ⟨by decide, by simp [Slice.length, Array.to_slice, Array.make],
    by simp [Slice.length, Array.to_slice, Array.make]⟩

theorem ivLength_eq (cs : suite.CipherSuite) : (specSuite cs).ivLength = 12 := by
  cases cs <;> rfl

theorem keyLength_le (cs : suite.CipherSuite) : (specSuite cs).keyLength ≤ 32 := by
  cases cs <;> simp [specSuite, Tls.Spec.CipherSuite.keyLength, Tls.Spec.CipherSuite.aead,
    Tls.Spec.CipherSuite.aeadSuite, Aead.Spec.Tls13.CipherSuite.aead, Aead.Spec.Rfc5116.aes128Gcm,
    Aead.Spec.Rfc5116.aes256Gcm, Aead.Spec.Rfc5116.chacha20Poly1305, Aead.Spec.Rfc5116.gcm] <;>
    decide

/-- `expand_label` with a schedule label whose HkdfLabel encodes: section 7.1's
`HKDF-Expand-Label`. -/
theorem expand_label_ok {P H K E M : Type} {inst : provider.Provider P H K E M} {p : P}
    (law : HmacLaw inst p) (alg : suite.HashAlg) (secret label context out : Slice Std.U8)
    (lab : String) (hlab : Label label lab) (hctx : context.length ≤ 255)
    (hLo : out.length ≤ 255 * (specHash alg).L) (hLo16 : out.length < 65536) :
    schedule.expand_label inst p alg secret label context out ⦃ r out' =>
      r = .Ok () ∧ out'.length = out.length ∧
      Tls.Spec.expandLabel (specHash alg) (bs secret.val) lab (bs context.val) out.length =
        some (bs out'.val) ⦄ := by
  have hlf := hlab.floor
  have hlc := hlab.ceiling
  have hok := hkdfLabel_ok out.length (bs label.val) (bs context.val) hLo16
    (by simp [Slice.length] at hlf ⊢; omega) (by simp [Slice.length] at hlc ⊢; omega)
    (by simp [Slice.length] at hctx ⊢; omega)
  apply WP.spec_mono (expand_label_spec law alg secret label context out
    (by simp only [Slice.length] at hlc ⊢; scalar_tac))
  rintro ⟨r, out'⟩ hr
  cases r with
  | Err e =>
    exact absurd hr.2 (expandLabelB_ne_none _ _ _ _ _ _ hok hLo)
  | Ok u =>
    obtain ⟨hl, hexp⟩ := hr
    exact ⟨rfl, hl, by rw [expandLabel_eq _ _ _ label lab hlab]; exact hexp⟩

/-- `traffic_keys`: section 7.3's write key and IV. -/
theorem traffic_keys_spec {P H K E M : Type} {inst : provider.Provider P H K E M} {p : P}
    (law : HmacLaw inst p) (cs : suite.CipherSuite) (secret : schedule.Secret) (hw : Wf secret) :
    schedule.traffic_keys inst p cs secret ⦃ k => k.key_len.val = (specSuite cs).keyLength ∧
      Tls.Spec.trafficKeys (specSuite cs) (sec secret) =
        some ⟨bs (k.key.val.take k.key_len.val), bs k.iv.val⟩ ⦄ := by
  have hk32 := keyLength_le cs
  unfold schedule.traffic_keys
  step with hash_spec cs as ⟨alg, halg⟩
  have hL := specHash_L alg
  apply WP.spec_bind (key_len_spec cs)
  intro a hka
  step with hka as ⟨kl, hkl⟩
  step with as_bytes_spec secret hw as ⟨b, hb, _⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  step with Array.index_mut_SliceIndexRangeToUsizeSlice (Array.repeat 32#usize 0#u8)
    { «end» := kl } (by simp; omega) as ⟨s3, back, hs3, hs3l, hback⟩
  rw [hs1, hs2]
  apply WP.spec_bind (expand_label_ok law alg b _ _ s3 "key" label_key (by simp [Slice.length, Array.to_slice])
    (by rw [hs3l]; omega) (by rw [hs3l]; omega))
  rintro ⟨r, s4⟩ ⟨hr, hs4l, hkey⟩
  rw [hr]
  step as ⟨s5, hs5⟩
  step as ⟨s6, hs6⟩
  step as ⟨s7, back2, hs7, hback2⟩
  rw [hs5, hs6]
  apply WP.spec_bind (expand_label_ok law alg b _ _ s7 "iv" label_iv (by simp [Slice.length, Array.to_slice])
    (by simp [Slice.length, hs7]; omega) (by simp [Slice.length, hs7]))
  rintro ⟨r1, s8⟩ ⟨hr1, hs8l, hiv⟩
  rw [hr1]
  simp only [core.result.Result.is_ok, bind_ok]
  step
  step
  refine ⟨hkl, ?_⟩
  have hsec : bs b.val = sec secret := sec_as_bytes secret b hb
  rw [hsec, empty_slice] at hkey hiv
  rw [hs3l, hkl] at hkey
  rw [Tls.Spec.trafficKeys, ← halg, hkey]
  have hs7l : s7.length = (specSuite cs).ivLength := by
    rw [ivLength_eq]; simp [Slice.length, hs7]
  rw [hs7l] at hiv
  rw [hiv]
  have hkv : (back s4).val.take kl.val = s4.val := by
    rw [hback]
    have h4 : s4.val.length = kl.val := by
      have : s4.length = kl.val := by rw [hs4l, hs3l]
      simpa [Slice.length] using this
    have := take_setSlice (Array.repeat 32#usize 0#u8).val s4.val 0 [] (by simp) (by rw [h4]; simp; omega)
    rw [h4] at this
    simpa using this
  have hiv' : (back2 s8).val = s8.val := by
    rw [hback2]
    apply Array.from_slice_val
    have : s8.length = s7.length := hs8l
    simpa [Slice.length, hs7] using this
  rw [hkv, hiv']
  rfl

theorem exporter_eq (Hs : HashFunction) (secret label ctx : ByteArray) (n : Nat) :
    Tls.Spec.exporter Hs secret label ctx n =
      (expandLabelB Hs secret label (Hs.hash ByteArray.empty) Hs.L).bind fun s =>
        expandLabelB Hs s (Tls.Spec.ascii "exporter") (Hs.hash ctx) n := by
  unfold Tls.Spec.exporter expandLabelB Tls.Spec.expandLabel
  cases Tls.Spec.hkdfLabel Hs.L label (Hs.hash ByteArray.empty) with
  | error e => rfl
  | ok info =>
    cases Hkdf.expand Hs secret info Hs.L with
    | none => rfl
    | some s => rfl

theorem transcriptHash_nil (Hs : HashFunction) :
    Tls.Spec.transcriptHash Hs [] = Hs.hash ByteArray.empty := rfl

theorem label_exporter :
    bs (Array.to_slice (Array.make 8#usize [101#u8, 120#u8, 112#u8, 111#u8, 114#u8, 116#u8,
      101#u8, 114#u8])).val = Tls.Spec.ascii "exporter" := by decide

/-- `exporter`: section 7.5's `TLS-Exporter(label, context_value, key_length)` over the exporter
secret, refusing exactly the labels, contexts and lengths it has no output for. A slice's length
is at most `isize::MAX`, so `label.length + 6` does not wrap. -/
theorem exporter_spec {P H K E M : Type} {inst : provider.Provider P H K E M} {p : P}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} (law : HmacLaw inst p)
    (hlaw : HashLaw inst p Abs) (alg : suite.HashAlg) (secret : schedule.Secret) (hw : Wf secret)
    (label context out : Slice Std.U8) (hl : label.length + 6 ≤ Usize.max) :
    schedule.exporter inst p alg secret label context out ⦃ r out' =>
      match r with
      | .Ok _ => out'.length = out.length ∧
        Tls.Spec.exporter (specHash alg) (sec secret) (bs label.val) (bs context.val)
          out.length = some (bs out'.val)
      | .Err _ => out' = out ∧
        Tls.Spec.exporter (specHash alg) (sec secret) (bs label.val) (bs context.val)
          out.length = none ⦄ := by
  have hL := specHash_L alg
  unfold schedule.exporter
  apply WP.spec_bind (empty_hash_spec hlaw alg)
  rintro ⟨e, n⟩ ⟨hn, he⟩
  simp only at hn he
  step with zero_spec alg as ⟨z, hzw, hzl, _, _⟩
  step with as_bytes_spec secret hw as ⟨sb, hsb, _⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    { «end» := n } e.to_slice (by simp [Slice.length, Array.to_slice]; omega) as ⟨s2, hs2, hs2l⟩
  step with Array.index_mut_SliceIndexRangeToUsizeSlice z.bytes { «end» := z.len }
    (by simp; exact hzw) as ⟨s3, back, hs3, hs3l, hback⟩
  apply WP.spec_bind (expand_label_spec law alg sb label s2 s3 hl)
  rintro ⟨r, s4⟩ hr
  have hsbv : bs sb.val = sec secret := sec_as_bytes secret sb hsb
  have hs2v : bs s2.val = (specHash alg).hash ByteArray.empty := by
    rw [← transcriptHash_nil, ← he, hs2, hn]
    simp [List.slice, Array.to_slice]
  have hs3len : s3.length = (specHash alg).L := by rw [hs3l, hzl]
  rw [hs3len, hsbv, hs2v] at hr
  rw [exporter_eq]
  cases r with
  | Err _ =>
    obtain ⟨_, hnone⟩ := hr
    step as ⟨cf, hcf⟩
    rw [hcf]
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, hnone]
  | Ok u =>
    obtain ⟨hs4l, hexp⟩ := hr
    step as ⟨cf, hcf⟩
    rw [hcf]
    simp only
    have hh := hlaw.new alg
    step with hh as ⟨h, habs⟩
    have hu := hlaw.update alg [] h context habs (by simpa using slice_lt context)
    step with hu as ⟨h1, habs1⟩
    apply WP.spec_bind (hlaw.current alg _ h1 (Array.repeat 48#usize 0#u8) habs1)
    rintro ⟨hn', hc1⟩ ⟨hhn, hhc⟩
    simp only at hhn hhc
    step with as_bytes_spec { z with bytes := back s4 } hzw as ⟨s5, hs5, _⟩
    step as ⟨s6, hs6⟩
    step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      { «end» := hn' } hc1.to_slice (by simp [Slice.length, Array.to_slice]; omega)
      as ⟨s7, hs7, hs7l⟩
    rw [hs6]
    apply WP.spec_mono (expand_label_spec law alg s5 _ s7 out
      (by simp [Slice.length, Array.to_slice]; scalar_tac))
    rintro ⟨r2, out'⟩ hr2
    have hs4v : s4.val.length = (specHash alg).L := by
      have : s4.length = (specHash alg).L := by rw [hs4l]
      simpa [Slice.length] using this
    have hs5v : bs s5.val = bs s4.val := by
      rw [hs5]
      rw [hback]
      have := take_setSlice z.bytes.val s4.val 0 [] (by simp) (by rw [hs4v]; simp; omega)
      rw [hs4v] at this
      simp at this
      rw [hzl, this]
    have hs7v : bs s7.val = (specHash alg).hash (bs context.val) := by
      rw [hs7, hhn]
      simpa [List.slice, Array.to_slice] using hhc
    rw [hs5v, hs7v, label_exporter] at hr2
    rw [hexp]
    exact hr2

/-- `ct_equal`: whether two octet strings are equal, through ct-choice's slice compare, with no
branch on their contents. -/
theorem ct_equal_spec (a b : Slice Std.U8) :
    schedule.ct_equal a b ⦃ r => r = decide (a.val = b.val) ⦄ := by
  unfold schedule.ct_equal
  have hu8 : ct_choice.Distinguishes (ctEqOf ct_choice.U8.Insts.Ct_choiceTraitsCtEq.ct_difference) :=
    ct_choice.u8_ct_difference_spec
  have hs : ∀ s t : Slice Std.U8,
      (ctEqOf (ct_choice.Slice.Insts.Ct_choiceTraitsCtEq.ct_difference
        (ctEqOf ct_choice.U8.Insts.Ct_choiceTraitsCtEq.ct_difference))).ct_difference s t
        ⦃ d => ct_choice.Differs s t d ⦄ :=
    fun s t => ct_choice.slice_ct_difference_spec _ hu8 s t
  step with ct_choice.ct_eq_default_spec _ hs a b as ⟨c, hc⟩
  step with ct_choice.to_bool_spec c _ hc as ⟨r, hr⟩
  rw [hr, decide_eq_decide]
  exact ⟨fun h => by rw [h], fun h => Slice.ext _ _ h⟩

end TlsClient.ScheduleP
