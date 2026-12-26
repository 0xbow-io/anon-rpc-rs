import TlsClient.Proofs.DualClient

/-!
# What the construction refuses

The checks that `Client::new` and `Client::with_tls12` make of their caller's configuration accept
every configuration that meets their conditions: the converses of `protocols_spec`,
`name_valid_spec`, `offer_is_valid_spec`, and of the TLS 1.2 offer's suites and groups.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.DualP

open TlsClient.EncodeP TlsClient.SessionP TlsClient.ChecksP

variable {P V H K E D : Type}

/-- An ALPN list that `protocols_are_valid` accepts: at most 8 names, each of 1 to 255 octets
(RFC 7301 section 3.1). -/
def AlpnOk (alpn : Slice (Slice Std.U8)) : Prop :=
  alpn.val.length ≤ 8 ∧ ∀ s ∈ alpn.val, 1 ≤ s.val.length ∧ s.val.length ≤ 255

/-- A server name that `ServerName::is_valid` accepts: a DNS name of 1 to 253 octets, or an IPv4 or
IPv6 address. -/
def NameOk : client.ServerName → Prop
  | .Dns d => 1 ≤ d.val.length ∧ d.val.length ≤ 253
  | .Ip a => a.val.length = 4 ∨ a.val.length = 16

/-- A configuration that `offer_is_valid` accepts: `ConfigOk`, with distinct key shares. -/
def OfferValid (c : client.Config V) : Prop := ConfigOk c ∧ c.key_shares.val.Nodup

/-- A group for TLS 1.2's ECDHE (RFC 8422 section 5.1.1): one without ML-KEM. -/
def Ecdhe (g : group.NamedGroup) : Prop := g = .Secp256r1 ∨ g = .Secp384r1 ∨ g = .X25519

instance (g : group.NamedGroup) : Decidable (Ecdhe g) := by unfold Ecdhe; infer_instance

theorem protocols_ok (alpn : Slice (Slice Std.U8)) (h : AlpnOk alpn) :
    client.protocols_are_valid (Shared0T.Insts.CoreConvertAsRef
      (Slice.Insts.CoreConvertAsRefSlice Std.U8)) alpn ⦃ b => b = true ⦄ := by
  obtain ⟨h8', hall⟩ := h
  have h8 : client.MAX_ALPN_PROTOCOLS.val = 8 := by simp [client.MAX_ALPN_PROTOCOLS]
  have hlv : (Slice.len alpn).val = alpn.val.length := by rw [Slice.len_val]
  unfold client.protocols_are_valid
  have hm : ¬ Slice.len alpn > client.MAX_ALPN_PROTOCOLS := by
    intro hm
    have : client.MAX_ALPN_PROTOCOLS.val < (Slice.len alpn).val := hm
    omega
  rw [ite_of_neg hm]
  unfold client.protocols_are_valid_loop
  apply WP.spec_bind (Pₘ := fun i : Std.Usize => i.val = alpn.val.length)
  · apply loop.spec_decr_nat (fun i : Std.Usize => alpn.val.length - i.val)
      (fun i : Std.Usize => i.val ≤ alpn.val.length)
    · intro i hi
      unfold client.protocols_are_valid_loop.body
      by_cases hlt : i < Slice.len alpn
      swap
      · rw [ite_of_neg hlt, WP.spec_ok]
        have : ¬ i.val < (Slice.len alpn).val := hlt
        show i.val = _
        omega
      rw [ite_of_pos hlt]
      have hlt : i.val < (Slice.len alpn).val := hlt
      step as ⟨t, ht⟩
      simp only [Shared0T.Insts.CoreConvertAsRef, Shared0T.Insts.CoreConvertAsRef.as_ref,
        Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref, bind_ok,
        core.slice.Slice.is_empty]
      have hmem : t ∈ alpn.val := by
        rw [ht]; exact List.getElem_mem (by omega)
      obtain ⟨l1, l2⟩ := hall t hmem
      have he : ¬ t.val = [] := by intro h; rw [h] at l1; simp at l1
      rw [ite_of_neg (by simpa [Slice.length] using he)]
      have h255 : Slice.len t ≤ 255#usize := by
        show (Slice.len t).val ≤ (255#usize).val
        rw [Slice.len_val]; simpa using l2
      rw [ite_of_pos h255]
      step as ⟨i3, hi3⟩
      refine ⟨by omega, by omega⟩
    · simp
  rintro i hi
  rw [WP.spec_ok]
  have : i = Slice.len alpn := UScalar.val_eq_imp _ _ (by rw [hi, hlv])
  simp [this]

theorem name_ok (n : client.ServerName) (h : NameOk n) :
    client.ServerName.is_valid n ⦃ b => b = true ⦄ := by
  have h253 : cache.MAX_NAME_LEN.val = 253 := by simp [cache.MAX_NAME_LEN]
  unfold client.ServerName.is_valid
  cases n with
  | Dns d =>
    obtain ⟨l1, l2⟩ := h
    simp only [core.slice.Slice.is_empty, bind_ok]
    have he : ¬ d.val = [] := by intro h; rw [h] at l1; simp at l1
    rw [ite_of_neg (by simpa [Slice.length] using he), WP.spec_ok]
    have : (Slice.len d).val ≤ cache.MAX_NAME_LEN.val := by rw [Slice.len_val, h253]; exact l2
    simpa using this
  | Ip a =>
    dsimp only
    rcases h with h | h
    · rw [ite_of_pos (UScalar.val_eq_imp _ _ (by rw [Slice.len_val]; simpa using h)), WP.spec_ok]
    · by_cases h4 : Slice.len a = 4#usize
      · rw [ite_of_pos h4, WP.spec_ok]
      · rw [ite_of_neg h4, WP.spec_ok]
        have : Slice.len a = 16#usize := UScalar.val_eq_imp _ _ (by rw [Slice.len_val]; simpa using h)
        simp [this]

theorem distinct_ok (g : Slice group.NamedGroup) (hg : g.val.Nodup) :
    handshake.distinct g ⦃ b => b = true ⦄ := by
  unfold handshake.distinct handshake.distinct_loop
  have hl : (Slice.len g).val = g.val.length := by rw [Slice.len_val]
  apply WP.spec_bind (Pₘ := fun i : Std.Usize => i.val = g.val.length)
  · apply loop.spec_decr_nat (fun i : Std.Usize => g.val.length - i.val)
      (fun i : Std.Usize => i.val ≤ g.val.length)
    · intro i hi
      unfold handshake.distinct_loop.body
      dsimp only
      by_cases hlt : i < Slice.len g
      swap
      · rw [ite_of_neg hlt, WP.spec_ok]
        have : ¬ i.val < (Slice.len g).val := hlt
        show i.val = _
        omega
      rw [ite_of_pos hlt]
      have hlt' : i.val < g.val.length := by rw [← hl]; exact hlt
      step as ⟨s, hs⟩
      step as ⟨x, hx⟩
      rw [contains_group]; simp only [bind_ok]
      have hs : s.val = g.val.take i.val := by rw [hs]; simp [List.slice]
      have hnot : x ∉ s.val := by
        rw [hs, hx]
        have := List.nodup_iff_getElem?_ne_getElem? |>.mp hg
        intro hm
        obtain ⟨j, hj, hj2⟩ := List.getElem_of_mem hm
        rw [List.length_take] at hj
        have hj' : j < i.val := by omega
        rw [List.getElem_take] at hj2
        exact this j i.val hj' hlt' (by rw [List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem hlt', hj2])
      rw [decide_eq_false hnot]
      simp only [Bool.false_eq_true, ite_false]
      step as ⟨i2, hi2⟩
      refine ⟨by omega, by omega⟩
    · simp
  · rintro i hi
    rw [WP.spec_ok]
    have : i = Slice.len g := UScalar.val_eq_imp _ _ (by rw [hi, hl])
    simp [this]

theorem all_in_ok (a b : Slice group.NamedGroup) (hab : ∀ g ∈ a.val, g ∈ b.val) :
    handshake.all_in a b ⦃ r => r = true ⦄ := by
  unfold handshake.all_in handshake.all_in_loop
  have hl : (Slice.len a).val = a.val.length := by rw [Slice.len_val]
  apply WP.spec_bind (Pₘ := fun i : Std.Usize => i.val = a.val.length)
  · apply loop.spec_decr_nat (fun i : Std.Usize => a.val.length - i.val)
      (fun i : Std.Usize => i.val ≤ a.val.length)
    · intro i hi
      unfold handshake.all_in_loop.body
      dsimp only
      by_cases hlt : i < Slice.len a
      swap
      · rw [ite_of_neg hlt, WP.spec_ok]
        have : ¬ i.val < (Slice.len a).val := hlt
        show i.val = _
        omega
      rw [ite_of_pos hlt]
      have hlt' : i.val < a.val.length := by rw [← hl]; exact hlt
      step as ⟨x, hx⟩
      rw [contains_group]; simp only [bind_ok]
      have hin : x ∈ b.val := hab x (by rw [hx]; exact List.getElem_mem hlt')
      rw [decide_eq_true hin]
      simp only [ite_true]
      step as ⟨i2, hi2⟩
      refine ⟨by omega, by omega⟩
    · simp
  · rintro i hi
    rw [WP.spec_ok]
    have : i = Slice.len a := UScalar.val_eq_imp _ _ (by rw [hi, hl])
    simp [this]

theorem offer_valid_ok (c : client.Config V) (h : OfferValid c) :
    handshake.offer_is_valid c ⦃ b => b = true ⦄ := by
  obtain ⟨⟨⟨s1, s2⟩, ⟨g1, g2⟩, ⟨k1, k2⟩, d1, o1⟩, kd⟩ := h
  have e : ∀ {α : Type} (s : Slice α), core.slice.Slice.is_empty s = ok (decide (s.val = [])) := by
    intro α s
    simp [core.slice.Slice.is_empty]
  have hm : handshake.MAX_SUITES.val = 3 := by simp [handshake.MAX_SUITES]
  have hg : handshake.MAX_GROUPS.val = 6 := by simp [handshake.MAX_GROUPS]
  have hk : group.MAX_KEY_SHARES.val = 3 := by simp [group.MAX_KEY_SHARES]
  have ne : ∀ {α : Type} {l : List α}, 1 ≤ l.length → ¬ decide (l = []) = true := by
    intro α l h hl
    simp only [decide_eq_true_eq] at hl
    rw [hl] at h; simp at h
  unfold handshake.offer_is_valid
  simp only [e, bind_ok]
  rw [if_neg (ne s1)]
  rw [if_pos (show Slice.len c.cipher_suites ≤ handshake.MAX_SUITES from
    (show (Slice.len c.cipher_suites).val ≤ handshake.MAX_SUITES.val by
      rw [Slice.len_val, hm]; exact s2))]
  rw [if_neg (ne g1)]
  rw [if_pos (show Slice.len c.groups ≤ handshake.MAX_GROUPS from
    (show (Slice.len c.groups).val ≤ handshake.MAX_GROUPS.val by
      rw [Slice.len_val, hg]; exact g2))]
  apply WP.spec_bind (distinct_ok _ d1)
  rintro _ rfl
  rw [if_pos rfl, if_neg (ne k1)]
  rw [if_pos (show Slice.len c.key_shares ≤ group.MAX_KEY_SHARES from
    (show (Slice.len c.key_shares).val ≤ group.MAX_KEY_SHARES.val by
      rw [Slice.len_val, hk]; exact k2))]
  apply WP.spec_bind (distinct_ok _ kd)
  rintro _ rfl
  rw [if_pos rfl]
  exact all_in_ok _ _ o1

theorem ecdhe_eq (g : group.NamedGroup) : versions.dual.ecdhe g = ok (decide (Ecdhe g)) := by
  cases g <;> simp [versions.dual.ecdhe, group.NamedGroup.parts, Ecdhe]

/-- `groups_12` keeps at least one group when the configuration has one for ECDHE. -/
theorem groups_12_pos (groups : Slice group.NamedGroup) (k : Nat) (hk : k < groups.val.length)
    (he : Ecdhe groups.val[k]) :
    versions.dual.groups_12 groups ⦃ r => r.2.val ≠ 0 ⦄ := by
  unfold versions.dual.groups_12 versions.dual.groups_12_loop
  apply loop.spec_decr_nat
    (fun (y : Array Std.U16 3#usize × Std.Usize × Std.Usize) => groups.length - y.2.2.val)
    (fun y => y.2.2.val ≤ groups.length ∧ y.2.1.val ≤ 3 ∧ (k < y.2.2.val → y.2.1.val ≠ 0))
  · rintro ⟨out, n, i⟩ ⟨hi, hn, hkn⟩
    simp only at hi hn hkn ⊢
    unfold versions.dual.groups_12_loop.body
    dsimp only
    split
    case isTrue hlt =>
      have hlt' : i.val < groups.length := by scalar_tac
      step with PrfP.get_usize_spec groups i hlt' as ⟨o, ho⟩
      subst ho
      simp only [ecdhe_eq, bind_ok]
      apply WP.spec_bind (Pₘ := fun (q : Array Std.U16 3#usize × Std.Usize) => q.2.val ≤ 3 ∧
        (k < i.val + 1 → q.2.val ≠ 0))
      · split
        · rcases hsm : Array.to_slice_mut out with ⟨s2, tback⟩
          simp only [Array.to_slice_mut, Prod.mk.injEq] at hsm
          obtain ⟨hs2', htback⟩ := hsm
          have hs2 : s2.val = out.val := by rw [← hs2']; simp [Array.to_slice]
          subst htback
          simp only [lift, bind_ok]
          by_cases hn3 : n.val < 3
          · step with PrfP.get_mut_usize_spec s2 n
              (by simp [Slice.length, hs2]; omega) as ⟨o1, back, ho1, hback⟩
            subst ho1
            simp only
            step with code_ok as ⟨slot, _⟩
            step as ⟨n2, hn2⟩
            exact ⟨by omega, fun _ => by omega⟩
          · step with Offer12P.get_mut_none_spec s2 n (by simp [Slice.length, hs2]; omega)
              as ⟨o1, back, ho1, hb⟩
            subst ho1
            simp only [WP.spec_ok]
            exact ⟨hn, fun _ => by omega⟩
        · rename_i hb
          simp only [WP.spec_ok]
          refine ⟨hn, fun h => hkn ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
          · exact h
          · exfalso; apply hb; subst h; simpa [Slice.length] using he
      · rintro ⟨out1, n1⟩ ⟨hn1, hk1⟩
        step as ⟨i1, hi1⟩
        exact ⟨by omega, hn1, fun h => hk1 (by omega), by omega⟩
    case isFalse hlt =>
      simp only [WP.spec_ok]
      exact hkn (by have : ¬ i.val < groups.length := by scalar_tac
                    simp only [Slice.length] at this; omega)
  · simp

/-- A TLS 1.3 suite and a TLS 1.2 suite under the same AEAD. -/
def sameAead : suite.CipherSuite → tls12.CipherSuite12 → Bool
  | .Aes128GcmSha256, .EcdheEcdsaAes128GcmSha256 => true
  | .Aes128GcmSha256, .EcdheRsaAes128GcmSha256 => true
  | .Aes256GcmSha384, .EcdheEcdsaAes256GcmSha384 => true
  | .Aes256GcmSha384, .EcdheRsaAes256GcmSha384 => true
  | .ChaCha20Poly1305Sha256, .EcdheEcdsaChaCha20Poly1305Sha256 => true
  | .ChaCha20Poly1305Sha256, .EcdheRsaChaCha20Poly1305Sha256 => true
  | _, _ => false

theorem aead_cmp {α : Type} (t : suite.CipherSuite) (s : tls12.CipherSuite12)
    (f : Bool → Result α) :
    (do
      let a ← suite.CipherSuite.aead t
      let a1 ← tls12.CipherSuite12.aead s
      let b ← suite.Aead.Insts.CoreCmpPartialEqAead.eq a a1
      f b) = f (sameAead t s) := by
  cases t <;> cases s <;> simp [suite.CipherSuite.aead, tls12.CipherSuite12.aead,
    suite.Aead.Insts.CoreCmpPartialEqAead.eq, sameAead, suite.Aead.read_discriminant]

/-- `offers_aead` finds a configured suite under the AEAD of `s`. -/
theorem offers_aead_true (suites : Slice suite.CipherSuite) (s : tls12.CipherSuite12) (k : Nat)
    (hk : k < suites.val.length) (hs : sameAead suites.val[k] s = true) :
    versions.dual.offers_aead suites s ⦃ b => b = true ⦄ := by
  unfold versions.dual.offers_aead versions.dual.offers_aead_loop
  apply loop.spec_decr_nat (fun (y : Bool × Std.Usize) => suites.length - y.2.val)
    (fun y => y.2.val ≤ suites.length ∧ (k < y.2.val → y.1 = true))
  · rintro ⟨found, i⟩ ⟨hi, hf⟩
    simp only at hi hf ⊢
    unfold versions.dual.offers_aead_loop.body
    dsimp only
    split
    case isTrue hlt =>
      have hlt' : i.val < suites.length := by simpa using hlt
      step with PrfP.get_usize_spec suites i hlt' as ⟨o, ho⟩
      subst ho
      simp only
      rw [aead_cmp]
      apply WP.spec_bind (Pₘ := fun b : Bool => k < i.val + 1 → b = true)
      · split
        · simp
        · rename_i hb
          simp only [WP.spec_ok]
          intro h
          rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
          · exact hf h
          · exfalso; apply hb; subst h; simpa [Slice.length] using hs
      · intro b hb
        step as ⟨i2, hi2⟩
        exact ⟨by omega, fun h => hb (by omega), by omega⟩
    case isFalse hlt =>
      simp only [WP.spec_ok]
      exact hf (by have : ¬ i.val < suites.length := by simpa using hlt
                   simp only [Slice.length] at this; omega)
  · simp

/-- The TLS 1.2 suite of `ALL` under the AEAD of a TLS 1.3 suite. -/
def index12 : suite.CipherSuite → Nat
  | .Aes256GcmSha384 => 0
  | .Aes128GcmSha256 => 1
  | .ChaCha20Poly1305Sha256 => 2

/-- `suites_12` keeps at least one suite when the configuration has any: every TLS 1.3 suite's AEAD
has an ECDHE suite of TLS 1.2. -/
theorem suites_12_pos (suites : Slice suite.CipherSuite) (hne : suites.val ≠ []) :
    versions.dual.suites_12 suites ⦃ r => r.2.val ≠ 0 ⦄ := by
  have h0 : 0 < suites.val.length := List.length_pos_iff.mpr hne
  obtain ⟨t0, ht0⟩ : ∃ t0, suites.val[0] = t0 := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = index12 t0 := ⟨_, rfl⟩
  have hJ3 : J < 3 := by rw [hJ]; cases t0 <;> simp [index12]
  unfold versions.dual.suites_12 versions.dual.suites_12_loop
  have hmax : tls12.handshake.MAX_SUITES_12.val = 6 := by
    unfold tls12.handshake.MAX_SUITES_12; simp [tls12.CipherSuite12.ALL, Array.to_slice]
  apply loop.spec_decr_nat
    (fun (y : Array Std.U16 6#usize × Std.Usize × Std.Usize) => 6 - y.2.2.val)
    (fun y => y.2.2.val ≤ 6 ∧ y.2.1.val ≤ 6 ∧ (J < y.2.2.val → y.2.1.val ≠ 0))
  · rintro ⟨out, n, i⟩ ⟨hi, hn, hc⟩
    simp only at hi hn hc ⊢
    unfold versions.dual.suites_12_loop.body
    split
    case isTrue hlt =>
      have hlt' : i.val < 6 := by rw [← hmax]; simpa using hlt
      have hol : out.val.length = 6 := by simp
      simp only [lift, bind_ok]
      step with PrfP.get_usize_spec (Array.to_slice tls12.CipherSuite12.ALL) i
        (by simp [Array.to_slice, Slice.length, tls12.CipherSuite12.ALL]; omega) as ⟨o, ho⟩
      subst ho
      simp only
      apply WP.spec_bind (Pₘ := fun (q : Array Std.U16 6#usize × Std.Usize) => q.2.val ≤ 6 ∧
        (J < i.val + 1 → q.2.val ≠ 0))
      · apply WP.spec_bind (Pₘ := fun b : Bool => i.val = J → b = true)
        · by_cases hiJ : i.val = J
          · refine WP.spec_mono (offers_aead_true suites _ 0 h0 ?_) fun b hb _ => hb
            rw [ht0]
            cases t0 <;> simp [hiJ, hJ, index12, Array.to_slice, tls12.CipherSuite12.ALL,
              sameAead]
          · exact WP.spec_mono (Offer12P.offers_aead_ok suites _) fun b _ h => absurd h hiJ
        intro b hb
        split
        · rcases hsm : Array.to_slice_mut out with ⟨s2, tback⟩
          simp only [Array.to_slice_mut, Prod.mk.injEq] at hsm
          obtain ⟨hs2', htback⟩ := hsm
          have hs2 : s2.val = out.val := by rw [← hs2']; simp [Array.to_slice]
          subst htback
          by_cases hn6 : n.val < 6
          · step with PrfP.get_mut_usize_spec s2 n
              (by simp [Slice.length, hs2]; omega) as ⟨o1, back, ho1, hback⟩
            subst ho1
            simp only
            step with Offer12P.code_mem as ⟨slot, hslot⟩
            step as ⟨n2, hn2⟩
            exact ⟨by omega, fun _ => by omega⟩
          · step with Offer12P.get_mut_none_spec s2 n (by simp [Slice.length, hs2]; omega)
              as ⟨o1, back, ho1, hb⟩
            subst ho1
            simp only [WP.spec_ok]
            exact ⟨hn, fun _ => by omega⟩
        · rename_i hbf
          simp only [WP.spec_ok]
          refine ⟨hn, fun h => hc ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
          · exact h
          · exact absurd (hb h.symm) hbf
      · rintro ⟨out1, n1⟩ ⟨hn1, hc1⟩
        step as ⟨i1, hi1⟩
        exact ⟨by omega, hn1, fun h => hc1 (by omega), by omega⟩
    case isFalse hlt =>
      simp only [WP.spec_ok]
      exact hc (by have : ¬ i.val < 6 := by rw [← hmax]; simpa using hlt
                   omega)
  · simp

/-- Both of two specifications of one computation. -/
theorem spec_and {α : Type} {m : Result α} {p q : α → Prop} (hp : m ⦃ p ⦄) (hq : m ⦃ q ⦄) :
    m ⦃ x => p x ∧ q x ⦄ := by
  obtain ⟨a, ha, h1⟩ := ok_of_spec hp
  rw [ha] at hq ⊢
  rw [WP.spec_ok] at hq ⊢
  exact ⟨h1, hq⟩

/-- The octets of `n` octets of a handshake message sent as plaintext records: 2^14 octets to a
record and 5 octets of header to each (RFC 8446 section 5.1). -/
def recordsLen (n : Nat) : Nat := n + 5 * ((n + 2 ^ 14 - 1) / 2 ^ 14)

theorem fragment_end_eq (at_ len : Std.Usize) (h : at_.val < len.val) :
    connection.fragment_end at_ len ⦃ e => e.val = min (at_.val + 2 ^ 14) len.val ⦄ := by
  unfold connection.fragment_end
  step as ⟨i, hi⟩
  step with RecordP.max_plaintext_spec as ⟨m, hm⟩
  have e14 : (2 : Nat) ^ 14 = 16384 := by norm_num
  split
  · rename_i hgt
    have hgt : m.val < i.val := hgt
    step as ⟨e, he⟩
    rw [Nat.min_def]; split <;> omega
  · rename_i hgt
    have hgt : ¬ m.val < i.val := hgt
    rw [WP.spec_ok, Nat.min_def]; split <;> omega

/-- `send_plaintext_handshake` runs out of room only when the message's records do not fit after
the octets already queued. -/
theorem send_plaintext_room (inst : provider.Provider P H K E D) (io : connection.Io P H K E D)
    (h : io.out.val.length ≤ outCap) (msg : Slice Std.U8) (version : Std.U16) :
    connection.Io.send_plaintext_handshake inst io msg version ⦃ x => match x.1 with
      | .Ok _ => True
      | .Err e => e = .BufferFull ∧ outCap < io.out.val.length + recordsLen msg.val.length ⦄ := by
  have e14 : (2 : Nat) ^ 14 = 16384 := by norm_num
  unfold connection.Io.send_plaintext_handshake connection.Io.send_plaintext_handshake_loop
  apply loop.spec_decr_nat
    (fun x : connection.Io P H K E D × Std.Usize × core.result.Result Unit error.Error =>
      msg.val.length - x.2.1.val)
    (fun x => x.1.out.val.length ≤ outCap ∧ x.2.1.val ≤ msg.val.length ∧ match x.2.2 with
      | .Ok _ => x.1.out.val.length = io.out.val.length + x.2.1.val +
            5 * ((x.2.1.val + 2 ^ 14 - 1) / 2 ^ 14) ∧
          (x.2.1.val = msg.val.length ∨ x.2.1.val % 2 ^ 14 = 0)
      | .Err e => e = .BufferFull ∧ outCap < io.out.val.length + recordsLen msg.val.length)
  · rintro ⟨io1, at_, res⟩ ⟨h1, h5, h6⟩
    dsimp only at h1 h5 h6 ⊢
    unfold connection.Io.send_plaintext_handshake_loop.body
    cases res with
    | Err e =>
      simp only [core.result.Result.is_ok, bind_ok, Bool.false_eq_true, ite_false, WP.spec_ok]
      exact h6
    | Ok u =>
      simp only [core.result.Result.is_ok, bind_ok, ite_true]
      have hl : (Slice.len msg).val = msg.val.length := by rw [Slice.len_val]
      by_cases hlt : at_ < Slice.len msg
      swap
      · rw [ite_of_neg hlt, WP.spec_ok]
        trivial
      rw [ite_of_pos hlt]
      have hlt' : at_.val < (Slice.len msg).val := hlt
      step with fragment_end_eq at_ (Slice.len msg) hlt' as ⟨e, he⟩
      step as ⟨s, hs, hsl⟩
      have hsl : s.val.length = e.val - at_.val := hsl
      step with plaintext_record_spec inst io1 h1 .Handshake version s (by omega)
        as ⟨r, io2, q1, q2, q3, q4, q5⟩
      obtain ⟨g1, g2⟩ := h6
      have hat : at_.val % 2 ^ 14 = 0 := by rcases g2 with g2 | g2 <;> omega
      refine ⟨q1, by omega, ?_, by omega⟩
      cases r with
      | Err e' =>
        obtain ⟨q5, -, q7⟩ := q5
        refine ⟨q5, ?_⟩
        unfold recordsLen
        omega
      | Ok u =>
        have hsz := congrArg ByteArray.size q5
        rw [ByteArray.size_append, Send12P.encode_record_size, bs_size, bs_size, bs_size] at hsz
        refine ⟨by omega, ?_⟩
        omega
  · refine ⟨h, by simp, ?_, by simp⟩
    simp

/-- A specification that holds when `Q` does, with a total one. -/
theorem spec_imp {α : Type} {m : Result α} {Q : Prop} {p : α → Prop} (h : Q → m ⦃ p ⦄)
    (ht : m ⦃ fun _ => True ⦄) : m ⦃ x => Q → p x ⦄ := by
  by_cases hq : Q
  · exact WP.spec_mono (h hq) fun x hx _ => hx
  · exact WP.spec_mono ht fun x _ h => absurd h hq

theorem protocols_or (alpn : Slice (Slice Std.U8)) :
    client.protocols_are_valid (Shared0T.Insts.CoreConvertAsRef
      (Slice.Insts.CoreConvertAsRefSlice Std.U8)) alpn ⦃ b => AlpnOk alpn → b = true ⦄ :=
  spec_imp (protocols_ok alpn) (WP.spec_mono (protocols_spec alpn) fun _ _ => trivial)

theorem name_or (n : client.ServerName) :
    client.ServerName.is_valid n ⦃ b => NameOk n → b = true ⦄ :=
  spec_imp (name_ok n) (WP.spec_mono (name_valid_spec n) fun _ _ => trivial)

theorem offer_valid_or (c : client.Config V) :
    handshake.offer_is_valid c ⦃ b => OfferValid c → b = true ⦄ :=
  spec_imp (offer_valid_ok c) (WP.spec_mono (offer_is_valid_spec c) fun _ _ => trivial)

theorem suites_12_or (suites : Slice suite.CipherSuite) :
    versions.dual.suites_12 suites ⦃ r => suites.val ≠ [] → r.2.val ≠ 0 ⦄ :=
  spec_imp (suites_12_pos suites) (WP.spec_mono (Offer12P.suites_12_spec suites) fun _ _ => trivial)

theorem groups_12_or (groups : Slice group.NamedGroup) :
    versions.dual.groups_12 groups ⦃ r => (∃ g ∈ groups.val, Ecdhe g) → r.2.val ≠ 0 ⦄ := by
  refine spec_imp (fun ⟨g, hg, he⟩ => ?_) (WP.spec_mono (groups_12_spec groups) fun _ _ => trivial)
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
  exact groups_12_pos groups k hk he

end TlsClient.DualP
