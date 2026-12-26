import TlsClient.Proofs.Refuse

/-!
# The ClientHello's size

Every ClientHello the construction draws encodes, in at most one record's 2^14 octets (RFC 8446
section 5.1): the two-version hello of `versions::hello::encode` (`dual_hello_size`) and the TLS 1.3
hello of `State::start` (`built_hello_size`), for the ALPN list and server name that `Client::new`
checks. Each extension's length is bounded (section 4.2), and their sum with the fixed fields is
below 2^14.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.DualP

open TlsClient.EncodeP TlsClient.SessionP TlsClient.ChecksP
open Tls.Spec (EncodeError)

/-- `E` encodes to between `lo` and `hi` octets. -/
def Rng (E : Except EncodeError ByteArray) (lo hi : Nat) : Prop :=
  ∃ b, E = .ok b ∧ lo ≤ b.size ∧ b.size ≤ hi

theorem rng_mono {E : Except EncodeError ByteArray} {lo hi lo' hi' : Nat} (h : Rng E lo hi)
    (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : Rng E lo' hi' := by
  obtain ⟨b, hb, l, u⟩ := h
  exact ⟨b, hb, by omega, by omega⟩

theorem ubytes_size (w x : Nat) : (Tls.Spec.uintBytes w x).size = w := by
  simp [Tls.Spec.uintBytes, ByteArray.size]

theorem rng_uint {w x : Nat} (h : x < 256 ^ w) : Rng (Tls.Spec.Encoder.uint w x) w w :=
  ⟨_, uint_fwd h, by rw [ubytes_size], by rw [ubytes_size]⟩

theorem rng_vector {floor ceiling : Nat} {b : ByteArray} (hf : floor ≤ b.size)
    (hc : b.size ≤ ceiling) :
    Rng (Tls.Spec.Encoder.vector floor ceiling b) (Tls.Spec.lengthWidth ceiling + b.size)
      (Tls.Spec.lengthWidth ceiling + b.size) := by
  unfold Tls.Spec.Encoder.vector
  rw [if_neg (by omega), if_neg (by omega)]
  exact ⟨_, rfl, by simp [ByteArray.size_append, ubytes_size],
    by simp [ByteArray.size_append, ubytes_size]⟩

theorem rng_vector' {floor ceiling lo hi : Nat} {b : ByteArray} (hb : lo ≤ b.size ∧ b.size ≤ hi)
    (hf : floor ≤ lo) (hc : hi ≤ ceiling) :
    Rng (Tls.Spec.Encoder.vector floor ceiling b) (Tls.Spec.lengthWidth ceiling + lo)
      (Tls.Spec.lengthWidth ceiling + hi) :=
  rng_mono (rng_vector (by omega) (by omega)) (by omega) (by omega)

theorem mapM_encAll {T : Type} {f : T → Except EncodeError ByteArray} :
    ∀ {l : List T} {b : ByteArray}, encAll f l = .ok b →
      ∃ bs, l.mapM f = .ok bs ∧ Tls.Spec.concatAll bs = b
  | [], b, h => ⟨[], rfl, by rw [← ok_inj h]; rfl⟩
  | x :: l, b, h => by
    obtain ⟨a, c, ha, hc, rfl⟩ := encAll_cons_inv h
    obtain ⟨bs, hbs, hcb⟩ := mapM_encAll hc
    refine ⟨a :: bs, ?_, by rw [concatAll_cons, hcb]⟩
    rw [List.mapM_cons, ha, hbs]; rfl

/-- `l`'s entries, encoded one after another, take between `lo` and `hi` octets. -/
def RngL {T : Type} (f : T → Except EncodeError ByteArray) (l : List T) (lo hi : Nat) : Prop :=
  Rng (encAll f l) lo hi

theorem rngl_nil {T : Type} (f : T → Except EncodeError ByteArray) : RngL f [] 0 0 :=
  ⟨_, rfl, by simp, by simp⟩

theorem rngl_cons {T : Type} {f : T → Except EncodeError ByteArray} {x : T} {l : List T}
    {a b c d : Nat} (hx : Rng (f x) a b) (hl : RngL f l c d) : RngL f (x :: l) (a + c) (b + d) := by
  obtain ⟨u, hu, u1, u2⟩ := hx
  obtain ⟨v, hv, v1, v2⟩ := hl
  refine ⟨u ++ v, by simp only [encAll, hu, hv], ?_, ?_⟩ <;>
    simp only [ByteArray.size_append] <;> omega

theorem rngl_one {T : Type} {f : T → Except EncodeError ByteArray} {x : T} {a b : Nat}
    (hx : Rng (f x) a b) : RngL f [x] a b := by
  simpa using rngl_cons hx (rngl_nil f)

theorem rngl_append {T : Type} {f : T → Except EncodeError ByteArray} {l1 l2 : List T}
    {a b c d : Nat} (h1 : RngL f l1 a b) (h2 : RngL f l2 c d) : RngL f (l1 ++ l2) (a + c) (b + d) := by
  obtain ⟨u, hu, u1, u2⟩ := h1
  obtain ⟨v, hv, v1, v2⟩ := h2
  refine ⟨u ++ v, encAll_append_fwd hu hv, ?_, ?_⟩ <;>
    simp only [ByteArray.size_append] <;> omega

theorem rngl_mono {T : Type} {f : T → Except EncodeError ByteArray} {l : List T}
    {lo hi lo' hi' : Nat} (h : RngL f l lo hi) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : RngL f l lo' hi' :=
  rng_mono h h1 h2

theorem rngl_all {T : Type} {f : T → Except EncodeError ByteArray} {lo hi : Nat} :
    ∀ {l : List T}, (∀ x ∈ l, Rng (f x) lo hi) → RngL f l (lo * l.length) (hi * l.length)
  | [], _ => by simpa using rngl_nil f
  | x :: l, h => by
    have := rngl_cons (h x List.mem_cons_self)
      (rngl_all (l := l) (fun y hy => h y (List.mem_cons_of_mem _ hy)))
    simp only [List.length_cons, Nat.mul_succ]
    exact rngl_mono this (by omega) (by omega)

theorem rng_vectorOf {T : Type} {f : T → Except EncodeError ByteArray} {l : List T}
    {floor ceiling lo hi : Nat} (h : RngL f l lo hi) (hf : floor ≤ lo) (hc : hi ≤ ceiling) :
    Rng (l.mapM f >>= fun bs => Tls.Spec.Encoder.vectorOf floor ceiling bs)
      (Tls.Spec.lengthWidth ceiling + lo) (Tls.Spec.lengthWidth ceiling + hi) := by
  obtain ⟨b, hb, l1, l2⟩ := h
  obtain ⟨bs, hbs, hcb⟩ := mapM_encAll hb
  rw [hbs]
  show Rng (Tls.Spec.Encoder.vector floor ceiling (Tls.Spec.concatAll bs)) _ _
  rw [hcb]
  exact rng_vector' ⟨l1, l2⟩ hf hc

theorem rng_u16Vector {floor ceiling : Nat} {xs : List Nat} (hx : ∀ x ∈ xs, x < 2 ^ 16)
    (hf : floor ≤ 2 * xs.length) (hc : 2 * xs.length ≤ ceiling) :
    Rng (Tls.Spec.Encoder.u16Vector floor ceiling xs) (Tls.Spec.lengthWidth ceiling + 2 * xs.length)
      (Tls.Spec.lengthWidth ceiling + 2 * xs.length) := by
  have h := rngl_all (f := Tls.Spec.Encoder.uint 2) (fun x hm => rng_uint (w := 2)
    (by have := hx x hm; omega))
  exact rng_vectorOf h hf hc

theorem lw16 : Tls.Spec.lengthWidth (2 ^ 16 - 1) = 2 := by decide
theorem lw16' : Tls.Spec.lengthWidth (2 ^ 16 - 2) = 2 := by decide
theorem lw255 : Tls.Spec.lengthWidth 255 = 1 := by decide
theorem lw254 : Tls.Spec.lengthWidth 254 = 1 := by decide
theorem lw32 : Tls.Spec.lengthWidth 32 = 1 := by decide

/-- Section 4.2's `Extension`: two octets of type, two of length, then the data. -/
theorem rng_ext {v : Tls.Spec.ExtensionValue} {lo hi : Nat}
    (hd : Rng (Tls.Spec.encodeExtensionData v) lo hi) (hc : hi ≤ 2 ^ 16 - 1)
    (ht : v.type < 2 ^ 16) : Rng (Tls.Spec.encodeExtension v) (4 + lo) (4 + hi) := by
  obtain ⟨d, hd, l1, l2⟩ := hd
  obtain ⟨t, h1, t1, t2⟩ := rng_uint (w := 2) (x := v.type) (by omega)
  obtain ⟨c, h2, c1, c2⟩ := rng_vector (floor := 0) (ceiling := 2 ^ 16 - 1) (b := d) (by omega)
    (by omega)
  rw [lw16] at c1 c2
  unfold Tls.Spec.encodeExtension
  rw [h1]
  refine ⟨t ++ c, ?_, ?_, ?_⟩
  · show (Tls.Spec.encodeExtensionData v >>= fun d => Tls.Spec.Encoder.vector 0 (2 ^ 16 - 1) d >>=
      fun x => pure (t ++ x)) = _
    rw [hd]; show (Tls.Spec.Encoder.vector 0 (2 ^ 16 - 1) d >>= fun x => pure (t ++ x)) = _
    rw [h2]; rfl
  all_goals simp only [ByteArray.size_append]; omega

/-- RFC 6066 section 3's `server_name` with one `host_name` of 1 to 255 octets. -/
theorem rng_sni {n : ByteArray} (h1 : 1 ≤ n.size) (h2 : n.size ≤ 255) :
    Rng (Tls.Spec.encodeExtension (.serverNameList [⟨0, n⟩])) 10 264 := by
  have hs : Rng (Tls.Spec.encodeServerName ⟨0, n⟩) (3 + n.size) (3 + n.size) := by
    obtain ⟨t, ht, t1, t2⟩ := rng_uint (w := 1) (x := 0) (by omega)
    obtain ⟨c, hc, c1, c2⟩ := rng_vector (floor := 1) (ceiling := 2 ^ 16 - 1) (b := n) h1 (by omega)
    rw [lw16] at c1 c2
    refine ⟨t ++ c, ?_, ?_, ?_⟩
    · unfold Tls.Spec.encodeServerName
      rw [ht]; show (Tls.Spec.Encoder.vector 1 (2 ^ 16 - 1) n >>= fun x => pure (t ++ x)) = _
      rw [hc]; rfl
    all_goals simp only [ByteArray.size_append]; omega
  have hd := rng_vectorOf (floor := 1) (ceiling := 2 ^ 16 - 1) (rngl_one hs) (by omega) (by omega)
  rw [lw16] at hd
  exact rng_mono (rng_ext hd (by omega) (by simp only [Tls.Spec.ExtensionValue.type]; decide)) (by omega) (by omega)

/-- Section 4.2.1's `supported_versions` with `k` versions. -/
theorem rng_versions {vs : List Nat} (hv : ∀ x ∈ vs, x < 2 ^ 16) (h1 : 1 ≤ vs.length)
    (h2 : vs.length ≤ 2) :
    Rng (Tls.Spec.encodeExtension (.supportedVersionsClient vs)) 7 9 := by
  have hd := rng_u16Vector (floor := 2) (ceiling := 254) hv (by omega) (by omega)
  rw [lw254] at hd
  exact rng_mono (rng_ext (v := .supportedVersionsClient vs) hd (by omega) (by simp only [Tls.Spec.ExtensionValue.type]; decide))
    (by omega) (by omega)

/-- Section 4.2.7's `supported_groups` with 1 to 6 groups. -/
theorem rng_groups {gs : List Nat} (hv : ∀ x ∈ gs, x < 2 ^ 16) (h1 : 1 ≤ gs.length)
    (h2 : gs.length ≤ 6) :
    Rng (Tls.Spec.encodeExtension (.supportedGroups gs)) 8 18 := by
  have hd := rng_u16Vector (floor := 2) (ceiling := 2 ^ 16 - 1) hv (by omega) (by omega)
  rw [lw16] at hd
  exact rng_mono (rng_ext (v := .supportedGroups gs) hd (by omega) (by simp only [Tls.Spec.ExtensionValue.type]; decide))
    (by omega) (by omega)

/-- Section 4.2.3's `signature_algorithms` with 1 to 12 schemes. -/
theorem rng_schemes {ss : List Nat} (hv : ∀ x ∈ ss, x < 2 ^ 16) (h1 : 1 ≤ ss.length)
    (h2 : ss.length ≤ 12) :
    Rng (Tls.Spec.encodeExtension (.signatureAlgorithms ss)) 8 30 := by
  have hd := rng_u16Vector (floor := 2) (ceiling := 2 ^ 16 - 2) hv (by omega) (by omega)
  rw [lw16'] at hd
  exact rng_mono (rng_ext (v := .signatureAlgorithms ss) hd (by omega) (by simp only [Tls.Spec.ExtensionValue.type]; decide))
    (by omega) (by omega)

/-- Section 4.2.8's `KeyShareEntry`: two octets of group, two of length, the public value. -/
theorem rng_entry {e : Tls.Spec.KeyShareEntry} (g1 : e.group < 2 ^ 16)
    (k1 : 1 ≤ e.keyExchange.size) (k2 : e.keyExchange.size ≤ 2 ^ 16 - 1) :
    Rng (Tls.Spec.encodeKeyShareEntry e) (4 + e.keyExchange.size) (4 + e.keyExchange.size) := by
  obtain ⟨t, ht, t1, t2⟩ := rng_uint (w := 2) (x := e.group) (by omega)
  obtain ⟨c, hc, c1, c2⟩ := rng_vector (floor := 1) (ceiling := 2 ^ 16 - 1) (b := e.keyExchange)
    k1 k2
  rw [lw16] at c1 c2
  refine ⟨t ++ c, ?_, ?_, ?_⟩
  · unfold Tls.Spec.encodeKeyShareEntry
    rw [ht]; show (Tls.Spec.Encoder.vector 1 (2 ^ 16 - 1) e.keyExchange >>=
      fun x => pure (t ++ x)) = _
    rw [hc]; rfl
  all_goals simp only [ByteArray.size_append]; omega

/-- Section 4.2.8's `key_share` with entries of `lo` to `hi` octets in all. -/
theorem rng_shares_by {es : List Tls.Spec.KeyShareEntry} {lo hi : Nat}
    (hl : RngL Tls.Spec.encodeKeyShareEntry es lo hi) (hh : hi ≤ 2 ^ 16 - 3) :
    Rng (Tls.Spec.encodeExtension (.keyShareClient es)) (6 + lo) (6 + hi) := by
  have hd := rng_vectorOf (floor := 0) (ceiling := 2 ^ 16 - 1) hl (by omega) (by omega)
  rw [lw16] at hd
  exact rng_mono (rng_ext (v := .keyShareClient es) hd (by omega)
    (by simp only [Tls.Spec.ExtensionValue.type]; decide)) (by omega) (by omega)

/-- Section 4.2.8's `key_share` with at most three entries of 1 to 1665 octets. -/
theorem rng_shares {es : List Tls.Spec.KeyShareEntry}
    (he : ∀ e ∈ es, e.group < 2 ^ 16 ∧ 1 ≤ e.keyExchange.size ∧ e.keyExchange.size ≤ 1665)
    (h3 : es.length ≤ 3) :
    Rng (Tls.Spec.encodeExtension (.keyShareClient es)) 6 5013 := by
  have hl : RngL Tls.Spec.encodeKeyShareEntry es (5 * es.length) (1669 * es.length) := by
    refine rngl_all fun e hm => ?_
    obtain ⟨g1, k1, k2⟩ := he e hm
    exact rng_mono (rng_entry g1 k1 (by omega)) (by omega) (by omega)
  exact rng_mono (rng_shares_by hl (by omega)) (by omega) (by omega)

/-- RFC 7301 section 3.1's `application_layer_protocol_negotiation` with 1 to 8 names of 1 to 255
octets. -/
theorem rng_alpn {ps : List ByteArray} (hp : ∀ p ∈ ps, 1 ≤ p.size ∧ p.size ≤ 255)
    (h1 : 1 ≤ ps.length) (h8 : ps.length ≤ 8) :
    Rng (Tls.Spec.encodeExtension (.alpn ps)) 8 2054 := by
  have hl : RngL (Tls.Spec.Encoder.vector 1 255) ps (2 * ps.length) (256 * ps.length) := by
    refine rngl_all fun p hm => ?_
    have := rng_vector (floor := 1) (ceiling := 255) (hp p hm).1 (hp p hm).2
    rw [lw255] at this
    exact rng_mono this (by have := (hp p hm).1; omega) (by have := (hp p hm).2; omega)
  have hd := rng_vectorOf (floor := 2) (ceiling := 2 ^ 16 - 1) hl (by omega) (by omega)
  rw [lw16] at hd
  exact rng_mono (rng_ext (v := .alpn ps) hd (by omega) (by simp only [Tls.Spec.ExtensionValue.type]; decide)) (by omega) (by omega)

/-- An extension of fixed data. -/
theorem rng_opaque (t : Nat) (d : ByteArray) (ht : t < 2 ^ 16) (hd : d.size ≤ 2 ^ 16 - 1) :
    Rng (Tls.Spec.encodeExtension (.opaque t d)) (4 + d.size) (4 + d.size) :=
  rng_ext (v := .opaque t d) ⟨d, rfl, le_refl _, le_refl _⟩ hd ht

/-- Section 4.1.2's `ClientHello` handshake message: fixed fields of 76 octets at most, the suites,
and the extension block of 8 to 16000 octets. -/
theorem hello_size (ch : Tls.Spec.ClientHello) {lo hi : Nat} (hr : ch.random.size = 32)
    (hs : ch.legacySessionId.size ≤ 32) (hc : ch.legacyCompressionMethods = Tls.Spec.u8 0)
    (hsu : ∀ x ∈ ch.cipherSuites, x < 2 ^ 16) (hn : 1 ≤ ch.cipherSuites.length)
    (hn' : ch.cipherSuites.length ≤ 16)
    (hx : RngL Tls.Spec.encodeExtension ch.extensions lo hi) (h8 : 8 ≤ lo) (hh : hi ≤ 16000) :
    ∃ c, Tls.Spec.encodeClientHello ch = .ok c ∧ c.size ≤ hi + 120 := by
  obtain ⟨v, hv, v1, v2⟩ := rng_uint (w := 2) (x := 0x0303) (by omega)
  obtain ⟨s, hs', -, s2⟩ := rng_vector (floor := 0) (ceiling := 32) (b := ch.legacySessionId)
    (by omega) hs
  obtain ⟨u, hu, -, u2⟩ := rng_u16Vector (floor := 2) (ceiling := 2 ^ 16 - 2) hsu (by omega)
    (by omega)
  obtain ⟨m, hm, -, m2⟩ := rng_vector (floor := 1) (ceiling := 255)
    (b := ch.legacyCompressionMethods) (by rw [hc, u8_size]) (by rw [hc, u8_size]; omega)
  obtain ⟨x, hx', x1, x2⟩ := rng_vectorOf (floor := 8) (ceiling := 2 ^ 16 - 1) hx h8 (by omega)
  rw [lw32] at s2
  rw [lw16'] at u2
  rw [lw255, hc, u8_size] at m2
  rw [lw16] at x1 x2
  have hb : Tls.Spec.encodeClientHelloBody ch =
      .ok (v ++ ch.random ++ s ++ u ++ m ++ x) := by
    unfold Tls.Spec.encodeClientHelloBody Tls.Spec.encodeExtensions
    simp only [hr, ne_eq, not_true_eq_false, ite_false]
    rw [hv]
    show (Tls.Spec.Encoder.vector 0 32 ch.legacySessionId >>= fun a =>
      Tls.Spec.Encoder.u16Vector 2 (2 ^ 16 - 2) ch.cipherSuites >>= fun b =>
      Tls.Spec.Encoder.vector 1 255 ch.legacyCompressionMethods >>= fun c =>
      (ch.extensions.mapM Tls.Spec.encodeExtension >>= fun bs =>
        Tls.Spec.Encoder.vectorOf 8 (2 ^ 16 - 1) bs) >>= fun d =>
      pure (v ++ ch.random ++ a ++ b ++ c ++ d)) = _
    rw [hs', hu, hm, hx']; rfl
  have hbs : (v ++ ch.random ++ s ++ u ++ m ++ x).size ≤ hi + 116 := by
    simp only [ByteArray.size_append]; omega
  obtain ⟨t, ht, -, t2⟩ := rng_uint (w := 1) (x := 1) (by omega)
  obtain ⟨l, hl, -, l2⟩ := rng_uint (w := 3) (x := (v ++ ch.random ++ s ++ u ++ m ++ x).size)
    (by omega)
  refine ⟨t ++ l ++ (v ++ ch.random ++ s ++ u ++ m ++ x), ?_, ?_⟩
  · unfold Tls.Spec.encodeClientHello Tls.Spec.encodeHandshake
    rw [hb]
    show (Tls.Spec.Encoder.uint 1 Tls.Spec.HandshakeType.clientHello >>= fun a =>
      Tls.Spec.Encoder.uint 3 (v ++ ch.random ++ s ++ u ++ m ++ x).size >>= fun b =>
      pure (a ++ b ++ (v ++ ch.random ++ s ++ u ++ m ++ x))) = _
    rw [show Tls.Spec.HandshakeType.clientHello = 1 from rfl, ht, hl]; rfl
  · simp only [ByteArray.size_append] at hbs ⊢; omega

theorem rng_opt_sni {o : Option (Slice Std.U8)}
    (h : ∀ s, o = some s → 1 ≤ s.val.length ∧ s.val.length ≤ 255) :
    RngL Tls.Spec.encodeExtension (match (generalizing := false) o with
      | none => []
      | some s => [.serverNameList [⟨0, bs s.val⟩]]) 0 264 := by
  split
  · exact rngl_mono (rngl_nil _) (le_refl _) (by omega)
  · rename_i s
    obtain ⟨h1, h2⟩ := h s rfl
    exact rngl_mono (rngl_one (rng_sni (n := bs s.val) (by rw [bs_size]; omega)
      (by rw [bs_size]; omega))) (by omega) (le_refl _)

theorem rng_opt_alpn (alpn : Slice (Slice Std.U8)) (h : AlpnOk alpn) :
    RngL Tls.Spec.encodeExtension
      (if alpn.val = [] then [] else [.alpn (alpn.val.map fun s => bs s.val)]) 0 2054 := by
  split
  · exact rngl_mono (rngl_nil _) (le_refl _) (by omega)
  · rename_i hne
    obtain ⟨h8, hall⟩ := h
    have h1 : 1 ≤ alpn.val.length := by
      cases hl : alpn.val with
      | nil => exact absurd hl hne
      | cons _ _ => simp
    refine rngl_mono (rngl_one (rng_alpn ?_ (by simpa using h1) (by simpa using h8))) (by omega)
      (le_refl _)
    intro p hp
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
    rw [bs_size]; exact hall s hs

theorem u16_lt (x : Std.U16) : x.val < 2 ^ 16 := by have := x.hBounds; scalar_tac

theorem u16s_lt (l : List Std.U16) : ∀ x ∈ l.map (·.val), x < 2 ^ 16 := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  exact u16_lt y

/-- `versions::hello::encode`'s ClientHello encodes, in one record (RFC 8446 section 5.1), for 1
to 3 TLS 1.3 suites, at most 6 TLS 1.2 suites, 1 to 6 groups, at most three key shares of 1 to 1665
octets, 1 to 12 signature schemes, a server name of 1 to 255 octets, an ALPN list that
`Client::new` accepts, and no cookie. -/
theorem dual_hello_size (f : messages.ClientHelloFields) (s12 : Slice Std.U16)
    (hs : 1 ≤ f.cipher_suites.val.length ∧ f.cipher_suites.val.length ≤ 3)
    (hg : 1 ≤ f.groups.val.length ∧ f.groups.val.length ≤ 6)
    (hk : ∀ k ∈ f.key_shares.val, 1 ≤ k.key_exchange.val.length ∧ k.key_exchange.val.length ≤ 1665)
    (hk3 : f.key_shares.val.length ≤ 3)
    (hn : ∀ s, f.server_name = some s → 1 ≤ s.val.length ∧ s.val.length ≤ 255)
    (hsc : 1 ≤ f.signature_schemes.val.length ∧ f.signature_schemes.val.length ≤ 12)
    (ha : AlpnOk f.alpn) (hc : f.cookie = none) (h12 : s12.val.length ≤ 6) :
    ∃ c, Tls.Spec.encodeClientHello (dualHelloOf f s12) = .ok c ∧ c.size ≤ 2 ^ 14 := by
  have hx : RngL Tls.Spec.encodeExtension (dualExtensionsOf f) 8 7400 := by
    unfold dualExtensionsOf
    rw [hc]
    have e1 := rng_opt_sni hn
    have e2 := rng_versions (vs := [0x0304, 0x0303]) (by decide) (by decide) (by decide)
    have e3 := rng_groups (u16s_lt f.groups.val) (by simpa using hg.1) (by simpa using hg.2)
    have e4 := rng_shares (es := f.key_shares.val.map shareOf) (by
      intro e he
      obtain ⟨k, hk', rfl⟩ := List.mem_map.mp he
      obtain ⟨k1, k2⟩ := hk k hk'
      exact ⟨u16_lt k.group, by simp [shareOf]; omega, by simp [shareOf]; omega⟩)
      (by simpa using hk3)
    have e5 := rng_schemes (u16s_lt f.signature_schemes.val) (by simpa using hsc.1)
      (by simpa using hsc.2)
    have e6 := rng_opt_alpn f.alpn ha
    have e7 := rng_opaque 11 (bs [1#u8, 0#u8]) (by decide) (by simp)
    have e8 := rng_opaque 23 ByteArray.empty (by decide) (by simp)
    have := rngl_append (rngl_append (rngl_append (rngl_append e1
      (rngl_cons e2 (rngl_cons e3 (rngl_cons e4 (rngl_one e5))))) e6)
      (rngl_cons e7 (rngl_one e8))) (rngl_nil Tls.Spec.encodeExtension)
    simp only [bs_size, List.length_cons, List.length_nil, ByteArray.size_empty] at this
    exact rngl_mono this (by omega) (by omega)
  obtain ⟨c, hc', hs'⟩ := hello_size (dualHelloOf f s12) (by simp [dualHelloOf])
    (by simp [dualHelloOf]) rfl
    (by
      intro x hx
      simp only [dualHelloOf, List.mem_append, List.mem_map, List.mem_singleton] at hx
      rcases hx with (⟨y, -, rfl⟩ | ⟨y, -, rfl⟩) | rfl
      · exact u16_lt y
      · exact u16_lt y
      · decide)
    (by simp [dualHelloOf]; omega) (by simp [dualHelloOf]; omega) hx (by omega) (by omega)
  exact ⟨c, hc', by omega⟩

theorem of_mem_zip {α β γ : Type} {f : α → β → γ} :
    ∀ {l1 : List α} {l2 : List β} {x : γ}, x ∈ List.zipWith f l1 l2 →
      ∃ a ∈ l1, ∃ b ∈ l2, x = f a b
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: l1, b :: l2, x, h => by
    rw [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, List.mem_cons_self, b, List.mem_cons_self, rfl⟩
    · obtain ⟨a', ha, b', hb, rfl⟩ := of_mem_zip h
      exact ⟨a', List.mem_cons_of_mem _ ha, b', List.mem_cons_of_mem _ hb, rfl⟩

/-- `State::start`'s ClientHello encodes, in one record (RFC 8446 section 5.1), for an offer within
its arrays (`OfferOk`), public values of 1 to 1665 octets, the ALPN list and server name that
`Client::new` has checked (`EnvOk`), and no cookie. -/
theorem built_hello_size {P V : Type} (env : handshake.Env P V) (o : handshake.OfferData)
    (pubs : List ByteArray) (ho : OfferOk o) (hq : ∀ q ∈ pubs, 1 ≤ q.size ∧ q.size ≤ 1665)
    (henv : EnvOk env) :
    ∃ c, Tls.Spec.encodeClientHello (builtHello env o (entriesOf o pubs) none) = .ok c ∧
      c.size ≤ 2 ^ 14 := by
  have hsch : verify.OFFERED_SCHEMES.val.length = 12 := by
    rw [verify.OFFERED_SCHEMES.property]; simp
  have hsl : o.suites.val.length = 3 := by rw [o.suites.property]; simp
  have hgl : o.groups.val.length = 6 := by rw [o.groups.property]; simp
  have hshl : o.share_groups.val.length = 3 := by rw [o.share_groups.property]; simp
  obtain ⟨⟨s1, s2⟩, ⟨g1, g2⟩, k3⟩ := ho
  have ha : AlpnOk env.config.alpn := ⟨henv.count, henv.alpn⟩
  have hdns : ∀ s, dnsOf env.server = some s → 1 ≤ s.val.length ∧ s.val.length ≤ 255 := by
    intro s hs
    cases h : env.server with
    | Dns d => rw [h] at hs; cases hs; exact henv.serverName _ h
    | Ip a => rw [h] at hs; cases hs
  have hx : RngL Tls.Spec.encodeExtension (builtHello env o (entriesOf o pubs) none).extensions 8
      7400 := by
    dsimp only [builtHello]
    have e1 := rng_opt_sni hdns
    have e2 := rng_versions (vs := [0x0304]) (by decide) (by decide) (by decide)
    have e3 := rng_groups (u16s_lt (o.groups.val.take o.n_groups.val))
      (by simp [hgl] <;> omega) (by simp [hgl] <;> omega)
    have e4 := rng_shares (es := entriesOf o pubs) (by
      intro e he
      obtain ⟨g, -, q, hq', rfl⟩ := of_mem_zip he
      obtain ⟨q1, q2⟩ := hq q hq'
      exact ⟨u16_lt g, q1, q2⟩)
      (by unfold entriesOf; simp [hshl] <;> omega)
    have e5 := rng_schemes (u16s_lt verify.OFFERED_SCHEMES.val) (by simp [hsch] <;> omega)
      (by simp [hsch] <;> omega)
    have e6 := rng_opt_alpn env.config.alpn ha
    have := rngl_append (rngl_append (rngl_append e1
      (rngl_cons e2 (rngl_cons e3 (rngl_cons e4 (rngl_one e5))))) e6)
      (rngl_nil Tls.Spec.encodeExtension)
    exact rngl_mono this (by omega) (by omega)
  obtain ⟨c, hc', hs'⟩ := hello_size (builtHello env o (entriesOf o pubs) none)
    (by simp [builtHello]) (by simp [builtHello]) rfl (u16s_lt _)
    (by simp [builtHello, hsl] <;> omega) (by simp [builtHello, hsl] <;> omega) hx (by omega) (by omega)
  exact ⟨c, hc', by omega⟩

/-- One record's 2^14 octets take at most 2^14 + 5 octets of output (RFC 8446 section 5.1). -/
theorem records_fit {n : Nat} (h : n ≤ 2 ^ 14) : recordsLen n ≤ outCap := by
  unfold recordsLen outCap; omega

end TlsClient.DualP
