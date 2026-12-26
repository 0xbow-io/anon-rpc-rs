import TlsClient.Proofs.Flight12
import TlsClient.Proofs.Certificates

/-!
# The TLS 1.2 server's Certificate

`handshake::certificate` against `Tls.Spec.Tls12.onCertificate12`. The client rewrites RFC 5246's
certificate list into TLS 1.3's form (`to_tls13_certificate`, `Tls.Spec.Tls12.form13`) and reads it
with TLS 1.3's reader, so the chain it keeps is the list of RFC 5246 section 7.4.2.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.Cert12P

open TlsClient.CodecP TlsClient.MessageP TlsClient.RecordP
open Tls.Spec (Decoder DecodeError Cursor CertificateEntry)
open Tls.Spec.Tls12 (entry13 form13 decodeCertificate12 onCertificate12)

/-! ## Reading at a known position -/

theorem u24_eq (x : Nat) : Tls.Spec.u24 x =
    ⟨#[UInt8.ofNat (x / 256 ^ 2), UInt8.ofNat (x / 256), UInt8.ofNat x]⟩ := by
  apply ByteArray.ext
  apply Array.ext'; simp [Tls.Spec.u24, Tls.Spec.uintBytes, Array.range_succ]

theorem bytesToNat_three (a b c : UInt8) :
    Tls.Spec.bytesToNat ⟨#[a, b, c]⟩ = 256 * (256 * a.toNat + b.toNat) + c.toNat := by
  show 256 * (256 * (256 * 0 + a.toNat) + b.toNat) + c.toNat = _
  omega

theorem bytesToNat_u24 (x : Nat) (h : x < 2 ^ 24) : Tls.Spec.bytesToNat (Tls.Spec.u24 x) = x := by
  rw [u24_eq, bytesToNat_three]
  simp only [UInt8.toNat_ofNat']
  omega

theorem u16_zero : Tls.Spec.u16 0 = ⟨#[0, 0]⟩ := by
  apply ByteArray.ext
  apply Array.ext'; simp [Tls.Spec.u16, Tls.Spec.uintBytes, Array.range_succ]

theorem u8_zero : Tls.Spec.u8 0 = ⟨#[0]⟩ := by
  apply ByteArray.ext
  apply Array.ext'; simp [Tls.Spec.u8, Tls.Spec.uintBytes, Array.range_succ]

theorem bytesToNat_u16_zero : Tls.Spec.bytesToNat (Tls.Spec.u16 0) = 0 := by rw [u16_zero]; rfl

theorem bytesToNat_u8_zero : Tls.Spec.bytesToNat (Tls.Spec.u8 0) = 0 := by rw [u8_zero]; rfl

theorem size_u24 (x : Nat) : (Tls.Spec.u24 x).size = 3 := by rw [u24_eq]; rfl

theorem size_u16_zero : (Tls.Spec.u16 0).size = 2 := by rw [u16_zero]; rfl

theorem size_u8_zero : (Tls.Spec.u8 0).size = 1 := by rw [u8_zero]; rfl

/-- The unread octets of `B` from `p` begin with `X`. -/
def Starts (B : ByteArray) (p : Nat) (X : ByteArray) : Prop :=
  p ≤ B.size ∧ ∃ R, B.data.toList.drop p = X.data.toList ++ R

theorem starts_extract {B : ByteArray} {p : Nat} {X : ByteArray} (h : Starts B p X) :
    B.extract p (p + X.size) = X ∧ p + X.size ≤ B.size := by
  obtain ⟨hp, R, hR⟩ := h
  have hl := congrArg List.length hR
  simp only [List.length_drop, List.length_append, Array.length_toList] at hl
  refine ⟨?_, ?_⟩
  · apply ByteArray.ext
    rw [ByteArray.data_extract]
    apply Array.ext'
    rw [Array.toList_extract, List.extract, Nat.add_sub_cancel_left, hR,
      List.take_left' (by rw [Array.length_toList]; rfl)]
  · simp only [ByteArray.size] at hp ⊢; omega

theorem starts_append {B : ByteArray} {p : Nat} {X Y : ByteArray} (h : Starts B p (X ++ Y)) :
    Starts B p X ∧ Starts B (p + X.size) Y := by
  obtain ⟨hp, R, hR⟩ := h
  simp only [ByteArray.data_append, Array.toList_append, List.append_assoc] at hR
  have hl := congrArg List.length hR
  simp only [List.length_drop, List.length_append, Array.length_toList] at hl
  refine ⟨⟨hp, _, hR⟩, ⟨by simp only [ByteArray.size] at hp ⊢; omega, R, ?_⟩⟩
  rw [← List.drop_drop, hR]
  exact List.drop_left' (by rw [Array.length_toList]; rfl)

theorem starts_self (B : ByteArray) : Starts B 0 B := ⟨Nat.zero_le _, [], by simp⟩

theorem take_at {B : ByteArray} {p : Nat} {X : ByteArray} (h : Starts B p X) :
    StateT.run (Decoder.take X.size) ⟨B, p⟩ = .ok (X, ⟨B, p + X.size⟩) := by
  obtain ⟨he, hle⟩ := starts_extract h
  rw [take_run, ite_of_pos hle, he]

theorem uint_at {B : ByteArray} {p : Nat} {X : ByteArray} (h : Starts B p X) :
    StateT.run (Decoder.uint X.size) ⟨B, p⟩ = .ok (Tls.Spec.bytesToNat X, ⟨B, p + X.size⟩) := by
  rw [uint_run, take_at h]

/-- A vector whose length prefix is `L` (of the width its ceiling sets) and whose contents are
`V`. -/
theorem vector_at {B : ByteArray} {p : Nat} {L V : ByteArray} {floor ceiling : Nat}
    (h : Starts B p (L ++ V)) (hw : L.size = Tls.Spec.lengthWidth ceiling)
    (hn : Tls.Spec.bytesToNat L = V.size) (hf : floor ≤ V.size) (hc : V.size ≤ ceiling) :
    StateT.run (Decoder.vector floor ceiling) ⟨B, p⟩ = .ok (V, ⟨B, p + L.size + V.size⟩) := by
  obtain ⟨hL, hV⟩ := starts_append h
  rw [vector_run, ← hw, uint_at hL]
  simp only [hn, ite_of_pos hf, ite_of_pos hc]
  exact take_at hV

theorem concatAll_cons (x : ByteArray) (xs : List ByteArray) :
    Tls.Spec.concatAll (x :: xs) = x ++ Tls.Spec.concatAll xs := by
  unfold Tls.Spec.concatAll
  suffices ∀ (a : ByteArray) (ys : List ByteArray),
      ys.foldl (· ++ ·) a = a ++ ys.foldl (· ++ ·) ByteArray.empty by
    rw [List.foldl_cons, this, ByteArray.empty_append]
  intro a ys
  induction ys generalizing a with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, ih (ByteArray.empty ++ y), ByteArray.empty_append,
      ByteArray.append_assoc]

/-! ## TLS 1.3's reader on the rewritten list -/

theorem lw255 : Tls.Spec.lengthWidth 255 = 1 := rfl
theorem lw16 : Tls.Spec.lengthWidth (2 ^ 16 - 1) = 2 := rfl
theorem lw24 : Tls.Spec.lengthWidth (2 ^ 24 - 1) = 3 := rfl

/-- An empty extension block. -/
theorem no_extensions_at {B : ByteArray} {q : Nat} (h : Starts B q (Tls.Spec.u16 0)) :
    StateT.run (Tls.Spec.decodeExtensions .certificate 0 (2 ^ 16 - 1)) ⟨B, q⟩ =
      .ok ([], ⟨B, q + 2⟩) := by
  unfold Tls.Spec.decodeExtensions Decoder.vectorOf
  have h' : Starts B q (Tls.Spec.u16 0 ++ ByteArray.empty) := by
    rw [ByteArray.append_empty]; exact h
  rw [run_bind, run_bind, vector_at h' (by rw [size_u16_zero]; rfl) bytesToNat_u16_zero
    (Nat.zero_le _) (by simp)]
  dsimp only
  rw [run_within, decoder_run, many_nil _ _ (by simp [left])]
  simp [size_u16_zero, run_require, Tls.Spec.hasDuplicate]

/-- One rewritten entry: the certificate, with no extensions. -/
theorem entry_at {B : ByteArray} {p : Nat} {c : ByteArray} (h : Starts B p (entry13 c))
    (h1 : 1 ≤ c.size) (h2 : c.size < 2 ^ 24) :
    StateT.run Tls.Spec.decodeCertificateEntry ⟨B, p⟩ =
      .ok (⟨c, []⟩, ⟨B, p + (entry13 c).size⟩) := by
  unfold entry13 at h ⊢
  obtain ⟨h12, h3⟩ := starts_append h
  unfold Tls.Spec.decodeCertificateEntry
  rw [run_bind_ok (vector_at h12 (by rw [size_u24]; rfl) (bytesToNat_u24 _ h2) h1 (by omega))]
  have h3' : Starts B (p + (Tls.Spec.u24 c.size).size + c.size) (Tls.Spec.u16 0) := by
    rw [ByteArray.size_append] at h3; rwa [Nat.add_assoc]
  rw [run_bind_ok (no_extensions_at h3'), run_pure]
  simp only [ByteArray.size_append, size_u24, size_u16_zero, Except.ok.injEq, Prod.mk.injEq,
    true_and]
  congr 1; omega

theorem many_at (B : ByteArray) : ∀ (chain : List ByteArray) (p : Nat),
    Starts B p (Tls.Spec.concatAll (chain.map entry13)) →
    p + (Tls.Spec.concatAll (chain.map entry13)).size = B.size →
    (∀ c ∈ chain, 1 ≤ c.size ∧ c.size < 2 ^ 24) →
    StateT.run (Decoder.many Tls.Spec.decodeCertificateEntry) ⟨B, p⟩ =
      .ok (chain.map (fun c => ⟨c, []⟩), ⟨B, B.size⟩)
  | [], p, _, hs, _ => by
    have hp : p = B.size := by simpa [Tls.Spec.concatAll] using hs
    subst hp
    rw [many_nil _ _ (by simp [left])]
    rfl
  | c :: cs, p, h, hs, hc => by
    simp only [List.map_cons, concatAll_cons] at h hs
    obtain ⟨he, hr⟩ := starts_append h
    have hc1 := hc c (by simp)
    have hx := entry_at he hc1.1 hc1.2
    have hsz : (entry13 c).size = 3 + c.size + 2 := by
      simp [entry13, ByteArray.size_append, size_u24, size_u16_zero]
    rw [ByteArray.size_append] at hs
    have hle := (starts_extract he).2
    rw [many_cons _ _ _ _ hx (by simp only [left]; omega),
      many_at B cs _ hr (by omega) (fun c' hc' => hc c' (by simp [hc']))]
    rfl

/-- TLS 1.3's reader takes the rewritten list to the chain, with an empty context and no
extensions. -/
theorem form13_decodes (chain : List ByteArray) (hc : ∀ c ∈ chain, 1 ≤ c.size ∧ c.size < 2 ^ 24)
    (hL : (Tls.Spec.concatAll (chain.map entry13)).size < 2 ^ 24) :
    Decoder.run Tls.Spec.decodeCertificateBody (form13 chain) =
      .ok ⟨ByteArray.empty, chain.map (fun c => ⟨c, []⟩)⟩ := by
  generalize hE : Tls.Spec.concatAll (chain.map entry13) = E at hL
  have hF : form13 chain = (Tls.Spec.u8 0 ++ ByteArray.empty) ++ (Tls.Spec.u24 E.size ++ E) := by
    rw [ByteArray.append_empty, ← ByteArray.append_assoc, ← hE]; rfl
  have hS : Starts (form13 chain) 0 ((Tls.Spec.u8 0 ++ ByteArray.empty) ++
      (Tls.Spec.u24 E.size ++ E)) := by
    rw [← hF]; exact starts_self _
  obtain ⟨hC, hLst⟩ := starts_append hS
  rw [ByteArray.size_append, ← Nat.add_assoc] at hLst
  unfold Tls.Spec.decodeCertificateBody Decoder.vectorOf
  rw [decoder_run, run_bind, vector_at hC (by rw [size_u8_zero]; rfl) bytesToNat_u8_zero
    (Nat.zero_le _) (by simp)]
  dsimp only
  rw [run_bind, run_bind, vector_at hLst (by rw [size_u24]; rfl) (bytesToNat_u24 _ hL)
    (Nat.zero_le _) (by omega)]
  dsimp only
  have hm := many_at E chain 0 (by rw [hE]; exact starts_self _) (by rw [hE]; simp) hc
  rw [run_within, decoder_run, hm]
  simp only [ite_true, run_pure]
  rw [hF]
  simp [ByteArray.size_append, size_u8_zero, size_u24]
  omega

/-! ## The specification's errors -/

theorem vector_not_illegal {floor ceiling : Nat} {c : Cursor} {de : DecodeError}
    (h : StateT.run (Decoder.vector floor ceiling) c = .error de) : de ≠ .illegal := by
  rw [vector_run, uint_run, take_run] at h
  split_ifs at h <;> simp only at h <;> (try split_ifs at h) <;> (try rw [take_run] at h) <;>
    (try split_ifs at h) <;> cases h <;> decide

theorem manyAux_not_illegal {α : Type} (elem : Decoder α)
    (hE : ∀ c de, StateT.run elem c = .error de → de ≠ .illegal)
    (hC : ∀ c x c', StateT.run elem c = .ok (x, c') → left c' < left c) :
    ∀ (fuel : Nat) (acc : List α) (c : Cursor) (de : DecodeError),
      StateT.run (Decoder.manyAux elem fuel acc) c = .error de → de ≠ .illegal
  | 0, acc, c, de, h => by
    rw [manyAux_zero] at h; split_ifs at h <;> cases h; decide
  | fuel + 1, acc, c, de, h => by
    rw [manyAux_succ] at h
    split_ifs at h
    cases hx : StateT.run elem c with
    | error e => rw [hx] at h; cases h; exact hE c _ hx
    | ok p =>
      obtain ⟨x, c'⟩ := p
      rw [hx] at h
      simp only at h
      rw [ite_of_pos (hC c x c' hx)] at h
      exact manyAux_not_illegal elem hE hC fuel _ c' de h

theorem many_certs_alert {c : Cursor} {de : DecodeError}
    (h : StateT.run (Decoder.many (Decoder.vector 1 (2 ^ 24 - 1))) c = .error de) :
    de.alert = .decodeError := by
  rw [many_run] at h
  have := manyAux_not_illegal _ (fun _ _ hv => vector_not_illegal hv)
    (fun c x c' hv => by
      obtain ⟨hb, hp, hle, _, hf, _⟩ := vector_pos hv
      simp only [left, hb, lw24] at hp ⊢; omega) _ _ _ _ h
  cases de <;> first | rfl | exact absurd rfl this

theorem concatAll_snoc (xs : List ByteArray) (x : ByteArray) :
    Tls.Spec.concatAll (xs ++ [x]) = Tls.Spec.concatAll xs ++ x := by
  unfold Tls.Spec.concatAll
  rw [List.foldl_append]; rfl

/-! ## The rewrite into TLS 1.3's form -/

theorem u24_rust_spec (n : Std.Usize) (h : n.val < 2 ^ 24) :
    tls12.messages.u24 n ⦃ a => bs (Array.to_slice a).val = Tls.Spec.u24 n.val ⦄ := by
  unfold tls12.messages.u24
  step
  step as ⟨r, hr1, _⟩
  obtain ⟨x, rfl, hx⟩ := hr1 (by scalar_tac)
  simp only [core.result.Result.unwrap_or_default, bind_ok, lift]
  step*
  apply bs_eq_of_data
  have hu : Tls.Spec.u24 n.val = Tls.Spec.uintBytes 3 x.val := by rw [hx]; rfl
  rw [hu, ← uintBytes_drop _ 3 (by omega) (by omega), ← u32_bytes, a1_post, b_post, c_post]
  apply List.ext_getElem (by simp [Array.make])
  intro i h1 h2
  have : i < 3 := by simpa [Array.make] using h2
  simp only [List.getElem_drop, List.getElem_map]
  interval_cases i <;> rfl

/-- The rewritten list so far: the four octets the request context and the list length will take,
then the entries. -/
def Out13 (xs : List ByteArray) : ByteArray :=
  ⟨#[0, 0, 0, 0]⟩ ++ Tls.Spec.concatAll (xs.map entry13)

/-- What `to_tls13_certificate`'s loop keeps after the certificates `xs`. -/
def LoopI (s : codec.Reader × alloc.vec.Vec Std.U8 × Std.Usize × Option error.Error)
    (xs : List ByteArray) : Prop :=
  bs s.2.1.val = Out13 xs ∧ s.2.2.1.val = xs.length ∧ xs.length ≤ 17 ∧
    (∀ c ∈ xs, 1 ≤ c.size ∧ c.size < 2 ^ 24) ∧
    (Tls.Spec.concatAll (xs.map entry13)).size = s.1.pos.val + 2 * xs.length

theorem size_entry13 (c : ByteArray) : (entry13 c).size = c.size + 5 := by
  simp [entry13, ByteArray.size_append, size_u24, size_u16_zero]; omega

theorem loop_step (val : Slice Std.U8) (hv : val.length + 40 < 2 ^ 24)
    (s : codec.Reader × alloc.vec.Vec Std.U8 × Std.Usize × Option error.Error)
    (xs : List ByteArray) (hfl : s.2.2.2 = none) (hw : Wf s.1)
    (hlt : s.1.pos.val < s.1.input.length) (hI : LoopI s xs) (hin : s.1.input = val) :
    tls12.messages.to_tls13_certificate_loop.body s.1 s.2.1 s.2.2.1 s.2.2.2 ⦃ cf =>
      ∃ s', cf = .cont s' ∧
        match s'.2.2.2 with
        | none => ∃ x, StateT.run (Decoder.vector 1 (2 ^ 24 - 1)) (cur s.1) = .ok (x, cur s'.1) ∧
            s'.1.input = s.1.input ∧ Wf s'.1 ∧ s.1.pos.val < s'.1.pos.val ∧ LoopI s' (xs ++ [x])
        | some e =>
          (∃ de, StateT.run (Decoder.vector 1 (2 ^ 24 - 1)) (cur s.1) = .error de ∧
            errAlert e = some de.alert) ∨
          (TooLong e ∧ ∃ x c', StateT.run (Decoder.vector 1 (2 ^ 24 - 1)) (cur s.1) = .ok (x, c') ∧
            left c' < left (cur s.1) ∧ ∀ ys, 17 < (xs ++ [x] ++ ys).length) ⦄ := by
  obtain ⟨br, out, cnt, fl⟩ := s
  dsimp only at hfl hw hlt hI hin ⊢
  subst hfl
  unfold tls12.messages.to_tls13_certificate_loop.body
  have hb : br.pos ≠ Slice.len br.input := by intro hb; rw [hb] at hlt; simp at hlt
  simp only [core.option.Option.is_none, Option.isNone_none, ite_true, codec.Reader.is_empty, hb,
    decide_false, bind_ok, Bool.false_eq_true, ite_false]
  apply WP.spec_bind (vector_reads br 3#usize _ _ 1 (2 ^ 24 - 1) hw rfl rfl rfl)
  rintro ⟨r, lr1⟩ h
  cases r with
  | Err e =>
    simp only [uncurry_apply_pair, WP.spec_ok]
    exact ⟨_, rfl, Or.inl h⟩
  | Ok cert =>
    obtain ⟨b, hrun, hb, hin1, hw1⟩ := h
    subst hb
    obtain ⟨hbuf, hp, hle, _, hfl1, hcl⟩ := vector_pos hrun
    simp only [cur, bs_size, lw24] at hp hle hfl1 hcl
    obtain ⟨hout, hcnt, hlen, hcs, hsz⟩ := hI
    dsimp only at hout hcnt hlen hcs hsz
    have hMAX : messages.MAX_CERTIFICATES.val = 17 := by simp [messages.MAX_CERTIFICATES]
    step as ⟨count1, hc1⟩
    split
    · rename_i hgt
      simp only [WP.spec_ok]
      refine ⟨_, rfl, Or.inr ⟨rfl, _, _, hrun, ?_⟩⟩
      have : messages.MAX_CERTIFICATES.val < count1.val := hgt
      refine ⟨by simp only [left, cur, bs_size]; rw [hin1]; omega,
        fun ys => ?_⟩
      simp only [List.length_append, List.length_singleton]; omega
    · rename_i hngt
      have hng : count1.val ≤ 17 := by
        have : ¬ messages.MAX_CERTIFICATES.val < count1.val := hngt
        omega
      have hcl' : (Slice.len cert).val < 2 ^ 24 := by rw [Slice.len_val]; simp only [Slice.length]; omega
      have hosz := congrArg ByteArray.size hout
      simp only [bs_size, Out13, ByteArray.size_append] at hosz
      have h4 : (⟨#[0, 0, 0, 0]⟩ : ByteArray).size = 4 := rfl
      rw [h4] at hosz
      step with u24_rust_spec (Slice.len cert) hcl' as ⟨a, ha⟩
      simp only [lift, bind_ok]
      have hbr : br.pos.val ≤ val.length := by rw [← hin]; exact hw
      have hmax : 2 ^ 24 ≤ Usize.max := by
        rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h]
      have hbr' : br.pos.val ≤ val.val.length := by
        have := hw; unfold Wf at this; rw [hin] at this; exact this
      have hv' : val.val.length + 40 < 2 ^ 24 := hv
      have hol : out.val.length ≤ val.val.length + 40 := by omega
      have ha3 : (Array.to_slice a).val.length = 3 := by simp
      have hr2 : (Array.to_slice (Array.repeat 2#usize 0#u8)).val.length = 2 := by simp
      have hcv : cert.val.length < 2 ^ 24 := by omega
      have hcv' : cert.length = cert.val.length := rfl
      have hle' : lr1.pos.val ≤ val.val.length := by rw [← hin]; exact hle
      have hfit : out.val.length + 3 + cert.val.length + 2 ≤ 2 ^ 24 := by omega
      apply WP.spec_bind (SessionP.extend_max out a.to_slice (le_trans (by omega) hmax))
      intro out1 ho1
      apply WP.spec_bind (SessionP.extend_max out1 cert
        (by rw [ho1, List.length_append, ha3]; exact le_trans (by omega) hmax))
      intro out2 ho2
      apply WP.spec_bind (SessionP.extend_max out2 (Array.repeat 2#usize 0#u8).to_slice (by
        rw [ho2, ho1, List.length_append, List.length_append, ha3, hr2]
        exact le_trans (by omega) hmax))
      intro out3 ho3
      simp only [WP.spec_ok]
      refine ⟨(lr1, out3, count1, none), rfl, ?_⟩
      dsimp only
      refine ⟨bs cert.val, hrun, hin1, hw1, by omega, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try dsimp only
      · have hz : bs (Array.to_slice (Array.repeat 2#usize 0#u8)).val = Tls.Spec.u16 0 := by
          rw [u16_zero]; rfl
        rw [ho3, ho2, ho1, bs_append, bs_append, bs_append, hout, ha, hz, Out13, Out13,
          List.map_append, List.map_singleton, concatAll_snoc, entry13, bs_size, Slice.len_val]
        simp only [ByteArray.append_assoc]
      · simp only [List.length_append, List.length_singleton]; omega
      · simp only [List.length_append, List.length_singleton]; omega
      · intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hcs c hc
        · rw [List.mem_singleton] at hc; subst hc; simp only [bs_size]; omega
      · rw [List.map_append, List.map_singleton, concatAll_snoc, ByteArray.size_append,
          size_entry13, hsz, bs_size]
        simp only [List.length_append, List.length_singleton]
        omega

/-- The client's bound of 17 certificates on the Certificate body `body`: its `certificate_list`
is framed with nothing after it, and the list's first 18 entries decode. -/
def ListTooLong12 (body : ByteArray) : Prop :=
  ∃ l c xs c', StateT.run (Decoder.vector 0 (2 ^ 24 - 1)) ⟨body, 0⟩ = .ok (l, c) ∧
    c.pos = body.size ∧ Prefix (Decoder.vector 1 (2 ^ 24 - 1)) ⟨l, 0⟩ xs c' ∧ 17 < xs.length

/-- What `to_tls13_certificate` returns for the body `b`: the specification's chain in TLS 1.3's
form, or the specification's refusal, or the client's own bound of 17 certificates. -/
def Conv13 (b : ByteArray) : core.result.Result (alloc.vec.Vec Std.U8) error.Error → Prop
  | .Ok out => ∃ chain, Decoder.run decodeCertificate12 b = .ok chain ∧ chain.length ≤ 17 ∧
      bs out.val = form13 chain ∧ (∀ c ∈ chain, 1 ≤ c.size ∧ c.size < 2 ^ 24) ∧
      (Tls.Spec.concatAll (chain.map entry13)).size < 2 ^ 24
  | .Err e => (∃ de, Decoder.run decodeCertificate12 b = .error de ∧ errAlert e = some de.alert) ∨
      (TooLong e ∧ (∀ chain, Decoder.run decodeCertificate12 b = .ok chain → 17 < chain.length) ∧
        ListTooLong12 b)

theorem run_certificate12 (b : ByteArray) :
    Decoder.run decodeCertificate12 b =
      match StateT.run (Decoder.vector 0 (2 ^ 24 - 1)) ⟨b, 0⟩ with
      | .ok (l, c) =>
        match Decoder.run (Decoder.many (Decoder.vector 1 (2 ^ 24 - 1))) l with
        | .ok xs => if c.pos = b.size then .ok xs else .error .trailingBytes
        | .error e => .error e
      | .error e => .error e := by
  unfold decodeCertificate12 Decoder.vectorOf
  rw [decoder_run, run_bind]
  cases StateT.run (Decoder.vector 0 (2 ^ 24 - 1)) ⟨b, 0⟩ with
  | error e => rfl
  | ok p =>
    obtain ⟨l, c⟩ := p
    dsimp only
    rw [run_within]
    cases Decoder.run (Decoder.many (Decoder.vector 1 (2 ^ 24 - 1))) l <;> rfl

theorem setSlice_head (l m : List Std.U8) (hm : m.length = 3) (hl : 4 ≤ l.length) :
    List.setSlice! l 1 m = l.take 1 ++ m ++ l.drop 4 := by
  simp only [List.setSlice!, hm]
  rw [Nat.min_eq_left (by omega), show List.take 3 m = m from List.take_of_length_le (by omega)]

theorem bs_take (l : List Std.U8) (n : Nat) : bs (l.take n) = (bs l).extract 0 n := by
  apply ByteArray.ext
  simp [bs, List.map_take]

theorem bs_drop (l : List Std.U8) (n : Nat) : bs (l.drop n) = (bs l).extract n (bs l).size := by
  apply ByteArray.ext
  simp [bs, List.map_drop, ByteArray.size]

/-- `to_tls13_certificate`: RFC 5246's certificate list, rewritten into TLS 1.3's. -/
theorem to_tls13_spec (body : Slice Std.U8) (hlen : body.length + 40 < 2 ^ 24) :
    tls12.messages.to_tls13_certificate body ⦃ r => Conv13 (bs body.val) r ⦄ := by
  unfold tls12.messages.to_tls13_certificate
  rw [new_eq]
  simp only [bind_ok]
  have hc0 : cur (start body) = ⟨bs body.val, 0⟩ := rfl
  apply WP.spec_bind (vector_reads (start body) 3#usize _ _ 0 (2 ^ 24 - 1) (start_wf body) rfl rfl rfl)
  rintro ⟨r1, r2⟩ h
  cases r1 with
  | Err e =>
    obtain ⟨de, hrun, he⟩ := h
    question
    refine Or.inl ⟨de, ?_, he⟩
    rw [run_certificate12, ← hc0, hrun]
  | Ok val =>
    obtain ⟨b, hrun, hb, hin, hw⟩ := h
    subst hb
    rw [hc0] at hrun
    question
    obtain ⟨_, hp, hple, hbe, _, hvl⟩ := vector_pos hrun
    simp only [bs_size, lw24] at hp hple hbe hvl
    have hvb : val.val.length + 40 < 2 ^ 24 := by
      simp only [Slice.length] at hlen ⊢; omega
    apply WP.spec_bind (ends hin)
    intro f hf
    cases f with
    | Err e =>
      have hf : (cur r2).pos ≠ (bs body.val).size ∧
          errAlert e = some DecodeError.trailingBytes.alert := hf
      question
      refine Or.inl ?_
      rw [run_certificate12, hrun]
      dsimp only
      cases hm : Decoder.run (Decoder.many (Decoder.vector 1 (2 ^ 24 - 1))) (bs val.val) with
      | ok xs => exact ⟨_, by dsimp only; rw [ite_of_neg hf.1], hf.2⟩
      | error de =>
        refine ⟨de, rfl, ?_⟩
        rw [hf.2]
        rw [decoder_run] at hm
        cases hmm : StateT.run (Decoder.many (Decoder.vector 1 (2 ^ 24 - 1))) ⟨bs val.val, 0⟩ with
        | error de' =>
          rw [hmm] at hm; cases hm; rw [many_certs_alert hmm]; rfl
        | ok q =>
          obtain ⟨ys, c⟩ := q
          rw [hmm] at hm
          dsimp only at hm
          split_ifs at hm; cases hm; rfl
    | Ok u =>
      have hf : (cur r2).pos = (bs body.val).size := hf
      question
      rw [new_eq]
      simp only [lift, bind_ok]
      have hmax : 2 ^ 24 ≤ Usize.max := by
        rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h]
      apply WP.spec_bind (SessionP.extend_max (alloc.vec.Vec.new Std.U8)
        (Array.repeat 4#usize 0#u8).to_slice (le_trans (by simp) hmax))
      intro out ho
      have hI0 : LoopI (start val, out, 0#usize, none) [] := by
        refine ⟨?_, rfl, by simp, by simp, by simp [Tls.Spec.concatAll, start]⟩
        dsimp only
        rw [ho]; rfl
      unfold tls12.messages.to_tls13_certificate_loop
      apply WP.spec_bind (many_loop_prefix (Decoder.vector 1 (2 ^ 24 - 1)) _ (fun s => s.1)
        (fun s => s.2.2.2) (fun s => (s.2.1, s.2.2.2)) LoopI TooLong (fun _ ys => 17 < ys.length)
        (start val, out, 0#usize, none) ?_ ?_ rfl (start_wf _) hI0)
      · have hcv : cur (start val) = ⟨bs val.val, 0⟩ := rfl
        rintro ⟨out1, fault⟩ ⟨⟨br, o, c, fl⟩, heq, h⟩
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        rw [hcv] at h
        simp only [uncurry_apply_pair]
        cases fault with
        | some e =>
          simp only [WP.spec_ok]
          dsimp only at h
          rcases h with ⟨de, hm, he⟩ | ⟨hT, hQ, xs, c1, hpre, hQ'⟩
          · refine Or.inl ⟨de, ?_, he⟩
            rw [run_certificate12, hrun]
            dsimp only
            rw [decoder_run, hm]
          · refine Or.inr ⟨hT, fun chain hch => ?_, _, _, xs, c1, hrun, hf, hpre,
              by simpa using hQ' []⟩
            rw [run_certificate12, hrun] at hch
            dsimp only at hch
            rw [decoder_run] at hch
            cases hmm : StateT.run (Decoder.many (Decoder.vector 1 (2 ^ 24 - 1))) ⟨bs val.val, 0⟩ with
            | error e' => rw [hmm] at hch; cases hch
            | ok q =>
              obtain ⟨ys, c'⟩ := q
              rw [hmm] at hch
              dsimp only at hch
              split_ifs at hch <;> cases hch
              exact hQ _ c' hmm
        | none =>
          dsimp only at h
          obtain ⟨xs, hm, hinb, hpos, hI⟩ := h
          obtain ⟨hout, hcnt, hlen, hcs, hsz⟩ := hI
          dsimp only at hout hcnt hlen hcs hsz
          have hinb' : br.input = val := hinb
          have hpos' : br.pos.val = val.val.length := by rw [hpos, hinb']
          have hosz := congrArg ByteArray.size hout
          simp only [bs_size, Out13, ByteArray.size_append] at hosz
          have h4 : (⟨#[0, 0, 0, 0]⟩ : ByteArray).size = 4 := rfl
          rw [h4] at hosz
          have hE : (Tls.Spec.concatAll (xs.map entry13)).size < 2 ^ 24 := by omega
          have hl4 : 4 ≤ (alloc.vec.Vec.len out1).val := by simp; omega
          step as ⟨i1, hi1⟩
          have hi1' : i1.val < 2 ^ 24 := by first | omega | (simp at hi1 ⊢; omega) | simp_all
          step with u24_rust_spec i1 hi1' as ⟨ll, hll⟩
          simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair, core.slice.Slice.get_mut,
            core.slice.index.SliceIndexRangeUsizeSlice.get_mut]
          have hsl : out1.slice.val.length = out1.val.length := rfl
          rw [ite_of_pos ⟨by decide, by simp only [Slice.length]; simp; omega⟩]
          simp only [bind_ok]
          step
          subst r_post
          rw [dite_eq_left (by simp)]
          have hbr : br.pos.val = (bs val.val).size := by simp only [bs_size]; exact hpos'
          refine ⟨xs, ?_, by omega, ?_, hcs, hE⟩
          · rw [run_certificate12, hrun]
            dsimp only
            rw [decoder_run, hm]
            dsimp only
            rw [ite_of_pos (by simp only [cur]; exact hbr)]
            dsimp only
            rw [ite_of_pos hf]
          · have key : bs (List.setSlice! out1.slice.val 1 (Array.to_slice ll).val) = form13 xs := by
              rw [setSlice_head _ _ (by simp) (by omega), bs_append, bs_append, hll, bs_take, bs_drop]
              have hsplit : bs out1.slice.val = (⟨#[0]⟩ ++ (⟨#[0, 0, 0]⟩ ++
                  Tls.Spec.concatAll (xs.map entry13))) := by
                rw [← ByteArray.append_assoc]; exact hout
              have hS : Starts (bs out1.slice.val) 0 (⟨#[0]⟩ ++ (⟨#[0, 0, 0]⟩ ++
                  Tls.Spec.concatAll (xs.map entry13))) :=
                ⟨Nat.zero_le _, [], by rw [List.drop_zero, hsplit, List.append_nil]⟩
              obtain ⟨h0, hr⟩ := starts_append hS
              obtain ⟨_, hr2⟩ := starts_append hr
              have e0 := (starts_extract h0).1
              have eE := (starts_extract hr2).1
              have hsz1 : (⟨#[0]⟩ : ByteArray).size = 1 := rfl
              have hsz3 : (⟨#[0, 0, 0]⟩ : ByteArray).size = 3 := rfl
              rw [hsz1] at e0 eE
              rw [hsz3] at eE
              have hls : (bs out1.slice.val).size = 4 + (Tls.Spec.concatAll (xs.map entry13)).size := by
                rw [bs_size, hsl]; omega
              have hi1v : i1.val = (Tls.Spec.concatAll (xs.map entry13)).size := by
                first | omega | (simp at hi1; omega)
              rw [show (bs out1.slice.val).extract 0 1 = ⟨#[0]⟩ from e0, hls,
                show (bs out1.slice.val).extract 4 (4 + (Tls.Spec.concatAll (xs.map entry13)).size) =
                  Tls.Spec.concatAll (xs.map entry13) from eE, hi1v, form13, u8_zero]
            convert key using 3; simp; simp only [alloc.vec.Vec.val, Slice.from_val]
      · rintro ⟨br, o, c, fl⟩ h
        unfold tls12.messages.to_tls13_certificate_loop.body
        cases fl with
        | some e => simp
        | none =>
          have hp : br.pos.val = br.input.length := by simpa using h
          have hb : br.pos = Slice.len br.input := UScalar.val_eq_imp _ _ (by rw [hp]; simp)
          simp [codec.Reader.is_empty, hb]
      · rintro ⟨br, o, c, fl⟩ xs hfl hwb hlt hI hinb
        exact loop_step val hvb (br, o, c, fl) xs hfl hwb hlt hI hinb

/-! ## The Certificate message -/

section Handshake

open TlsClient.SuiteP TlsClient.ScheduleP TlsClient.PrfP TlsClient.Hello12P TlsClient.Flight12P

variable {P H K E D : Type} {inst : prf.PrfProvider P H K E D} {p : P}
  {Abs : suite.HashAlg → List Std.U8 → H → Prop}

/-- The spans `spans` of `cert` are the certificates of `chain`, in order. -/
structure ChainOk (cert : alloc.vec.Vec Std.U8) (spans : messages.Spans) (chain : List ByteArray) :
    Prop where
  len : spans.len.val = chain.length
  item : ∀ i (hi : i < chain.length), ∃ a n, spans.at.val[i]? = some (a, n) ∧
    a.val + n.val ≤ cert.val.length ∧ (bs cert.val).extract a.val (a.val + n.val) = chain[i]

/-- `certificate` on the message `msg` from a base whose transcript holds `m`: the specification's
chain kept as spans, in both the TLS 1.2 form and TLS 1.3's (`SpansOk`), and `msg` absorbed; or the specification's alert; or the client's bound of 17
certificates. -/
def CertOut (Abs : suite.HashAlg → List Std.U8 → H → Prop) (b : tls12.handshake.Base P H K E D)
    (m : List Std.U8) (msg : Slice Std.U8) :
    core.result.Result (tls12.handshake.State12 P H K E D) error.Error → Prop
  | .Ok st => ∃ chain w, onCertificate12 (bs msg.val) = .ok chain ∧
      st = .WaitKeyExchange w ∧ w.base = { b with transcript := w.base.transcript } ∧
      w.base.transcript.alg = b.transcript.alg ∧
      Abs b.transcript.alg (m ++ msg.val) w.base.transcript.hash ∧
      w.status_pending = b.status_acked ∧ ChainOk w.certificate w.spans chain ∧
      SpansOk (alloc.vec.Vec.deref w.certificate) w.spans (chain.map (⟨·, []⟩))
  | .Err e => (∃ a, onCertificate12 (bs msg.val) = .error a ∧ errAlert e = some a) ∨
      (TooLong e ∧ (∀ chain, onCertificate12 (bs msg.val) = .ok chain → 17 < chain.length) ∧
        ListTooLong12 ((bs msg.val).extract 4 (bs msg.val).size))

/-- `certificate`: RFC 5246 section 7.4.2's Certificate. -/
theorem certificate_spec12 (hlaw : HashLaw inst.providerProviderInst p Abs)
    (b : tls12.handshake.Base P H K E D) (m : List Std.U8)
    (habs : Abs b.transcript.alg m b.transcript.hash) (msg : Slice Std.U8)
    (hmsg : msg.length + 40 < 2 ^ 24) (hlen : m.length + msg.length < 2 ^ 64) :
    tls12.handshake.certificate inst b msg ⦃ r => CertOut Abs b m msg r ⦄ := by
  unfold tls12.handshake.certificate
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  by_cases h4 : 4 ≤ msg.length
  · have h4' : (4#usize : Std.Usize) ≤ Slice.length msg := by simpa using h4
    simp only [h4', ite_true, bind_ok]
    have hbody : (bs msg.val).extract 4 (bs msg.val).size = bs (msg.drop 4#usize).val := by
      rw [show (msg.drop 4#usize).val = msg.val.drop 4 by simp [Slice.drop], bs_drop]
    have hon : onCertificate12 (bs msg.val) = (do
        let chain ← match Decoder.run decodeCertificate12 (bs (msg.drop 4#usize).val) with
          | .ok c => pure c
          | .error e => throw e.alert
        Tls.Spec.ensure (!chain.isEmpty) .decodeError
        pure chain) := by
      unfold onCertificate12
      rw [ensure_true' (by simpa [Slice.length] using h4), ex_ok_bind, hbody]
      rfl
    apply WP.spec_bind (to_tls13_spec (msg.drop 4#usize) (by
      simp only [Slice.length, Slice.drop] at hmsg ⊢; simp; omega))
    intro r hr
    cases r with
    | Err e =>
      question
      rcases hr with ⟨de, hrun, he⟩ | ⟨hT, hQ, hL⟩
      · exact Or.inl ⟨de.alert, by rw [hon, hrun]; rfl, he⟩
      · refine Or.inr ⟨hT, fun chain hch => ?_, by rw [hbody]; exact hL⟩
        rw [hon] at hch
        cases hrun : Decoder.run decodeCertificate12 (bs (msg.drop 4#usize).val) with
        | error de => rw [hrun] at hch; cases hch
        | ok c =>
          rw [hrun] at hch
          have := hQ c hrun
          dsimp only at hch
          have hc0 : c ≠ [] := by intro h0; rw [h0] at this; simp at this
          simp [Tls.Spec.ensure, hc0] at hch
          have hch' : Except.ok c = (Except.ok chain : Except Tls.Spec.AlertDescription _) := hch
          cases hch'
          exact this
    | Ok val =>
      obtain ⟨chain, hrun, hle, hform, hcs, hE⟩ := hr
      question
      have hdv : (alloc.vec.Vec.deref val).val = val.val := by
        simp only [alloc.vec.Vec.deref, Slice.from_val]
      have hdec : Decoder.run Tls.Spec.decodeCertificateBody (bs (alloc.vec.Vec.deref val).val) =
          .ok ⟨ByteArray.empty, chain.map (fun c => ⟨c, []⟩)⟩ := by
        rw [hdv, hform]
        exact form13_decodes chain hcs hE
      simp only [lift, bind_ok]
      apply WP.spec_bind (MessageP.decode_certificate_spec (alloc.vec.Vec.deref val) _)
      intro r1 h1
      rw [hdec] at h1
      cases r1 with
      | Err e =>
        exfalso
        rcases h1 with ⟨de, hde, _⟩ | ⟨_, hQ⟩
        · cases hde
        · rcases hQ _ rfl with ⟨_, x, hx, h32⟩ | ⟨_, h17⟩
          · simp only [List.mem_map] at hx
            obtain ⟨c, _, rfl⟩ := hx
            simp at h32
          · simp only [List.length_map] at h17; omega
      | Ok c =>
        obtain ⟨cb, hcb, hok⟩ := h1
        cases hcb
        question
        have hsp := hok.spans
        have hlen' : c.chain.spans.len.val = chain.length := by rw [hsp.len, List.length_map]
        simp only [messages.Chain.is_empty, bind_ok]
        split
        · rename_i he
          have hl0 : chain = [] := by
            have : c.chain.spans.len.val = 0 := by
              have := of_decide_eq_true he; rw [this]; rfl
            exact List.eq_nil_of_length_eq_zero (by omega)
          simp only [WP.spec_ok]
          refine Or.inl ⟨.decodeError, ?_, rfl⟩
          rw [hon, hrun]
          subst hl0
          rfl
        · rename_i hne
          have hc0 : chain ≠ [] := by
            intro h0
            apply hne
            apply decide_eq_true
            apply UScalar.val_eq_imp
            rw [hlen', h0]; rfl
          simp only [messages.Chain.impl.spans, bind_ok]
          step with tupdate_spec hlaw habs msg hlen as ⟨t, hta, htm⟩
          try simp only [WP.spec_ok]
          refine ⟨chain, _, ?_, rfl, rfl, hta, htm, rfl, ⟨hlen', fun i hi => ?_⟩, hsp⟩
          · rw [hon, hrun]
            simp [Tls.Spec.ensure, hc0]
            rfl
          · obtain ⟨a, n, h1, h2, h3⟩ := hsp.item i (by simpa using hi)
            refine ⟨a, n, h1, ?_, ?_⟩
            · show _ ≤ val.val.length
              rw [← hdv]; exact h2
            · show (bs val.val).extract _ _ = _
              rw [← hdv, h3]
              simp
  · have h4' : ¬ (4#usize : Std.Usize) ≤ Slice.length msg := by simpa using h4
    simp only [h4', ite_false, bind_ok, tls12.handshake.unexpected, error.Error.unexpected,
      WP.spec_ok]
    refine Or.inl ⟨.unexpectedMessage, ?_, rfl⟩
    unfold onCertificate12
    rw [ensure_false' (by simpa [Slice.length] using h4), ex_err_bind]

end Handshake

/-! ## CertificateStatus -/

open TlsClient.CodecP TlsClient.MessageP TlsClient.RecordP
open Tls.Spec (Decoder DecodeError Cursor)
open Tls.Spec.Tls12 (decodeCertificateStatus certificateStatusBody onCertificateStatus)

theorem ocsp_val : link.hello.OCSP.val = 1 := by simp [link.hello.OCSP]

/-- `decode_certificate_status`: RFC 6066 section 8's CertificateStatus body. -/
theorem decode_certificate_status_spec (body : Slice Std.U8) :
    tls12.messages.decode_certificate_status body ⦃ r =>
      Agrees (fun _ _ => True) r (certificateStatusBody (bs body.val)) ⦄ := by
  unfold tls12.messages.decode_certificate_status certificateStatusBody decodeCertificateStatus
  rw [decoder_run, new_eq, show (⟨bs body.val, 0⟩ : Cursor) = cur (start body) from rfl]
  simp only [bind_ok]
  apply WP.spec_bind (u8_spec _ (start_wf body))
  rintro ⟨r1, r2⟩ h
  cases r1 with
  | Err e =>
    obtain ⟨de, hrun, he⟩ := h
    question; rw [run_bind_err hrun]; exact he
  | Ok t =>
    obtain ⟨n, hrun, hn, hin, hw⟩ := h
    question; rw [run_bind_ok hrun]
    have hn' : t.val = n := hn
    by_cases h1 : n = 1
    · have hne : (t != link.hello.OCSP) = false := by
        simp only [bne_eq_false_iff_eq]
        apply UScalar.val_eq_imp; rw [hn', h1, ocsp_val]
      rw [hne]
      simp only [h1, ite_true, Bool.false_eq_true, ite_false]
      apply WP.spec_bind (vector_reads r2 3#usize _ _ 1 (2 ^ 24 - 1) hw rfl rfl rfl)
      rintro ⟨r3, r4⟩ h
      cases r3 with
      | Err e =>
        obtain ⟨de, hrun2, he⟩ := h
        question; rw [run_bind_err hrun2]; exact he
      | Ok v =>
        obtain ⟨b, hrun2, _, hin2, _⟩ := h
        question; rw [run_bind_ok hrun2, run_pure]
        apply WP.spec_mono (ends (data := body) (hin2.trans hin))
        intro f hf
        dsimp only
        cases f with
        | Err e => rw [ite_of_neg hf.1]; exact hf.2
        | Ok u => rw [ite_of_pos (show (cur _).pos = (bs body.val).size from hf)]; trivial
    · have hne : (t != link.hello.OCSP) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro he; apply h1; rw [← hn', he, ocsp_val]
      rw [hne]
      simp only [h1, ite_true, ite_false, error.Error.decode, bind_ok, WP.spec_ok, run_pure]
      by_cases hp : (cur r2).pos = (bs body.val).size
      · rw [ite_of_pos hp]; rfl
      · rw [ite_of_neg hp]; rfl

section Status

open TlsClient.SuiteP TlsClient.ScheduleP TlsClient.PrfP TlsClient.Hello12P TlsClient.Flight12P

variable {P H K E D : Type} {inst : prf.PrfProvider P H K E D} {p : P}
  {Abs : suite.HashAlg → List Std.U8 → H → Prop}

theorem ensure_true (a : Tls.Spec.AlertDescription) : Tls.Spec.ensure true a = .ok () := rfl
theorem ensure_false (a : Tls.Spec.AlertDescription) : Tls.Spec.ensure false a = .error a := rfl

/-- `certificate_status`: RFC 6066 section 8's CertificateStatus, when the client still waits for
one; `msg` is absorbed and the state otherwise kept. -/
theorem certificate_status_spec12 (hlaw : HashLaw inst.providerProviderInst p Abs)
    (s : tls12.handshake.WaitKeyExchange P H K E D) (m : List Std.U8)
    (habs : Abs s.base.transcript.alg m s.base.transcript.hash) (msg : Slice Std.U8)
    (hlen : m.length + msg.length < 2 ^ 64) :
    tls12.handshake.certificate_status inst s msg ⦃ r =>
      Agrees (fun st (_ : Unit) => ∃ w, st = .WaitKeyExchange w ∧
          w.base = { s.base with transcript := w.base.transcript } ∧
          w.base.transcript.alg = s.base.transcript.alg ∧
          Abs s.base.transcript.alg (m ++ msg.val) w.base.transcript.hash ∧
          w.certificate = s.certificate ∧ w.spans = s.spans ∧ w.status_pending = false) r
        (onCertificateStatus s.status_pending (bs msg.val)) ⦄ := by
  unfold tls12.handshake.certificate_status onCertificateStatus
  cases hp : s.status_pending
  · simp only [Bool.false_eq_true, ite_false, bind_ok, tls12.handshake.unexpected,
      error.Error.unexpected, WP.spec_ok]
    rw [ensure_false, ex_err_bind]
    rfl
  · simp only [ite_true]
    rw [ensure_true, ex_ok_bind]
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
    by_cases h4 : 4 ≤ msg.length
    · have h4' : (4#usize : Std.Usize) ≤ Slice.length msg := by simpa using h4
      simp only [h4', ite_true, bind_ok]
      rw [ensure_true' (by simpa [Slice.length] using h4), ex_ok_bind]
      have hbody : (bs msg.val).extract 4 (bs msg.val).size = bs (msg.drop 4#usize).val := by
        rw [show (msg.drop 4#usize).val = msg.val.drop 4 by simp [Slice.drop], bs_drop]
      rw [hbody]
      apply WP.spec_bind (decode_certificate_status_spec (msg.drop 4#usize))
      intro r hd
      cases r with
      | Err e =>
        question
        cases hc : certificateStatusBody (bs (msg.drop 4#usize).val) with
        | ok u => rw [hc] at hd; exact absurd hd (by simp [Agrees])
        | error x => rw [hc] at hd; exact hd
      | Ok u =>
        cases hc : certificateStatusBody (bs (msg.drop 4#usize).val) with
        | error x => rw [hc] at hd; exact absurd hd (by simp [Agrees])
        | ok u' =>
          question
          step with tupdate_spec hlaw habs msg hlen as ⟨t, hta, htm⟩
          try simp only [WP.spec_ok]
          exact ⟨_, rfl, rfl, hta, htm, rfl, rfl, rfl⟩
    · have h4' : ¬ (4#usize : Std.Usize) ≤ Slice.length msg := by simpa using h4
      simp only [h4', ite_false, bind_ok, tls12.handshake.unexpected, error.Error.unexpected,
        WP.spec_ok]
      rw [ensure_false' (by simpa [Slice.length] using h4), ex_err_bind]
      rfl

end Status

end TlsClient.Cert12P
