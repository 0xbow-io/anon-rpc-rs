import TlsClient.Proofs.DualRetry
import TlsClient.Proofs.DualOctets

/-!
# The first `WAIT_SH` reads the stream's first message

While the client is in the first `WAIT_SH`, it has taken no message, so the handshake octets that
it holds are those of the server's octets, `Dual.handshakeOctets`. A HelloRetryRequest that the
client reads there (`EscRun`) is the stream's first message.
-/

open Aeneas Aeneas.Std
open tls_client

namespace TlsClient.DualP

open Tls.Spec TlsClient.InboxP

/-! ## Octets as lists -/

def ofBA (b : ByteArray) : List Std.U8 := b.data.toList.map fun u => ⟨u.toBitVec⟩

theorem bs_ofBA (b : ByteArray) : bs (ofBA b) = b := by
  apply ByteArray.ext
  simp [bs, ofBA, w8, List.map_map, Function.comp_def]

theorem ofBA_length (b : ByteArray) : (ofBA b).length = b.size := by
  unfold ofBA
  rw [List.length_map, Array.length_toList]
  rfl

theorem ofBA_append (a b : ByteArray) : ofBA (a ++ b) = ofBA a ++ ofBA b := by
  simp [ofBA, ByteArray.data_append]

theorem enc_data (t v : Nat) (f : ByteArray) :
    ofBA (encodeRecord t v f) =
      ⟨(UInt8.ofNat t).toBitVec⟩ :: ⟨(UInt8.ofNat (v / 256)).toBitVec⟩ ::
        ⟨(UInt8.ofNat v).toBitVec⟩ :: ⟨(UInt8.ofNat (f.size / 256)).toBitVec⟩ ::
        ⟨(UInt8.ofNat f.size).toBitVec⟩ :: ofBA f := by
  unfold encodeRecord
  simp only [ofBA_append]
  simp [ofBA, u8, u16, uintBytes, Array.toList_range, List.range_succ]

theorem v8 (x : Nat) : (⟨(UInt8.ofNat x).toBitVec⟩ : Std.U8).val = x % 256 := by
  simp [UScalar.val]

theorem enc_facts (t v : Nat) (f : ByteArray) (ht : t < 256) (hf : f.size < 65536) :
    WholeRec (ofBA (encodeRecord t v f)) ∧ recType (ofBA (encodeRecord t v f)) = t ∧
      recLen (ofBA (encodeRecord t v f)) = f.size ∧
      (ofBA (encodeRecord t v f)).drop 5 = ofBA f := by
  rw [enc_data]
  have hfl := ofBA_length f
  refine ⟨⟨by simp, ?_⟩, ?_, ?_, by simp⟩
  · simp only [recLen, List.getElem!_cons_succ, List.getElem!_cons_zero, v8, List.length_cons, hfl]
    omega
  · simp only [recType, List.getElem!_cons_zero, v8]; omega
  · simp only [recLen, List.getElem!_cons_succ, List.getElem!_cons_zero, v8]
    omega

theorem ho_enc (n t v : Nat) (f y : ByteArray) (ht : t = 22 ∨ t = 20 ∨ t = 21)
    (hf : f.size ≤ 2 ^ 14) :
    Dual.handshakeOctets (n + 1) (encodeRecord t v f ++ y) =
      (if t = 22 then f else ByteArray.empty) ++ Dual.handshakeOctets n y := by
  obtain ⟨hw, hty, hln, hdr⟩ := enc_facts t v f (by omega) (by omega)
  rw [← bs_ofBA (encodeRecord t v f), ← bs_ofBA y, ← bs_append, ho_bs,
    hoL_rec n _ (ofBA y) hw (by unfold typeOk; rw [hty]; exact ht) (by rw [hln]; exact hf),
    bs_append, ← ho_bs, hty, hdr]
  split_ifs <;> simp [bs_ofBA]

/-! ## No message leads back to a first `WAIT_SH` -/

variable {K : Type} {cfg : ClientConfig K}

theorem hrr_retried {fresh : NamedGroup → ClientKey} {h h2 : Hello} {msg : ByteArray}
    {sh : ServerHello} (hs : onHelloRetryRequest fresh h msg sh = .ok h2) :
    h2.retry.isSome = true := by
  unfold onHelloRetryRequest at hs
  obtain ⟨r, -, hs⟩ := ok_bind hs
  obtain ⟨-, -, hs⟩ := ok_bind hs
  dsimp only at hs
  split at hs
  · simp only [pure_bind] at hs
    obtain ⟨ch2, -, hs⟩ := ok_bind hs
    cases hs
    rfl
  · split at hs
    · cases hs
    · obtain ⟨pub, -, hs⟩ := ok_bind hs
      simp only [pure_bind] at hs
      obtain ⟨ch2, -, hs⟩ := ok_bind hs
      cases hs
      rfl

theorem takes_fresh {s : Session} {msg : ByteArray} {h2 : Hello}
    (ht : Takes cfg s msg (.waitSh h2)) (hn : h2.retry = none) : False := by
  obtain ⟨h1, rfl, hr1⟩ := takes_out ht
  cases ht with
  | handshake fresh h =>
    cases hh : isHelloRetryRequest msg
    · rw [step_sh_eq cfg fresh h1 hh] at h
      by_cases ht : msg[0]!.toNat ≠ HandshakeType.serverHello
      · rw [if_pos ht] at h; cases h
      · rw [if_neg ht] at h
        obtain ⟨_, _, h⟩ := ok_bind h
        obtain ⟨_, _, h⟩ := ok_bind h
        cases h
    · unfold clientStep at h
      dsimp only at h
      by_cases ht : msg[0]!.toNat ≠ HandshakeType.serverHello
      · rw [if_pos ht] at h; cases h
      rw [if_neg ht] at h
      simp only [hh, hr1, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨sh, -, h⟩ := ok_bind h
      obtain ⟨h3, h4, h⟩ := ok_bind h
      cases h
      have := hrr_retried h4
      rw [hn] at this
      cases this

/-- A first `WAIT_SH` after messages is the one before them: none was taken. -/
theorem reads_fresh {c c' : Connection} (hr : Reads cfg c c') {h' : Hello}
    (hs : c'.session = .waitSh h') (hn : h'.retry = none) : c' = c := by
  cases hr with
  | refl => rfl
  | message hc hp hm ht hre =>
    simp only at hs
    rw [hs] at ht
    exact (takes_fresh ht hn).elim

/-! ## The handshake octets of a first `WAIT_SH` -/

theorem of_code {n : Nat} {t : ContentType} (h : ContentType.ofCode? n = some t) : t.code = n := by
  unfold ContentType.ofCode? at h
  simp only [List.find?] at h
  split at h
  · rename_i hc; cases h; simpa using hc
  split at h
  · rename_i hc; cases h; simpa using hc
  split at h
  · rename_i hc; cases h; simpa using hc
  split at h
  · rename_i hc; cases h; simpa using hc
  split at h
  · rename_i hc; cases h; simpa using hc
  cases h

theorem check_ok {r : Record} {t : ContentType} (h : checkPlaintextRecord r = .ok t) :
    r.fragment.size ≤ 2 ^ 14 ∧ r.type = t.code := by
  unfold checkPlaintextRecord at h
  by_cases hs : r.fragment.size > maxPlaintextLength
  · rw [if_pos hs] at h; cases h
  rw [if_neg hs] at h
  refine ⟨by unfold maxPlaintextLength at hs; omega, ?_⟩
  revert h
  cases ho : ContentType.ofCode? r.type with
  | none => intro h; cases h
  | some t' =>
    intro h
    dsimp only at h
    split_ifs at h
    cases h
    exact (of_code ho).symm

theorem open_fresh {c : Connection} {h' : Hello} (hs : c.session = .waitSh h') {r : Record}
    {t : ContentType} {x : ByteArray} (ho : c.openRecord r = .ok (t, x)) :
    r.fragment.size ≤ 2 ^ 14 ∧ r.type = t.code ∧ x = r.fragment := by
  unfold Connection.openRecord at ho
  rw [hs] at ho
  simp only [Session.serverSecret] at ho
  cases hc : checkPlaintextRecord r with
  | error e => rw [hc] at ho; cases ho
  | ok t' =>
    rw [hc] at ho
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    exact ⟨(check_ok hc).1, (check_ok hc).2, rfl⟩

theorem enc_size (t v : Nat) (f : ByteArray) : (encodeRecord t v f).size = 5 + f.size := by
  rw [← ofBA_length, enc_data]; simp [ofBA_length]; omega

/-- The step of `run_fresh` over one record that leaves the pending octets `p ++ x`. -/
theorem ho_step {b : ByteArray} {r : Record} {p x : ByteArray}
    (ht : r.type = 22 ∨ r.type = 20 ∨ r.type = 21) (hf : r.fragment.size ≤ 2 ^ 14)
    (hx : x = if r.type = 22 then r.fragment else ByteArray.empty)
    (ih : ∀ y n, b.size ≤ n → ∃ m, n - b.size ≤ m ∧
      Dual.handshakeOctets n (b ++ y) = p ++ Dual.handshakeOctets m y) :
    ∀ y n, (b ++ encodeRecord r.type r.version r.fragment).size ≤ n → ∃ m,
      n - (b ++ encodeRecord r.type r.version r.fragment).size ≤ m ∧
      Dual.handshakeOctets n (b ++ encodeRecord r.type r.version r.fragment ++ y) =
        p ++ x ++ Dual.handshakeOctets m y := by
  intro y n hn
  have he := enc_size r.type r.version r.fragment
  rw [ByteArray.size_append, he] at hn ⊢
  obtain ⟨m, hm, hy⟩ := ih (encodeRecord r.type r.version r.fragment ++ y) n (by omega)
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  refine ⟨m', by omega, ?_⟩
  rw [ByteArray.append_assoc, hy, ho_enc m' _ _ _ _ ht hf, ← hx, ByteArray.append_assoc]

/-- In a first `WAIT_SH`, the client holds the handshake octets of the server's octets. -/
theorem run_fresh {h : Hello} {b : ByteArray} {c : Connection} (hr : Run cfg h b c)
    (hc : c.closed = false) {h' : Hello} (hs : c.session = .waitSh h') (hn : h'.retry = none) :
    ∀ y n, b.size ≤ n → ∃ m, n - b.size ≤ m ∧
      Dual.handshakeOctets n (b ++ y) = c.pending ++ Dual.handshakeOctets m y := by
  induction hr generalizing h' with
  | start => intro y n _; exact ⟨n, by simp, by simp⟩
  | @record b c c1 r hc0 ho hrc ih =>
    cases hrc with
    | changeCipherSpec ht ha hp =>
      have hsz : r.fragment.size = 1 := by
        unfold acceptChangeCipherSpec at ha
        split_ifs at ha with hq
        have := hq.2.2
        unfold bytesEq at this
        have e := beq_iff_eq.mp this
        have := congrArg Array.size e
        simpa [u8, uintBytes] using this
      have := ho_step (p := c.pending) (x := ByteArray.empty)
        (Or.inr (Or.inl (by rw [ht]; rfl))) (by omega) (by rw [if_neg (by rw [ht]; decide)])
        (ih ho hs hn)
      simpa using this
    | handshake ht hop hreads hpart =>
      have e := reads_fresh hreads hs hn
      subst e
      simp only at hs hc ⊢
      obtain ⟨hf, hty, rfl⟩ := open_fresh hs hop
      exact ho_step (p := c.pending) (Or.inl (by rw [hty]; rfl)) hf
        (by rw [if_pos (by rw [hty]; rfl)]) (ih ho hs hn)
    | userCanceled ht hop hp hx hd =>
      simp only at hs hc ⊢
      obtain ⟨hf, hty, -⟩ := open_fresh hs hop
      have := ho_step (p := c.pending) (x := ByteArray.empty) (Or.inr (Or.inr (by rw [hty]; rfl)))
        hf (by rw [if_neg (by rw [hty]; decide)]) (ih ho hs hn)
      simpa using this
    | closeNotify ht hop hp hx hd hh =>
      simp only at hs; rw [hs] at hh; cases hh
    | applicationData ht hop hp hh =>
      simp only at hs; rw [hs] at hh; cases hh
  | update hc0 he hu ih => simp only at hs; cases hs
  | ignored hc0 ho x ih => rw [ho] at hc; cases hc

theorem whole_of {m : ByteArray} (hm : IsMessage m) : SessionP.Whole (ofBA m) := by
  obtain ⟨h4, hl⟩ := hm
  have hlen := ofBA_length m
  have g : ∀ i, i < m.size → (ofBA m)[i]!.val = m[i]!.toNat := by
    intro i hi
    rw [← SessionP.bs_get (ofBA m) i (by omega), bs_ofBA]
  refine ⟨by omega, ?_⟩
  rw [g 1 (by omega), g 2 (by omega), g 3 (by omega), hlen]
  exact hl

theorem first_of {b msg z : ByteArray} (hb : Dual.handshakeOctets b.size b = msg ++ z)
    (hm : IsMessage msg) : Dual.firstMessage b = some msg := by
  have := first_of_prefix (msg := ofBA msg) (z := ofBA z)
    (by rw [bs_append, bs_ofBA, bs_ofBA]; exact hb) (whole_of hm)
  rwa [bs_ofBA] at this

/-- A HelloRetryRequest that a client with no retry reads in `WAIT_SH` is the server's first
handshake message. -/
theorem esc_first {h : Hello} {b : ByteArray} (he : EscRun cfg h b) :
    ∃ msg, Dual.firstMessage b = some msg ∧ isHelloRetryRequest msg = true := by
  obtain ⟨b0, c0, r, y, hrun, hcl, ⟨x, -, hop, c2, msg, rest, h2, hreads, hp, hm, hs2, hn2, hhrr⟩,
    rfl⟩ := he
  have e := reads_fresh hreads hs2 hn2
  subst e
  simp only at hs2 hp
  obtain ⟨hf, hty, rfl⟩ := open_fresh hs2 hop
  have hz := enc_size r.type r.version r.fragment
  obtain ⟨m, hm', hy⟩ := run_fresh hrun hcl hs2 hn2
    (encodeRecord r.type r.version r.fragment ++ y) (b0 ++ encodeRecord r.type r.version r.fragment ++ y).size
    (by simp only [ByteArray.size_append]; omega)
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp only [ByteArray.size_append] at hm'; omega⟩
  rw [ho_enc m' _ _ _ _ (Or.inl (by rw [hty]; rfl)) hf, if_pos (by rw [hty]; rfl)] at hy
  refine ⟨msg, first_of (z := rest ++ Dual.handshakeOctets m' y) ?_ hm, hhrr⟩
  rw [ByteArray.append_assoc] at hy ⊢
  rw [hy, ← ByteArray.append_assoc, hp, ByteArray.append_assoc]

end TlsClient.DualP
