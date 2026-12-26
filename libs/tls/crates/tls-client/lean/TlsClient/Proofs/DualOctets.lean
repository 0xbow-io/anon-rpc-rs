import TlsClient.Proofs.Inbox

/-!
# The first handshake message of the dual client's input

`Tls.Spec.Dual.chooses12` reads the first whole handshake message of the server's octets. The
inbox finds the same message in its records: `first_message_at` shows that octets that start with
the inbox's records `W`, a record `r`, and anything after have the inbox's first message as theirs,
and `decide_tls12` and `decide_retry` that the inbox's choice is the specification's.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.InboxP

open Tls.Spec

/-- `handshakeOctets` on a list of Rust bytes. -/
def hoL : Nat → List Std.U8 → List Std.U8
  | 0, _ => []
  | n + 1, l =>
    if 5 ≤ l.length ∧ 5 + recLen l ≤ l.length ∧ recLen l ≤ 2 ^ 14 ∧
        (recType l = 22 ∨ recType l = 21 ∨ recType l = 20) then
      (if recType l = 22 then (l.drop 5).take (recLen l) else []) ++ hoL n (l.drop (5 + recLen l))
    else []

theorem bs_extract_mid (l : List Std.U8) (a b : Nat) :
    (bs l).extract a b = bs ((l.drop a).take (b - a)) := by
  apply ByteArray.ext
  simp [bs, List.map_take, List.map_drop]

theorem bs_get (l : List Std.U8) (i : Nat) (h : i < l.length) : (bs l)[i]!.toNat = l[i]!.val := by
  rw [RecordP.bs_getElem! l i h, w8_toNat, getElem!_pos l i h]

theorem ho_bs (n : Nat) (l : List Std.U8) :
    Dual.handshakeOctets n (bs l) = bs (hoL n l) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    by_cases h5 : 5 ≤ l.length
    · have hlen : (bs l)[3]!.toNat * 256 + (bs l)[4]!.toNat = recLen l := by
        rw [bs_get l 3 (by omega), bs_get l 4 (by omega)]; rfl
      have ht : (bs l)[0]!.toNat = recType l := by rw [bs_get l 0 (by omega)]; rfl
      simp only [Dual.handshakeOctets, hoL, hlen, ht, bs_size, maxPlaintextLength,
        ContentType.code]
      split_ifs with h1 h2 h2 <;> first
        | rfl
        | (rw [bs_extract_mid, bs_extract_mid, ih, ← bs_append, Nat.add_sub_cancel_left,
            List.take_of_length_le (l := List.drop (5 + recLen l) l) (by simp)])
        | (rw [bs_extract_mid, ih, ByteArray.empty_append,
            List.take_of_length_le (l := List.drop (5 + recLen l) l) (by simp)]; rfl)
        | (exfalso; omega)
    · simp only [Dual.handshakeOctets, hoL, bs_size]
      rw [if_neg (fun h => h5 h.1), if_neg (fun h => h5 h.1), bs_nil]

/-- More octets only add handshake octets. -/
theorem hoL_prefix (n m : Nat) (l y : List Std.U8) (hnm : n ≤ m) :
    ∃ z, hoL m (l ++ y) = hoL n l ++ z := by
  induction n generalizing m l with
  | zero => exact ⟨hoL m (l ++ y), rfl⟩
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    by_cases hc : 5 ≤ l.length ∧ 5 + recLen l ≤ l.length ∧ recLen l ≤ 2 ^ 14 ∧
        (recType l = 22 ∨ recType l = 21 ∨ recType l = 20)
    · have hl : recLen (l ++ y) = recLen l := recLen_app hc.1
      have ht : recType (l ++ y) = recType l := recType_app hc.1
      have hc' : 5 ≤ (l ++ y).length ∧ 5 + recLen (l ++ y) ≤ (l ++ y).length ∧
          recLen (l ++ y) ≤ 2 ^ 14 ∧
          (recType (l ++ y) = 22 ∨ recType (l ++ y) = 21 ∨ recType (l ++ y) = 20) := by
        rw [hl, ht, List.length_append]; omega
      obtain ⟨z, hz⟩ := ih m (l.drop (5 + recLen l)) (by omega)
      refine ⟨z, ?_⟩
      have hd5 : (l ++ y).drop 5 = l.drop 5 ++ y := List.drop_append_of_le_length hc.1
      have hdl : (l ++ y).drop (5 + recLen l) = l.drop (5 + recLen l) ++ y :=
        List.drop_append_of_le_length hc.2.1
      simp only [hoL]
      rw [if_pos hc', if_pos hc, hl, ht, hd5, hdl, hz]
      split_ifs
      · rw [List.take_append_of_le_length (by simp; omega), List.append_assoc]
      · rw [List.nil_append, List.nil_append]
    · refine ⟨hoL (m + 1) (l ++ y), ?_⟩
      simp only [hoL]
      rw [if_neg hc, List.nil_append]

/-- A whole record that the inbox reads before the ServerHello. -/
theorem hoL_rec (n : Nat) (r y : List Std.U8) (hr : WholeRec r) (ht : typeOk (recType r))
    (hl : recLen r ≤ 2 ^ 14) :
    hoL (n + 1) (r ++ y) = (if recType r = 22 then r.drop 5 else []) ++ hoL n y := by
  have hw := whole_len hr
  have hc : 5 ≤ (r ++ y).length ∧ 5 + recLen (r ++ y) ≤ (r ++ y).length ∧
      recLen (r ++ y) ≤ 2 ^ 14 ∧
      (recType (r ++ y) = 22 ∨ recType (r ++ y) = 21 ∨ recType (r ++ y) = 20) := by
    rw [recLen_app hr.1, recType_app hr.1, List.length_append]
    refine ⟨by omega, by omega, hl, ?_⟩
    rcases ht with h | h | h <;> simp [h]
  have hd5 : (r ++ y).drop 5 = r.drop 5 ++ y := List.drop_append_of_le_length hr.1
  have hdy : (r ++ y).drop (5 + recLen r) = y := by
    rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
      List.nil_append]
  simp only [hoL]
  rw [if_pos hc, recLen_app hr.1, recType_app hr.1, hd5, hdy]
  split_ifs
  · rw [List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp; omega)]
  · rfl

/-- The inbox's records give the handshake octets that it collected. -/
theorem hoL_plain {W hs : List Std.U8} (hp : Plain W hs) (y : List Std.U8) (n : Nat)
    (hn : W.length ≤ n) : ∃ m, n - W.length ≤ m ∧ hoL n (W ++ y) = hs ++ hoL m y := by
  induction hp generalizing y n with
  | nil => exact ⟨n, by simp, rfl⟩
  | @snoc W hs r hW hr ht hl ih =>
    have h5 := hr.1
    obtain ⟨m, hm, he⟩ := ih (r ++ y) n (by simp at hn; omega)
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hn; omega⟩
    refine ⟨m', by simp at hn ⊢; omega, ?_⟩
    rw [List.append_assoc, he, hoL_rec m' r y hr ht hl, List.append_assoc]

theorem hoL_len (n : Nat) (l : List Std.U8) : (hoL n l).length ≤ l.length := by
  induction n generalizing l with
  | zero => simp [hoL]
  | succ n ih =>
    simp only [hoL]
    split_ifs with h1 h2
    · have := ih (l.drop (5 + recLen l))
      simp only [List.length_append, List.length_take, List.length_drop] at this ⊢
      omega
    · have := ih (l.drop (5 + recLen l))
      simp only [List.length_append, List.length_drop, List.length_nil] at this ⊢
      omega
    · simp

/-- The first message of octets whose handshake octets start with a whole message `msg`. -/
theorem first_of_prefix {b : ByteArray} {msg z : List Std.U8}
    (hb : Dual.handshakeOctets b.size b = bs (msg ++ z)) (hw : SessionP.Whole msg) :
    Dual.firstMessage b = some (bs msg) := by
  unfold Dual.firstMessage
  simp only [hb]
  have h4 := hw.header
  have hlen := hw.length
  have e1 : (bs (msg ++ z))[1]!.toNat = msg[1]!.val := by
    rw [bs_get _ 1 (by simp; omega), get_app (by omega)]
  have e2 : (bs (msg ++ z))[2]!.toNat = msg[2]!.val := by
    rw [bs_get _ 2 (by simp; omega), get_app (by omega)]
  have e3 : (bs (msg ++ z))[3]!.toNat = msg[3]!.val := by
    rw [bs_get _ 3 (by simp; omega), get_app (by omega)]
  rw [e1, e2, e3, hlen, if_pos (by simp; omega)]
  congr 1
  rw [bs_extract_mid, List.drop_zero, Nat.sub_zero, List.take_append_of_le_length (by omega)]
  congr 1
  rw [List.take_of_length_le (by omega)]

/-- The inbox's first message `msg`, in the record `r` after its records `W`, is the first message
of every octets that start with them. -/
theorem first_message_at {W hs0 r msg : List Std.U8} (hp : Plain W hs0) (hr : WholeRec r)
    (ht : recType r = 22) (hl : recLen r ≤ 2 ^ 14) {k : Nat} (hk : k ≤ (hs0 ++ r.drop 5).length)
    (hw : SessionP.Whole ((hs0 ++ r.drop 5).take k)) (y : List Std.U8) :
    Dual.firstMessage (bs (W ++ r ++ y)) = some (bs ((hs0 ++ r.drop 5).take k)) := by
  have hp' : Plain (W ++ r) (hs0 ++ r.drop 5) := by
    have := Plain.snoc hp hr (Or.inl ht) hl
    rwa [if_pos ht] at this
  obtain ⟨m, -, he⟩ := hoL_plain hp' y (W ++ r ++ y).length (by simp)
  refine first_of_prefix (z := (hs0 ++ r.drop 5).drop k ++ hoL m y) ?_ hw
  rw [bs_size, ho_bs, he, ← List.append_assoc, List.take_append_drop]

/-- Octets whose handshake octets have no whole message have no first message. -/
theorem first_none {b : ByteArray} {hs : List Std.U8}
    (hb : Dual.handshakeOctets b.size b = bs hs) (hp : IsPartial (bs hs)) :
    Dual.firstMessage b = none := by
  unfold Dual.firstMessage
  simp only [hb]
  rw [if_neg]
  rintro ⟨h4, hn⟩
  rcases hp with h | h <;> omega

/-! ## The inbox's choice -/

theorem body_eq (l : List Std.U8) : (bs l).extract 4 (bs l).size = bs (l.drop 4) := by
  rw [bs_extract_mid, bs_size, List.take_of_length_le (by simp)]

theorem hrr_body_eq (l : List Std.U8) (h0 : l[0]!.val = 2) (h4 : 4 ≤ l.length) :
    hrrBody ((bs l).extract 4 (bs l).size) = isHelloRetryRequest (bs l) := by
  have hb : ((bs l)[0]! == UInt8.ofNat serverHelloType) = true := by
    rw [RecordP.bs_getElem! l 0 (by omega), w8_ofNat, ← getElem!_pos l 0 (by omega), h0]; rfl
  unfold hrrBody isHelloRetryRequest
  rw [hb, body_eq, bs_extract_mid, bs_extract_mid, bs_size, bs_size, List.drop_drop]
  by_cases h : 38 ≤ l.length
  · simp [h, show 34 ≤ l.length - 4 by omega]
  · simp [h, show ¬ 34 ≤ l.length - 4 by omega]

theorem type_bs (l : List Std.U8) (h4 : 4 ≤ l.length) : (bs l)[0]!.toNat = l[0]!.val :=
  bs_get l 0 (by omega)

/-- The inbox retries on a HelloRetryRequest. -/
theorem decide_retry (l : List Std.U8) (h4 : 4 ≤ l.length) :
    decideOf (bs l) = .Retry ↔ isHelloRetryRequest (bs l) = true := by
  unfold decideOf
  rw [type_bs l h4]
  by_cases h0 : l[0]!.val = 2
  · rw [if_pos h0, ← hrr_body_eq l h0 h4]
    unfold peekOf
    split_ifs <;> simp_all
  · rw [if_neg h0]
    have : isHelloRetryRequest (bs l) = false := by
      unfold isHelloRetryRequest
      have hb : ((bs l)[0]! == UInt8.ofNat serverHelloType) = false := by
        rw [RecordP.bs_getElem! l 0 (by omega), w8_ofNat, ← getElem!_pos l 0 (by omega)]
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro he
        have := congrArg UInt8.toNat he
        rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by scalar_tac)] at this
        exact h0 (by simpa [serverHelloType] using this)
      rw [hb]; simp
    simp [this]

/-- The inbox chooses TLS 1.2 where the specification does. -/
theorem decide_tls12 (l : List Std.U8) (h4 : 4 ≤ l.length) :
    decideOf (bs l) = .Tls12 ↔ Dual.selects12 (bs l) = true := by
  unfold decideOf Dual.selects12
  rw [type_bs l h4]
  by_cases h0 : l[0]!.val = 2
  · rw [if_pos h0, ← hrr_body_eq l h0 h4]
    generalize (bs l).extract 4 (bs l).size = B
    unfold peekOf bwv
    simp only [h0, serverHelloType, decide_true, Bool.true_and]
    split_ifs with ha hb <;> simp_all <;> exact hb
  · rw [if_neg h0]
    simp only [serverHelloType, h0, decide_false, Bool.false_and]
    simp

end TlsClient.InboxP
