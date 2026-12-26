import TlsClient.Proofs.DualPlain

/-!
# Leaving the first `WAIT_SH`

A client with no HelloRetryRequest leaves its first `WAIT_SH` only on a whole handshake message,
so the server's octets that move it on have a first message (`left_first`).
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.DualP

open Tls.Spec TlsClient.InboxP

variable {K : Type} {cfg : ClientConfig K}

/-- More octets keep the first message. -/
theorem first_ext {b y m : ByteArray} (h : Dual.firstMessage b = some m) :
    Dual.firstMessage (b ++ y) = some m := by
  rw [← bs_ofBA b] at h
  rw [← bs_ofBA b, ← bs_ofBA y, ← bs_append]
  set l := ofBA b
  set k := ofBA y
  unfold Dual.firstMessage at h
  rw [bs_size, ho_bs] at h
  set H := hoL l.length l with hH
  dsimp only at h
  split_ifs at h with hc
  cases h
  obtain ⟨h4, hn⟩ := hc
  rw [bs_size] at h4 hn
  rw [bs_get H 1 (by omega), bs_get H 2 (by omega), bs_get H 3 (by omega)] at hn ⊢
  have hw : SessionP.Whole (H.take (4 + (H[1]!.val * 65536 + H[2]!.val * 256 + H[3]!.val))) := by
    refine ⟨by rw [List.length_take]; omega, ?_⟩
    rw [List.length_take, Nat.min_eq_left hn]
    have g : ∀ i, i < 4 → (H.take (4 + (H[1]!.val * 65536 + H[2]!.val * 256 + H[3]!.val)))[i]! =
        H[i]! := by
      intro i hi
      rw [getElem!_pos _ i (by rw [List.length_take]; omega), getElem!_pos H i (by omega),
        List.getElem_take]
    rw [g 1 (by omega), g 2 (by omega), g 3 (by omega)]
    omega
  obtain ⟨z, hz⟩ := hoL_prefix l.length (l ++ k).length l k (by simp)
  have := first_of_prefix (b := bs (l ++ k))
    (msg := H.take (4 + (H[1]!.val * 65536 + H[2]!.val * 256 + H[3]!.val)))
    (z := H.drop (4 + (H[1]!.val * 65536 + H[2]!.val * 256 + H[3]!.val)) ++ z)
    (by rw [bs_size, ho_bs, hz, ← hH, ← List.append_assoc, List.take_append_drop]) hw
  rw [this, bs_extract_mid, List.drop_zero, Nat.sub_zero]

theorem reads_first {c c' : Connection} (hr : Reads cfg c c') :
    c' = c ∨ ∃ msg rest, c.pending = msg ++ rest ∧ IsMessage msg := by
  induction hr with
  | refl => exact Or.inl rfl
  | message hc hp hm hs hre ih =>
    right
    rcases ih with rfl | h
    · exact ⟨_, _, hp, hm⟩
    · exact h

/-- A client with no HelloRetryRequest is still in its first `WAIT_SH`, or the server's octets
have a first message. -/
theorem left_first {h : Hello} (hh : h.retry = none) {b : ByteArray} {c : Connection}
    (hr : Run cfg h b c) :
    (∃ h', c.session = .waitSh h' ∧ h'.retry = none ∧ c.closed = false) ∨
      ∃ m, Dual.firstMessage b = some m := by
  induction hr with
  | start => exact Or.inl ⟨h, rfl, hh, rfl⟩
  | @record b c c1 r hc0 ho hrc ih =>
    rcases ih with ⟨h', hs, hn, hcl⟩ | ⟨m, hm⟩
    · cases hrc with
      | changeCipherSpec => exact Or.inl ⟨h', hs, hn, hcl⟩
      | userCanceled => exact Or.inl ⟨h', hs, hn, hcl⟩
      | closeNotify ht hop hp hx hd hhs => rw [hs] at hhs; cases hhs
      | applicationData ht hop hp hhs => rw [hs] at hhs; cases hhs
      | handshake ht hop hreads hpart =>
        rcases reads_first hreads with e | ⟨msg, rest, hp, hm⟩
        · rw [e]; exact Or.inl ⟨h', hs, hn, hcl⟩
        · right
          simp only at hp
          obtain ⟨hf, hty, rfl⟩ := open_fresh hs hop
          have hz := enc_size r.type r.version r.fragment
          obtain ⟨m, hm', hy⟩ := run_fresh hc0 hcl hs hn
            (encodeRecord r.type r.version r.fragment ++ ByteArray.empty)
            (b ++ encodeRecord r.type r.version r.fragment).size
            (by simp only [ByteArray.size_append]; omega)
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 :=
            ⟨m - 1, by simp only [ByteArray.size_append] at hm'; omega⟩
          rw [ho_enc m' _ _ _ _ (Or.inl (by rw [hty]; rfl)) hf, if_pos (by rw [hty]; rfl)] at hy
          refine ⟨msg, first_of (z := rest ++ Dual.handshakeOctets m' ByteArray.empty) ?_ hm⟩
          rw [ByteArray.append_empty] at hy
          rw [hy, ← ByteArray.append_assoc, hp, ByteArray.append_assoc]
    · exact Or.inr ⟨m, first_ext hm⟩
  | update hc0 he hu ih =>
    rcases ih with ⟨h', hs, -, -⟩ | hm
    · rw [hs] at he; cases he
    · exact Or.inr hm
  | ignored hc0 hcl' x ih =>
    rcases ih with ⟨h', hs, hn, hcl⟩ | ⟨m, hm⟩
    · rw [hcl] at hcl'; cases hcl'
    · exact Or.inr ⟨m, first_ext hm⟩

end TlsClient.DualP
