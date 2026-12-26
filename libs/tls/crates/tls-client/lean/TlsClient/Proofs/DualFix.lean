import TlsClient.Proofs.DualDecide

/-!
# The version that the dual client's octets fix

The first whole handshake message of the server's octets stays the first of every longer octets
(`first_mono`). So once the inbox chooses TLS 1.3 by a whole ServerHello, or by a header that ends
the handshake octets, no later octets choose TLS 1.2 or hold a HelloRetryRequest that the TLS 1.3
client reads in its first `WAIT_SH` (`Fixed13`).
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.DualP

open Tls.Spec TlsClient.InboxP

variable {K : Type} {cfg : ClientConfig K}

/-- The first message of `b` is the first of `b ++ y`. -/
theorem first_mono {b m : ByteArray} (hf : Dual.firstMessage b = some m) (y : ByteArray) :
    Dual.firstMessage (b ++ y) = some m := by
  rw [← bs_ofBA b] at hf ⊢
  rw [← bs_ofBA y, ← bs_append]
  generalize ofBA b = l at hf
  generalize ofBA y = ly
  obtain ⟨z, hz⟩ := hoL_prefix l.length (l ++ ly).length l ly (by simp)
  have hf' := hf
  unfold Dual.firstMessage at hf'
  simp only [bs_size, ho_bs] at hf'
  generalize hhs : hoL l.length l = hs at hf' hz
  split_ifs at hf' with hc
  injection hf' with hm
  obtain ⟨h4, hn⟩ := hc
  try rw [bs_size] at h4
  try rw [bs_size] at hn
  rw [bs_get hs 1 (by omega), bs_get hs 2 (by omega), bs_get hs 3 (by omega)] at hn hm
  generalize hN : 4 + (hs[1]!.val * 65536 + hs[2]!.val * 256 + hs[3]!.val) = N at hn hm
  have hw : SessionP.Whole (hs.take N) := by
    refine ⟨by simp; omega, ?_⟩
    rw [← List.take_append_drop N hs] at hN
    rw [get_app (by simp; omega), get_app (by simp; omega), get_app (by simp; omega)] at hN
    simp only [List.length_take]
    omega
  have hsplit : Dual.handshakeOctets (bs (l ++ ly)).size (bs (l ++ ly)) =
      bs (hs.take N ++ (hs.drop N ++ z)) := by
    rw [bs_size, ho_bs, hz, ← List.append_assoc, List.take_append_drop]
  rw [first_of_prefix hsplit hw, ← hm, bs_extract_mid, List.drop_zero, Nat.sub_zero]

/-- Whether octets choose TLS 1.2 depends only on their first message. -/
theorem chooses_mono {b : ByteArray} (hc : Dual.chooses12 b = true) (y : ByteArray) :
    Dual.chooses12 (b ++ y) = true := by
  unfold Dual.chooses12 at hc ⊢
  cases hf : Dual.firstMessage b with
  | none => rw [hf] at hc; cases hc
  | some m => rw [hf] at hc; rw [first_mono hf y]; exact hc

/-- No octets that start with `L` hold a HelloRetryRequest that the TLS 1.3 client at `h` reads in
its first `WAIT_SH`, or choose TLS 1.2. -/
def Fixed13 (cfg : ClientConfig K) (h : Hello) (L : List Std.U8) : Prop :=
  ∀ y : List Std.U8, ¬ EscRun cfg h (bs (L ++ y)) ∧ Dual.chooses12 (bs (L ++ y)) = false

theorem Fixed13.more {h : Hello} {L : List Std.U8} (hf : Fixed13 cfg h L) (z : List Std.U8) :
    Fixed13 cfg h (L ++ z) := by
  intro y
  rw [List.append_assoc]
  exact hf (z ++ y)

/-- `Fixed13` holds of every octets that a prefix of an extension of `L` has. -/
theorem Fixed13.prefix {h : Hello} {L : List Std.U8} (hf : Fixed13 cfg h L) {b y : ByteArray}
    {z : List Std.U8} (hb : bs (L ++ z) = b ++ y) :
    ¬ EscRun cfg h b ∧ Dual.chooses12 b = false := by
  obtain ⟨h1, h2⟩ := hf z
  rw [hb] at h1 h2
  refine ⟨fun he => h1 (esc_more he y), ?_⟩
  cases hc : Dual.chooses12 b with
  | false => rfl
  | true => rw [chooses_mono hc y] at h2; cases h2

/-- Octets whose every extension has the first message `l`, a ServerHello that chooses TLS 1.3. -/
theorem fixed_first {h : Hello} {L l : List Std.U8}
    (hfm : ∀ y : List Std.U8, Dual.firstMessage (bs (L ++ y)) = some (bs l)) (h4 : 4 ≤ l.length)
    (hd : decideOf (bs l) = .Tls13) : Fixed13 cfg h L := by
  intro y
  refine ⟨fun he => ?_, ?_⟩
  · obtain ⟨msg, hm, hh⟩ := esc_first he
    rw [hfm y] at hm
    injection hm with hm
    rw [← hm, ← decide_retry l h4, hd] at hh
    cases hh
  · unfold Dual.chooses12
    rw [hfm y]
    cases hs : Dual.selects12 (bs l) with
    | false => exact hs
    | true => rw [← decide_tls12 l h4, hd] at hs; cases hs

/-- Octets none of whose extensions has a first message. -/
theorem fixed_none {h : Hello} {L : List Std.U8}
    (hfm : ∀ y : List Std.U8, Dual.firstMessage (bs (L ++ y)) = none) : Fixed13 cfg h L := by
  intro y
  refine ⟨fun he => ?_, ?_⟩
  · obtain ⟨msg, hm, -⟩ := esc_first he
    rw [hfm y] at hm
    cases hm
  · unfold Dual.chooses12
    rw [hfm y]

/-- A record whose header the 1.3 client refuses ends the handshake octets of every extension. -/
theorem header_all {W hs0 r : List Std.U8} (hp : Plain W hs0) (hpart : IsPartial (bs hs0))
    (h5 : 5 ≤ r.length) (ht : ¬ (typeOk (recType r) ∧ recLen r ≤ 2 ^ 14)) (y : List Std.U8) :
    Dual.firstMessage (bs (W ++ r ++ y)) = none := by
  apply first_none (hs := hs0) _ hpart
  rw [bs_size, ho_bs, List.append_assoc]
  obtain ⟨m, hm, he⟩ := hoL_plain hp (r ++ y) (W ++ (r ++ y)).length (by simp)
  rw [he]
  have : hoL m (r ++ y) = [] := by
    cases m with
    | zero => rfl
    | succ m =>
      unfold hoL
      rw [if_neg]
      intro hc
      apply ht
      rw [recType_app h5, recLen_app h5] at hc
      refine ⟨?_, hc.2.2.1⟩
      unfold typeOk
      omega
  rw [this, List.append_nil]

theorem first_size {b m : ByteArray} (hf : Dual.firstMessage b = some m) : 4 ≤ m.size := by
  unfold Dual.firstMessage at hf
  dsimp only at hf
  split_ifs at hf with hc
  injection hf with hm
  rw [← hm, ByteArray.size_extract]
  omega

/-- The inbox chose TLS 1.3 by its rule for a `change_cipher_spec` (alternative 18), or for
handshake octets past `4 + 65535` (alternatives 7, 14 and 16) whose first message is not whole,
is a HelloRetryRequest, or chooses TLS 1.2. -/
def AltWhy13 (W hs0 r : List Std.U8) (x : inbox.Inbox) : Prop :=
  (WholeRec r ∧ recType r = 20 ∧ recLen r ≤ 2 ^ 14 ∧ hs0 = [] ∧
      ¬ (r.drop 5 = [1#u8] ∧ x.ccs.val ≤ 2)) ∨
    (WholeRec r ∧ recType r = 22 ∧ recLen r ≤ 2 ^ 14 ∧ 65535 + 4 < hs0.length + (r.drop 5).length ∧
      (Dual.firstMessage (bs (W ++ r)) = none ∨ ∃ m, Dual.firstMessage (bs (W ++ r)) = some m ∧
        (isHelloRetryRequest m = true ∨ Dual.selects12 m = true)))

/-- When the inbox chooses TLS 1.3, the octets fix it, or one of the rules `AltWhy13` names chose. -/
theorem why13 {h : Hello} {W hs0 r : List Std.U8} {x : inbox.Inbox} {v : inbox.Version}
    (hp : Plain W hs0) (hpre : Pre cfg h W hs0) (hwhy : DecideWhy W hs0 r x v) (hv : v = .Tls13) :
    Fixed13 cfg h (W ++ r) ∨ AltWhy13 W hs0 r x := by
  cases hwhy with
  | @peek k hr ht hl hh hk4 hk hkm hw hc hre =>
    left
    rw [hh] at hk hw hv
    exact fixed_first (fun y => first_message_at (msg := []) hp hr ht hl hk hw y)
      (by rw [List.length_take]; omega) hv
  | header h5 hle ht => exact Or.inl (fixed_none (header_all hp hpre.1 h5 ht))
  | ccs hr ht hl hh hq => exact Or.inr (Or.inl ⟨hr, ht, hl, hh, hq⟩)
  | long hr ht hl hf hb =>
    cases hfm : Dual.firstMessage (bs (W ++ r)) with
    | none => exact Or.inr (Or.inr ⟨hr, ht, hl, hb, Or.inl hfm⟩)
    | some m =>
      have h4 : 4 ≤ (ofBA m).length := by rw [ofBA_length]; exact first_size hfm
      have hm : m = bs (ofBA m) := (bs_ofBA m).symm
      cases hd : decideOf m with
      | Tls13 =>
        left
        rw [hm] at hd hfm
        exact fixed_first (fun y => by rw [bs_append, first_mono hfm]) h4 hd
      | Retry =>
        rw [hm] at hd
        exact Or.inr (Or.inr ⟨hr, ht, hl, hb, Or.inr ⟨m, hfm, Or.inl (by
          rw [hm]; exact (decide_retry _ h4).1 hd)⟩⟩)
      | Tls12 =>
        rw [hm] at hd
        exact Or.inr (Or.inr ⟨hr, ht, hl, hb, Or.inr ⟨m, hfm, Or.inr (by
          rw [hm]; exact (decide_tls12 _ h4).1 hd)⟩⟩)

/-- A ServerHello step to `WAIT_SH` reads a HelloRetryRequest. -/
theorem hrr_some {fresh : NamedGroup → ClientKey} {h h2 : Hello} {msg : ByteArray}
    {sent : List ByteArray} (hs : clientStep cfg fresh (.waitSh h) msg = .ok (.waitSh h2, sent)) :
    h2.retry.isSome = true := by
  unfold clientStep at hs
  dsimp only at hs
  split_ifs at hs with h1 h2' h3
  all_goals first
    | (cases hs; done)
    | (obtain ⟨sh, -, hs⟩ := ok_bind hs
       obtain ⟨n, -, hs⟩ := ok_bind hs
       injection hs with hs
       injection hs with ha hb
       cases ha; done)
    | (obtain ⟨sh, -, hs⟩ := ok_bind hs
       obtain ⟨h', ho, hs⟩ := ok_bind hs
       injection hs with hs
       injection hs with ha hb
       injection ha with ha
       subst ha
       unfold onHelloRetryRequest at ho
       obtain ⟨_, _, ho⟩ := ok_bind ho
       obtain ⟨_, _, ho⟩ := ok_bind ho
       dsimp only at ho
       repeat' (first | (obtain ⟨_, _, ho⟩ := ok_bind ho) | (dsimp only at ho) | (split at ho))
       all_goals (try (cases ho; done))
       all_goals (injection ho with ho; rw [← ho]; rfl))

end TlsClient.DualP
