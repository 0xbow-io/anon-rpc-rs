/-
rend-spec-v3 section 6's address encoding and parse are inverse: `parse (address pk) = .ok pk` for
every 32-octet key. So `Spec.OnionAddress.parse` accepts real addresses, and with
`Proofs.OnionChecksum.parse_spec`, `OnionAddress::parse` returns `Ok` on them. This makes the parse
theorem non-vacuous.
-/
import AnonRpcTor.Spec.OnionAddress
import KeccakKmac.Proofs.Sponge

namespace AnonRpcTor.Proofs.OnionAddressRoundTrip

open AnonRpcTor.Spec AnonRpcTor.Spec.OnionAddress

/-- Slice `g` of a flattening of `n` blocks of length `k` is block `g`. -/
theorem flat_slice {α : Type} (f : Nat → List α) (k : Nat) (hf : ∀ i, (f i).length = k) :
    ∀ n g, g < n → (((List.range n).flatMap f).drop (k * g)).take k = f g := by
  have hlen : ∀ n, ((List.range n).flatMap f).length = k * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, List.flatMap_append, ih, hf, Nat.mul_succ]
  intro n
  induction n with
  | zero => intro g hg; omega
  | succ n ih =>
    intro g hg
    rw [List.range_succ, List.flatMap_append]
    by_cases hgn : g < n
    · rw [List.drop_append_of_le_length (by rw [hlen]; exact Nat.mul_le_mul_left k (by omega)),
        List.take_append_of_le_length (by
          rw [List.length_drop, hlen, ← Nat.mul_sub]
          exact Nat.le_mul_of_pos_right k (by omega)), ih g hgn]
    · have : g = n := by omega
      subst this
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [show k * g = ((List.range g).flatMap f).length by rw [hlen], List.drop_left,
        List.take_of_length_le (by rw [hf])]

/-- The first `n` blocks of length `k` of a list flatten back to its first `k * n` elements. -/
theorem flat_groups {α : Type} (l : List α) (k : Nat) :
    ∀ n, (List.range n).flatMap (fun g => (l.drop (k * g)).take k) = l.take (k * n) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [Nat.mul_succ, List.take_add]

theorem be32_append_one (l : List Nat) (x : Nat) : be32 (l ++ [x]) = 32 * be32 l + x := by
  simp [be32, List.foldl_append]

theorem length_digits32 (n v : Nat) : (digits32 n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [digits32, ih]

theorem digits32_lt (n v : Nat) : ∀ d ∈ digits32 n v, d < 32 := by
  induction n generalizing v with
  | zero => intro d hd; simp [digits32] at hd
  | succ n ih =>
    intro d hd
    simp only [digits32, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | hd
    · exact ih _ d hd
    · omega

theorem be32_digits32 (n v : Nat) : be32 (digits32 n v) = v % 32 ^ n := by
  induction n generalizing v with
  | zero => simp [digits32, be32, Nat.mod_one]
  | succ n ih =>
    rw [digits32, be32_append_one, ih, Nat.pow_succ, Nat.mul_comm (32 ^ n) 32, Nat.mod_mul]
    omega

theorem be_lt (l : List Nat) (h : Octets l) : be l < 256 ^ l.length := by
  have e := be_beBytes l.length (be l)
  rw [beBytes_be l h] at e
  rw [e]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))

/-- The alphabet's symbols read back as their values. -/
theorem symbol_alphabet : ∀ d, d < 32 → symbol (ALPHABET.getD d 0) = some d := by decide

/-- No symbol of the alphabet is a dot. -/
theorem alphabet_ne_dot : ∀ d, d < 32 → ALPHABET.getD d 0 ≠ 46 := by decide

theorem mapM_symbol (D : List Nat) (h : ∀ d ∈ D, d < 32) :
    (D.map fun d => ALPHABET.getD d 0).mapM symbol = some D := by
  induction D with
  | nil => rfl
  | cons d D ih =>
    simp only [List.map_cons, List.mapM_cons, symbol_alphabet d (h d (by simp)),
      ih (fun x hx => h x (by simp [hx]))]
    rfl

theorem suffix_lower : SUFFIX.map lower = SUFFIX := by decide

theorem checksum_octets (pk : List Nat) : Octets (checksum pk) := by
  intro x hx
  unfold checksum sha3_256 at hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  simp only [List.getElem_take, List.getElem_map]
  exact UInt8.toNat_lt _

theorem sha3_length (m : List Nat) : (sha3_256 m).length = 32 := by
  unfold sha3_256
  rw [List.length_map, Keccak.SpongeBytes.sha3_256_hash, keccak_kmac.Sponge.stream_eq 136 (by decide),
    List.length_ofFn]

/-- The symbol values `base32` writes for `bs`. -/
def digitsOf (bs : List Nat) : List Nat :=
  (List.range (bs.length / 5)).flatMap fun g => digits32 8 (be (group bs g))

theorem base32_eq (bs : List Nat) : base32 bs = (digitsOf bs).map fun d => ALPHABET.getD d 0 := by
  unfold base32 digitsOf
  rw [List.map_flatMap]

/-- 35 octets come back from their 56 symbol values. -/
theorem decode_digits (bs : List Nat) (hl : bs.length = 35) (ho : Octets bs) :
    decode (digitsOf bs) = bs ∧ (digitsOf bs).length = 56 := by
  have hn : bs.length / 5 = 7 := by omega
  have hd : ∀ i, (digits32 8 (be (group bs i))).length = 8 := fun i => length_digits32 _ _
  have hlen : (digitsOf bs).length = 56 := by
    unfold digitsOf; rw [hn]
    simp [List.length_flatMap, hd]
  refine ⟨?_, hlen⟩
  unfold decode
  have hg : ∀ g, g < 7 → beBytes 5 (be32 (symbols (digitsOf bs) g)) = group bs g := by
    intro g hgl
    unfold symbols digitsOf
    rw [hn, flat_slice _ 8 hd 7 g hgl, be32_digits32]
    have hgo : Octets (group bs g) := fun x hx =>
      ho x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    have hgl5 : (group bs g).length = 5 := by
      unfold group; simp only [List.length_take, List.length_drop]; omega
    have hlt := be_lt _ hgo
    rw [hgl5] at hlt
    rw [Nat.mod_eq_of_lt (by simpa using hlt)]
    have := beBytes_be _ hgo
    rw [hgl5] at this
    exact this
  rw [List.flatMap_congr (fun g hg' => hg g (List.mem_range.mp hg'))]
  unfold group
  rw [flat_groups bs 5 7, List.take_of_length_le (by omega)]

/-- Section 6: an address parses back to its key. -/
theorem parse_address (pk : List Nat) (hl : pk.length = 32) (ho : Octets pk) :
    parse (address pk) = .ok pk := by
  have hcl : (checksum pk).length = 2 := by
    unfold checksum; simp [sha3_length]
  generalize hb : pk ++ checksum pk ++ [VERSION] = bs
  have hbl : bs.length = 35 := by rw [← hb]; simp [hl, hcl]
  have hbo : Octets bs := by
    rw [← hb]; intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | hx
    · exact ho x hx
    · exact checksum_octets pk x hx
    · rw [hx]; decide
  obtain ⟨hdec, hdl⟩ := decode_digits bs hbl hbo
  have hdlt : ∀ d ∈ digitsOf bs, d < 32 := by
    intro d hd
    unfold digitsOf at hd
    simp only [List.mem_flatMap] at hd
    obtain ⟨_, _, hd⟩ := hd
    exact digits32_lt _ _ d hd
  unfold address
  rw [hb, base32_eq]
  generalize hL : (digitsOf bs).map (fun d => ALPHABET.getD d 0) = L
  have hLl : L.length = 56 := by rw [← hL, List.length_map, hdl]
  unfold parse
  have e1 : (L ++ SUFFIX).length - SUFFIX.length = L.length := by simp
  rw [if_neg (by
    rw [e1, List.drop_left, suffix_lower]
    simp)]
  simp only [e1, List.take_left]
  have hdot : ¬ 46 ∈ L := by
    rw [← hL]; intro h
    simp only [List.mem_map] at h
    obtain ⟨d, hd, e⟩ := h
    exact alphabet_ne_dot d (hdlt d hd) e
  rw [if_neg hdot, ← hL, mapM_symbol _ hdlt]
  simp only [hdl, ne_eq, not_true_eq_false, if_false, hdec]
  rw [← hb]
  have h34 : (pk ++ checksum pk ++ [VERSION]).getD 34 0 = VERSION := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hl, hcl])]
    simp [hl, hcl]
  have hpk : (pk ++ checksum pk ++ [VERSION]).take 32 = pk := by
    rw [List.append_assoc, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
  have hck : ((pk ++ checksum pk ++ [VERSION]).drop 32).take 2 = checksum pk := by
    rw [List.append_assoc, List.drop_append_of_le_length (by omega),
      List.drop_of_length_le (by omega), List.nil_append,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  simp only [h34, hpk, hck, not_true_eq_false, if_false]

/-- A real key reaches `.ok`: the all-zero key's address parses back to it. -/
theorem parse_address_zero :
    parse (address (List.replicate 32 0)) = .ok (List.replicate 32 0) :=
  parse_address _ (by simp) (by intro x hx; simp at hx; omega)

end AnonRpcTor.Proofs.OnionAddressRoundTrip
