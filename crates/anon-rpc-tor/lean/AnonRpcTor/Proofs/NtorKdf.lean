/-
`hkdf_expand_sha256` against RFC 5869's `HKDF-Expand` (section 2.3), which tor-spec's
KDF-RFC5869 (section 5.2.2) uses for ntor's key material. `tL` and `bL` are `T(i)` and
`T(1) | … | T(n)` on octet lists, as the hkdf package states them.
-/
import AnonRpcTor.Proofs.Ntor

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.NtorKdf

open Sha2Hmac Sha2Hmac.HmacP Sha2Hmac.Common AnonRpcTor.Proofs.Ntor

/-- `T(i)` of RFC 5869 section 2.3. -/
def tL (K info : List UInt8) : Nat → List UInt8
  | 0 => []
  | i + 1 => hmacL Sha2.Spec.HashFunction.sha256 K (tL K info i ++ info ++ [UInt8.ofNat (i + 1)])

/-- `T(1) | … | T(n)` of RFC 5869 section 2.3. -/
def bL (K info : List UInt8) : Nat → List UInt8
  | 0 => []
  | i + 1 => bL K info i ++ tL K info (i + 1)

section Model
variable (K info : List UInt8)

theorem hHL : ∀ l, (Sha2.Spec.HashFunction.sha256.hash (Model.bytes l)).size =
    Sha2.Spec.HashFunction.sha256.L := Sha2Hmac.C256.lawful256.hHL

theorem hLB : Sha2.Spec.HashFunction.sha256.L ≤ Sha2.Spec.HashFunction.sha256.B :=
  Sha2Hmac.C256.lawful256.hLB

theorem sha256_L : Sha2.Spec.HashFunction.sha256.L = 32 := by decide

theorem fold_eq (n : Nat) :
    (List.range n).foldl
      (fun (acc : ByteArray × ByteArray) i =>
        let Ti := Sha2.Spec.hmac Sha2.Spec.HashFunction.sha256 (Model.bytes K)
          (acc.2 ++ Model.bytes info ++ ByteArray.mk #[UInt8.ofNat (i + 1)])
        (acc.1 ++ Ti, Ti))
      (ByteArray.empty, ByteArray.empty) =
      (Model.bytes (bL K info n), Model.bytes (tL K info n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    dsimp only [List.foldl_cons, List.foldl_nil]
    rw [show ByteArray.mk #[UInt8.ofNat (n + 1)] = Model.bytes [UInt8.ofNat (n + 1)] from rfl,
      ← bytes_append, ← bytes_append, hmac_eq _ hLB hHL, ← bytes_append]
    rfl

theorem tL_len (i : Nat) : (tL K info (i + 1)).length = 32 := by
  simp only [tL, hmacL, hl_len _ hHL, sha256_L]

theorem bL_len (n : Nat) : (bL K info n).length = n * 32 := by
  induction n with
  | zero => simp [bL]
  | succ n ih => rw [bL, List.length_append, ih, tL_len, Nat.succ_mul]

theorem bL_add (c k : Nat) : ∃ X, bL K info (c + k) = bL K info c ++ X := by
  induction k with
  | zero => exact ⟨[], by simp⟩
  | succ k ih =>
    obtain ⟨X, hX⟩ := ih
    exact ⟨X ++ tL K info (c + k + 1), by rw [← Nat.add_assoc, bL, hX, List.append_assoc]⟩

theorem take_bL_le (c d n : Nat) (hcd : c ≤ d) (hc : n ≤ c * 32) :
    (bL K info c).take n = (bL K info d).take n := by
  obtain ⟨X, hX⟩ := bL_add K info c (d - c)
  rw [show d = c + (d - c) by omega, hX,
    List.take_append_of_le_length (by rw [bL_len]; exact hc)]

/-- `HKDF-Expand(PRK, info, n)` through `bL`. -/
theorem expand_eq (n : Nat) :
    Sha2.Spec.Hkdf.expand Sha2.Spec.HashFunction.sha256 (Model.bytes K) (Model.bytes info) n =
      if n > 255 * 32 then none
      else some (Model.bytes ((bL K info ((n + 32 - 1) / 32)).take n)) := by
  unfold Sha2.Spec.Hkdf.expand Sha2.Spec.Hkdf.blocks
  simp only [sha256_L]
  split
  · rfl
  · rw [fold_eq]; simp only [extract_bytes]

end Model

/-- The previous block as octets, empty before the first. -/
def prevL : Option (Array Std.U8 32#usize) → List Std.U8
  | none => []
  | some p => p.val

theorem prevL_len (p : Option (Array Std.U8 32#usize)) : (prevL p).length ≤ 32 := by
  cases p <;> simp [prevL]

/-- What the expand loop keeps: `c` blocks done, `done = min(32·c, n)`, the octets written so
far are the first `done` of `T(1) | … | T(c)`, and `previous` is `T(c)`. -/
def Inv (prk info : List UInt8) (n : Nat)
    (x : Std.Usize × Slice Std.U8 × Option (Array Std.U8 32#usize) × Std.U8) : Prop :=
  ∃ c, x.2.2.2.val = c + 1 ∧ x.1.val = min (c * 32) n ∧ x.2.1.length = n ∧
    Hide ((x.2.1.val.take x.1.val).map w8 = (bL prk info c).take x.1.val) ∧
    Hide (oct (prevL x.2.2.1) = tL prk info c)

theorem take_min (l : List Std.U8) (b : Array Std.U8 32#usize) (t : Nat) (ht : t ≤ l.length)
    (h32 : t ≤ 32) :
    (List.setSlice! l 0 (b.val.take t)) = b.val.take t ++ l.drop t := by
  have hb : (b.val.take t).length = t := by simp; omega
  simp only [List.setSlice!, List.take_zero, List.nil_append, hb, Nat.zero_add, Nat.sub_zero,
    Nat.min_eq_left ht]
  rw [List.take_of_length_le (by omega)]

theorem take_bL (c d n : Nat) (hc : n ≤ c * 32) (hd : n ≤ d * 32) :
    (bL K info c).take n = (bL K info d).take n := by
  rcases Nat.le_total c d with h | h
  · exact take_bL_le K info c d n h hc
  · exact (take_bL_le K info d c n h hd).symm

/-- One block's write: the first `d + t` octets after it are the first `d` before it, then the
first `t` of the block. -/
theorem write_eq (o b : List Std.U8) (d t : Nat) (hd : d + t ≤ o.length) (ht : t ≤ b.length) :
    (o.setSlice! d ((o.drop d).setSlice! 0 (b.take t))).take (d + t) = o.take d ++ b.take t := by
  have hs : ((o.drop d).setSlice! 0 (b.take t)).length = o.length - d := by simp
  have h1 := setSlice_take o ((o.drop d).setSlice! 0 (b.take t)) d (by rw [hs]; omega)
  have hbt : (b.take t).length = t := by simp; omega
  have h2 := setSlice_take (o.drop d) (b.take t) 0 (by simp; omega)
  rw [hbt, Nat.zero_add, List.take_zero, List.nil_append] at h2
  rw [show d + t = min (d + t) (d + ((o.drop d).setSlice! 0 (b.take t)).length) by rw [hs]; omega,
    ← List.take_take, h1, List.take_append, List.length_take, Nat.min_eq_left (by omega),
    List.take_of_length_le (by simp <;> omega), Nat.add_sub_cancel_left, h2]

/-- `tail_mut` within bounds gives `octets[start..]`, and its back function writes a tail back
at `start`. -/
theorem tail_mut_spec (o : Slice Std.U8) (d : Std.Usize) (h : d.val ≤ o.length) :
    handshake.tail_mut o d ⦃ r back => r = some (o.drop d) ∧
      (back r).val = o.val ∧ ∀ s' : Slice Std.U8, (back (some s')).val = o.val.setSlice! d.val s'.val ⦄ := by
  unfold handshake.tail_mut
  have h' : d ≤ Slice.len o := by scalar_tac
  simp only [h', ↓reduceIte, Slice.index_mut_SliceIndexRangeFromUsizeSliceInst,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut, bind_ok]
  rw [if_pos (by scalar_tac)]
  simp only [bind_ok]
  refine (WP.spec_ok _).mpr ?_
  exact ⟨rfl, by simp [Slice.drop], fun _ => by simp⟩

theorem sha256_len : handshake.SHA256_LEN = 32#usize := by unfold handshake.SHA256_LEN; rfl

/-- `s.get_mut(..t)` within bounds: the first `t` octets, and a back function that writes `t`
octets at the front. -/
theorem get_mut_spec (s : Slice Std.U8) (t : Std.Usize) (h : t.val ≤ s.length) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s
      { «end» := t } ⦃ o back => ∃ c, o = some c ∧ c.val = s.val.take t.val ∧
        ∀ s' : Slice Std.U8, s'.length = t.val → (back (some s')).val = s.val.setSlice! 0 s'.val ⦄ := by
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.get_mut]
  rw [if_pos h]
  refine (WP.spec_ok _).mpr ⟨_, rfl, by simp [List.slice], fun s' hs' => ?_⟩
  simp [hs']

/-- `s.get(..t)` within bounds is the first `t` octets. -/
theorem get_spec (s : Slice Std.U8) (t : Std.Usize) (h : t.val ≤ s.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s
      { «end» := t } ⦃ o => ∃ c, o = some c ∧ c.val = s.val.take t.val ⦄ := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.get]
  rw [if_pos h]
  exact (WP.spec_ok _).mpr ⟨_, rfl, by simp [List.slice]⟩

theorem take_spec (s : Slice Std.U8) : ∃ t : Std.Usize, (if s.len < handshake.SHA256_LEN
    then ok s.len else ok handshake.SHA256_LEN) = ok t ∧ t.val = min s.length 32 := by
  rw [sha256_len]
  split
  · rename_i hlt
    exact ⟨_, rfl, by scalar_tac⟩
  · rename_i hlt
    exact ⟨_, rfl, by scalar_tac⟩

/-- The loop fills `out` with the first `n` octets of `T(1) | … | T(N)`. -/
theorem loop_spec (prk : Array Std.U8 32#usize) (info out : Slice Std.U8)
    (hn : out.length ≤ 128) (hi : info.length ≤ 2 ^ 32) :
    handshake.hkdf_expand_sha256_loop 0#usize prk info out none 1#u8 ⦃ r =>
      r.length = out.length ∧ oct r.val =
        (bL (oct prk.val) (oct info.val) ((out.length + 32 - 1) / 32)).take out.length ⦄ := by
  unfold handshake.hkdf_expand_sha256_loop
  apply loop.spec_decr_nat
    (fun (x : Std.Usize × Slice Std.U8 × Option (Array Std.U8 32#usize) × Std.U8) =>
      out.length - x.1.val)
    (Inv (oct prk.val) (oct info.val) out.length)
  · rintro ⟨d, o, prev, cnt⟩ ⟨c, hc, hd, hol, hw, hp⟩
    simp only at hc hd hol hw hp ⊢
    unfold handshake.hkdf_expand_sha256_loop.body
    have hdl : d.val ≤ o.length := by omega
    step with tail_mut_spec o d hdl as ⟨r, back, hr, hb0, hb⟩
    subst hr
    simp only [core.slice.Slice.is_empty, bind_ok]
    have hrl : (o.drop d).length = out.length - d.val := by
      simp only [Slice.length, Slice.getElem!_val_drop, List.length_drop]
      simp only [Slice.length] at hol; omega
    by_cases hemp : (o.drop d).length = 0
    · simp only [hemp, decide_true, ↓reduceIte, WP.spec_ok]
      have hdn : d.val = out.length := by omega
      have hcn : out.length ≤ c * 32 := by omega
      have hov : o.val.length ≤ d.val := by
        have : o.val.length = o.length := rfl
        omega
      have hy := hb0
      refine ⟨by simp only [Slice.length] at hol ⊢; rw [hy]; exact hol, ?_⟩
      rw [hy, ← List.take_of_length_le hov]
      rw [Hide] at hw
      rw [oct, hw, hdn]
      exact take_bL c _ _ hcn (ceil_cover 32 _ (by decide))
    · simp only [hemp, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hdlt : d.val < out.length := by omega
      have hdc : d.val = c * 32 := by omega
      have hc4 : c < 4 := by omega
      have hil : info.val.length = info.length := rfl
      simp only [lift, bind_ok]
      step with prims.new prk.to_slice as ⟨m0, h0⟩
      apply WP.spec_bind (Pₘ := fun m1 => prims.HA prk.to_slice.val (prevL prev) m1)
      · split
        · simpa [prevL] using h0
        · rename_i p
          apply WP.spec_mono (prims.update _ _ _ p.to_slice h0 (by simp [Slice.length]))
          intro m hm
          simpa only [prevL, List.nil_append, Array.val_to_slice] using hm
      intro m1 h1
      have hpl := prevL_len prev
      step with prims.update _ _ _ info h1 (by omega) as ⟨m2, h2⟩
      step with prims.update _ _ _ (Array.make 1#usize [cnt]).to_slice h2
        (by simp [Slice.length]; omega) as ⟨m3, h3⟩
      step with prims.finalize _ _ _ h3 (by simp; omega) as ⟨blk, hblk⟩
      obtain ⟨t, ht1, ht2⟩ := take_spec (o.drop d)
      rw [ht1, bind_ok]
      have htr : t.val ≤ (o.drop d).length := by omega
      have htb : t.val ≤ blk.to_slice.length := by simp [Slice.length]; omega
      step with get_mut_spec (o.drop d) t htr as ⟨o1, gb, ch, ho1, hch, hgb⟩
      subst ho1
      simp only
      step with get_spec blk.to_slice t htb as ⟨o2, hd2, ho2, hhd⟩
      subst ho2
      simp only
      have h1 : t.val ≤ (o.drop d).val.length := htr
      have h2 : t.val ≤ blk.to_slice.val.length := htb
      have hlen : ch.length = hd2.length := by
        simp only [Slice.length, hch, hhd, List.length_take, Nat.min_eq_left h1, Nat.min_eq_left h2]
      step with core.slice.Slice.copy_from_slice.step_spec _ ch hd2 hlen as ⟨c1, hc1⟩
      subst hc1
      have hcl : c1.length = t.val := by
        simp only [Slice.length, hhd, List.length_take, Nat.min_eq_left h2]
      step as ⟨cnt1, hcnt1⟩
      step as ⟨d1, hd1⟩
      have hT : oct blk.val = tL (oct prk.val) (oct info.val) (c + 1) := by
        rw [Hide] at hp
        rw [hblk, tL, ← hp]
        simp only [oct, Array.val_to_slice, List.map_append, Array.make, Array.from_val,
          List.map_cons, List.map_nil, w8_ofNat, hc]
      have hov : (back (some (gb (some c1)))).val =
          o.val.setSlice! d.val ((o.val.drop d.val).setSlice! 0 (blk.val.take t.val)) := by
        rw [hb, hgb _ hcl, hhd]
        simp
      have hbc : (bL (oct prk.val) (oct info.val) c).length = d.val := by rw [bL_len]; omega
      have hdl' : (o.drop d).val.length = (o.drop d).length := rfl
      refine ⟨⟨c + 1, by (try dsimp only); omega, by (try dsimp only); omega, ?_, ?_, ?_⟩,
        by (try dsimp only); omega⟩
      · simp only [Slice.length, hov, List.length_setSlice!]
        exact hol
      · rw [Hide] at hw ⊢
        have hdt : d.val + t.val ≤ o.val.length := by
          have : o.val.length = o.length := rfl
          omega
        simp only [hov, hd1]
        have hT' : blk.val.map w8 = tL (oct prk.val) (oct info.val) (c + 1) := hT
        rw [write_eq _ _ _ _ hdt (by simp; omega), List.map_append, hw, List.map_take, hT', bL,
          List.take_append, hbc, Nat.add_sub_cancel_left]
        simp [List.take_of_length_le, hbc]
      · rw [Hide]
        exact hT
  · exact ⟨0, rfl, by simp, rfl, by simp [Hide], rfl⟩

/-- `hkdf_expand_sha256` gives the first `n` octets of `T(1) | … | T(N)` for `n ≤ 128`, and
`KeyMaterialTooLong` with `out` untouched past that. -/
theorem hkdf_expand_spec (prk : Array Std.U8 32#usize) (info out : Slice Std.U8)
    (hi : info.length ≤ 2 ^ 32) :
    handshake.hkdf_expand_sha256 prk info out ⦃ r =>
      (out.length ≤ 128 → r.1 = .Ok () ∧ r.2.length = out.length ∧ oct r.2.val =
        (bL (oct prk.val) (oct info.val) ((out.length + 32 - 1) / 32)).take out.length) ∧
      (128 < out.length → r = (.Err .KeyMaterialTooLong, out)) ⦄ := by
  unfold handshake.hkdf_expand_sha256
  have hk : handshake.KEY_MATERIAL_MAX = 128#usize := by unfold handshake.KEY_MATERIAL_MAX; rfl
  rw [hk]
  dsimp only
  split
  · rename_i hgt
    have : 128 < out.length := by scalar_tac
    exact (WP.spec_ok _).mpr ⟨fun h => absurd h (by omega), fun _ => rfl⟩
  · rename_i hle
    have hle' : out.length ≤ 128 := by scalar_tac
    apply WP.spec_bind (loop_spec prk info out hle' hi)
    rintro r ⟨hr1, hr2⟩
    exact (WP.spec_ok _).mpr ⟨fun _ => ⟨rfl, hr1, hr2⟩, fun h => absurd h (by omega)⟩

/-- A `finish` result is the specification's: the key material on `Ok`, and each refusal with
`out` untouched. -/
def Matches (out : Slice Std.U8) :
    Except Spec.Ntor.Refusal (List UInt8) →
      core.result.Result Unit handshake.HandshakeError × Slice Std.U8 → Prop
  | .ok k, r => r.1 = .Ok () ∧ r.2.length = out.length ∧ oct r.2.val = k
  | .error .malformed, r => r = (.Err .Malformed, out)
  | .error .refused, r => r = (.Err .Refused, out)
  | .error .tooLong, r => r = (.Err .KeyMaterialTooLong, out)

theorem m_expand_len : handshake.NTOR_M_EXPAND.length ≤ 2 ^ 32 := by
  simp [handshake.NTOR_M_EXPAND, Slice.length]

/-- `NtorClient::finish` is tor-spec's ntor client (section 5.1.4): `Ok` exactly when the
relay's `AUTH` checks and both shared secrets are contributory, and then exactly
`HKDF-Expand(KEY_SEED, m_expand, n)`; otherwise the specification's refusal, `out` untouched. -/
theorem finish_spec (self : handshake.NtorClient) (reply out : Slice Std.U8) :
    handshake.NtorClient.finish self reply out ⦃ r =>
      Matches out (Spec.Ntor.clientFinish (oct self.secret.val) (oct self.relay.rsa_id.val)
        (oct self.relay.onion_key.val) (oct self.public.val) (oct reply.val) out.length) r ⦄ := by
  have hrl : (oct reply.val).length = reply.length := by simp [Slice.length]
  apply finish_core prims
  · intro h
    have : reply.val.length < 64 := h
    simp [Spec.Ntor.clientFinish, List.length_map, this, Matches]
  · intro h hA
    have : ¬ reply.val.length < 64 := by have : reply.val.length = reply.length := rfl; omega
    unfold Accept at hA
    simp only [Spec.Ntor.clientFinish, List.length_map, this, ↓reduceIte]
    rw [if_neg hA]
    rfl
  · intro h hA ks hks
    have : ¬ reply.val.length < 64 := by have : reply.val.length = reply.length := rfl; omega
    unfold Accept at hA
    apply WP.spec_mono (hkdf_expand_spec ks handshake.NTOR_M_EXPAND out m_expand_len)
    rintro r ⟨hok, herr⟩
    simp only [Spec.Ntor.clientFinish, List.length_map, this, ↓reduceIte]
    rw [if_pos hA]
    by_cases hn : out.length ≤ 128
    · have hn' : out.length ≤ Spec.Ntor.KEY_MATERIAL_MAX := hn
      rw [if_pos hn']
      have he := expand_eq (oct ks.val) (oct handshake.NTOR_M_EXPAND.val) out.length
      rw [if_neg (by omega)] at he
      rw [show Spec.Ntor.toBA (Spec.Ntor.H _ Spec.Ntor.t_key) = Model.bytes (oct ks.val) by
          rw [hks]; rfl,
        show Spec.Ntor.toBA Spec.Ntor.m_expand = Model.bytes (oct handshake.NTOR_M_EXPAND.val) by
          rw [m_expand_eq]; rfl, he]
      obtain ⟨h1, h2, h3⟩ := hok hn
      exact ⟨h1, h2, by rw [h3]; simp [Model.bytes]⟩
    · have hn' : ¬ out.length ≤ Spec.Ntor.KEY_MATERIAL_MAX := hn
      rw [if_neg hn']
      exact herr (by omega)

end AnonRpcTor.Proofs.NtorKdf
