/-
`kdf_tor` against tor-spec's KDF-TOR (section 5.2.1, `Spec.Fast.kdfTor`), each block SHA-1 from
sha1's theorems (`Sha1.new_spec`, `Sha1.update_spec`, `Sha1.finalize_spec`,
`Sha1.SpecBytes.sha1_eq`).
-/
import AnonRpcTor.Proofs.NtorKdf
import AnonRpcTor.Spec.Fast
import Sha1.Proofs.Hash
import Sha2Hmac.Proofs.Inst256

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.Fast

open AnonRpcTor.Proofs.NtorKdf (write_eq tail_mut_spec get_mut_spec get_spec)
open Sha2Hmac.Common (Hide)

/-- The octets of an extracted byte list, as sha1's proofs read them. -/
abbrev oct (l : List Std.U8) : List UInt8 := l.map Sha1.w8

theorem H_eq (l : List UInt8) : Spec.Fast.H l = Sha1.SpecBytes.digest (Sha1.SpecBytes.hash l) := by
  have := Sha1.SpecBytes.sha1_eq l
  unfold Spec.Fast.H
  rw [show (⟨l.toArray⟩ : ByteArray) = Sha2Hmac.Model.bytes l from rfl, this]
  simp [Sha2Hmac.Model.bytes]

theorem H_len (l : List UInt8) : (Spec.Fast.H l).length = 20 := by
  rw [H_eq]
  have hbe (k : Nat) : (Sha2Hmac.Model.beBytes 4 k).length = 4 := Sha2Hmac.C256.beBytes_len 4 k
  simp [Sha1.SpecBytes.digest, hbe]

theorem blocks_succ (K : List UInt8) (c : Nat) :
    Spec.Fast.kdfBlocks K (c + 1) = Spec.Fast.kdfBlocks K c ++ Spec.Fast.H (K ++ [UInt8.ofNat c]) := by
  simp [Spec.Fast.kdfBlocks, List.range_succ]

theorem blocks_len (K : List UInt8) (c : Nat) : (Spec.Fast.kdfBlocks K c).length = c * 20 := by
  induction c with
  | zero => simp [Spec.Fast.kdfBlocks]
  | succ c ih => rw [blocks_succ, List.length_append, ih, H_len, Nat.succ_mul]

theorem blocks_add (K : List UInt8) (c k : Nat) :
    ∃ X, Spec.Fast.kdfBlocks K (c + k) = Spec.Fast.kdfBlocks K c ++ X := by
  induction k with
  | zero => exact ⟨[], by simp⟩
  | succ k ih =>
    obtain ⟨X, hX⟩ := ih
    exact ⟨X ++ Spec.Fast.H (K ++ [UInt8.ofNat (c + k)]), by
      rw [← Nat.add_assoc, blocks_succ, hX, List.append_assoc]⟩

theorem take_blocks_le (K : List UInt8) (c d n : Nat) (hcd : c ≤ d) (hc : n ≤ c * 20) :
    (Spec.Fast.kdfBlocks K c).take n = (Spec.Fast.kdfBlocks K d).take n := by
  obtain ⟨X, hX⟩ := blocks_add K c (d - c)
  rw [show d = c + (d - c) by omega, hX,
    List.take_append_of_le_length (by rw [blocks_len]; exact hc)]

theorem take_blocks (K : List UInt8) (c d n : Nat) (hc : n ≤ c * 20) (hd : n ≤ d * 20) :
    (Spec.Fast.kdfBlocks K c).take n = (Spec.Fast.kdfBlocks K d).take n := by
  rcases Nat.le_total c d with h | h
  · exact take_blocks_le K c d n h hc
  · exact (take_blocks_le K d c n h hd).symm

/-- What the KDF-TOR loop keeps: `c` blocks done, `done = min(20·c, n)`, and the octets written so
far are the first `done` of `H(K0|[00]) | … | H(K0|[c-1])`. -/
def Inv (K : List UInt8) (n : Nat) (x : Std.Usize × Slice Std.U8 × Std.U8) : Prop :=
  ∃ c, x.2.2.val = c ∧ x.1.val = min (c * 20) n ∧ x.2.1.length = n ∧
    Hide ((x.2.1.val.take x.1.val).map Sha1.w8 = (Spec.Fast.kdfBlocks K c).take x.1.val)

theorem take20_spec (s : Slice Std.U8) (i : Std.Usize) (hi : i.val = 20) :
    ∃ t : Std.Usize, (if s.len < i then ok s.len else ok i) = ok t ∧ t.val = min s.length 20 := by
  split
  · rename_i hlt
    exact ⟨_, rfl, by scalar_tac⟩
  · rename_i hlt
    exact ⟨_, rfl, by scalar_tac⟩

/-- The loop fills `out` with the first `n` octets of `H(K0|[00]) | H(K0|[01]) | …`. -/
theorem loop_spec (i : Std.Usize) (hi : i.val = 20) (seed out : Slice Std.U8)
    (hn : out.length ≤ 255 * 20) :
    handshake.kdf_tor_loop i 0#usize seed out 0#u8 ⦃ r =>
      r.length = out.length ∧ oct r.val = Spec.Fast.kdfTor (oct seed.val) out.length ⦄ := by
  unfold handshake.kdf_tor_loop
  apply loop.spec_decr_nat
    (fun (x : Std.Usize × Slice Std.U8 × Std.U8) => out.length - x.1.val)
    (Inv (oct seed.val) out.length)
  · rintro ⟨d, o, cnt⟩ ⟨c, hc, hd, hol, hw⟩
    simp only at hc hd hol hw ⊢
    unfold handshake.kdf_tor_loop.body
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
      have hcn : out.length ≤ c * 20 := by omega
      have hov : o.val.length ≤ d.val := by
        have : o.val.length = o.length := rfl
        omega
      refine ⟨by simp only [Slice.length] at hol ⊢; rw [hb0]; exact hol, ?_⟩
      rw [hb0, ← List.take_of_length_le hov]
      rw [Hide] at hw
      rw [oct, hw, hdn, Spec.Fast.kdfTor]
      exact take_blocks _ c _ _ hcn (by
        have h1 := Nat.div_add_mod (out.length + 19) 20
        have h2 := Nat.mod_lt (out.length + 19) (show 0 < 20 by decide)
        omega)
    · simp only [hemp, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hdlt : d.val < out.length := by omega
      have hdc : d.val = c * 20 := by omega
      have hc255 : c < 255 := by omega
      step with Sha1.new_spec as ⟨h0, hA0⟩
      step with Sha1.update_spec _ _ seed hA0 as ⟨h1, hA1⟩
      simp only [lift, bind_ok]
      step with Sha1.update_spec _ _ (Array.make 1#usize [cnt]).to_slice hA1 as ⟨h2, hA2⟩
      step with Sha1.finalize_spec _ _ hA2 as ⟨blk, hblk⟩
      obtain ⟨t, ht1, ht2⟩ := take20_spec (o.drop d) i hi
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
      step as ⟨d1, hd1⟩
      have hT : oct blk.val = Spec.Fast.H (oct seed.val ++ [UInt8.ofNat c]) := by
        have hw8 : Sha1.w8 cnt = UInt8.ofNat c := by
          rw [← hc]; exact Sha2Hmac.Common.w8_ofNat cnt
        rw [oct, hblk, H_eq]
        simp only [List.nil_append, Array.val_to_slice, List.map_append, Array.make,
          Array.from_val, List.map_cons, List.map_nil, hw8]
      have hov : (back (some (gb (some c1)))).val =
          o.val.setSlice! d.val ((o.val.drop d.val).setSlice! 0 (blk.val.take t.val)) := by
        rw [hb, hgb _ hcl, hhd]
        simp
      have hbc : (Spec.Fast.kdfBlocks (oct seed.val) c).length = d.val := by
        rw [blocks_len]; omega
      have hdl' : (o.drop d).val.length = (o.drop d).length := rfl
      have hcnt : (core.num.U8.wrapping_add cnt 1#u8).val = c + 1 := by
        rw [core.num.U8.wrapping_add_val_eq,
          show UScalar.size UScalarTy.U8 = 256 by simp [UScalar.size_def], hc,
          show (1#u8 : Std.U8).val = 1 by rfl]
        omega
      refine ⟨⟨c + 1, hcnt, by (try dsimp only); omega, ?_, ?_⟩,
        by (try dsimp only); omega⟩
      · simp only [Slice.length, hov, List.length_setSlice!]
        exact hol
      · rw [Hide] at hw ⊢
        have hdt : d.val + t.val ≤ o.val.length := by
          have : o.val.length = o.length := rfl
          omega
        have hT' : blk.val.map Sha1.w8 = Spec.Fast.H (oct seed.val ++ [UInt8.ofNat c]) := hT
        simp only [hov, hd1]
        rw [write_eq _ _ _ _ hdt (by simp; omega), List.map_append, hw, List.map_take, hT',
          blocks_succ, List.take_append, hbc, Nat.add_sub_cancel_left]
        simp [List.take_of_length_le, hbc]
  · exact ⟨0, rfl, by simp, rfl, by simp [Hide]⟩

/-- `kdf_tor(K0, out)` is KDF-TOR: the first `out.len()` octets of
`H(K0|[00]) | H(K0|[01]) | …`, for any length the one-octet counter reaches. -/
theorem kdf_tor_spec (seed out : Slice Std.U8) (hn : out.length ≤ 255 * 20) :
    handshake.kdf_tor seed out ⦃ r =>
      r.length = out.length ∧ oct r.val = Spec.Fast.kdfTor (oct seed.val) out.length ⦄ := by
  unfold handshake.kdf_tor
  obtain ⟨g, hg⟩ := Ntor.prims.guard
  simp only [hg, bind_ok, lift, sha1.DIGEST_LEN]
  step as ⟨i3, hi3⟩
  · simp [core.convert.num.FromUsizeU8.from_val_eq, core.num.U8.MAX, U8.rMax]
    scalar_tac
  have hle : (Slice.len out ≤ i3) := by
    simp [core.convert.num.FromUsizeU8.from_val_eq, core.num.U8.MAX, U8.rMax] at hi3
    scalar_tac
  simp only [massert, hle, ↓reduceIte, bind_ok]
  exact loop_spec 20#usize rfl seed out hn

end AnonRpcTor.Proofs.Fast
