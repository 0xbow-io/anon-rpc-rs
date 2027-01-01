/-
Sphinx payload framing, from the Sphinx paper's payload format as Nym uses it: 16 zero octets, the
message, a 1 octet, then zero padding to the payload length. Unpadding strips the trailing zeros
and the 1 marker.
-/
import AnonRpcNym.Proofs.Octets
open Aeneas Aeneas.Std Result

namespace AnonRpcNym.Sphinx
open anon_rpc_nym AnonRpcNym.Proofs

@[step] theorem byte_at_spec (bytes : Slice Std.U8) (i : Std.Usize) (h : i.val < bytes.length) :
    sphinx.byte_at bytes i ⦃ b => b = bytes.val[i.val]'(by simpa [Slice.length] using h) ⦄ := by
  unfold sphinx.byte_at
  step*

theorem get_append_one (m : List Std.U8) (k j : Nat) (hj : j < (m ++ 1#u8 :: List.replicate k 0#u8).length) :
    (m ++ 1#u8 :: List.replicate k 0#u8)[j] =
      if h : j < m.length then m[j] else if j = m.length then 1#u8 else 0#u8 := by
  by_cases h1 : j < m.length
  · rw [dif_pos h1, List.getElem_append_left h1]
  · rw [dif_neg h1, List.getElem_append_right (by omega)]
    by_cases h2 : j = m.length
    · subst h2; rw [if_pos rfl]; simp
    · rw [if_neg h2]
      obtain ⟨t, ht⟩ : ∃ t, j - m.length = t + 1 := ⟨j - m.length - 1, by omega⟩
      simp only [ht, List.getElem_cons_succ, List.getElem_replicate]

theorem unpad_loop_spec (bytes : Slice Std.U8) (m : List Std.U8) (k : Nat)
    (hb : bytes.val = m ++ 1#u8 :: List.replicate k 0#u8) (e : Std.Usize)
    (he : m.length + 1 ≤ e.val ∧ e.val ≤ bytes.length) :
    sphinx.unpad_loop bytes e ⦃ r => r.val = m.length + 1 ⦄ := by
  unfold sphinx.unpad_loop
  apply loop.spec_decr_nat (fun (x : Std.Usize) => x.val)
    (fun x => m.length + 1 ≤ x.val ∧ x.val ≤ bytes.length)
  · rintro x ⟨h1, h2⟩
    unfold sphinx.unpad_loop.body
    have hlen : bytes.length = m.length + 1 + k := by
      simp [Slice.length, hb]; omega
    have hvl : bytes.val.length = bytes.length := by simp [Slice.length]
    rw [if_pos (by scalar_tac)]
    step*
    all_goals
      have hv : (bytes.val[i.val]'(by omega)) = if h : i.val < m.length then m[i.val] else
          if i.val = m.length then 1#u8 else 0#u8 := by
        simp only [hb]; exact get_append_one m k i.val (by rw [← hb]; omega)
    · refine ⟨?_, by omega, by omega⟩
      by_contra hc
      rename_i hz
      rw [i1_post, hv, dif_neg (by omega), if_pos (by omega)] at hz
      exact absurd hz (by decide)
    · by_contra hc
      rename_i hz
      exact hz (by rw [i1_post, hv, dif_neg (by omega), if_neg (by omega)])
  · exact he

/-- `unpad` of a message, the 1 marker and any number of zero octets gives the message back. -/
theorem unpad_spec (bytes : Slice Std.U8) (m : List Std.U8) (k : Nat)
    (hb : bytes.val = m ++ 1#u8 :: List.replicate k 0#u8) :
    sphinx.unpad bytes ⦃ r => ∃ s, r = some s ∧ s.val = m ⦄ := by
  unfold sphinx.unpad
  have hlen : bytes.length = m.length + 1 + k := by simp [Slice.length, hb]; omega
  have hl : (Slice.len bytes).val = bytes.length := by simp [Slice.len, Slice.length]
  have hL := unpad_loop_spec bytes m k hb (Slice.len bytes) ⟨by omega, by omega⟩
  step*
  cases o with
  | none => simp at o_post; omega
  | some z =>
    simp only at o_post
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, Std.bind_ok]
    have hz : z.val = m.length := by omega
    have hv : (bytes.val[z.val]'(by simp [Slice.length] at hlen; omega)) = 1#u8 := by
      simp only [hb, hz, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero]
    step
    rw [if_pos (by rw [i_post, hv])]
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get]
    rw [if_pos (by simp only [Slice.length] at hlen ⊢; omega)]
    simp only [WP.spec_ok, Option.some.injEq, exists_eq_left', Slice.from_val, hb, hz]
    simp [List.slice]

@[step] theorem payload_overhead_spec : sphinx.PAYLOAD_OVERHEAD ⦃ n => n.val = 17 ⦄ := by
  unfold sphinx.PAYLOAD_OVERHEAD sphinx.ZEROS_LEN
  step*

@[step] theorem clone_u8_spec (x : Std.U8) : core.clone.CloneU8.clone x ⦃ v => v = x ⦄ := by
  simp [core.clone.CloneU8, WP.spec_ok]

@[step] theorem split_first_mut_spec (s : Slice Std.U8) (h : 0 < s.length) :
    core.slice.Slice.split_first_mut s ⦃ o back => ∃ r : Slice Std.U8, o = some (s.val[0]'(by
        simpa [Slice.length] using h), r) ∧ r.val = s.val.drop 1 ∧
      ∀ x (r' : Slice Std.U8), r'.length = s.length - 1 → (back (some (x, r'))).val = x :: r'.val ⦄ := by
  unfold core.slice.Slice.split_first_mut
  rw [dif_pos h]
  simp only [WP.spec_ok]
  refine ⟨_, rfl, by simp [Slice.from_val], fun x r' hr => ?_⟩
  simp only
  rw [dif_pos hr]
  simp [Slice.from_val]

/-- `frame_payload` lays out 16 zero octets, the message, the 1 marker and zero padding, and hands
back the message's place; whatever message is written there ends up framed. -/
theorem frame_payload_spec (payload : Slice Std.U8) (len : Std.Usize)
    (h : len.val + 17 ≤ payload.length) :
    sphinx.frame_payload payload len ⦃ message back => message.length = len.val ∧
      ∀ s : Slice Std.U8, s.length = len.val → (back s).val =
        List.replicate 16 0#u8 ++ s.val ++ 1#u8 :: List.replicate (payload.length - 17 - len.val) 0#u8 ⦄ := by
  unfold sphinx.frame_payload
  simp only [sphinx.ZEROS_LEN]
  have hl : (Slice.len payload).val = payload.length := by simp [Slice.len, Slice.length]
  step*
  all_goals try (exact clone_u8_spec _)
  all_goals try omega
  rename_i p hp
  rw [o_post] at hp
  have ht : 0 < tail.val.length := by
    have e1 : tail.val.length = rest.val.length - len.val := message_post1
    have e2 : rest.val.length = payload.val.length - 16 := zeros_post1
    have e3 : len.val + 17 ≤ payload.val.length := h
    omega
  obtain rfl : p = ((tail.val)[0]'ht, r) := (Option.some.inj hp).symm
  step*
  all_goals try (exact clone_u8_spec _)
  constructor
  · exact message_post
  intro s hs
  have hr : r.val.length = tail.val.length - 1 := by rw [o_post1]; simp
  have e1 : tail.val.length = rest.val.length - len.val := message_post1
  have e2 : rest.val.length = payload.val.length - 16 := zeros_post1
  have e3 : len.val + 17 ≤ payload.val.length := h
  have b1 := o_post2 1#u8 padding1 (by
    show padding1.val.length = tail.val.length - 1
    rw [show padding1.val.length = r.val.length from padding1_post, hr])
  have b2 := message_post4 s (split_first_mut_back (some (1#u8, padding1))) hs (by
    show (split_first_mut_back (some (1#u8, padding1))).val.length = rest.val.length - len.val
    rw [b1]; simp [padding1_post1]; omega)
  have b3 := zeros_post4 zeros1 (split_at_mut_back1 (s, split_first_mut_back (some (1#u8, padding1))))
    (by rw [zeros1_post, zeros_post]) (by
      show (split_at_mut_back1 (s, split_first_mut_back (some (1#u8, padding1)))).val.length =
        payload.val.length - 16
      exact b2.2.trans e2)
  have hrl : r.length = payload.length - 17 - len.val := by
    show r.val.length = payload.val.length - 17 - len.val
    omega
  rw [b3.1, b2.1, b1, zeros1_post1, padding1_post1, zeros_post, hrl]
  simp

/-- `unpad` inverts `frame_payload`: whatever message is written into the framed payload, unpadding
the payload past its 16 zero octets gives that message back. -/
theorem unpad_frame_payload (payload : Slice Std.U8) (len : Std.Usize)
    (h : len.val + 17 ≤ payload.length) :
    sphinx.frame_payload payload len ⦃ message back => message.length = len.val ∧
      ∀ s : Slice Std.U8, s.length = len.val → ∀ t : Slice Std.U8, t.val = (back s).val.drop 16 →
        sphinx.unpad t ⦃ r => ∃ u, r = some u ∧ u.val = s.val ⦄ ⦄ := by
  apply WP.spec_mono (frame_payload_spec payload len h)
  rintro ⟨message, back⟩ ⟨hm, hb⟩
  refine ⟨hm, fun s hs t ht => unpad_spec t s.val (payload.length - 17 - len.val) ?_⟩
  rw [ht, hb s hs, List.append_assoc, List.drop_left' (by simp)]

end AnonRpcNym.Sphinx
