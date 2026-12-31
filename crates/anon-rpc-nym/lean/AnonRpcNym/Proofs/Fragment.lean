/-
Fragments (nym `common/nymsphinx/chunking`): the 5-octet fragment id is the big-endian set id and
the position, a message of `n` octets plus its padding marker takes `⌈(n + 1) / 1604⌉` pieces of
1,604 octets, and the padding fills the last piece.
-/
import AnonRpcNym.Proofs.Octets
open Aeneas Aeneas.Std Result ControlFlow

namespace AnonRpcNym.Fragment
open anon_rpc_nym AnonRpcNym.Proofs

theorem version_len : sphinx.VERSION.to_slice.len.val = 3 := by
  simp [Slice.len, Array.val_to_slice]

@[step] theorem delivered_len_spec : packet.DELIVERED_LEN ⦃ n => n.val = 1643 ⦄ := by
  unfold packet.DELIVERED_LEN packet.PLAINTEXT_LEN packet.ACK_LEN packet.ACK_PACKET_LEN
    packet.ACK_PAYLOAD_LEN packet.ACK_CONTENT_LEN packet.ACK_IV_LEN packet.FRAGMENT_ID_LEN
    sphinx.HEADER_LEN sphinx.ROUTING_LEN sphinx.HOP_LEN sphinx.PATH_MAX sphinx.ADDRESS_LEN
    sphinx.MAC_LEN sphinx.PAYLOAD_OVERHEAD sphinx.ZEROS_LEN crypt.KEY_LEN address.NODE_LEN_MAX
  have := version_len
  step*
  all_goals done

@[step] theorem content_len_spec : packet.CONTENT_LEN ⦃ n => n.val = 1611 ⦄ := by
  unfold packet.CONTENT_LEN crypt.KEY_LEN
  step*

@[step] theorem piece_len_spec : fragment.PIECE_LEN ⦃ n => n.val = 1604 ⦄ := by
  unfold fragment.PIECE_LEN fragment.HEADER_LEN
  step*

@[step] theorem message_len_max_spec : fragment.MESSAGE_LEN_MAX ⦃ n => n.val = 51327 ⦄ := by
  unfold fragment.MESSAGE_LEN_MAX fragment.PIECES_MAX
  step*

/-- The fragment id's octets: the set id big-endian, then the position. -/
def idBytes (id : fragment.FragmentId) : List Nat :=
  [id.set.val / 2 ^ 24, id.set.val / 2 ^ 16 % 256, id.set.val / 2 ^ 8 % 256, id.set.val % 256,
    id.position.val]

theorem u32_to_be_get (x : Std.U32) (i : Nat) (hi : i < 4) :
    ((core.num.U32.to_be_bytes x).val[i]!).val = x.val / 256 ^ (3 - i) % 256 := by
  have hv : leNat (((core.num.U32.to_be_bytes x).val.map U8.bv).reverse) = x.val := by
    simp only [core.num.U32.to_be_bytes, Array.from_val, List.map_map, BitVec.toBEBytes,
      List.map_reverse, List.reverse_reverse]
    rw [show (U8.bv ∘ UScalar.mk (ty := .U8)) = id from rfl, List.map_id]
    exact leNat_toLEBytes (by decide) _
  have hl : (core.num.U32.to_be_bytes x).val.length = 4 := by simp
  match h : (core.num.U32.to_be_bytes x).val, hl with
  | [a, b, c, d], _ =>
    rw [h] at hv
    simp only [leNat, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.singleton_append] at hv
    simp only [U8.bv, UScalar.bv_toNat] at hv
    have ha : a.val < 256 := by scalar_tac
    have hb : b.val < 256 := by scalar_tac
    have hc : c.val < 256 := by scalar_tac
    have hd : d.val < 256 := by scalar_tac
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp <;> omega

theorem u32_from_be_val (a b c d : Std.U8) :
    (core.num.U32.from_be_bytes (Array.make 4#usize [a, b, c, d])).val =
      a.val * 2 ^ 24 + b.val * 2 ^ 16 + c.val * 2 ^ 8 + d.val := by
  have hm : (Array.make 4#usize [a, b, c, d]).val = [a, b, c, d] := rfl
  simp only [core.num.U32.from_be_bytes, UScalar.val, BitVec.fromBEBytes]
  rw [BitVec.toNat_cast, BitVec.toNat_cast, fromLEBytes_toNat, hm]
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.singleton_append, leNat]
  simp only [U8.bv, UScalar.bv_toNat]
  omega

/-- `FragmentId::bytes` writes the set id big-endian, then the position. -/
theorem bytes_spec (id : fragment.FragmentId) :
    id.bytes ⦃ b => b.val.map (·.val) = idBytes id ⦄ := by
  unfold fragment.FragmentId.bytes
  have hl : ∀ x : Std.U32, (core.num.U32.to_be_bytes x).val.length = 4 := by simp
  simp only [lift, Std.bind_ok]
  step*
  have hm : (Array.make 5#usize [a1, b, c, d, id.position]).val = [a1, b, c, d, id.position] := rfl
  rw [hm]
  have g : ∀ i (h : i < 4), ((core.num.U32.to_be_bytes id.set).val[i]'(by rw [hl]; exact h)).val =
      id.set.val / 256 ^ (3 - i) % 256 := fun i h => by
    rw [← u32_to_be_get _ i h, getElem!_pos]
  simp only [List.map_cons, List.map_nil, idBytes, a1_post, b_post, c_post, d_post,
    g 0 (by omega), g 1 (by omega), g 2 (by omega), g 3 (by omega)]
  have := id.set.hBounds
  simp only [UScalarTy.U32_numBits_eq] at this
  simp only [List.cons.injEq, and_true]
  omega

theorem from_bytes_spec (b : Array Std.U8 5#usize) :
    fragment.FragmentId.from_bytes b ⦃ id => idBytes id = b.val.map (·.val) ⦄ := by
  unfold fragment.FragmentId.from_bytes
  have hl : b.val.length = 5 := by simp
  simp only [lift, Std.bind_ok]
  step*
  simp only [idBytes, u32_from_be_val]
  subst_vars
  obtain ⟨x0, x1, x2, x3, x4, h5⟩ : ∃ x0 x1 x2 x3 x4, b.val = [x0, x1, x2, x3, x4] := by
    match b.val, hl with | [x0, x1, x2, x3, x4], _ => exact ⟨x0, x1, x2, x3, x4, rfl⟩
  simp only [h5, List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons, List.map_nil]
  have h0 : x0.val < 256 := by scalar_tac
  have h1 : x1.val < 256 := by scalar_tac
  have h2 : x2.val < 256 := by scalar_tac
  have h3 : x3.val < 256 := by scalar_tac
  generalize x0.val = a0 at *
  generalize x1.val = a1 at *
  generalize x2.val = a2 at *
  generalize x3.val = a3 at *
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- `from_bytes` inverts `bytes`. -/
theorem from_bytes_bytes (id : fragment.FragmentId) :
    (do let b ← id.bytes; fragment.FragmentId.from_bytes b) = ok id := by
  obtain ⟨b, hb, hbv⟩ := exists_of_spec (bytes_spec id)
  obtain ⟨id', hid, hidv⟩ := exists_of_spec (from_bytes_spec b)
  simp only [hb, hid, bind_tc_ok, Std.bind_ok]
  congr 1
  rw [hbv] at hidv
  have hs := id.set.hBounds
  have hs' := id'.set.hBounds
  simp only [UScalarTy.U32_numBits_eq] at hs hs'
  simp only [idBytes, List.cons.injEq, and_true] at hidv
  cases id with | mk set pos => cases id' with | mk set' pos' =>
  simp only at hidv hs hs' ⊢
  obtain ⟨e0, e1, e2, e3, e4⟩ := hidv
  congr 1
  · apply UScalar.eq_of_val_eq; omega
  · exact UScalar.eq_of_val_eq e4

/-- `bytes` inverts `from_bytes`. -/
theorem bytes_from_bytes (b : Array Std.U8 5#usize) :
    (do let id ← fragment.FragmentId.from_bytes b; id.bytes) = ok b := by
  obtain ⟨id, hid, hidv⟩ := exists_of_spec (from_bytes_spec b)
  obtain ⟨c, hc, hcv⟩ := exists_of_spec (bytes_spec id)
  simp only [hid, hc, bind_tc_ok, Std.bind_ok]
  congr 1
  apply Std.Array.ext
  rw [hidv] at hcv
  exact List.map_injective_iff.mpr (fun x y h => UScalar.eq_of_val_eq h) hcv

@[step] theorem try_from_usize_u8_spec (i : Std.Usize) (h : i.val < 256) :
    U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from i
      ⦃ r => ∃ x : Std.U8, r = .Ok x ∧ x.val = i.val ⦄ := by
  unfold U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from core.num.tryFromUScalar
  rw [if_pos (by scalar_tac)]
  simp only [WP.spec_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [UScalar.cast_val_eq, UScalarTy.numBits]
  omega

/-- `pieces` refuses a message longer than `MESSAGE_LEN_MAX` and otherwise counts the 1,604-octet
pieces of the message and its padding marker. -/
theorem pieces_spec (n : Std.Usize) :
    fragment.pieces n ⦃ r => if 51327 < n.val then r = .Err () else
      ∃ t : Std.U8, r = .Ok t ∧ t.val = (n.val + 1 + 1603) / 1604 ⦄ := by
  unfold fragment.pieces
  step*
  · rw [i3_post, Nat.ceilDiv_eq_add_pred_div, i1_post, i2_post]
    have : n.val ≤ 51327 := by scalar_tac
    omega
  · subst r_post
    have : ¬ 51327 < n.val := by scalar_tac
    simp only [core.result.Result.map_err, WP.spec_ok, this, ite_false]
    refine ⟨x, rfl, ?_⟩
    rw [r_post1, i3_post, Nat.ceilDiv_eq_add_pred_div, i1_post, i2_post]
    omega

/-- `padding_left` is the room the message and its marker leave in the last piece. -/
theorem padding_left_spec (n : Std.Usize) (h : n.val ≤ 51327) :
    fragment.padding_left n ⦃ p => p.val = (1604 - (n.val + 1) % 1604) % 1604 ⦄ := by
  unfold fragment.padding_left core.num.Usize.next_multiple_of
  step*
  rw [if_neg (by omega)]
  by_cases hm : padded.val % i.val = 0
  · rw [if_pos hm]
    step*
  · rw [if_neg hm, dif_pos (by scalar_tac)]
    step*
    simp only [Usize.ofNatCore_val_eq] at p_post
    rw [i_post] at p_post hm
    omega


end AnonRpcNym.Fragment
