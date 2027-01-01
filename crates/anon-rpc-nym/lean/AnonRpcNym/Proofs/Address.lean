/-
Addresses: a recipient's byte form is its identity key, encryption key and gateway key, 32 octets
each, in that order; a node address is a type octet (4 or 6), the port big-endian and the IP
octets in network order, zero-padded to 32 octets, and its meaningful prefix is 7 octets for IPv4
and 19 for IPv6.
-/
import AnonRpcNym.Proofs.Octets
open Aeneas Aeneas.Std Result

namespace AnonRpcNym.Address
open anon_rpc_nym AnonRpcNym.Proofs

theorem lift_to_slice {α : Type} {n : Std.Usize} (a : Array α n) :
    lift a.to_slice = ok a.to_slice := rfl

theorem lift_to_slice_mut {α : Type} {n : Std.Usize} (a : Array α n) :
    lift a.to_slice_mut = ok (a.to_slice, a.from_slice) := rfl

/-- `from_bytes` takes the identity, encryption and gateway keys in that order. -/
theorem from_bytes_spec (b : Array Std.U8 96#usize) :
    address.Recipient.from_bytes b ⦃ r =>
      r.identity.val = b.val.take 32 ∧ r.encryption.val = (b.val.drop 32).take 32 ∧
        r.gateway.val = (b.val.drop 32).drop 32 ⦄ := by
  unfold address.Recipient.from_bytes
  simp only [lift_to_slice, lift_to_slice_mut, Std.bind_ok, address.KEY_LEN]
  have hb : b.val.length = 96 := by simp
  step*
  have ht : b.to_slice.val = b.val := Array.val_to_slice b
  have hl : b.to_slice.length = 96 := by simp [Slice.length, ht]
  subst_vars
  have h32 : (32#usize : Std.Usize).val = 32 := rfl
  rw [Array.from_slice_val _ _ (by simp [Slice.length] at head_post; rw [h32]; omega),
    Array.from_slice_val _ _ (by simp [Slice.length] at head1_post; rw [h32]; omega),
    Array.from_slice_val _ _ (by
      simp [Slice.length] at head1_post1 head_post1 hl; rw [h32]; omega)]
  rw [head_post2, head1_post2, head1_post3, head_post3, ht]
  exact ⟨rfl, rfl, rfl⟩

/-- The recipient `from_bytes` gives is the one whose byte form, identity then encryption then
gateway key, is the input. -/
theorem from_bytes_concat (b : Array Std.U8 96#usize) :
    address.Recipient.from_bytes b ⦃ r =>
      r.identity.val ++ r.encryption.val ++ r.gateway.val = b.val ⦄ := by
  apply WP.spec_mono (from_bytes_spec b)
  intro r ⟨h1, h2, h3⟩
  rw [h1, h2, h3, List.append_assoc, List.take_append_drop, List.take_append_drop]

/-- `matches` holds exactly when the recipient's byte form is the input. -/
theorem matches_spec (r : address.Recipient) (b : Array Std.U8 96#usize) :
    address.Recipient.matches r b =
      ok (decide (r.identity.val ++ r.encryption.val ++ r.gateway.val = b.val)) := by
  obtain ⟨f, hf, h1, h2, h3⟩ := exists_of_spec (from_bytes_spec b)
  unfold address.Recipient.matches address.Recipient.Insts.CoreCmpPartialEqRecipient.eq
  simp only [hf, Std.bind_ok, array_u8_eq]
  have hb : b.val.length = 96 := by simp
  have hi : r.identity.val.length = 32 := by simp
  have he : r.encryption.val.length = 32 := by simp
  have hfi : f.identity.val.length = 32 := by simp
  have hfe : f.encryption.val.length = 32 := by simp
  by_cases a : r.identity = f.identity <;> by_cases c : r.encryption = f.encryption <;>
    by_cases g : r.gateway = f.gateway <;>
    simp only [a, c, g, decide_true, decide_false, if_true, if_false, Std.bind_ok, Bool.false_eq_true,
      ok.injEq] <;>
    symm <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  · rw [h1, h2, h3, List.append_assoc, List.take_append_drop, List.take_append_drop]
  all_goals
    intro hc
    rw [List.append_assoc] at hc
    have t1 := congrArg (List.take 32) hc
    have t2 := congrArg (fun l => (l.drop 32).take 32) hc
    have t3 := congrArg (fun l => (l.drop 32).drop 32) hc
    simp (failIfUnchanged := false) only [List.take_left' hi, List.drop_left' hi,
      List.take_left' he, List.drop_left' he, List.take_left' hfi, List.drop_left' hfi,
      List.take_left' hfe, List.drop_left' hfe] at t1 t2 t3
    first
      | exact a (Std.Array.ext _ _ (by rw [t1, h1]))
      | exact c (Std.Array.ext _ _ (by rw [t2, h2]))
      | exact g (Std.Array.ext _ _ (by rw [t3, h3]))

/-- `Writer::put` consumes the front of the writer's room, and its back function writes the octets
in front of whatever the later writes left. -/
@[step] theorem put_spec (w : wire.Writer) (b : Slice Std.U8) (h : b.length ≤ w.rest.length) :
    wire.Writer.put w b ⦃ w' back => w'.rest.val = w.rest.val.drop b.length ∧
      (∀ w'' : wire.Writer, w''.rest.length = w.rest.length - b.length →
        (back w'').rest.val = b.val ++ w''.rest.val ∧ (back w'').rest.length = w.rest.length) ∧
      w'.rest.length = w.rest.length - b.length ⦄ := by
  unfold wire.Writer.put wire.Writer.reserve core.mem.take
  simp only [Mut0Slice.Insts.CoreDefaultDefault, Mut0Slice.Insts.CoreDefaultDefault.default,
    Std.bind_ok]
  step*
  obtain ⟨⟨head, rest⟩, back⟩ := x
  simp only [Std.bind_ok] at *
  step*
  have hbl : b.len.val = b.length := by simp [Slice.len, Slice.length]
  refine ⟨by rw [x_post3, hbl], fun w'' hw => ?_, by rw [x_post1, hbl]⟩
  rw [hbl] at x_post4 x_post
  rw [s1_post]
  exact x_post4 b w''.rest rfl hw

/-- `u16::to_be_bytes` gives the high octet, then the low one. -/
theorem u16_to_be (x : Std.U16) :
    (core.num.U16.to_be_bytes x).val.map (·.val) = [x.val / 256, x.val % 256] := by
  have hv : leNat (((core.num.U16.to_be_bytes x).val.map U8.bv).reverse) = x.val := by
    simp only [core.num.U16.to_be_bytes, Array.from_val, List.map_map, BitVec.toBEBytes,
      List.map_reverse, List.reverse_reverse]
    rw [show (U8.bv ∘ UScalar.mk (ty := .U8)) = id from rfl, List.map_id]
    exact leNat_toLEBytes (by decide) _
  have hl : (core.num.U16.to_be_bytes x).val.length = 2 := by simp
  match h : (core.num.U16.to_be_bytes x).val, hl with
  | [a, b], _ =>
    rw [h] at hv
    simp only [leNat, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.singleton_append] at hv
    have ha : a.val < 256 := by scalar_tac
    have hb : b.val < 256 := by scalar_tac
    simp only [U8.bv, UScalar.bv_toNat] at hv
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    constructor <;> omega

/-- The meaningful octets of a node address: the type, the port big-endian, the IP octets. -/
def nodeOctets : core.net.socket_addr.SocketAddr → List Nat
  | .V4 v4 => [4, v4.portNumber.val / 256, v4.portNumber.val % 256] ++
      v4.address.bytes.val.map (·.val)
  | .V6 v6 => [6, v6.portNumber.val / 256, v6.portNumber.val % 256] ++
      v6.address.bytes.val.map (·.val)

theorem nodeOctets_length (n : core.net.socket_addr.SocketAddr) :
    (nodeOctets n).length = match n with | .V4 _ => 7 | .V6 _ => 19 := by
  cases n <;> simp [nodeOctets]

/-- `node_address` writes the meaningful octets and pads them with zeros to 32. -/
theorem node_address_spec (n : core.net.socket_addr.SocketAddr) :
    address.node_address n ⦃ out => out.val.map (·.val) =
      nodeOctets n ++ List.replicate (32 - (nodeOctets n).length) 0 ⦄ := by
  unfold address.node_address
  simp only [lift_to_slice, lift_to_slice_mut, Std.bind_ok, wire.Writer.new]
  have hl : (Array.repeat 32#usize (0#u8 : Std.U8)).to_slice.length = 32 := by
    simp [Slice.length, Array.val_to_slice, Array.repeat_val]
  cases n with
  | V4 v4 =>
    simp only [core.net.socket_addr.SocketAddrV4.port, core.net.socket_addr.SocketAddrV4.ip,
      core.net.ip_addr.Ipv4Addr.octets, address.TYPE_V4, Std.bind_ok,
      show ∀ x, lift (core.num.U16.to_be_bytes x) = ok (core.num.U16.to_be_bytes x) from fun _ => rfl]
    step*
    have hz : (Array.repeat 32#usize (0#u8 : Std.U8)).to_slice.val = List.replicate 32 0#u8 := by
      simp [Array.val_to_slice, Array.repeat_val]
    have hp := u16_to_be v4.portNumber
    have hpl : (core.num.U16.to_be_bytes v4.portNumber).to_slice.val.length = 2 := by
      simp [Array.val_to_slice]
    have hil : v4.address.bytes.to_slice.val.length = 4 := by simp [Array.val_to_slice]
    have htl : (Array.make 1#usize [4#u8] (by simp)).to_slice.val.length = 1 := by
      simp [Array.val_to_slice]
    simp only [Slice.length] at *
    rw [hil] at writer3_post writer3_post1
    rw [hpl] at writer2_post writer2_post1
    rw [htl, hz] at writer1_post writer1_post1
    simp only [hz, List.length_replicate] at writer1_post1
    have l1 : writer1.rest.val.length = 31 := by rw [writer1_post]; simp
    have l2 : writer2.rest.val.length = 29 := by rw [writer2_post]; simp [l1]
    have h3 := writer3_post1 writer3 (by rw [writer3_post]; simp [l2])
    have h2 := writer2_post1 _ (by rw [h3.2, l2, l1])
    have h1 := writer1_post1 _ (by rw [h2.2, l1])
    rw [Array.from_slice_val _ _ (by rw [h1.2]; rfl), h1.1, h2.1, h3.1, writer3_post, writer2_post,
      writer1_post]
    simp only [List.map_append, Array.val_to_slice, hp, List.drop_replicate, List.map_replicate,
      nodeOctets, List.length_append, List.length_cons, List.length_map, hil]
    simp [Array.val_to_slice] at hil
    simp [hil]
  | V6 v6 =>
    simp only [core.net.socket_addr.SocketAddrV6.port, core.net.socket_addr.SocketAddrV6.ip,
      core.net.ip_addr.Ipv6Addr.octets, address.TYPE_V6, Std.bind_ok,
      show ∀ x, lift (core.num.U16.to_be_bytes x) = ok (core.num.U16.to_be_bytes x) from fun _ => rfl]
    step*
    have hz : (Array.repeat 32#usize (0#u8 : Std.U8)).to_slice.val = List.replicate 32 0#u8 := by
      simp [Array.val_to_slice, Array.repeat_val]
    have hp := u16_to_be v6.portNumber
    have hpl : (core.num.U16.to_be_bytes v6.portNumber).to_slice.val.length = 2 := by
      simp [Array.val_to_slice]
    have hil : v6.address.bytes.to_slice.val.length = 16 := by simp [Array.val_to_slice]
    have htl : (Array.make 1#usize [6#u8] (by simp)).to_slice.val.length = 1 := by
      simp [Array.val_to_slice]
    simp only [Slice.length] at *
    rw [hil] at writer3_post writer3_post1
    rw [hpl] at writer2_post writer2_post1
    rw [htl, hz] at writer1_post writer1_post1
    simp only [hz, List.length_replicate] at writer1_post1
    have l1 : writer1.rest.val.length = 31 := by rw [writer1_post]; simp
    have l2 : writer2.rest.val.length = 29 := by rw [writer2_post]; simp [l1]
    have h3 := writer3_post1 writer3 (by rw [writer3_post]; simp [l2])
    have h2 := writer2_post1 _ (by rw [h3.2, l2, l1])
    have h1 := writer1_post1 _ (by rw [h2.2, l1])
    rw [Array.from_slice_val _ _ (by rw [h1.2]; rfl), h1.1, h2.1, h3.1, writer3_post, writer2_post,
      writer1_post]
    simp only [List.map_append, Array.val_to_slice, hp, List.drop_replicate, List.map_replicate,
      nodeOctets, List.length_append, List.length_cons, List.length_map, hil]
    simp [Array.val_to_slice] at hil
    simp [hil]

/-- `trimmed` keeps 7 octets of an IPv4 node address and 19 of any other. -/
theorem trimmed_spec (node : Array Std.U8 32#usize) :
    address.trimmed node ⦃ t => t.val = node.val.take
      (if (node.val[0]'(by simp)).val = 4 then 7 else 19) ⦄ := by
  unfold address.trimmed
  simp only [lift_to_slice, address.TYPE_V4, address.NODE_V4_LEN, address.NODE_LEN_MAX]
  have hl : node.to_slice.length = 32 := by simp [Slice.length, Array.val_to_slice]
  step*
  by_cases h : (node.val[0]'(by simp)).val = 4
  · rw [if_pos (UScalar.eq_of_val_eq (by rw [i_post, h]; rfl))]
    step*
  · rw [if_neg (fun e => h (by rw [← i_post, e]; rfl))]
    step*

/-- `node_address` then `trimmed` gives back exactly the meaningful octets. -/
theorem trimmed_node_address (n : core.net.socket_addr.SocketAddr) :
    (do let a ← address.node_address n; address.trimmed a) ⦃ t =>
      t.val.map (·.val) = nodeOctets n ⦄ := by
  obtain ⟨a, ha, hP⟩ := exists_of_spec (node_address_spec n)
  obtain ⟨t, ht, hQ⟩ := exists_of_spec (trimmed_spec a)
  simp only [ha, ht, bind_tc_ok, Std.bind_ok, WP.spec_ok]
  have hl : (nodeOctets n).length ≤ 32 := by cases n <;> simp [nodeOctets]
  have h0 : (a.val[0]'(by simp)).val = (nodeOctets n)[0]'(by cases n <;> simp [nodeOctets]) := by
    have := congrArg (fun l => l[0]?) hP
    simp only [List.getElem?_map] at this
    rw [List.getElem?_append_left (by cases n <;> simp [nodeOctets]),
      List.getElem?_eq_getElem (by simp)] at this
    rw [List.getElem?_eq_getElem (by cases n <;> simp [nodeOctets])] at this
    simpa using this
  rw [hQ, List.map_take, hP]
  cases n with
  | V4 v4 =>
    rw [if_pos (by rw [h0]; rfl)]
    simp [nodeOctets]
  | V6 v6 =>
    rw [if_neg (by rw [h0]; simp [nodeOctets])]
    simp [nodeOctets]

end AnonRpcNym.Address
