/-
`cell::decode`, `cell::encode_fixed` and `cell::encode_var` (`src/cell.rs`) against tor-spec's
cell framing (`Spec.Cell`): decoding is `Spec.frame` on every input, and encoding writes
`Spec.encodeFixed` and `Spec.encodeVar`, so decoding what was encoded gives the cell back
(`decode_encode_fixed`, `decode_encode_var`). With `Spec.frame_prefix_pending` and
`Spec.frame_append`, the decoder takes no cell from fewer octets than its length field
declares and reads no octet past it.
-/
import AnonRpcTor.Proofs.Wire
import AnonRpcTor.Spec.Cell
import Mathlib.Tactic.IntervalCases

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs

open AnonRpcTor.Spec

/-- The command's number in tor-spec's tables. -/
def cmdByte : cell.Command → Nat
  | .Padding => 0 | .Create => 1 | .Created => 2 | .Relay => 3 | .Destroy => 4
  | .CreateFast => 5 | .CreatedFast => 6 | .Versions => 7 | .Netinfo => 8 | .RelayEarly => 9
  | .Create2 => 10 | .Created2 => 11 | .PaddingNegotiate => 12 | .Vpadding => 128
  | .Certs => 129 | .AuthChallenge => 130 | .Authenticate => 131 | .Authorize => 132

/-- A decode result as the specification's frame. -/
def view : core.result.Result (Option (cell.RawCell × Std.Usize)) cell.CellError → Frame
  | .Ok none => .pending
  | .Ok (some (c, used)) => .cell c.circ_id.val (cmdByte c.command) (nats c.body.val) used.val
  | .Err (.UnknownCommand v) => .unknown v.val
  | .Err (.CircuitIdZero c) => .circuitZero (cmdByte c)
  | .Err (.CircuitIdNonzero c) => .circuitNonzero (cmdByte c)

theorem from_u8_spec (v : Std.U8) :
    cell.Command.from_u8 v ⦃ o => o.isSome = known v.val ∧ ∀ c, o = some c → cmdByte c = v.val ⦄ := by
  unfold cell.Command.from_u8
  split <;> simp_all [known, cmdByte]
  all_goals try decide
  simp (disch := omega) only [u8_lit] at *
  omega

theorem is_variable_spec (v : Std.U8) :
    cell.Command.is_variable v ⦃ b => b = isVariable v.val ⦄ := by
  unfold cell.Command.is_variable
  step*
  · have : v.val = 7 := by simp_all
    rename_i h
    subst h
    simp [isVariable, this]
  · have hi : i1.val = 7 := by simp_all
    have : v.val ≠ 7 := fun e => by rename_i h; exact h (UScalar.eq_of_val_eq (by omega))
    have h128 : (v ≥ 128#u8) ↔ 128 ≤ v.val := by scalar_tac
    simp [isVariable, this, h128]

theorem needs_circuit_spec (c : cell.Command) :
    cell.Command.needs_circuit c ⦃ b => b = onCircuit (cmdByte c) ⦄ := by
  unfold cell.Command.needs_circuit
  cases c <;> simp [onCircuit, cmdByte]

/-- Every command, in the order of the tables. -/
def commands : List cell.Command :=
  [.Padding, .Create, .Created, .Relay, .Destroy, .CreateFast, .CreatedFast, .Versions, .Netinfo,
    .RelayEarly, .Create2, .Created2, .PaddingNegotiate, .Vpadding, .Certs, .AuthChallenge,
    .Authenticate, .Authorize]

/-- The command whose number is `n`. -/
def cmdOf (n : Nat) : Option cell.Command := commands.find? (fun c => cmdByte c == n)

theorem cmdOf_byte {n : Nat} {c : cell.Command} (h : cmdOf n = some c) : cmdByte c = n := by
  have := List.find?_some h
  simpa using this

theorem cmdOf_isSome (n : Nat) : (cmdOf n).isSome = known n := by
  by_cases hn : n ≤ 132
  · interval_cases n <;> rfl
  · have : known n = false := by simp [known]; omega
    rw [this, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, cmdOf, List.find?_eq_none]
    intro c _
    cases c <;> simp [cmdByte] <;> omega

theorem cmdOf_none {n : Nat} (h : known n = false) : cmdOf n = none := by
  rw [← cmdOf_isSome] at h
  simpa using h

theorem from_u8_eq (v : Std.U8) : cell.Command.from_u8 v = ok (cmdOf v.val) := by
  unfold cell.Command.from_u8
  split
  all_goals try simp (disch := omega) only [u8_lit] at *
  all_goals try rfl
  rw [cmdOf_none]
  simp only [UScalar.eq_equiv] at *
  simp (disch := omega) only [u8_lit] at *
  simp only [known]
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  simp only [imp_false] at *
  omega

theorem is_variable_eq (v : Std.U8) : cell.Command.is_variable v = ok (isVariable v.val) :=
  eq_ok_of_spec (is_variable_spec v)

theorem needs_circuit_eq (c : cell.Command) :
    cell.Command.needs_circuit c = ok (onCircuit (cmdByte c)) :=
  eq_ok_of_spec (needs_circuit_spec c)

/-- What `decode_total` reads, before the CircID check, against the specification's frame. -/
def TotalOk (k : Nat) (b : List Nat) :
    core.result.Result (core.result.Result (cell.RawCell × Std.Usize) cell.CellError)
      wire.Truncated → Prop
  | .Err _ => frame k b = .pending
  | .Ok (.Err (.UnknownCommand v)) => frame k b = .unknown v.val
  | .Ok (.Err _) => False
  | .Ok (.Ok (c, used)) => used.val ≤ b.length ∧
    accept c.circ_id.val (cmdByte c.command) (nats c.body.val) used.val = frame k b

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

theorem u16_widen (x : Std.U16) :
    (UScalar.mk (ty := .U32) (BitVec.setWidth 32 x.bv)).val = x.val := by
  simp only [UScalar.val]
  erw [BitVec.toNat_setWidth]

theorem decode_total_spec4 (input : Slice Std.U8) :
    cell.decode_total input 4#usize ⦃ r => TotalOk 4 (nats input.val) r ⦄ := by
  unfold cell.decode_total
  simp only [cell.CIRC_ID_LEN, cell.COMMAND_LEN, cell.VAR_LENGTH_LEN, ↓reduceIte, wire.Reader.new,
    u32_eq]
  by_cases h4 : 4 ≤ input.val.length
  · simp only [h4, ↓reduceDIte, bind_ok, u8_eq,
      core.result.Result.Insts.CoreOpsTry.branch]
    by_cases h5 : 5 ≤ input.val.length
    · simp [show 1 ≤ input.val.length - 4 by omega, from_u8_eq, is_variable_eq]
      have hg : (nats input.val).getD 4 0 = (input.val[4]'(by omega)).val := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 4 < input.val.length by omega)]
      cases hc : cmdOf (input.val[4]'(by omega)).val with
      | none =>
        have hk : known (input.val[4]'(by omega)).val = false := by rw [← cmdOf_isSome, hc]; rfl
        simp [TotalOk, frame, hk, List.getElem?_eq_getElem (show 4 < input.val.length by omega)]
        omega
      | some c =>
        have hk : known (input.val[4]'(by omega)).val = true := by rw [← cmdOf_isSome, hc]; rfl
        have hb := cmdOf_byte hc
        by_cases hv : isVariable (input.val[4]'(by omega)).val
        · simp [hv, u16_eq]
          by_cases h7 : 7 ≤ input.val.length
          · simp [show 2 ≤ input.val.length - 5 by omega, lift, take_eq]
            have hn := u16_from_be (Array.make 2#usize (List.take 2 (List.drop 5 input.val))
              (by simp; omega))
            simp only [Array.make_val] at hn
            generalize core.num.U16.from_be_bytes (Array.make 2#usize (List.take 2 (List.drop 5 input.val))
              (by simp; omega)) = n at hn ⊢
            have hn' : be (List.take 2 (List.drop 5 (nats input.val))) = n.val := by
              rw [hn]; simp [nats, List.map_take, List.map_drop]
            by_cases hb7 : n.val ≤ input.val.length - 7
            · simp [hb7, wire.Reader.remaining]
              step*
              simp [TotalOk, frame, hk, hv, List.getElem?_eq_getElem (show 4 < input.val.length by omega),
                u32_from_be, hb]
              have hu : used.val = 7 + n.val := by simp [used_post, Slice.len]; omega
              rw [hn', hu]
              refine ⟨by omega, ?_⟩
              simp [show ¬ input.val.length < 5 by omega, show ¬ input.val.length < 7 by omega,
                show ¬ input.val.length < 7 + n.val by omega]
            · simp [hb7, TotalOk, frame, hk, hv,
                List.getElem?_eq_getElem (show 4 < input.val.length by omega)]
              rw [hn']
              omega
          · simp [show ¬ 2 ≤ input.val.length - 5 by omega, TotalOk, frame, hk, hv,
              List.getElem?_eq_getElem (show 4 < input.val.length by omega)]
            omega
        · simp [hv, take_eq, cell.CELL_BODY_LEN]
          by_cases h514 : 514 ≤ input.val.length
          · simp [show 509 ≤ input.val.length - 5 by omega, wire.Reader.remaining]
            step*
            simp [TotalOk, frame, hk, hv, List.getElem?_eq_getElem (show 4 < input.val.length by omega),
              cellBodyLen, u32_from_be, hb]
            have hu : used.val = 514 := by simp [used_post, Slice.len]; omega
            refine ⟨by omega, ?_⟩
            simp [hu, show ¬ input.val.length < 5 by omega, show ¬ input.val.length < 514 by omega]
          · simp [show ¬ 509 ≤ input.val.length - 5 by omega, TotalOk, frame, hk, hv,
              cellBodyLen, List.getElem?_eq_getElem (show 4 < input.val.length by omega)]
            omega
    · simp [show ¬ 1 ≤ input.val.length - 4 by omega, TotalOk, frame]
      omega
  · simp [h4, TotalOk, frame]
    omega

theorem decode_total_spec2 (input : Slice Std.U8) :
    cell.decode_total input 2#usize ⦃ r => TotalOk 2 (nats input.val) r ⦄ := by
  unfold cell.decode_total
  simp only [cell.CIRC_ID_LEN, cell.COMMAND_LEN, cell.VAR_LENGTH_LEN, ↓reduceIte, wire.Reader.new,
    u16_eq,
    show ¬ ((2#usize : Std.Usize) = 4#usize) by decide]
  by_cases h4 : 2 ≤ input.val.length
  · simp only [h4, ↓reduceDIte, bind_ok, u8_eq,
      core.result.Result.Insts.CoreOpsTry.branch]
    by_cases h5 : 3 ≤ input.val.length
    · simp [show 1 ≤ input.val.length - 2 by omega, from_u8_eq, is_variable_eq, lift]
      have hg : (nats input.val).getD 2 0 = (input.val[2]'(by omega)).val := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 2 < input.val.length by omega)]
      cases hc : cmdOf (input.val[2]'(by omega)).val with
      | none =>
        have hk : known (input.val[2]'(by omega)).val = false := by rw [← cmdOf_isSome, hc]; rfl
        simp [TotalOk, frame, hk, List.getElem?_eq_getElem (show 2 < input.val.length by omega)]
        omega
      | some c =>
        have hk : known (input.val[2]'(by omega)).val = true := by rw [← cmdOf_isSome, hc]; rfl
        have hb := cmdOf_byte hc
        by_cases hv : isVariable (input.val[2]'(by omega)).val
        · simp [hv]
          by_cases h7 : 5 ≤ input.val.length
          · simp [show 2 ≤ input.val.length - 3 by omega, take_eq]
            have hn := u16_from_be (Array.make 2#usize (List.take 2 (List.drop 3 input.val))
              (by simp; omega))
            simp only [Array.make_val] at hn
            generalize core.num.U16.from_be_bytes (Array.make 2#usize (List.take 2 (List.drop 3 input.val))
              (by simp; omega)) = n at hn ⊢
            have hn' : be (List.take 2 (List.drop 3 (nats input.val))) = n.val := by
              rw [hn]; simp [nats, List.map_take, List.map_drop]
            by_cases hb7 : n.val ≤ input.val.length - 5
            · simp [hb7, wire.Reader.remaining]
              step*
              simp [TotalOk, frame, hk, hv, List.getElem?_eq_getElem (show 2 < input.val.length by omega),
                u16_from_be, hb, core.convert.num.FromU32U16.from, u16_widen, List.map_take]
              have hu : used.val = 5 + n.val := by simp [used_post, Slice.len]; omega
              rw [hn', hu]
              refine ⟨by omega, ?_⟩
              simp [show ¬ input.val.length < 3 by omega, show ¬ input.val.length < 5 by omega,
                show ¬ input.val.length < 5 + n.val by omega]
            · simp [hb7, TotalOk, frame, hk, hv,
                List.getElem?_eq_getElem (show 2 < input.val.length by omega)]
              rw [hn']
              omega
          · simp [show ¬ 2 ≤ input.val.length - 3 by omega, TotalOk, frame, hk, hv,
              List.getElem?_eq_getElem (show 2 < input.val.length by omega)]
            omega
        · simp [hv, take_eq, cell.CELL_BODY_LEN]
          by_cases h514 : 512 ≤ input.val.length
          · simp [show 509 ≤ input.val.length - 3 by omega, wire.Reader.remaining]
            step*
            simp [TotalOk, frame, hk, hv, List.getElem?_eq_getElem (show 2 < input.val.length by omega),
              cellBodyLen, u16_from_be, hb, core.convert.num.FromU32U16.from, u16_widen, List.map_take]
            have hu : used.val = 512 := by simp [used_post, Slice.len]; omega
            refine ⟨by omega, ?_⟩
            simp [hu, show ¬ input.val.length < 3 by omega, show ¬ input.val.length < 512 by omega]
          · simp [show ¬ 509 ≤ input.val.length - 3 by omega, TotalOk, frame, hk, hv,
              cellBodyLen, List.getElem?_eq_getElem (show 2 < input.val.length by omega)]
            omega
    · simp [show ¬ 1 ≤ input.val.length - 2 by omega, TotalOk, frame, lift]
      omega
  · simp [h4, TotalOk, frame]
    omega

theorem decode_total_spec (input : Slice Std.U8) (k : Std.Usize) (hk : k.val = 4 ∨ k.val = 2) :
    cell.decode_total input k ⦃ r => TotalOk k.val (nats input.val) r ⦄ := by
  rcases hk with h | h
  · have : k = 4#usize := UScalar.eq_of_val_eq (by simp [h])
    subst this
    exact decode_total_spec4 input
  · have : k = 2#usize := UScalar.eq_of_val_eq (by simp [h])
    subst this
    exact decode_total_spec2 input

theorem check_circuit_eq (c : cell.RawCell) :
    cell.check_circuit c = ok (
      if onCircuit (cmdByte c.command) ∧ c.circ_id.val = 0 then .Err (.CircuitIdZero c.command)
      else if !onCircuit (cmdByte c.command) ∧ c.circ_id.val ≠ 0 then
        .Err (.CircuitIdNonzero c.command)
      else .Ok ()) := by
  unfold cell.check_circuit
  rw [needs_circuit_eq]
  by_cases hn : onCircuit (cmdByte c.command) <;> by_cases hz : c.circ_id.val = 0 <;>
    simp [hn, hz, UScalar.eq_equiv]

/-- `cell::decode` is `Spec.frame` on every input, for the two CircID lengths tor-spec allows. -/
theorem decode_spec (input : Slice Std.U8) (k : Std.Usize) (hk : k.val = 4 ∨ k.val = 2) :
    cell.decode input k ⦃ r => view r = frame k.val (nats input.val) ⦄ := by
  unfold cell.decode
  have hm : (decide (k = cell.CIRC_ID_LEN) || decide (k = cell.CIRC_ID_LEN_VERSIONS)) = true := by
    rcases hk with h | h
    · have : k = 4#usize := UScalar.eq_of_val_eq (by simp [h])
      subst this; simp [cell.CIRC_ID_LEN]
    · have : k = 2#usize := UScalar.eq_of_val_eq (by simp [h])
      subst this; simp [cell.CIRC_ID_LEN_VERSIONS]
  simp only [massert, hm, ↓reduceIte, bind_ok]
  apply WP.spec_bind (decode_total_spec input k hk)
  intro r hr
  rcases r with (⟨c, used⟩ | e) | t
  · obtain ⟨hu, hf⟩ := hr
    have hu' : used.val ≤ input.val.length := by simpa using hu
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      check_circuit_eq]
    rw [← hf]
    unfold accept
    by_cases hn : onCircuit (cmdByte c.command) <;> by_cases hz : c.circ_id.val = 0 <;>
      simp [hn, hz, view, hu']
  · rcases e with v | c | c <;> simp_all [TotalOk, view]
  · simp_all [TotalOk, view]

@[step] theorem fixed_cell_len : cell.FIXED_CELL_LEN ⦃ n => n.val = 514 ⦄ := by
  unfold cell.FIXED_CELL_LEN cell.CIRC_ID_LEN cell.COMMAND_LEN cell.CELL_BODY_LEN
  step*

@[step] theorem extend_from_slice_spec (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (h : v.length + s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ v' => v'.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  simp only [h, ↓reduceDIte]
  apply WP.spec_bind (List.clone_spec (by intros; rfl))
  intro l hl
  simp [hl]

theorem read_discriminant_eq (c : cell.Command) :
    (UScalar.cast .U8 (read_discriminant c)) = ⟨BitVec.ofNat 8 (cmdByte c)⟩ := by
  cases c <;> rfl

/-- `cell::encode_fixed` appends `Spec.encodeFixed`. -/
theorem encode_fixed_spec (circ : Std.U32) (command : cell.Command) (body : Slice Std.U8)
    (out : alloc.vec.Vec Std.U8) (hv : isVariable (cmdByte command) = false)
    (hb : body.length ≤ cellBodyLen) (ho : out.length + 514 ≤ Usize.max) :
    cell.encode_fixed circ command body out ⦃ out' =>
      nats out'.val = nats out.val ++ encodeFixed circ.val (cmdByte command) (nats body.val) ⦄ := by
  unfold cell.encode_fixed
  step*
  have hi : i.val = cmdByte command := by
    rw [i_post, read_discriminant_eq]; exact u8_lit _ (by cases command <;> decide)
  rw [is_variable_eq, hi, hv]
  step*
  all_goals simp_all [cell.CELL_BODY_LEN, cellBodyLen, Slice.len, Slice.length, Array.to_slice]
  · omega
  · omega
  · have hc : (UScalar.cast UScalarTy.U8 (read_discriminant command)).val = cmdByte command := by
      rw [read_discriminant_eq]; exact u8_lit _ (by cases command <;> decide)
    have ht : nats a.val = beBytes 4 circ.val := by
      rw [← u32_to_be circ]; simp [nats, a_post, core.num.U32.to_be_bytes]
    have hl : a.val.length = 4 := by simp
    rw [← a_post]
    rw [List.resize, ite_eq_left_iff.mpr (fun h => absurd (Nat.zero_le _) h), List.take_of_length_le (by simp; omega)]
    simp only [nats, List.map_append, List.map_cons, List.map_replicate, List.length_append,
      List.length_cons, hl, encodeFixed, cellBodyLen, hc]
    simp only [nats] at ht
    rw [ht]
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_map]
    congr 4
    rw [show out.val.length + 514 - (out.val.length + (4 + (body.val.length + 1)))
      = 509 - body.val.length by omega]
    rfl

@[step] theorem try_from_u32_spec (x : Std.U32) (h : x.val ≤ 65535) :
    U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from x ⦃ r =>
      ∃ y : Std.U16, r = .Ok y ∧ y.val = x.val ⦄ := by
  unfold U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from core.num.tryFromUScalar
  have hc := UScalar.cast_inBounds_spec (src_ty := .U32) (tgt_ty := .U16) x (by scalar_tac)
  simp only [lift, WP.spec_ok] at hc
  simp [show x.val ≤ U16.max by scalar_tac, hc]

@[step] theorem try_from_usize_spec (x : Std.Usize) (h : x.val ≤ 65535) :
    U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from x ⦃ r =>
      ∃ y : Std.U16, r = .Ok y ∧ y.val = x.val ⦄ := by
  unfold U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from core.num.tryFromUScalar
  have hc := UScalar.cast_inBounds_spec (src_ty := .Usize) (tgt_ty := .U16) x (by scalar_tac)
  simp only [lift, WP.spec_ok] at hc
  simp [show x.val ≤ U16.max by scalar_tac, hc]

theorem from_usize_u16_eq (z : Std.U16) (x : Std.Usize) (h : z.val = x.val) :
    core.convert.num.FromUsizeU16.from z = x :=
  UScalar.eq_of_val_eq (by rw [core.convert.num.FromUsizeU16.from_val_eq]; exact h)

theorem var_body_len_max_eq : cell.VAR_BODY_LEN_MAX = ok 65535#usize := by
  unfold cell.VAR_BODY_LEN_MAX
  congr 1
  apply UScalar.eq_of_val_eq
  simp [core.num.U16.MAX, UScalar.cast_val_eq, U16.rMax]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide)
    (show 32 ≤ System.Platform.numBits by cases System.Platform.numBits_eq <;> simp_all)))

/-- `cell::encode_var` appends `Spec.encodeVar`. -/
theorem encode_var_spec (circ : Std.U32) (command : cell.Command) (body : Slice Std.U8)
    (k : Std.Usize) (out : alloc.vec.Vec Std.U8) (hv : isVariable (cmdByte command) = true)
    (hk : k.val = 4 ∨ (k.val = 2 ∧ circ.val ≤ 65535)) (hb : body.length ≤ 65535)
    (ho : out.length + 7 + body.length ≤ Usize.max) :
    cell.encode_var circ command body k out ⦃ out' =>
      nats out'.val = nats out.val ++ encodeVar k.val circ.val (cmdByte command) (nats body.val) ⦄ := by
  unfold cell.encode_var
  simp only [lift, bind_ok, var_body_len_max_eq, cell.COMMAND_LEN, cell.VAR_LENGTH_LEN]
  have hi : (UScalar.cast UScalarTy.U8 (read_discriminant command)).val = cmdByte command := by
    rw [read_discriminant_eq]; exact u8_lit _ (by cases command <;> decide)
  rw [is_variable_eq, hi, hv]
  have hm : (decide (k = cell.CIRC_ID_LEN_VERSIONS) || decide (k = cell.CIRC_ID_LEN)) = true := by
    rcases hk with h | ⟨h, _⟩
    · have : k = 4#usize := UScalar.eq_of_val_eq (by simp [h])
      subst this; simp [cell.CIRC_ID_LEN]
    · have : k = 2#usize := UScalar.eq_of_val_eq (by simp [h])
      subst this; simp [cell.CIRC_ID_LEN_VERSIONS]
  have hlen : body.len.val ≤ 65535 := by simpa using hb
  have hlen' : body.len ≤ 65535#usize := by scalar_tac
  simp only [bind_ok, massert, hlen', hm, ↓reduceIte]
  by_cases h2 : k = cell.CIRC_ID_LEN_VERSIONS
  · simp only [h2, ↓reduceIte]
    have hc : circ.val ≤ 65535 := by
      rcases hk with h | ⟨_, h⟩
      · simp_all [cell.CIRC_ID_LEN_VERSIONS]
      · exact h
    step with try_from_u32_spec
    subst r_post
    have hn : core.convert.num.FromU32U16.from y = circ :=
      UScalar.eq_of_val_eq (by rw [core.convert.num.FromU32U16.from_val_eq]; exact r_post1)
    simp only [core.result.Result.unwrap_or, hn, ↓reduceIte, bind_ok]
    have ht := u16_to_be y
    rw [r_post1] at ht
    step*
    all_goals try (simp_all [Array.to_slice, Slice.length]; omega)
    subst r1_post
    simp only [from_usize_u16_eq _ _ r1_post1, ↓reduceIte, bind_ok]
    step*
    all_goals try (simp_all [Array.to_slice, Slice.length, cell.CIRC_ID_LEN_VERSIONS]; omega)
    have hl : left_val2 = right_val1 := UScalar.eq_of_val_eq (by
      simp_all [Array.to_slice, Slice.length, cell.CIRC_ID_LEN_VERSIONS, Slice.len]; omega)
    simp only [hl, ↓reduceIte, bind_ok, WP.spec_ok]
    have hb2 := u16_to_be y
    rw [r1_post1] at hb2
    rw [out4_post, out3_post, out2_post, out1_post]
    simp only [nats, Array.to_slice, Slice.from_val, List.map_append, List.map_cons, List.map_nil, hi] at ht hb2 ⊢
    rw [ht, hb2]
    simp [encodeVar, cell.CIRC_ID_LEN_VERSIONS, Slice.len]
  · simp only [h2, ↓reduceIte]
    step*
    all_goals try (simp_all [Array.to_slice, Slice.length]; omega)
    subst r1_post
    simp only [core.result.Result.unwrap_or, from_usize_u16_eq _ _ r1_post1, ↓reduceIte, bind_ok]
    step*
    all_goals try (simp_all [Array.to_slice, Slice.length, cell.CIRC_ID_LEN_VERSIONS]; omega)
    · have l4 : (core.num.U32.to_be_bytes circ).to_slice.val.length = 4 := by simp [Array.to_slice]
      have l2 : (core.num.U16.to_be_bytes y).to_slice.val.length = 2 := by simp [Array.to_slice]
      simp only [alloc.vec.Vec.length, Slice.length, out3_post, out2_post, out1_post,
        List.length_append, l4, l2, List.length_singleton] at ho ⊢
      omega
    have hk4 : k.val = 4 := by
      rcases hk with h | ⟨h, _⟩
      · exact h
      · exact absurd (UScalar.eq_of_val_eq (by simp [h, cell.CIRC_ID_LEN_VERSIONS])) h2
    have hl : left_val2 = right_val1 := UScalar.eq_of_val_eq (by
      simp_all [Array.to_slice, Slice.length, Slice.len]; omega)
    simp only [hl, ↓reduceIte, bind_ok, WP.spec_ok]
    have ht := u32_to_be circ
    have hb2 := u16_to_be y
    rw [r1_post1] at hb2
    rw [out4_post, out3_post, out2_post, out1_post]
    simp only [nats, Array.to_slice, Slice.from_val, List.map_append, List.map_cons, List.map_nil,
      hi] at ht hb2 ⊢
    rw [ht, hb2, hk4]
    simp [encodeVar, Slice.len]

theorem known_cmdByte (c : cell.Command) : known (cmdByte c) = true := by
  cases c <;> rfl

/-- Decoding octets that start with `Spec.encodeFixed` gives the cell back, zero-padded. -/
theorem decode_encode_fixed (input : Slice Std.U8) (circ : Std.U32) (command : cell.Command)
    (body : List Nat) (rest : List Nat) (hin : nats input.val = encodeFixed circ.val (cmdByte command) body ++ rest)
    (hv : isVariable (cmdByte command) = false) (hb : body.length ≤ cellBodyLen)
    (ha : Allowed circ.val (cmdByte command)) :
    cell.decode input 4#usize ⦃ r =>
      view r = .cell circ.val (cmdByte command) (body ++ List.replicate (cellBodyLen - body.length) 0)
        (5 + cellBodyLen) ⦄ := by
  have h := decode_spec input 4#usize (by simp)
  rw [show ((4#usize : Std.Usize).val) = 4 by simp] at h
  rw [hin, frame_encodeFixed _ _ _ _ (by have := circ.hBounds; simp at this ⊢; omega) (known_cmdByte command) hv hb ha] at h
  exact h

/-- Decoding octets that start with `Spec.encodeVar` gives the cell back. -/
theorem decode_encode_var (input : Slice Std.U8) (k : Std.Usize) (hk : k.val = 4 ∨ k.val = 2)
    (circ : Std.U32) (command : cell.Command) (body : List Nat) (rest : List Nat)
    (hin : nats input.val = encodeVar k.val circ.val (cmdByte command) body ++ rest)
    (hc : circ.val < 256 ^ k.val) (hv : isVariable (cmdByte command) = true)
    (hb : body.length < 256 ^ 2) (ha : Allowed circ.val (cmdByte command)) :
    cell.decode input k ⦃ r => view r = .cell circ.val (cmdByte command) body (k.val + 3 + body.length) ⦄ := by
  have h := decode_spec input k hk
  rw [hin, frame_encodeVar _ _ _ _ _ hc (known_cmdByte command) hv hb ha] at h
  exact h

end AnonRpcTor.Proofs
