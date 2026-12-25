/-
`OnionAddress::checksum` against rend-spec-v3's `CHECKSUM` ("Encoding onion addresses
[ONIONADDRESS]", section 6): the first two bytes of `SHA3_256(".onion checksum" | PUBKEY |
VERSION)`. The Rust absorbs the 48-byte input as six little-endian lanes of a zero state, adds
SHA3's domain bits `0x06` at byte 48 and the final pad bit `0x80` at byte 135 (FIPS 202
section 5.1, rate 136 bytes, the input fitting one block), runs Keccak-f[1600] once and reads
bytes 0 and 1. `checksum_lanes_spec` states that state against `Keccak.SpongeBytes`, and
`sha3_checksum` states the specification's hash on the same one-block state with
`Keccak.SpongeBytes.sha3_256_hash`, the keccak package's proof that its byte sponge is FIPS 202's
SHA3-256.
-/
import AnonRpcTor.Proofs.OnionAddress
import KeccakKmac.Proofs.Sponge

open Aeneas Aeneas.Std Result anon_rpc_tor
open Keccak.Lanes Keccak.SpongeBytes keccak_kmac.Sponge keccak_kmac.Spec

namespace AnonRpcTor.Proofs.OnionChecksum

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open AnonRpcTor.Spec AnonRpcTor.Spec.OnionAddress AnonRpcTor.Proofs AnonRpcTor.Proofs.OnionAddress

theorem prefix_val : onion.address.CHECKSUM_PREFIX.val =
    [46#u8, 111#u8, 110#u8, 105#u8, 111#u8, 110#u8, 32#u8, 99#u8, 104#u8,
      101#u8, 99#u8, 107#u8, 115#u8, 117#u8, 109#u8] := by
  unfold onion.address.CHECKSUM_PREFIX; rfl

theorem prefix_length : onion.address.CHECKSUM_PREFIX.length = 15 := by
  simp [Slice.length, prefix_val]

theorem prefix_len : onion.address.CHECKSUM_PREFIX.len.val = 15 := by
  simp [Slice.len, prefix_length]

theorem identity_len : onion.address.IDENTITY_LEN.val = 32 := by
  unfold onion.address.IDENTITY_LEN; rfl

theorem version_u8 : onion.address.VERSION = 3#u8 := by unfold onion.address.VERSION; rfl

/-- The checksum's input bytes: `".onion checksum"`, the key and the version. -/
@[step] theorem checksum_input_spec (identity : Array Std.U8 32#usize) :
    onion.address.checksum_input identity ⦃ r =>
      r.val = onion.address.CHECKSUM_PREFIX.val ++ identity.val ++ [3#u8] ⦄ := by
  unfold onion.address.checksum_input
  step*
  all_goals first
    | (simp_all [prefix_len, prefix_val, identity_len, version_u8, Slice.length, Array.to_slice]; done)
    | skip
  subst key1_post
  have hv1 : version1.length = 1 := by
    rw [version1_post]; simp [Slice.length, key_post3, prefix_post3, s_post, prefix_len, prefix_val, identity_len]
  have hrest : rest.length = 33 := by
    simp [Slice.length, prefix_post3, s_post, prefix_len, prefix_val]
  obtain ⟨h1, h1l⟩ := key_post4 key1 version1
    (by simp [s1_post, Slice.length, identity_len, Array.to_slice])
    (by rw [hv1, hrest, identity_len])
  obtain ⟨h2, h2l⟩ := prefix_post4 onion.address.CHECKSUM_PREFIX (split_at_mut_back1 (key1, version1))
    (by simp [prefix_length, prefix_len]) (by rw [h1l, prefix_post1])
  have hs48 : s.length = 48 := by simp [Slice.length, s_post]
  subst prefix1_post to_slice_mut_back_post
  rw [Array.from_slice_val _ _ (by have := h2l; simp only [Slice.length] at this hs48; rw [this, hs48]; rfl),
    h2, h1, version1_post1, key_post1, hrest, identity_len]
  simp [s1_post, Array.to_slice, version_u8]

/-- The input bytes as the keccak model's bytes. -/
def inBytes (input : List Std.U8) : List UInt8 := input.map b8

theorem lg_inBytes (input : List Std.U8) (k : Nat) (hk : k < input.length) :
    lg (inBytes input) k = b8 (input[k]'hk) := by
  simp [lg, inBytes, List.getD_eq_getElem?_getD, hk]

@[step] theorem lanes_input : onion.address.CHECKSUM_INPUT_LANES ⦃ r => r.val = 6 ⦄ := by
  unfold onion.address.CHECKSUM_INPUT_LANES onion.address.CHECKSUM_INPUT_LEN
  simp only [onion.address.IDENTITY_LEN, onion.address.LANE_BYTES]
  have h15 : (Slice.len onion.address.CHECKSUM_PREFIX).val = 15 := prefix_len
  step*

/-- `lane_value` is lane `lane` of the input read little-endian, bit by bit as `lane_xorG` takes
it. -/
@[step] theorem lane_value_spec (input : Slice Std.U8) (lane : Std.Usize)
    (hl : input.length = 48) (h : lane.val < 6) :
    onion.address.lane_value input lane ⦃ w => ∀ z, z < 64 → w.bv.getLsbD z =
      (decide (8 * 0 ≤ z ∧ z < 8 * (0 + 8)) &&
        (lg (inBytes input.val) (8 * lane.val + (z - 8 * 0) / 8)).toNat.testBit ((z - 8 * 0) % 8)) ⦄ := by
  unfold onion.address.lane_value
  simp only [onion.address.LANE_BYTES]
  step*
  have hi : i.val ≤ input.length := by rw [i_post]; omega
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get, if_pos (show i ≤ input.length from hi),
    bind_tc_eq, bind_ok, core.option.Option.unwrap_or_default]
  step with split_first_chunk_spec
  · simp [Slice.drop, Slice.length, i_post] at hl ⊢; omega
  · subst o1_post
    obtain ⟨b, r⟩ := p
    simp only at o1_post1
    split
    next heq => cases heq
    next p' heq =>
    cases heq
    show (ok (core.num.U64.from_le_bytes b)) ⦃ w => _ ⦄
    simp only [WP.spec_ok]
    intro z hz
    have hz8 : z / 8 < 8 := by omega
    rw [from_le_bytes_bit _ z hz, getElem!_pos b.val (z / 8) (by simp [b.length_eq]; omega)]
    simp only [o1_post1, Slice.drop, Slice.from_val, List.getElem_take, List.getElem_drop]
    rw [lg_inBytes _ _ (by simp [Slice.length] at hl; omega), testBit_b8]
    simp only [Nat.mul_zero, Nat.sub_zero, Nat.zero_le, true_and, Nat.zero_add,
      decide_eq_true (show z < 8 * 8 by omega), Bool.true_and]
    have e : i.val + z / 8 = 8 * lane.val + z / 8 := by rw [i_post]; ring
    simp only [e]

/-- The zero state. -/
abbrev Z : Lanes := Vector.replicate 25 0

theorem set_opt_some {α : Type} : ∀ (l : List α) (i : Nat) (v : α), l.set_opt i (some v) = l.set i v
  | [], _, _ => rfl
  | _ :: _, 0, _ => by simp [List.set_opt]
  | _ :: tl, i + 1, v => by simp [List.set_opt, set_opt_some tl i v]

theorem set_back (a : Array Std.U64 25#usize) (i : Std.Usize) (v : Std.U64) (hi : i.val < 25) :
    Array.from_slice a ((Array.to_slice a).set_opt i (some v)) = a.set i v := by
  apply Std.Array.ext
  rw [Array.from_slice_val _ _ (by simp [Slice.set_opt_val_eq, Array.to_slice]),
    Slice.set_opt_val_eq, Array.set_val_eq]
  simp [Array.to_slice, set_opt_some]

theorem zero_xor (w : Std.U64) : (0#u64 : Std.U64) ^^^ w = w := by
  apply UScalar.eq_of_val_eq
  simp

/-- The absorbing loop's invariant after `l` lanes. -/
def LoopInv (input : Array Std.U8 48#usize) (state : Array Std.U64 25#usize) (l : Nat) : Prop :=
  l ≤ 6 ∧ toL state = xorG Z 0 (8 * l) (lg (inBytes input.val)) ∧
    ∀ j, l ≤ j → j < 25 → state.val[j]! = 0#u64

theorem checksum_body_spec (input : Array Std.U8 48#usize) (state : Array Std.U64 25#usize)
    (lane : Std.Usize) (h : LoopInv input state lane.val) :
    onion.address.OnionAddress.checksum_loop.body input state lane ⦃ r =>
      match r with
      | .done y => LoopInv input y 6
      | .cont x => LoopInv input x.1 x.2.val ∧ 6 - x.2.val < 6 - lane.val ⦄ := by
  obtain ⟨hl6, hL, hz⟩ := h
  unfold onion.address.OnionAddress.checksum_loop.body
  step*
  · have hlt : lane.val < 6 := by rw [← i_post]; scalar_tac
    have h25 : lane.val < 25 := by omega
    have hs : s = state.to_slice := by
      apply Slice.ext; rw [s_post]; simp [Array.to_slice]
    subst hs
    simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice,
      core.slice.index.Usize.get_mut, bind_ok]
    have hget : (Array.to_slice state)[lane]? = some (state.val[lane.val]'(by simp; omega)) := by
      simp [Array.to_slice]
    rw [hget]
    show (do
      let state1 ← (do
        let s1 ← lift input.to_slice
        let slot ← onion.address.lane_value s1 lane
        ok (to_slice_mut_back ((Array.to_slice state).set_opt lane (some slot))))
      let lane1 ← lane + 1#usize
      ok (ControlFlow.cont (state1, lane1))) ⦃ r => _ ⦄
    step*
    rw [to_slice_mut_back_post, set_back _ _ _ h25]
    have h0 : state.val[lane.val]! = 0#u64 := hz _ (le_refl _) h25
    have hset : state.set lane x = state.set lane (state.val[lane.val]! ^^^ x) := by
      rw [h0, zero_xor]
    have hl1 : lane1.val = lane.val + 1 := by rw [lane1_post]
    have hx : ∀ z, z < 64 → x.bv.getLsbD z = (decide (8 * 0 ≤ z ∧ z < 8 * (0 + 8)) &&
        ((fun k => lg (inBytes input.val) (8 * lane.val + k)) ((z - 8 * 0) / 8)).toNat.testBit
          ((z - 8 * 0) % 8)) := by
      intro z hz
      rw [x_post z hz]
      subst_vars
      simp only [Array.to_slice, Slice.from_val]
    refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
    · rw [hset, lane_xorG state lane h25 lane.val rfl 0 8 (by omega)
        (fun k => lg (inBytes input.val) (8 * lane.val + k)) x hx, hL, Nat.add_zero, hl1]
      have e := xorG_xorG Z 0 (8 * lane.val) 8 (lg (inBytes input.val))
      rw [Nat.zero_add] at e
      rw [e]
      congr 1
    · intro j hj hj25
      rw [Array.set_val_eq, getElem!_pos _ j (by simp; omega), List.getElem_set_ne (by omega),
        ← getElem!_pos state.val j (by simp; omega)]
      exact hz j (by omega) hj25
  · have h6 : lane.val = 6 := by
      have : ¬ lane.val < i.val := by scalar_tac
      omega
    rw [h6] at hL hz
    exact ⟨le_refl _, hL, hz⟩

theorem repeat_zero_val (j : Nat) (hj : j < 25) : (Array.repeat 25#usize 0#u64).val[j]! = 0#u64 := by
  rw [Array.repeat_val, getElem!_pos _ j (by simp; exact hj), List.getElem_replicate]

theorem toL_zero : toL (Array.repeat 25#usize 0#u64) = Z := by
  apply lanes_ext
  intro t ht
  rw [stBit_toL _ ht, repeat_zero_val _ (by omega)]
  simp only [stBit, Z, bit, Vector.toArray_replicate]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, if_pos (by omega)]
  simp

theorem checksum_loop_spec (input : Array Std.U8 48#usize) :
    onion.address.OnionAddress.checksum_loop input (Array.repeat 25#usize 0#u64) 0#usize ⦃ r =>
      LoopInv input r 6 ⦄ := by
  unfold onion.address.OnionAddress.checksum_loop
  apply loop.spec_decr_nat
    (fun (x : Array Std.U64 25#usize × Std.Usize) => 6 - x.2.val)
    (fun x => LoopInv input x.1 x.2.val)
  · rintro ⟨st, l⟩ hinv
    apply WP.spec_mono (checksum_body_spec input st l hinv)
    intro r hr
    cases r <;> exact hr
  · refine ⟨by simp, ?_, fun j _ hj => repeat_zero_val j hj⟩
    simp only [toL_zero]
    simp [xorG_zero]

theorem pad_first : onion.address.SHA3_PAD_FIRST = 6#u64 := by
  unfold onion.address.SHA3_PAD_FIRST; rfl

theorem pad_last : onion.address.SHA3_PAD_LAST = ok 9223372036854775808#u64 := by
  unfold onion.address.SHA3_PAD_LAST; rfl

theorem pad_first_bits : ∀ z, z < 64 → (6#u64 : Std.U64).bv.getLsbD z =
    (decide (8 * 0 ≤ z ∧ z < 8 * (0 + 1)) &&
      ((fun _ => (6 : UInt8)) ((z - 8 * 0) / 8)).toNat.testBit ((z - 8 * 0) % 8)) := by
  decide

theorem pad_last_bits : ∀ z, z < 64 → (9223372036854775808#u64 : Std.U64).bv.getLsbD z =
    (decide (8 * 7 ≤ z ∧ z < 8 * (7 + 1)) &&
      ((fun _ => (0x80 : UInt8)) ((z - 8 * 7) / 8)).toNat.testBit ((z - 8 * 7) % 8)) := by
  decide

/-- The state the Rust permutes: the input's six lanes, `0x06` at byte 48 and `0x80` at byte 135. -/
def padded (input : List Std.U8) : Lanes :=
  xorByte (xorByte (xorG Z 0 48 (lg (inBytes input))) 48 6) 135 0x80

theorem checksum_code_spec
    (identity : Array Std.U8 32#usize) :
    onion.address.OnionAddress.checksum identity ⦃ c =>
      c.val.map b8 = [getByte (keccakPL 24 (padded
          (onion.address.CHECKSUM_PREFIX.val ++ identity.val ++ [3#u8]))) 0,
        getByte (keccakPL 24 (padded
          (onion.address.CHECKSUM_PREFIX.val ++ identity.val ++ [3#u8]))) 1] ⦄ := by
  unfold onion.address.OnionAddress.checksum
  step with checksum_input_spec as ⟨input, hin⟩
  step with checksum_loop_spec as ⟨st1, hinv⟩
  step*
  have hs : s = st1.to_slice := by apply Slice.ext; rw [s_post]; simp [Array.to_slice]
  subst hs
  obtain ⟨hl6, hL, hz⟩ := hinv
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice,
    core.slice.index.Usize.get_mut, bind_ok]
  have hget : (Array.to_slice st1)[i]? = some (st1.val[i.val]'(by simp; omega)) := by
    simp [Array.to_slice]
  rw [hget]
  show (Bind.bind (do
      let lane1 ← lift (st1.val[i.val]'(by simp; omega) ^^^ onion.address.SHA3_PAD_FIRST)
      ok (to_slice_mut_back ((Array.to_slice st1).set_opt i (some lane1)))) _) ⦃ c => _ ⦄
  have hlast : onion.address.SHA3_PAD_LAST_LANE ⦃ r => r.val = 16 ⦄ := by
    unfold onion.address.SHA3_PAD_LAST_LANE
    simp only [anon_rpc_tor.keccak_kmac.fips202.SHA3_256_RATE, _root_.keccak_kmac.fips202.SHA3_256_RATE, lift, bind_ok, onion.address.LANE_BYTES]
    step*
  have hi6 : i = 6#usize := by apply UScalar.eq_of_val_eq; rw [i_post]; rfl
  subst hi6
  simp only [lift, bind_tc_eq, bind_ok]
  rw [to_slice_mut_back_post, set_back _ _ _ (by decide)]
  show Bind.bind onion.address.SHA3_PAD_LAST_LANE _ ⦃ c => _ ⦄
  step with hlast
  have hi16 : i1 = 16#usize := by apply UScalar.eq_of_val_eq; rw [i1_post]; rfl
  subst hi16
  generalize hS2 : st1.set 6#usize (st1.val[(6#usize : Std.Usize).val]'(by simp) ^^^
    onion.address.SHA3_PAD_FIRST) = S2
  have hget2 : (Array.to_slice S2)[16#usize]? = some (S2.val[16]'(by simp)) := by
    simp [Array.to_slice]
  rw [hget2, pad_last]
  split
  next heq => cases heq
  next lane heq =>
  cases heq
  simp only [bind_tc_eq, bind_ok]
  rw [set_back _ _ _ (by decide), keccak_kmac.Spec.keccak_f1600_spec]
  simp only [bind_tc_eq, bind_ok]
  -- The permuted state is the specification's padded block.
  have h6 : st1.val[(6#usize : Std.Usize).val]'(by simp) = st1.val[6]! := by
    rw [getElem!_pos st1.val 6 (by simp)]; rfl
  have hS2L : toL S2 = xorG (toL st1) (8 * 6 + 0) 1 (fun _ => (6 : UInt8)) := by
    rw [← hS2, h6, pad_first]
    exact lane_xorG st1 6#usize (by decide) 6 rfl 0 1 (by omega) (fun _ => 6) 6#u64 pad_first_bits
  have h16 : S2.val[16]'(by simp) = S2.val[16]! := by rw [getElem!_pos S2.val 16 (by simp)]
  have hS3L : toL (S2.set 16#usize (S2.val[16]'(by simp) ^^^ 9223372036854775808#u64)) =
      padded (onion.address.CHECKSUM_PREFIX.val ++ identity.val ++ [3#u8]) := by
    rw [h16, lane_xorG S2 16#usize (by decide) 16 rfl 7 1 (by omega) (fun _ => 0x80) _ pad_last_bits,
      hS2L, hL, ← hin]
    simp only [padded, xorByte_xorG]
  rw [hS3L]
  generalize keccakPL 24 (padded (onion.address.CHECKSUM_PREFIX.val ++ identity.val ++ [3#u8])) = A
  simp only [core.slice.Slice.first, core.option.OptionShared0T.copied, bind_tc_eq, bind_ok,
    Array.to_slice, Slice.from_val]
  have hhead : core.option.Option.unwrap_or (ofL A).val.head? 0#u64 = (ofL A).val[0]! := by
    have hl : (ofL A).val.length = 25 := (ofL A).property
    match h : (ofL A).val, hl with
    | x :: _, _ => simp [core.option.Option.unwrap_or]
  rw [hhead]
  step with Array.index_usize_spec as ⟨first, hfirst⟩
  step with Array.index_usize_spec as ⟨second, hsecond⟩
  simp only [WP.spec_ok, Array.make, List.map_cons, List.map_nil]
  have e0 := byteU_spec (ofL A) 0 (by omega)
  have e1 := byteU_spec (ofL A) 1 (by omega)
  rw [toL_ofL] at e0 e1
  rw [← e0, ← e1, hfirst, hsecond]
  simp only [byteU]
  have hb : (core.num.U64.to_le_bytes (ofL A).val[0]!).val.length = 8 :=
    (core.num.U64.to_le_bytes _).property
  simp only [Array.from_val, Nat.zero_div, Nat.zero_mod, show (1 : Nat) / 8 = 0 from rfl,
    show (1 : Nat) % 8 = 1 from rfl, List.map_cons, List.map_nil]
  have hl25 : (ofL A).val.length = 25 := (ofL A).property
  have hb' : (core.num.U64.to_le_bytes (ofL A).val[0]).val.length = 8 :=
    (core.num.U64.to_le_bytes _).property
  rw [getElem!_pos (ofL A).val 0 (by rw [hl25]; omega),
    getElem!_pos (core.num.U64.to_le_bytes _).val 0 (by rw [hb']; omega),
    getElem!_pos (core.num.U64.to_le_bytes _).val 1 (by rw [hb']; omega)]

/-! ## The specification's hash on the same block -/

theorem squeeze_two (S : Lanes) (n : Nat) :
    (squeeze 136 (n + 2) (S, 0)).take 2 = [getByte S 0, getByte S 1] := by
  simp [squeeze]

/-- rend-spec's `CHECKSUM` is the two first bytes of one Keccak-f[1600] on the padded block. -/
theorem sha3_checksum (pk : List Nat) (hl : pk.length = 32) :
    checksum pk = [(getByte (keccakPL 24 (xorByte (xorByte (xorG Z 0 48
        (lg ((ascii ".onion checksum" ++ pk ++ [VERSION]).map UInt8.ofNat))) 48 6) 135 0x80)) 0).toNat,
      (getByte (keccakPL 24 (xorByte (xorByte (xorG Z 0 48
        (lg ((ascii ".onion checksum" ++ pk ++ [VERSION]).map UInt8.ofNat))) 48 6) 135 0x80)) 1).toNat] := by
  have hasc : (ascii ".onion checksum").length = 15 := by decide
  have hM : ((ascii ".onion checksum" ++ pk ++ [VERSION]).map UInt8.ofNat).length = 48 := by
    simp [hasc, hl]
  unfold checksum Spec.OnionAddress.sha3_256
  rw [sha3_256_hash]
  simp only [List.toList_toArray]
  unfold Keccak.SpongeBytes.hash
  rw [absorb_lt 136 _ Z 0 (by rw [hM]; omega), hM]
  simp only [pad, Nat.zero_add, show 136 - 1 = 135 from rfl]
  rw [← List.map_take, show 32 = 30 + 2 from rfl, squeeze_two]
  rfl

theorem b8_toNat (x : Std.U8) : (b8 x).toNat = x.val := by
  simp [b8]

theorem b8_eq (x : Std.U8) : b8 x = UInt8.ofNat x.val := by
  apply UInt8.toNat_inj.mp
  rw [b8_toNat, UInt8.toNat_ofNat']
  have := x.hBounds
  simp [UScalarTy.numBits] at this
  omega

theorem inBytes_eq (identity : Array Std.U8 32#usize) :
    inBytes (onion.address.CHECKSUM_PREFIX.val ++ identity.val ++ [3#u8]) =
      (ascii ".onion checksum" ++ nats identity.val ++ [VERSION]).map UInt8.ofNat := by
  have ha : ascii ".onion checksum" = nats onion.address.CHECKSUM_PREFIX.val := by
    rw [prefix_val]; decide
  rw [ha]
  simp only [inBytes, nats, List.map_append, List.map_map]
  congr 1
  · congr 1 <;> exact List.map_congr_left (fun x _ => b8_eq x)

/-- `OnionAddress::checksum` is rend-spec-v3's `CHECKSUM` (section 6): the first two bytes of
`SHA3_256(".onion checksum" | PUBKEY | VERSION)`. The Rust reaches keccak-kmac's own
`SHA3_256_RATE` and `keccak_f1600`, which that package proves FIPS 202's. -/
theorem checksum_spec
    (identity : Array Std.U8 32#usize) :
    onion.address.OnionAddress.checksum identity ⦃ c =>
      nats c.val = checksum (nats identity.val) ⦄ := by
  apply WP.spec_mono (checksum_code_spec identity)
  intro c hc
  have hn : nats c.val = (c.val.map b8).map UInt8.toNat := by
    simp only [nats, List.map_map]
    exact List.map_congr_left (fun x _ => (b8_toNat x).symm)
  rw [hn, hc, sha3_checksum _ (by simp [nats]), ← inBytes_eq]
  rfl

/-- `OnionAddress::parse` is rend-spec-v3's address decoding (section 6), with the refusals in
the order the Rust checks them. -/
theorem parse_spec
    (host : Slice Std.U8) :
    onion.address.OnionAddress.parse host ⦃ r =>
      match r with
      | .Ok a => Spec.OnionAddress.parse (nats host.val) = .ok (nats a.identity.val)
      | .Err e => Spec.OnionAddress.parse (nats host.val) = .error (refusalOf e) ⦄ :=
  parse_spec_of_checksum checksum_spec host
