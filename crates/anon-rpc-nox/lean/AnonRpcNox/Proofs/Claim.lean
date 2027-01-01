import AnonRpcNox.Proofs.Payload
open Aeneas Aeneas.Std Result ControlFlow

/-!
The claim batch the Nox relayer returns: a version octet 1, the item count as a big-endian
`u16`, then each item as a flags octet, the id text length as a big-endian `u16`, the id text
`reply-0-` and the 16-octet delivery id in lowercase hex, the data length as a big-endian `u32`,
and the data.
-/

namespace AnonRpcNox.Claim
open anon_rpc_nox

theorem ids_max : claim.IDS_MAX = 128#usize := by unfold claim.IDS_MAX; rfl
theorem id_text_max : claim.ID_TEXT_MAX = 64#usize := by unfold claim.ID_TEXT_MAX; rfl
theorem batch_version : claim.BATCH_VERSION = 1#u8 := by unfold claim.BATCH_VERSION; rfl
theorem reclaimed_val : claim.RECLAIMED = 1#u8 := by unfold claim.RECLAIMED; rfl
theorem body_len : sphinx.BODY_LEN ⦃ n => n.val = 32296 ⦄ := by
  unfold sphinx.BODY_LEN sphinx.HEADER_LEN primitives.KEY_LEN sphinx.ROUTING_LEN sphinx.MAC_LEN
    sphinx.NONCE_LEN sphinx.PACKET_LEN
  step*

/-- `rest` is what is left of `s` after some octets at its front. -/
def Suffix (rest s : List Std.U8) : Prop := ∃ k, rest = s.drop k

theorem suffix_refl (s : List Std.U8) : Suffix s s := ⟨0, by simp⟩

theorem suffix_trans {a b c : List Std.U8} (h1 : Suffix a b) (h2 : Suffix b c) : Suffix a c := by
  obtain ⟨k1, rfl⟩ := h1
  obtain ⟨k2, rfl⟩ := h2
  exact ⟨k2 + k1, by simp [List.drop_drop]⟩

theorem split_first_spec (s : Slice Std.U8) :
    core.slice.Slice.split_first s ⦃ o => ∀ x r, o = some (x, r) → s.val = x :: r.val ⦄ := by
  unfold core.slice.Slice.split_first
  split <;> simp_all

theorem get_to_total (s : Slice Std.U8) (k : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s
      { «end» := k } ⦃ _ => True ⦄ := by
  rw [Basic.get_to]; simp

theorem get_from_suffix (s : Slice Std.U8) (k : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s
      { start := k } ⦃ o => ∀ x, o = some x → x.val = s.val.drop k.val ⦄ := by
  rw [Basic.get_from]; split <;> simp_all [Slice.drop]

theorem and_then_total {T U F : Type} (inst : core.ops.function.FnOnce F T (Option U))
    (o : Option T) (f : F) (h : ∀ x, ∃ y, inst.call_once f x = ok y) :
    core.option.Option.and_then inst o f ⦃ _ => True ⦄ := by
  cases o with
  | none => simp [core.option.Option.and_then]
  | some x =>
    obtain ⟨y, hy⟩ := h x
    simp [core.option.Option.and_then, hy]

theorem ok_or_spec {T E : Type} (o : Option T) (e : E) :
    core.option.Option.ok_or o e ⦃ r => ∀ x, r = .Ok x → o = some x ⦄ := by
  cases o <;> simp [core.option.Option.ok_or]

theorem unwrap_default_spec (o : Option (Slice Std.U8)) :
    core.option.Option.unwrap_or_default (Shared0Slice.Insts.CoreDefaultDefault Std.U8) o
      ⦃ s => o = some s ∨ s.val = [] ⦄ := by
  cases o <;> simp [core.option.Option.unwrap_or_default,
    Shared0Slice.Insts.CoreDefaultDefault, Shared0Slice.Insts.CoreDefaultDefault.default]

theorem from_u16_spec (x : Std.U16) :
    lift (core.convert.num.FromUsizeU16.from x) ⦃ y => y.val = x.val ⦄ := by
  simp [lift, core.convert.num.FromUsizeU16.from_val_eq]

theorem count_total (o : Option (Slice Std.U8)) :
    core.option.Option.and_then
      claim.read_batch.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU8OptionArrayU82 o ()
      ⦃ _ => True ⦄ := by
  apply and_then_total
  intro x
  simp only [claim.read_batch.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU8OptionArrayU82,
    claim.read_batch.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU8OptionArrayU82.call_once,
    core.array.TryFromArrayCopySlice.try_from]
  split <;> simp [core.result.Result.ok]

attribute [local step] count_total split_first_spec get_to_total get_from_suffix ok_or_spec
  unwrap_default_spec from_u16_spec

/-- A batch the reader accepts announces at most `IDS_MAX` items, and its rest is the body after
the header. -/
theorem read_batch_spec (body : Slice Std.U8) :
    claim.read_batch body ⦃ r => ∀ b, r = .Ok b → b.left.val ≤ 128 ∧ Suffix b.rest.val body.val ⦄ := by
  unfold claim.read_batch
  step*
  obtain ⟨version, rest⟩ := p
  step*
  intro b hb
  simp only [core.result.Result.Ok.injEq] at hb
  subst hb
  have hbody : body.val = version :: rest.val := by
    cases r with
    | Ok x => simp_all
    | Err e => simp_all
  refine ⟨?_, ?_⟩
  · simp only [ids_max, gt_iff_lt] at *; scalar_tac
  · rcases s_post with h | h
    · exact ⟨3, by rw [o3_post s h, hbody]; simp⟩
    · exact ⟨body.val.length, by simp [h]⟩

/-! The id text: `reply-0-` and the delivery id in lowercase hex, high nibble first. -/

/-- The lowercase hex digit of a nibble. -/
def digit (n : Nat) : Std.U8 := if n < 10 then ⟨BitVec.ofNat 8 (48 + n)⟩ else ⟨BitVec.ofNat 8 (87 + n)⟩

def hexOf (id : List Std.U8) : List Std.U8 :=
  id.flatMap fun b => [digit (b.val / 16), digit (b.val % 16)]

def nib (n : Nat) : Std.U8 := ⟨BitVec.ofNat 8 n⟩

theorem nib_val (n : Nat) (h : n < 256) : (nib n).val = n := by
  simp [nib, UScalar.val]; omega

theorem digit_val (n : Nat) (h : n < 16) :
    (digit n).val = if n < 10 then 48 + n else 87 + n := by
  unfold digit; split <;> simp [UScalar.val] <;> omega

theorem nibble_digit_spec (n : Nat) (h : n < 16) :
    claim.nibble (digit n) ⦃ o => o = some (nib n) ⦄ := by
  have hv := digit_val n h
  unfold claim.nibble
  repeat' split
  all_goals (try step*)
  all_goals first
    | (simp only [Option.some.injEq]; rw [UScalar.eq_equiv, nib_val n (by omega)];
       split at hv <;> scalar_tac)
    | (split at hv <;> scalar_tac)
    | skip
  all_goals done

theorem nibble_total (d : Std.U8) : claim.nibble d ⦃ _ => True ⦄ := by
  unfold claim.nibble
  repeat' split
  all_goals step*

theorem nibble_spec (d : Std.U8) :
    claim.nibble d ⦃ r => ∀ n, n < 16 → d = digit n → r = some (nib n) ⦄ := by
  obtain ⟨y, hy, -⟩ := Bincode.exists_of_spec (nibble_total d)
  rw [hy]
  simp only [WP.spec_ok]
  intro n hn hd
  subst hd
  obtain ⟨y', hy', hp⟩ := Bincode.exists_of_spec (nibble_digit_spec n hn)
  rw [hy'] at hy
  have e : y' = y := by simpa using hy
  subst e
  exact hp

theorem high_spec {N : Std.Usize} (o : Option Std.U8) :
    core.option.Option.and_then
      (claim.decode_hex.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U8OptionU8 N) o ()
      ⦃ r => ∀ n, n < 16 → o = some (digit n) → r = some (nib n) ⦄ := by
  cases o with
  | none => simp [core.option.Option.and_then]
  | some d =>
    simp only [core.option.Option.and_then,
      claim.decode_hex.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U8OptionU8,
      claim.decode_hex.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U8OptionU8.call_once]
    exact WP.spec_mono (nibble_spec d) fun r hr n hn hd => hr n hn (by simpa using hd)

theorem low_spec {N : Std.Usize} (o : Option Std.U8) :
    core.option.Option.and_then
      (claim.decode_hex.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0U8OptionU8 N) o ()
      ⦃ r => ∀ n, n < 16 → o = some (digit n) → r = some (nib n) ⦄ := by
  cases o with
  | none => simp [core.option.Option.and_then]
  | some d =>
    simp only [core.option.Option.and_then,
      claim.decode_hex.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0U8OptionU8,
      claim.decode_hex.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0U8OptionU8.call_once]
    exact WP.spec_mono (nibble_spec d) fun r hr n hn hd => hr n hn (by simpa using hd)

theorem hexOf_length (id : List Std.U8) : (hexOf id).length = 2 * id.length := by
  induction id with
  | nil => simp [hexOf]
  | cons b t ih => simp only [hexOf, List.flatMap_cons, List.length_append] at *; simp [ih]; omega

theorem hexOf_get (id : List Std.U8) (j : Nat) (hj : j < id.length) :
    (hexOf id)[2 * j]? = some (digit (id[j].val / 16)) ∧
      (hexOf id)[2 * j + 1]? = some (digit (id[j].val % 16)) := by
  induction id generalizing j with
  | nil => simp at hj
  | cons b t ih =>
    rcases j with _ | j
    · simp [hexOf]
    · have := ih j (by simpa using hj)
      simp only [hexOf, List.flatMap_cons] at this ⊢
      have e1 : 2 * (j + 1) = 2 * j + 2 := by omega
      rw [e1]
      simp only [List.getElem?_append_right (show [digit (b.val / 16), digit (b.val % 16)].length ≤ 2 * j + 2 by simp),
        List.getElem?_append_right (show [digit (b.val / 16), digit (b.val % 16)].length ≤ 2 * j + 2 + 1 by simp)]
      simpa using this

theorem get_usize_spec (s : Slice Std.U8) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) s i
      ⦃ o => o = s.val[i.val]? ⦄ := by
  rw [Basic.get_usize]; split <;> simp_all [Slice.length]

theorem combine (b hi lo : Std.U8) (hh : hi.val = b.val / 16) (hl : lo.val = b.val % 16) :
    (hi.val <<< 4) % 256 ||| lo.val = b.val := by
  have hb := b.hBounds
  have h1 : hi.val <<< 4 = hi.val * 16 := by simp [Nat.shiftLeft_eq]
  rw [h1, Nat.mod_eq_of_lt (by scalar_tac), ← Nat.mul_comm 16, Nat.mul_comm]
  rw [show hi.val * 16 = hi.val <<< 4 by simp [Nat.shiftLeft_eq],
    ← Nat.shiftLeft_add_eq_or_of_lt (by scalar_tac), Nat.shiftLeft_eq]
  omega

theorem set_opt_some {α : Type} (l : List α) (i : Nat) (x : α) : l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp
  | cons h t ih => rcases i with _ | i <;> simp [List.set_opt, ih]

attribute [local step] get_usize_spec high_spec low_spec

theorem decode_loop_spec {N : Std.Usize} (hex : Slice Std.U8) (id : Std.Array Std.U8 N)
    (hhex : hex.val = hexOf id.val) (out : Std.Array Std.U8 N) («at» : Std.Usize)
    (hat : «at».val ≤ N.val) (hpre : ∀ j, j < «at».val → out.val[j]? = id.val[j]?) :
    claim.decode_hex_loop hex out true «at» ⦃ r => r.1 = id ∧ r.2 = true ⦄ := by
  have hidl : id.val.length = N.val := id.property
  have hlen : hex.length = 2 * N.val := by
    have := hexOf_length id.val; simp only [Slice.length, hhex]; omega
  unfold claim.decode_hex_loop
  apply loop.spec_decr_nat (fun x : Std.Array Std.U8 N × Bool × Std.Usize => N.val - x.2.2.val)
    (fun x => x.2.1 = true ∧ x.2.2.val ≤ N.val ∧ ∀ j, j < x.2.2.val → x.1.val[j]? = id.val[j]?)
  · rintro ⟨out, valid, at'⟩ ⟨hv, ha, hp⟩
    simp only at hv ha hp
    subst hv
    dsimp only
    unfold claim.decode_hex_loop.body
    split
    · rename_i hlt
      have hlt' : at'.val < N.val := by scalar_tac
      have hj : at'.val < id.val.length := by rw [hidl]; exact hlt'
      obtain ⟨g1, g2⟩ := hexOf_get id.val at'.val hj
      have hb := ((id.val)[at'.val]'hj).hBounds
      step
      step
      have ho : o = some (digit ((id.val)[at'.val].val / 16)) := by rw [o_post, hhex, i_post]; exact g1
      step
      have hh := high_post _ (by scalar_tac) ho
      subst hh
      step
      step
      have ho1 : o1 = some (digit ((id.val)[at'.val].val % 16)) := by
        rw [o1_post, hhex, i1_post, i_post]; exact g2
      step
      have hl := low_post _ (by omega) ho1
      subst hl
      step
      subst to_slice_mut_back_post
      have hsl : at'.val < s.val.length := by rw [s_post]; have := out.property; scalar_tac
      simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice,
        core.slice.index.Usize.get_mut, bind_ok, Slice.getElem?_Usize_eq,
        List.getElem?_eq_getElem hsl]
      step
      step
      have hx : x = (id.val)[at'.val]'hj := by
        rw [UScalar.eq_equiv, x_post, UScalar.val_or, r_post]
        have hb' : ((id.val)[at'.val]'hj).val < 256 := by scalar_tac
        rw [show U8.size = 256 by simp [U8.size, UScalar.size, U8.numBits]]
        exact combine ((id.val)[at'.val]'hj) _ _ (nib_val _ (by omega)) (nib_val _ (by omega))
      subst hx
      step
      have hl2 : (s.set_opt at' (some ((id.val)[at'.val]'hj))).val.length = N.val := by
        simp [Slice.set_opt_val_eq, List.length_set_opt, s_post, out.property]
      refine ⟨by omega, ?_, by omega⟩
      intro j hj2
      have hol : out.val.length = N.val := out.property
      rw [Std.Array.from_slice_val _ _ hl2, Slice.set_opt_val_eq, set_opt_some, s_post,
        List.getElem?_set]
      split
      · rename_i he; subst he; rw [List.getElem?_eq_getElem hj]; simp [hol, hlt']
      · rename_i hne; exact hp j (by omega)
    · simp only [WP.spec_ok, and_true]
      have hN : at'.val = N.val := by scalar_tac
      have hol : out.val.length = N.val := out.property
      apply Std.Array.ext
      apply List.ext_getElem?
      intro j
      by_cases hj : j < N.val
      · exact hp j (by omega)
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · exact ⟨rfl, hat, hpre⟩

theorem decode_hex_spec (hex : Slice Std.U8) (id : Std.Array Std.U8 16#usize)
    (hhex : hex.val = hexOf id.val) :
    claim.decode_hex 16#usize hex ⦃ o => o = some id ⦄ := by
  have hidl : id.val.length = 16 := id.property
  have hlen : hex.length = 32 := by
    have := hexOf_length id.val; simp only [Slice.length, hhex]; omega
  unfold claim.decode_hex
  dsimp only
  step
  split
  · rename_i hne
    exfalso
    simp only [bne_iff_ne, ne_eq] at hne
    apply hne
    rw [UScalar.eq_equiv, Slice.len_val]; scalar_tac
  apply WP.spec_bind (decode_loop_spec hex id hhex _ 0#usize (by simp) (by simp))
  rintro ⟨o, v⟩ ⟨h1, h2⟩
  simp only at h1 h2
  subst h1 h2
  simp [core.bool.Bool.then_some]

def IsLow (d : Std.U8) : Prop := (48 ≤ d.val ∧ d.val ≤ 57) ∨ (97 ≤ d.val ∧ d.val ≤ 102)

theorem lower_loop_spec (hex : Slice Std.U8) (lower : Bool) («at» : Std.Usize)
    (hat : «at».val ≤ hex.length) :
    claim.lower_hex_loop hex lower «at» ⦃ b =>
      (lower = true ∧ ∀ d ∈ hex.val.drop «at».val, IsLow d) → b = true ⦄ := by
  unfold claim.lower_hex_loop
  apply loop.spec_decr_nat (fun x : Bool × Std.Usize => hex.length - x.2.val)
    (fun x => x.2.val ≤ hex.length ∧
      ((lower = true ∧ ∀ d ∈ hex.val.drop «at».val, IsLow d) →
        x.1 = true ∧ ∀ d ∈ hex.val.drop x.2.val, IsLow d))
  · rintro ⟨low, a⟩ ⟨ha, hi⟩
    simp only at ha hi
    dsimp only
    unfold claim.lower_hex_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : a.val < hex.val.length := by scalar_tac
      step
      rw [o_post, List.getElem?_eq_getElem hlt']
      simp only [bind_ok]
      have hd : hex.val.drop a.val = hex.val[a.val] :: hex.val.drop (a.val + 1) :=
        List.drop_eq_getElem_cons hlt'
      generalize hex.val[a.val] = d at hd
      repeat' split
      all_goals step*
      all_goals refine ⟨by scalar_tac, fun h1 h2 => ?_, by scalar_tac⟩
      all_goals obtain ⟨hl, hall⟩ := hi ⟨h1, h2⟩
      all_goals rw [hd] at hall
      all_goals simp only [List.mem_cons, forall_eq_or_imp] at hall
      all_goals obtain ⟨hdl, hrest⟩ := hall
      all_goals simp only [at1_post]
      all_goals first
        | (refine ⟨?_, hrest⟩; simp [hl]; done)
        | (exfalso; rcases hdl with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> scalar_tac)
    · simp only [WP.spec_ok]
      intro hpre
      obtain ⟨hl, -⟩ := hi hpre
      exact hl
  · exact ⟨hat, id⟩

theorem starts_prefix (p t : List Std.U8) :
    listStartsWith core.cmp.PartialEqU8 p (p ++ t) = ok true := by
  induction p with
  | nil => simp [listStartsWith]
  | cons a p ih => simp [listStartsWith, ih]

theorem starts_total (p l : List Std.U8) : listStartsWith core.cmp.PartialEqU8 p l ⦃ _ => True ⦄ := by
  induction p generalizing l with
  | nil => simp [listStartsWith]
  | cons a p ih =>
    cases l with
    | nil => simp [listStartsWith]
    | cons b l =>
      simp only [listStartsWith]
      step*

theorem reply_prefix_val : claim.REPLY_PREFIX.val =
    [114#u8, 101#u8, 112#u8, 108#u8, 121#u8, 45#u8, 48#u8, 45#u8] := by
  unfold claim.REPLY_PREFIX; rfl

theorem digit_low (n : Nat) (h : n < 16) : IsLow (digit n) := by
  have := digit_val n h
  unfold IsLow
  split at this <;> omega

theorem hexOf_low (id : List Std.U8) : ∀ d ∈ hexOf id, IsLow d := by
  intro d hd
  simp only [hexOf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hd
  obtain ⟨b, -, hb⟩ := hd
  have := b.hBounds
  have hb' : b.val < 256 := by scalar_tac
  rcases hb with rfl | rfl
  · exact digit_low _ (by omega)
  · exact digit_low _ (by omega)

/-- The id text of a delivery id parses back to the id. -/
theorem parse_reply_id_spec (text : Slice Std.U8) (id : Std.Array Std.U8 16#usize)
    (h : text.val = claim.REPLY_PREFIX.val ++ hexOf id.val) :
    claim.parse_reply_id text ⦃ o => o = some id ⦄ := by
  unfold claim.parse_reply_id
  simp only [core.slice.Slice.strip_prefix, Slice.Insts.CoreSliceSlicePattern.as_slice, bind_ok, h,
    starts_prefix, if_true]
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
  have hd : (claim.REPLY_PREFIX.val ++ hexOf id.val).drop claim.REPLY_PREFIX.val.length =
      hexOf id.val := by simp
  generalize hx : (Slice.from _ _ : Slice Std.U8) = x
  have hxv : x.val = hexOf id.val := by rw [← hx]; simp
  apply WP.spec_bind (lower_loop_spec x true 0#usize (by simp))
  intro b hb
  have hb' : b = true := hb ⟨rfl, by simpa [hxv] using hexOf_low id.val⟩
  subst hb'
  simp only [if_true]
  exact decode_hex_spec x id hxv

theorem decode_loop_total {N : Std.Usize} (hex : Slice Std.U8) (out : Std.Array Std.U8 N)
    (valid : Bool) («at» : Std.Usize) (hlen : hex.length = 2 * N.val) (hat : «at».val ≤ N.val) :
    claim.decode_hex_loop hex out valid «at» ⦃ _ => True ⦄ := by
  unfold claim.decode_hex_loop
  apply loop.spec_decr_nat (fun x : Std.Array Std.U8 N × Bool × Std.Usize => N.val - x.2.2.val)
    (fun x => x.2.2.val ≤ N.val)
  · rintro ⟨out, valid, a⟩ ha
    simp only at ha
    dsimp only
    unfold claim.decode_hex_loop.body
    split
    · rename_i hlt
      have hlt' : a.val < N.val := by scalar_tac
      have hb : hex.length ≤ Std.Usize.max := by scalar_tac
      step
      step
      step
      step
      step
      step
      step
      simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice,
        core.slice.index.Usize.get_mut, bind_ok]
      split <;> (try split) <;> (try dsimp only) <;> (try split) <;> step*
      all_goals (cases s[a]? <;> step*)
    · simp
  · exact hat

theorem strip_total (text : Slice Std.U8) :
    core.slice.Slice.strip_prefix (Slice.Insts.CoreSliceSlicePattern Std.U8) core.cmp.PartialEqU8
      text claim.REPLY_PREFIX ⦃ _ => True ⦄ := by
  simp only [core.slice.Slice.strip_prefix, Slice.Insts.CoreSliceSlicePattern.as_slice, bind_ok]
  apply WP.spec_bind (starts_total _ _)
  intro b _
  split <;> simp

theorem decode_hex_total (hex : Slice Std.U8) : claim.decode_hex 16#usize hex ⦃ _ => True ⦄ := by
  unfold claim.decode_hex
  dsimp only
  step
  split
  · simp
  · rename_i heq
    have hl : hex.length = 2 * (16#usize : Std.Usize).val := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq
      have := Slice.len_val hex
      rw [UScalar.eq_equiv] at heq
      scalar_tac
    apply WP.spec_bind (decode_loop_total hex _ true 0#usize hl (by simp))
    rintro ⟨_, _⟩ _
    simp [core.bool.Bool.then_some]

theorem parse_total (text : Slice Std.U8) : claim.parse_reply_id text ⦃ _ => True ⦄ := by
  unfold claim.parse_reply_id
  apply WP.spec_bind (strip_total text)
  intro o _
  cases o with
  | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  | some x =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
    apply WP.spec_bind (lower_loop_spec x true 0#usize (by simp))
    intro b _
    split
    · exact decode_hex_total x
    · simp

theorem take_spec (b : claim.Batch) (len : Std.Usize) :
    claim.Batch.take b len ⦃ r b' => b'.left = b.left ∧ Suffix b'.rest.val b.rest.val ∧
      ∀ h, r = .Ok h → h.val = b.rest.val.take len.val ∧ b'.rest.val = b.rest.val.drop len.val ⦄ := by
  unfold claim.Batch.take
  dsimp only
  split
  · simp [suffix_refl]
  · step
    refine ⟨⟨len.val, by simp [*]⟩, ?_⟩
    intro h hh
    simp only [core.result.Result.Ok.injEq] at hh
    subst hh
    simp [*]

theorem take_array_spec (N : Std.Usize) (b : claim.Batch) :
    claim.Batch.take_array N b ⦃ r b' => b'.left = b.left ∧ Suffix b'.rest.val b.rest.val ∧
      ∀ a, r = .Ok a → a.val = b.rest.val.take N.val ∧ b'.rest.val = b.rest.val.drop N.val ⦄ := by
  unfold claim.Batch.take_array
  apply WP.spec_bind (take_spec b N)
  rintro ⟨r, b'⟩ ⟨h1, h2, h3⟩
  cases r with
  | Err e =>
    simp [h1, h2, Basic.branch_err, Basic.residual_err]
  | Ok h =>
    obtain ⟨e1, e2⟩ := h3 h rfl
    by_cases hl : h.length = N.val
    · simp [hl, core.array.TryFromArrayCopySlice.try_from, core.result.Result.map_err, h1, h2, e2]
      exact ⟨⟨N.val, rfl⟩, e1⟩
    · simp [hl, core.array.TryFromArrayCopySlice.try_from, core.result.Result.map_err, h1, h2,
        claim.Batch.take_array.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorBatchError,
        claim.Batch.take_array.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorBatchError.call_once]

theorem is_some_and_total {T F : Type} (inst : core.ops.function.FnOnce F T Bool) (o : Option T)
    (f : F) (h : ∀ x, ∃ b, inst.call_once f x = ok b) :
    core.option.Option.is_some_and inst o f ⦃ _ => True ⦄ := by
  cases o with
  | none => simp [core.option.Option.is_some_and]
  | some x =>
    obtain ⟨b, hb⟩ := h x
    simp [core.option.Option.is_some_and, hb]

theorem flags_total (o : Option Std.U8) :
    core.option.Option.is_some_and
      claim.Batch.next_item.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool o () ⦃ _ => True ⦄ :=
  is_some_and_total _ _ _ fun x => ⟨_, by
    simp [claim.Batch.next_item.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool,
      claim.Batch.next_item.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool.call_once,
      lift, Shared0U8.Insts.CoreOpsBitBitAndU8U8.bitand]; rfl⟩

theorem reclaimed_total (o : Option Std.U8) :
    core.option.Option.is_some_and
      claim.Batch.next_item.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool o ()
      ⦃ _ => True ⦄ :=
  is_some_and_total _ _ _ fun x => ⟨_, by
    simp [claim.Batch.next_item.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool,
      claim.Batch.next_item.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool.call_once,
      Shared0U8.Insts.CoreOpsBitBitAndU8U8.bitand]; rfl⟩

theorem data_len_total (r : core.result.Result Std.Usize core.num.error.TryFromIntError) :
    core.result.Result.map_err
      claim.Batch.next_item.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorBatchError r ()
      ⦃ _ => True ⦄ :=
  Payload.map_err_total _ _ _ fun _ => ⟨_, rfl⟩

theorem first_spec (s : Slice Std.U8) : core.slice.Slice.first s ⦃ o => o = s.val.head? ⦄ := by
  simp [core.slice.Slice.first]

macro "suffix_chain" : tactic => `(tactic| (repeat' (first | exact suffix_refl _ | assumption |
  (apply suffix_trans; assumption))))

attribute [local step] take_spec take_array_spec parse_total flags_total reclaimed_total
  data_len_total body_len Payload.try_from_u32_spec first_spec ok_or_spec from_u16_spec
  Payload.option_branch_total

/-- Each call takes one item off the count and moves the rest forward within the body; it ends
only when the count is zero. -/
theorem next_item_spec (b : claim.Batch) :
    claim.Batch.next_item b ⦃ r b' => Suffix b'.rest.val b.rest.val ∧
      (∀ it, r = .Ok (some it) → b'.left.val + 1 = b.left.val) ∧
      (r = .Ok none → b.left.val = 0) ⦄ := by
  unfold claim.Batch.next_item
  step*
  all_goals refine ⟨by suffix_chain, ?_, ?_⟩
  all_goals (try simp)
  all_goals (try intro _ _)
  all_goals (simp_all; try scalar_tac)

/-- Reading `left` items from a batch, stopping at the end or the first error. -/
def collect : Nat → claim.Batch → Result (List claim.Item)
  | 0, _ => ok []
  | n + 1, b => do
    let (r, b') ← claim.Batch.next_item b
    match r with
    | .Ok (some it) => do
      let l ← collect n b'
      ok (it :: l)
    | _ => ok []

theorem collect_spec (n : Nat) (b : claim.Batch) : collect n b ⦃ l => l.length ≤ b.left.val ⦄ := by
  induction n generalizing b with
  | zero => simp [collect]
  | succ n ih =>
    simp only [collect]
    apply WP.spec_bind (next_item_spec b)
    rintro ⟨r, b'⟩ ⟨-, hl, -⟩
    rcases r with (_ | it) | e
    · simp
    · apply WP.spec_bind (ih b')
      intro l hl'
      have := hl it rfl
      simp only [WP.spec_ok, List.length_cons]
      omega
    · simp

/-- However many times the reader is asked, a batch yields at most `IDS_MAX` items. -/
theorem batch_items_bounded (body : Slice Std.U8) (n : Nat) :
    (do
      let r ← claim.read_batch body
      match r with
      | .Ok b => collect n b
      | .Err _ => ok []) ⦃ l => l.length ≤ claim.IDS_MAX.val ⦄ := by
  apply WP.spec_bind (read_batch_spec body)
  intro r hr
  rw [ids_max]
  cases r with
  | Ok b =>
    obtain ⟨h1, -⟩ := hr b rfl
    exact WP.spec_mono (collect_spec n b) fun l hl => by simp; omega
  | Err e => simp

/-! The batch layout, and reading it back. -/

/-- The big-endian octets of a scalar. -/
def be {ty : UScalarTy} (x : UScalar ty) : List Std.U8 := x.bv.toBEBytes.map UScalar.mk

theorem from_be_u16 (a : Std.Array Std.U8 2#usize) (v : Std.U16) (h : a.val = be v) :
    core.num.U16.from_be_bytes a = v := by
  rw [UScalar.eq_equiv_bv_eq]
  simp only [core.num.U16.from_be_bytes, BitVec.fromBEBytes]
  rw [BitVec.cast_cast]
  exact Bincode.cast_from_le (by simp) _ _ (by
    rw [h]; simp [be, BitVec.toBEBytes, List.map_reverse, Function.comp_def, U8.bv]) (by simp)

theorem from_be_u32 (a : Std.Array Std.U8 4#usize) (v : Std.U32) (h : a.val = be v) :
    core.num.U32.from_be_bytes a = v := by
  rw [UScalar.eq_equiv_bv_eq]
  simp only [core.num.U32.from_be_bytes, BitVec.fromBEBytes]
  rw [BitVec.cast_cast]
  exact Bincode.cast_from_le (by simp) _ _ (by
    rw [h]; simp [be, BitVec.toBEBytes, List.map_reverse, Function.comp_def, U8.bv]) (by simp)

theorem be_len_u16 (x : Std.U16) : (be x).length = 2 := by simp [be]
theorem be_len_u32 (x : Std.U32) : (be x).length = 4 := by simp [be]

theorem take_ok (b : claim.Batch) (len : Std.Usize) (h : len.val ≤ b.rest.val.length) :
    ∃ hd b', claim.Batch.take b len = ok (.Ok hd, b') ∧ hd.val = b.rest.val.take len.val ∧
      b'.rest.val = b.rest.val.drop len.val ∧ b'.left = b.left := by
  unfold claim.Batch.take
  have hn : ¬ len > Slice.len b.rest := by have := Slice.len_val b.rest; scalar_tac
  simp only [hn, if_false]
  obtain ⟨⟨s0, s1⟩, e, h1, h2, h3, h4⟩ :=
    Bincode.exists_of_spec (core.slice.Slice.split_at.spec b.rest len (by scalar_tac))
  rw [e]
  exact ⟨s0, { b with rest := s1 }, by simp, h3, h4, rfl⟩

theorem take_array_ok (N : Std.Usize) (b : claim.Batch) (h : N.val ≤ b.rest.val.length) :
    ∃ a b', claim.Batch.take_array N b = ok (.Ok a, b') ∧ a.val = b.rest.val.take N.val ∧
      b'.rest.val = b.rest.val.drop N.val ∧ b'.left = b.left := by
  obtain ⟨hd, b', e, h1, h2, h3⟩ := take_ok b N h
  have hl : hd.length = N.val := by
    have : hd.length = hd.val.length := rfl
    rw [this, h1, List.length_take]; omega
  unfold claim.Batch.take_array
  rw [e]
  refine ⟨Std.Array.from hd.val (by simpa using hl), b', ?_, by simp [h1], h2, h3⟩
  simp [core.array.TryFromArrayCopySlice.try_from, hl, core.result.Result.map_err]

theorem sub_one (x : Std.U16) (h : 1 ≤ x.val) : ∃ y, x - 1#u16 = ok y ∧ y.val = x.val - 1 :=
  Bincode.exists_of_spec (by step*)

theorem flags_ok (r : Bool) :
    core.option.Option.is_some_and
      claim.Batch.next_item.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool
      (some (if r then 1#u8 else 0#u8)) () = ok false := by
  cases r <;> simp [core.option.Option.is_some_and,
    claim.Batch.next_item.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool,
    claim.Batch.next_item.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool.call_once,
    lift, Shared0U8.Insts.CoreOpsBitBitAndU8U8.bitand, reclaimed_val] <;> decide

theorem reclaimed_ok (r : Bool) :
    core.option.Option.is_some_and
      claim.Batch.next_item.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool
      (some (if r then 1#u8 else 0#u8)) () = ok r := by
  cases r <;> simp [core.option.Option.is_some_and,
    claim.Batch.next_item.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool,
    claim.Batch.next_item.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool.call_once,
    Shared0U8.Insts.CoreOpsBitBitAndU8U8.bitand, reclaimed_val] <;> decide

theorem flags_call (r : Bool) :
    claim.Batch.next_item.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool.call_once ()
      (if r then 1#u8 else 0#u8) = ok false := by
  have := flags_ok r
  simpa [core.option.Option.is_some_and] using this

theorem reclaimed_call (r : Bool) :
    claim.Batch.next_item.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool.call_once ()
      (if r then 1#u8 else 0#u8) = ok r := by
  have := reclaimed_ok r
  simpa [core.option.Option.is_some_and] using this

/-- The id text of a delivery id: `reply-0-` and 32 lowercase hex digits. -/
def idText (id : Std.Array Std.U8 16#usize) : List Std.U8 := claim.REPLY_PREFIX.val ++ hexOf id.val

theorem idText_length (id : Std.Array Std.U8 16#usize) : (idText id).length = 40 := by
  have : id.val.length = 16 := id.property
  simp [idText, reply_prefix_val, hexOf_length, this]

/-- One item: the flags octet (1 when reclaimed), the id text length, the id text, the data
length and the data. -/
def encItem (it : claim.Item) : List Std.U8 :=
  (if it.reclaimed then 1#u8 else 0#u8) :: (be (40#u16 : Std.U16) ++ (idText it.id ++
    (be (⟨BitVec.ofNat 32 it.data.val.length⟩ : Std.U32) ++ it.data.val)))

theorem next_item_eq (b : claim.Batch) (it : claim.Item) (t : List Std.U8)
    (h : b.rest.val = encItem it ++ t) (hl : 1 ≤ b.left.val)
    (hd : it.data.val.length ≤ 32296) :
    ∃ b', claim.Batch.next_item b = ok (.Ok (some it), b') ∧ b'.rest.val = t ∧
      b'.left.val + 1 = b.left.val := by
  obtain ⟨reclaimed, id, data⟩ := it
  simp only [encItem, List.cons_append, List.append_assoc] at h hd
  have h0 : ¬ b.left = 0#u16 := by intro e; rw [e] at hl; simp at hl
  obtain ⟨i, ei, hi⟩ := sub_one b.left hl
  obtain ⟨hd1, b1, e1, h11, h12, h13⟩ := take_ok { b with left := i } 1#usize (by simp [h])
  simp only [h] at h11 h12
  obtain ⟨a2, b2, e2, h21, h22, h23⟩ := take_array_ok 2#usize b1 (by simp [h12, be_len_u16])
  have ha2 : a2.val = be (40#u16 : Std.U16) := by
    rw [h21, h12]; simp [List.take_append_of_le_length, be_len_u16]
  have hb2 : b2.rest.val = idText id ++ (be (⟨BitVec.ofNat 32 data.val.length⟩ : Std.U32) ++
      (data.val ++ t)) := by
    rw [h22, h12]; simp [List.drop_append_of_le_length, be_len_u16]
  have f2 := from_be_u16 a2 _ ha2
  have hfrom : core.convert.num.FromUsizeU16.from 40#u16 = 40#usize := by
    rw [UScalar.eq_equiv, core.convert.num.FromUsizeU16.from_val_eq]; rfl
  obtain ⟨hd3, b3, e3, h31, h32, h33⟩ := take_ok b2 40#usize (by simp [hb2, idText_length])
  have hd3v : hd3.val = idText id := by
    rw [h31, hb2]; simp [List.take_append_of_le_length, idText_length]
  have hb3 : b3.rest.val = be (⟨BitVec.ofNat 32 data.val.length⟩ : Std.U32) ++ (data.val ++ t) := by
    rw [h32, hb2]; simp [List.drop_append_of_le_length, idText_length]
  obtain ⟨o, eo, ho⟩ := Bincode.exists_of_spec (parse_reply_id_spec hd3 id hd3v)
  subst ho
  obtain ⟨a4, b4, e4, h41, h42, h43⟩ := take_array_ok 4#usize b3 (by simp [hb3, be_len_u32])
  have ha4 : a4.val = be (⟨BitVec.ofNat 32 data.val.length⟩ : Std.U32) := by
    rw [h41, hb3]; simp [List.take_append_of_le_length, be_len_u32]
  have hb4 : b4.rest.val = data.val ++ t := by
    rw [h42, hb3]; simp [List.drop_append_of_le_length, be_len_u32]
  have f4 := from_be_u32 a4 _ ha4
  obtain ⟨r5, e5, h5⟩ := Bincode.exists_of_spec (Payload.try_from_u32_spec
    (⟨BitVec.ofNat 32 data.val.length⟩ : Std.U32))
  obtain ⟨k, rfl, hk⟩ := h5
  have hkv : k.val = data.val.length := by rw [hk]; simp [UScalar.val]; omega
  obtain ⟨n6, e6, h6⟩ := Bincode.exists_of_spec body_len
  have hk6 : ¬ n6.val < k.val := by omega
  obtain ⟨hd7, b7, e7, h71, h72, h73⟩ := take_ok b4 k (by simp [hb4, hkv])
  have hd7v : hd7 = data := by
    apply Slice.ext; rw [h71, hb4, hkv]; simp
  have hb7 : b7.rest.val = t := by rw [h72, hb4, hkv]; simp
  subst hd7v
  refine ⟨b7, ?_, hb7, ?_⟩
  · unfold claim.Batch.next_item
    simp [h0, ei, e1, core.slice.Slice.first, h11, flags_ok, e2, lift, f2, hfrom, id_text_max, e3,
      eo, core.option.Option.ok_or, e4, f4, e5, core.result.Result.map_err, e6, hk6, e7,
      reclaimed_ok, flags_call, reclaimed_call]
    done
  · rw [h73, h43, h33, h23, h13]; simp only; omega

/-- A batch: the version octet 1, the item count, and the items. -/
def encBatch (items : List claim.Item) : List Std.U8 :=
  1#u8 :: (be (⟨BitVec.ofNat 16 items.length⟩ : Std.U16) ++ items.flatMap encItem)

theorem read_batch_eq (body : Slice Std.U8) (c : Std.U16) (t : List Std.U8)
    (h : body.val = 1#u8 :: (be c ++ t)) (hc : c.val ≤ 128) :
    ∃ b, claim.read_batch body = ok (.Ok b) ∧ b.rest.val = t ∧ b.left = c := by
  have hbe : (be c).length = 2 := be_len_u16 c
  obtain ⟨o, eo, ho⟩ := Bincode.exists_of_spec (split_first_spec body)
  have hsf : ∃ rest : Slice Std.U8, rest.val = be c ++ t ∧ o = some (1#u8, rest) := by
    rcases o with _ | ⟨x, r⟩
    · exfalso
      unfold core.slice.Slice.split_first at eo
      split at eo
      · rename_i hv; rw [hv] at h; simp at h
      · simp at eo
    · have := ho x r rfl
      rw [h] at this
      simp only [List.cons.injEq] at this
      obtain ⟨rfl, hr⟩ := this
      exact ⟨r, hr.symm, rfl⟩
  obtain ⟨rest, hr, rfl⟩ := hsf
  have hrl : 2 ≤ rest.length := by
    have : rest.length = rest.val.length := rfl
    rw [this, hr]; simp [hbe]
  obtain ⟨a, ha⟩ : ∃ a : Std.Array Std.U8 2#usize, a.val = be c :=
    ⟨Std.Array.from (be c) (by simp [hbe]), by simp⟩
  have hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) rest
      { «end» := 2#usize } = ok (some (Slice.from (be c) (by have := rest.property; scalar_tac))) := by
    rw [Basic.get_to]
    have hrl' : (2#usize : Std.Usize).val ≤ rest.length := by simpa using hrl
    rw [dif_pos hrl']
    congr 2
    apply Slice.ext
    simp [hr, List.take_append_of_le_length, hbe]
  have hcount : core.option.Option.and_then
      claim.read_batch.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU8OptionArrayU82
      (some (Slice.from (be c) (by have := rest.property; scalar_tac))) () = ok (some a) := by
    simp [core.option.Option.and_then,
      claim.read_batch.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU8OptionArrayU82,
      claim.read_batch.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU8OptionArrayU82.call_once,
      core.array.TryFromArrayCopySlice.try_from, Slice.length, hbe, core.result.Result.ok]
    apply Std.Array.ext; simp [ha]
  have f := from_be_u16 a c ha
  have hn : ¬ core.convert.num.FromUsizeU16.from c > claim.IDS_MAX := by
    rw [ids_max]; intro hc'
    have : (128#usize : Std.Usize).val < (core.convert.num.FromUsizeU16.from c).val := hc'
    rw [core.convert.num.FromUsizeU16.from_val_eq] at this; simp at this; omega
  have htl : t.length ≤ Std.Usize.max := by
    have := rest.property; simp [hr] at this; scalar_tac
  refine ⟨{ rest := Slice.from t htl, left := c }, ?_, by simp, rfl⟩
  unfold claim.read_batch
  have hc2 : ¬ (128 : Nat) < c.val := by omega
  simp [eo, core.option.Option.ok_or, batch_version, hget, hcount, lift, f, hn, Basic.get_from,
    hrl, core.option.Option.unwrap_or_default, ids_max, hc2]
  apply Slice.ext; simp [Slice.drop, hr, hbe]

theorem next_item_end (b : claim.Batch) (h0 : b.left.val = 0) (hr : b.rest.val = []) :
    claim.Batch.next_item b = ok (.Ok none, b) := by
  have e : b.left = 0#u16 := by rw [UScalar.eq_equiv]; simpa using h0
  have hl : b.rest.length = 0 := by
    have : b.rest.length = b.rest.val.length := rfl
    rw [this, hr]; rfl
  unfold claim.Batch.next_item
  simp [e, core.slice.Slice.is_empty, hl]

theorem collect_eq (items : List claim.Item) (hd : ∀ it ∈ items, it.data.val.length ≤ 32296) :
    ∀ b : claim.Batch, b.rest.val = items.flatMap encItem → b.left.val = items.length →
      collect (items.length + 1) b = ok items := by
  induction items with
  | nil =>
    intro b hr hl
    simp only [List.flatMap_nil] at hr
    simp [collect, next_item_end b (by simpa using hl) hr]
  | cons it rest ih =>
    intro b hr hl
    simp only [List.flatMap_cons] at hr
    obtain ⟨b', e, hr', hl'⟩ := next_item_eq b it _ hr (by simp at hl; omega)
      (hd it (by simp))
    have := ih (fun x hx => hd x (by simp [hx])) b' hr' (by simp at hl; omega)
    show collect (rest.length + 1 + 1) b = ok (it :: rest)
    rw [collect, e]
    simp [this]

/-- Reading back a batch the relayer wrote gives its items, in order, and then the end. -/
theorem batch_roundtrip (body : Slice Std.U8) (items : List claim.Item)
    (h : body.val = encBatch items) (hn : items.length ≤ 128)
    (hd : ∀ it ∈ items, it.data.val.length ≤ 32296) :
    (do
      let r ← claim.read_batch body
      match r with
      | .Ok b => collect (items.length + 1) b
      | .Err _ => ok []) = ok items := by
  have hc : (⟨BitVec.ofNat 16 items.length⟩ : Std.U16).val = items.length := by
    simp [UScalar.val]; omega
  obtain ⟨b, e, hr, hl⟩ := read_batch_eq body _ _ h (by rw [hc]; exact hn)
  rw [e]
  simp only [bind_ok]
  exact collect_eq items hd b hr (by rw [hl, hc])

end AnonRpcNox.Claim
