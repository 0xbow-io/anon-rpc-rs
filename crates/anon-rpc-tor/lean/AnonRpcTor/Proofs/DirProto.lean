/-
A router status entry's `pr` item (`src/dir/protover.rs`, `src/dir/consensus.rs`) against
`Spec.Netdoc.protoRead`: `Protocols::parse` in Tor-compatible mode accepts exactly the lines
`protoRead` reads and refuses the others as it does, and an entry `router_status` returns holds
the text of a `pr` line that `protoRead` reads. Partial correctness (`OkSpec`), as for the rest of
the lexer.
-/
import AnonRpcTor.Proofs.DirWeight
import AnonRpcTor.Spec.DirProto
import AnonRpcTor.Proofs.DirVerify

open Aeneas Aeneas.Std Result
open anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.Dir

open AnonRpcTor.Spec.Netdoc AnonRpcTor.Proofs.Lexer AnonRpcTor.Proofs

set_option linter.unusedSimpArgs false

/-! ## Character classes -/

theorem in_class_digit (x : Std.U8) : dir.args.in_class x .Digit = ok (isDigit x.val) := by
  obtain ⟨n, h, rfl⟩ := u8_cases x
  interval_cases n <;> rfl

theorem in_class_alnumDash (x : Std.U8) :
    dir.args.in_class x .AlnumDash = ok (isAlnumDash x.val) := by
  obtain ⟨n, h, rfl⟩ := u8_cases x
  interval_cases n <;> rfl

/-- `run_end` over a class from 0 reaches the end exactly when every byte is in it. -/
theorem run_end_class (bytes : Slice Std.U8) (cls : dir.args.Class) (pred : Nat → Bool)
    (hcls : ∀ x, dir.args.in_class x cls = ok (pred x.val)) :
    dir.args.run_end bytes 0#usize cls true ⦃ e =>
      (e = Slice.len bytes ↔ ∀ b ∈ bytes.val, pred b.val = true) ⦄ := by
  unfold dir.args.run_end dir.args.run_end_loop
  apply loop.spec_decr_nat (fun (s : Std.Usize) => bytes.val.length - s.val)
    (fun s => s.val ≤ bytes.val.length ∧ ∀ j (hj : j < s.val), j < bytes.val.length →
      ∀ h : j < bytes.val.length, pred (bytes.val[j]'h).val = true)
  · intro index ⟨hle, hall⟩
    unfold dir.args.run_end_loop.body
    by_cases hi : index < Slice.len bytes
    · have hiv : index.val < bytes.val.length := by simpa using hi
      have hbi : dir.args.byte_in bytes index cls = ok (pred (bytes.val[index.val]'hiv).val) := by
        unfold dir.args.byte_in dir.args.byte_at
        simp only [slice_get_usize, bind_ok]
        rw [List.getElem?_eq_getElem hiv]
        simp only [bind_ok]
        exact hcls _
      simp only [hi, ite_true, hbi, bind_ok]
      by_cases ha : pred (bytes.val[index.val]'hiv).val = true
      · simp only [ha, ite_true]
        step as ⟨i1, hi1⟩
        refine ⟨by omega, fun j hj _ h => ?_, by omega⟩
        by_cases hj' : j < index.val
        · exact hall j hj' h h
        · have : j = index.val := by omega
          subst this; exact ha
      · simp only [ha, Bool.false_eq_true, ite_false, WP.spec_ok]
        constructor
        · intro e; rw [e] at hiv; simp at hiv
        · intro hb; exact (ha (hb _ (List.getElem_mem hiv))).elim
    · simp only [hi, ite_false, WP.spec_ok]
      have hfull : index.val = bytes.val.length := by
        have : ¬ index.val < bytes.val.length := by simpa using hi
        omega
      constructor
      · intro _ b hb
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
        exact hall j (by omega) hj hj
      · intro _
        exact UScalar.eq_of_val_eq (by simp [hfull])
  · exact ⟨by simp, fun j hj => by simp at hj⟩

theorem all_in_eq (text : Str) (cls : dir.args.Class) (pred : Nat → Bool)
    (hcls : ∀ x, dir.args.in_class x cls = ok (pred x.val)) :
    dir.args.all_in text cls = ok ((nats text.val).all pred) := by
  unfold dir.args.all_in
  rw [as_bytes_bind]
  obtain ⟨e, he, hev⟩ := spec_ok_exists (run_end_class text cls pred hcls)
  rw [he, bind_ok]
  simp only []
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_iff, hev, List.all_eq_true]
  simp [nats]

/-- `valid_name` is `validKeyword`. -/
theorem valid_name_eq (nm : Str) : dir.protover.valid_name nm = ok (validKeyword (nats nm.val)) := by
  unfold dir.protover.valid_name
  simp only [core.str.Str.len, bind_ok]
  have hlen : (Slice.len nm).val = (nats nm.val).length := by simp [nats, Slice.len_val, Slice.length]
  unfold validKeyword
  by_cases h1 : 1#usize ≤ Slice.len nm
  · have h1' : 1 ≤ (nats nm.val).length := by
      have : (1#usize).val ≤ (Slice.len nm).val := h1; rw [hlen] at this; simpa using this
    by_cases h2 : Slice.len nm ≤ 100#usize
    · have h2' : (nats nm.val).length ≤ 100 := by
        have : (Slice.len nm).val ≤ (100#usize).val := h2; rw [hlen] at this; simpa using this
      simp only [h1, h2, ite_true, bind_ok, all_in_eq nm _ _ in_class_alnumDash]
      simp only [nats, List.length_map] at h1' h2'
      simp [nats, h1', h2']
    · have h2' : ¬ (nats nm.val).length ≤ 100 := by
        intro h; apply h2; show (Slice.len nm).val ≤ (100#usize).val; rw [hlen]; simpa using h
      simp only [h1, h2, ite_true, ite_false, bind_ok]
      simp only [nats, List.length_map] at h2'
      simp [nats, h2']
  · have h1' : ¬ 1 ≤ (nats nm.val).length := by
      intro h; apply h1; show (1#usize).val ≤ (Slice.len nm).val; rw [hlen]; simpa using h
    simp only [h1, ite_false, bind_ok]
    simp only [nats, List.length_map] at h1'
    simp [nats, h1']

theorem str_eq_lit (nm : Str) (s : Str) :
    Str.Insts.CoreCmpPartialEqStr.eq nm s = ok (decide (nats nm.val = nats s.val)) := by
  unfold Str.Insts.CoreCmpPartialEqStr.eq
  congr 2
  exact propext ⟨fun h => by rw [h], nats_inj.mp⟩

/-! ## Keywords -/

theorem lit_Link : nats (toStr "Link").val = ascii "Link" := by decide +kernel
theorem lit_LinkAuth : nats (toStr "LinkAuth").val = ascii "LinkAuth" := by decide +kernel
theorem lit_Relay : nats (toStr "Relay").val = ascii "Relay" := by decide +kernel
theorem lit_DirCache : nats (toStr "DirCache").val = ascii "DirCache" := by decide +kernel
theorem lit_HSDir : nats (toStr "HSDir").val = ascii "HSDir" := by decide +kernel
theorem lit_HSIntro : nats (toStr "HSIntro").val = ascii "HSIntro" := by decide +kernel
theorem lit_HSRend : nats (toStr "HSRend").val = ascii "HSRend" := by decide +kernel
theorem lit_Desc : nats (toStr "Desc").val = ascii "Desc" := by decide +kernel
theorem lit_Microdesc : nats (toStr "Microdesc").val = ascii "Microdesc" := by decide +kernel
theorem lit_Cons : nats (toStr "Cons").val = ascii "Cons" := by decide +kernel
theorem lit_Padding : nats (toStr "Padding").val = ascii "Padding" := by decide +kernel
theorem lit_FlowCtrl : nats (toStr "FlowCtrl").val = ascii "FlowCtrl" := by decide +kernel
theorem lit_Conflux : nats (toStr "Conflux").val = ascii "Conflux" := by decide +kernel

/-- `from_name` recognizes exactly the keywords of `knownProtos`. -/
theorem from_name_none (nm : Str) (o : Option dir.protover.ProtoKind)
    (h : dir.protover.ProtoKind.from_name nm = ok o) : (o = none ↔ nats nm.val ∉ knownProtos) := by
  unfold dir.protover.ProtoKind.from_name at h
  simp only [str_eq_lit, lit_Link, lit_LinkAuth, lit_Relay, lit_DirCache, lit_HSDir, lit_HSIntro, lit_HSRend, lit_Desc, lit_Microdesc, lit_Cons, lit_Padding, lit_FlowCtrl, lit_Conflux, bind_ok] at h
  generalize nats nm.val = L at h
  by_cases h0 : L = ascii "Link"
  · rw [if_pos (decide_eq_true h0)] at h; simp only [ok.injEq] at h; subst h; subst h0
    simp only [reduceCtorEq, false_iff, not_not]; decide
  rw [if_neg (by simpa using h0)] at h
  by_cases h1 : L = ascii "LinkAuth"
  · rw [if_pos (decide_eq_true h1)] at h; simp only [ok.injEq] at h; subst h; subst h1
    simp only [reduceCtorEq, false_iff, not_not]; decide
  rw [if_neg (by simpa using h1)] at h
  by_cases h2 : L = ascii "Relay"
  · rw [if_pos (decide_eq_true h2)] at h; simp only [ok.injEq] at h; subst h; subst h2
    simp only [reduceCtorEq, false_iff, not_not]; decide
  rw [if_neg (by simpa using h2)] at h
  by_cases h3 : L = ascii "DirCache"
  · rw [if_pos (decide_eq_true h3)] at h; simp only [ok.injEq] at h; subst h; subst h3
    simp only [reduceCtorEq, false_iff, not_not]; decide
  rw [if_neg (by simpa using h3)] at h
  by_cases h4 : L = ascii "HSDir"
  · rw [if_pos (decide_eq_true h4)] at h; simp only [ok.injEq] at h; subst h; subst h4
    simp only [reduceCtorEq, false_iff, not_not]; decide
  rw [if_neg (by simpa using h4)] at h
  by_cases h5 : L = ascii "HSIntro"
  · rw [if_pos (decide_eq_true h5)] at h; simp only [ok.injEq] at h; subst h; subst h5
    simp only [reduceCtorEq, false_iff, not_not]; decide
  rw [if_neg (by simpa using h5)] at h
  by_cases h6 : L = ascii "HSRend"
  · rw [if_pos (decide_eq_true h6)] at h; simp only [ok.injEq] at h; subst h; subst h6
    simp only [reduceCtorEq, false_iff, not_not]; decide
  rw [if_neg (by simpa using h6)] at h
  by_cases h7 : L = ascii "Desc"
  · rw [if_pos (decide_eq_true h7)] at h; simp only [ok.injEq] at h; subst h; subst h7
    simp only [reduceCtorEq, false_iff, not_not]; decide
  rw [if_neg (by simpa using h7)] at h
  by_cases h8 : L = ascii "Microdesc"
  · rw [if_pos (decide_eq_true h8)] at h; simp only [ok.injEq] at h; subst h; subst h8
    simp only [reduceCtorEq, false_iff, not_not]; decide
  rw [if_neg (by simpa using h8)] at h
  by_cases h9 : L = ascii "Cons"
  · rw [if_pos (decide_eq_true h9)] at h; simp only [ok.injEq] at h; subst h; subst h9
    simp only [reduceCtorEq, false_iff, not_not]; decide
  rw [if_neg (by simpa using h9)] at h
  by_cases h10 : L = ascii "Padding"
  · rw [if_pos (decide_eq_true h10)] at h; simp only [ok.injEq] at h; subst h; subst h10
    simp only [reduceCtorEq, false_iff, not_not]; decide
  rw [if_neg (by simpa using h10)] at h
  by_cases h11 : L = ascii "FlowCtrl"
  · rw [if_pos (decide_eq_true h11)] at h; simp only [ok.injEq] at h; subst h; subst h11
    simp only [reduceCtorEq, false_iff, not_not]; decide
  rw [if_neg (by simpa using h11)] at h
  by_cases h12 : L = ascii "Conflux"
  · rw [if_pos (decide_eq_true h12)] at h; simp only [ok.injEq] at h; subst h; subst h12
    simp only [reduceCtorEq, false_iff, not_not]; decide
  rw [if_neg (by simpa using h12)] at h
  simp only [ok.injEq] at h; subst h
  simp only [knownProtos, List.mem_cons, List.not_mem_nil, true_iff]
  simp_all

/-! ## Numbers -/

/-- `from_str` on decimal digits: their value, if it is at most `max`. -/
theorem parse_digits (max : Nat) (l : List Std.U8) (hd : (nats l).all isDigit = true) :
    (parseUnsignedDec max l).toOption =
      if l ≠ [] ∧ digitsVal (nats l) ≤ max then some (digitsVal (nats l)) else none := by
  match l with
  | [] => simp [parseUnsignedDec, Except.toOption]
  | [b] =>
    have hb : isDigit b.val = true := by simpa [nats] using hd
    have hs : ¬ (b.val = 0x2B ∨ b.val = 0x2D) := by simp [isDigit] at hb; omega
    simp only [parseUnsignedDec]
    rw [if_neg hs, parseDecDigits_opt _ _ 0 _ (Nat.zero_le _)]
    simp only [digitsVal, hd, true_and, ne_eq, reduceCtorEq, not_false_eq_true]
  | b :: c :: rest =>
    have hb : isDigit b.val = true := by simp [nats] at hd; exact hd.1
    have hs : ¬ b.val = 0x2B := by simp [isDigit] at hb; omega
    simp only [parseUnsignedDec]
    rw [if_neg hs, parseDecDigits_opt _ _ 0 _ (Nat.zero_le _)]
    simp only [digitsVal, hd, true_and, ne_eq, reduceCtorEq, not_false_eq_true]

theorem strict_ne : dir.protover.Strictness.Insts.CoreCmpPartialEqStrictness.eq
    .TorCompatible .Strict = ok false := by
  unfold dir.protover.Strictness.Insts.CoreCmpPartialEqStrictness.eq; simp only []; congr 1; simp only [decide_eq_false_iff_not]; intro h; have h2 := congrArg IScalar.val h; revert h2; simp [read_discriminant, dir.protover.Strictness.read_discriminant]

/-- A number of a `pr` range, Tor-compatibly: decimal digits whose value fits a `u64`. -/
theorem number_tc (text : Str) (r : core.result.Result Std.U64 dir.protover.ProtocolsError)
    (h : dir.protover.number text .TorCompatible = ok r) :
    match r with
    | .Ok v => text.val ≠ [] ∧ (nats text.val).all isDigit = true ∧
        digitsVal (nats text.val) ≤ 18446744073709551615 ∧ v.val = digitsVal (nats text.val)
    | .Err e => e = .Invalid ∧ ¬ (text.val ≠ [] ∧ (nats text.val).all isDigit = true ∧
        digitsVal (nats text.val) ≤ 18446744073709551615) := by
  unfold dir.protover.number at h
  rw [strict_ne, bind_ok] at h
  simp only [Bool.false_eq_true, ite_false, all_in_eq text _ _ in_class_digit, bind_ok] at h
  by_cases hd : (nats text.val).all isDigit = true
  · rw [if_pos hd] at h
    simp only [core.str.Str.parse, U64.Insts.CoreStrTraitsFromStrParseIntError.from_str,
      bind_ok] at h
    have hp := parse_digits 18446744073709551615 text.val hd
    cases hq : parseUnsignedDec 18446744073709551615 text.val with
    | error k =>
      rw [hq] at hp h
      simp only [intResult] at h
      simp only [ok.injEq] at h; subst h
      refine ⟨rfl, fun ⟨h1, _, h3⟩ => ?_⟩
      rw [if_pos ⟨h1, h3⟩] at hp; cases hp
    | ok m =>
      rw [hq] at hp h
      simp only [intResult] at h
      simp only [ok.injEq] at h; subst h
      by_cases hc : text.val ≠ [] ∧ digitsVal (nats text.val) ≤ 18446744073709551615
      · rw [if_pos hc] at hp
        simp only [Except.toOption, Option.some.injEq] at hp
        refine ⟨hc.1, hd, hc.2, ?_⟩
        show (BitVec.ofNat 64 m).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hp]
      · rw [if_neg hc] at hp; cases hp
  · rw [if_neg hd] at h
    simp only [ok.injEq] at h; subst h
    exact ⟨rfl, fun ⟨_, h2, _⟩ => hd h2⟩

/-- The number a `pr` range bound reads, with the bound `capMax`: `protoInt`. -/
theorem protoInt_of_number {text : Str} {v : Std.U64}
    (h : text.val ≠ [] ∧ (nats text.val).all isDigit = true ∧
        digitsVal (nats text.val) ≤ 18446744073709551615 ∧ v.val = digitsVal (nats text.val)) :
    protoInt (nats text.val) = if v.val ≤ 63 then some v.val else none := by
  obtain ⟨h1, h2, -, h4⟩ := h
  unfold protoInt capMax
  have hn : nats text.val ≠ [] := by simpa [nats] using h1
  rw [h4]
  by_cases hv : digitsVal (nats text.val) ≤ 63
  · rw [if_pos ⟨hn, h2, hv⟩, if_pos hv]
  · rw [if_neg (fun h => hv h.2.2), if_neg hv]

theorem protoInt_none_of_number {text : Str}
    (h : ¬ (text.val ≠ [] ∧ (nats text.val).all isDigit = true ∧
        digitsVal (nats text.val) ≤ 18446744073709551615)) :
    protoInt (nats text.val) = none := by
  unfold protoInt capMax
  rw [if_neg]
  intro ⟨h1, h2, h3⟩
  exact h ⟨by simpa [nats] using h1, h2, by omega⟩

/-! ## Capability masks -/

theorem max_bv : (core.num.U64.MAX).bv = BitVec.allOnes 64 := by decide

/-- The mask of a range `lo..=hi` without capability 0. -/
theorem range_bits (lo hi k : Nat) (hle : lo ≤ hi) (hhi : hi ≤ 63) (hk : k < 64) :
    ((BitVec.allOnes 64 >>> (63 - hi)) &&& (BitVec.allOnes 64 <<< lo) &&& ~~~(1#64)).getLsbD k =
      (k != 0 && (lo ≤ k && k ≤ hi)) := by
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_not, BitVec.getLsbD_one]
  by_cases h0 : k = 0
  · subst h0; simp
  · have e1 : decide (63 - hi + k < 64) = decide (k ≤ hi) := by
      apply decide_eq_decide.mpr; omega
    have e2 : decide (k - lo < 64) = true := by simp; omega
    have e3 : (k != 0) = true := by simpa using h0
    rw [e1, e2, e3]
    by_cases h1 : lo ≤ k <;> by_cases h2 : k ≤ hi <;> simp [h1, h2]
    all_goals omega

/-! ## Splitting a piece at an octet -/

theorem rangeTo_get (s : Str) (n : Std.Usize) (hb : isCharBoundary s n.val = true) :
    ∃ t : Str, core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
      { «end» := n } s = ok (some t) ∧ t.val = s.val.take n.val := by
  unfold core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
  have : charBoundary s n.val = true := hb
  rw [if_pos this]
  exact ⟨_, rfl, by simp [Slice.from_val]⟩

theorem rangeFrom_get (s : Str) (n : Std.Usize) (hb : isCharBoundary s n.val = true) :
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
      { start := n } s = ok (some (strFrom s n.val)) := by
  unfold core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
  rw [if_pos hb]

/-- A piece split at the first `c`: the part before and the part after, as the spec splits it. -/
theorem split_at_first (pair : Str) (hpa : asciiBounded (nats pair.val)) (c : Std.U8)
    (hc : c.val < 0x80) (dash : Std.Usize)
    (hd : dir.args.byte_from pair 0#usize c = ok dash) (hne : ¬ dash.val = pair.val.length) :
    ((nats pair.val).takeWhile (· != c.val)).length = dash.val ∧
    ∃ low : Str, core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
      { «end» := dash } pair = ok (some low) ∧
      nats low.val = (nats pair.val).takeWhile (· != c.val) ∧
      ∃ i1 : Std.Usize, dash + 1#usize = ok i1 ∧
      core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
        { start := i1 } pair = ok (some (strFrom pair i1.val)) ∧
      nats (strFrom pair i1.val).val = (nats pair.val).drop (dash.val + 1) := by
  obtain ⟨-, hel, hne', hat⟩ := byte_from_ok pair 0#usize c (by simp) dash hd
  have htw : ((nats pair.val).takeWhile (· != c.val)).length = dash.val :=
    takeWhile_len_of_index _ c.val dash.val (by simpa [nats] using hel)
      (fun k hk => nats_ne _ _ _ (hne' k (by simp) hk))
      (fun hl => nats_eq _ _ _ (hat (by simpa [nats] using hl)))
  have hlt : dash.val < pair.val.length := by omega
  have hc' := hat hlt
  refine ⟨htw, ?_⟩
  obtain ⟨low, hlow, hlv⟩ := rangeTo_get pair dash (bnd_ascii pair _ c hc' hc)
  refine ⟨low, hlow, ?_, ?_⟩
  · rw [hlv, ← take_length_takeWhile, htw]; simp [nats, List.map_take]
  · obtain ⟨i1, hi1, hiv⟩ : ∃ i1 : Std.Usize, dash + 1#usize = ok i1 ∧ i1.val = dash.val + 1 := by
      have := Usize.add_spec (x := dash) (y := 1#usize) (by scalar_tac)
      obtain ⟨z, hz, hp⟩ := spec_ok_exists this
      exact ⟨z, hz, by simpa using hp⟩
    refine ⟨i1, hi1, ?_, ?_⟩
    · apply rangeFrom_get; rw [hiv]; exact bnd_after pair hpa dash.val c hc' hc
    · simp [strFrom, Slice.from_val, nats, List.map_drop, hiv]

/-! ## Version ranges -/

/-- A `Ranges` reader holding the ranges `rs`, Tor-compatibly. -/
def RangeRep (rs : List (Nat × Nat)) (r : dir.protover.Ranges) : Prop :=
  r.strictness = .TorCompatible ∧ ∀ k, k < 64 → r.supported.bv.getLsbD k = capOf rs k

theorem version_max_eq : dir.protover.VERSION_MAX = 63#u64 := by unfold dir.protover.VERSION_MAX; rfl

theorem ranges_piece_spec (text : Str) (ha : asciiBounded (nats text.val)) :
    PieceSpec dir.protover.Ranges.Insts.Anon_rpc_torDirArgsPieces0ProtocolsError text rangeStep
      RangeRep (fun _ e => e = .Invalid) := by
  intro rs self st en ⟨hstr, hbits⟩ hse hen hb hbe x h
  change dir.protover.Ranges.Insts.Anon_rpc_torDirArgsPieces0ProtocolsError.piece self text st en
    = ok x at h
  rw [dir.protover.Ranges.Insts.Anon_rpc_torDirArgsPieces0ProtocolsError.piece] at h
  have hro : rangeOk text st.val en.val = true := by simp [rangeOk, hse, hb, hbe]
  simp only [core.str.Str.get, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get,
    hro, ite_true, bind_ok, lift, core.option.Option.unwrap_or, as_bytes_bind, hstr] at h
  have hpa : asciiBounded (nats (strRange text st.val en.val).val) :=
    asciiBounded_infix (strRange_infix _ _ _) ha
  have hpc : nats (strRange text st.val en.val).val =
      ((nats text.val).drop st.val).take (en.val - st.val) := by
    simp [strRange_val, nats, List.map_drop, List.map_take]
  generalize strRange text st.val en.val = pair at h hpa hpc
  rw [← hpc]
  obtain ⟨dash, hdash, h⟩ := bind_eq_ok h
  obtain ⟨⟨low, high⟩, hlh, h⟩ := bind_eq_ok h
  -- the two bounds, as the spec splits the value
  have hab : nats low.val = (if ((nats pair.val).takeWhile (· != 45)).length = (nats pair.val).length
        then (nats pair.val, nats pair.val)
        else ((nats pair.val).takeWhile (· != 45),
          (nats pair.val).drop (((nats pair.val).takeWhile (· != 45)).length + 1))).1 ∧
      nats high.val = (if ((nats pair.val).takeWhile (· != 45)).length = (nats pair.val).length
        then (nats pair.val, nats pair.val)
        else ((nats pair.val).takeWhile (· != 45),
          (nats pair.val).drop (((nats pair.val).takeWhile (· != 45)).length + 1))).2 := by
    have hlen : (Slice.len pair).val = pair.val.length := by simp [Slice.len_val, Slice.length]
    by_cases hq : dash = Slice.len pair
    · rw [if_pos hq] at hlh
      simp only [ok.injEq, Prod.mk.injEq] at hlh
      obtain ⟨e1, e2⟩ := hlh
      rw [← e1, ← e2]
      obtain ⟨-, hel, hne', -⟩ := byte_from_ok pair 0#usize 45#u8 (by simp) dash hdash
      have htw : ((nats pair.val).takeWhile (· != 45)).length = (nats pair.val).length := by
        apply takeWhile_len_of_index _ 45 _ (le_refl _)
        · intro k hk
          have : k < dash.val := by rw [hq, hlen]; simpa [nats] using hk
          exact nats_ne _ _ _ (hne' k (by simp) this)
        · intro hl; exact absurd hl (lt_irrefl _)
      rw [if_pos htw]; exact ⟨rfl, rfl⟩
    · rw [if_neg hq] at hlh
      have hne : ¬ dash.val = pair.val.length := fun h' => hq (UScalar.eq_of_val_eq (by rw [hlen, h']))
      obtain ⟨htw, l0, hl0, hl0v, i1, hi1, hh, hhv⟩ := split_at_first pair hpa 45#u8 (by decide) dash hdash hne
      have h45 : (45#u8 : Std.U8).val = 45 := rfl
      rw [h45] at htw hl0v
      simp only [hl0, bind_ok, hi1, hh] at hlh
      simp only [ok.injEq, Prod.mk.injEq] at hlh
      obtain ⟨e1, e2⟩ := hlh
      rw [← e1, ← e2]
      have : ¬ ((nats pair.val).takeWhile (· != 45)).length = (nats pair.val).length := by
        rw [htw]; simpa [nats] using hne
      rw [if_neg this, htw]
      exact ⟨hl0v, hhv⟩
  unfold rangeStep protoRange
  simp only []
  rw [← hab.1, ← hab.2]
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  have hn := number_tc low r hr
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp only at h
    obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
    obtain ⟨e', he', rfl⟩ := (from_residual_same _ _).mp hr1
    cases he'
    simp only [ok.injEq] at h; subst h
    rw [protoInt_none_of_number hn.2]
    exact ⟨(), rfl, hn.1⟩
  | Ok v =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp only at h
    rw [protoInt_of_number hn]
    obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
    have hn1 := number_tc high r1 hr1
    obtain ⟨cf1, hcf1, h⟩ := bind_eq_ok h
    cases r1 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1; subst hcf1
      simp only at h
      obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
      obtain ⟨e', he', rfl⟩ := (from_residual_same _ _).mp hr2
      cases he'
      simp only [ok.injEq] at h; subst h
      rw [protoInt_none_of_number hn1.2]
      exact ⟨(), by by_cases hv : v.val ≤ 63 <;> simp [hv], hn1.1⟩
    | Ok v1 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1; subst hcf1
      simp only at h
      rw [protoInt_of_number hn1]
      simp only [version_max_eq, gt_iff_lt, UScalar.lt_equiv] at h
      have h63 : (63#u64 : Std.U64).val = 63 := rfl
      rw [h63] at h
      by_cases hv : 63 < v.val
      · rw [if_pos hv] at h; simp only [ok.injEq] at h; subst h
        rw [if_neg (by omega)]
        exact ⟨(), rfl, rfl⟩
      rw [if_neg hv] at h
      by_cases hv1 : 63 < v1.val
      · rw [if_pos hv1] at h; simp only [ok.injEq] at h; subst h
        rw [if_pos (by omega), if_neg (by omega)]
        exact ⟨(), rfl, rfl⟩
      rw [if_neg hv1] at h
      rw [if_pos (by omega), if_pos (by omega)]
      simp only []
      by_cases hvv : v1.val < v.val
      · rw [if_pos hvv] at h; simp only [ok.injEq] at h; subst h
        rw [if_neg (by omega)]
        exact ⟨(), rfl, rfl⟩
      rw [if_neg hvv] at h
      rw [if_pos (by omega)]
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      have hi1v : i1.val = 63 - v1.val := by
        have := post_of_eq (U64.sub_spec (x := 63#u64) (y := v1) (by simp; omega)) hi1
        simp at this; exact this.1
      obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
      have hi2v : i2.bv = core.num.U64.MAX.bv >>> i1.val :=
        (post_of_eq (U64.ShiftRight_spec core.num.U64.MAX i1 (by omega)) hi2).2
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
      have hi3v : i3.bv = core.num.U64.MAX.bv <<< v.val :=
        (post_of_eq (U64.ShiftLeft_spec core.num.U64.MAX v (by omega)) hi3).2
      rw [strict_ne] at h
      simp only [bind_ok, Bool.false_eq_true, ite_false, ok.injEq] at h
      subst h
      refine ⟨_, rfl, rfl, fun k hk => ?_⟩
      simp only [UScalar.bv_or, UScalar.bv_and, UScalar.bv_not, BitVec.getLsbD_or, hi2v, hi3v,
        max_bv, hi1v]
      have hrb := range_bits v.val v1.val k (by omega) (by omega) hk
      have h1 : (1#u64 : Std.U64).bv = 1#64 := rfl
      rw [h1, hrb, hbits k hk]
      simp [capOf, List.any_append]
      cases k <;> simp

/-- `version_mask` reads `protoValues`: its mask holds the capabilities the ranges list. -/
theorem version_mask_ok (v : Str) (ha : asciiBounded (nats v.val))
    (r : core.result.Result Std.U64 dir.protover.ProtocolsError)
    (h : dir.protover.version_mask v .TorCompatible = ok r) :
    match r with
    | .Ok m => ∃ rs, protoValues (nats v.val) = .ok rs ∧
        ∀ k, k < 64 → m.bv.getLsbD k = capOf rs k
    | .Err e => e = .Invalid ∧ ∃ u, protoValues (nats v.val) = .error u := by
  unfold dir.protover.version_mask at h
  simp only [core.str.Str.is_empty, bind_ok] at h
  by_cases he : v.length = 0
  · rw [if_pos (by simpa using he)] at h
    simp only [ok.injEq] at h; subst h
    have : nats v.val = [] := by simpa [nats, Slice.length] using he
    refine ⟨[], by simp [protoValues, this], fun k _ => ?_⟩
    simp [capOf]
  · rw [if_neg (by simpa using he)] at h
    have hne : nats v.val ≠ [] := by simpa [nats, Slice.length] using he
    obtain ⟨⟨r0, rg⟩, hsp, h⟩ := bind_eq_ok h
    have hs := split_spec _ v ha 44#u8 (by decide) false rangeStep RangeRep (fun _ e => e = .Invalid)
      (ranges_piece_spec v ha) [] _ ⟨rfl, fun k _ => by simp [capOf]⟩ _ hsp
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    unfold protoValues
    rw [if_neg hne]
    cases r0 with
    | Ok u =>
      cases u
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
      simp only [ok.injEq] at h; subst h
      obtain ⟨rs, hf, -, hb⟩ := hs
      exact ⟨rs, hf, hb⟩
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
      obtain ⟨e', he', rfl⟩ := (from_residual_same _ _).mp h
      cases he'
      obtain ⟨u, hf, hu⟩ := hs
      exact ⟨hu, u, hf⟩

/-- A mask with the capabilities of `rs` is zero exactly when `rs` lists none. -/
theorem mask_zero (m : Std.U64) (rs : List (Nat × Nat))
    (hb : ∀ k, k < 64 → m.bv.getLsbD k = capOf rs k) : (m = 0#u64) ↔ listsCap rs = false := by
  constructor
  · intro h; subst h
    simp only [listsCap, List.any_eq_false, List.mem_range, capMax]
    intro k hk
    rw [← hb k (by omega)]; simp
  · intro h
    apply UScalar.eq_of_val_eq
    have hz : m.bv = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      rw [hb k hk]
      simp only [listsCap, List.any_eq_false, List.mem_range, capMax] at h
      simpa using h k (by omega)
    have : m.val = m.bv.toNat := rfl
    rw [this, hz]; rfl

/-! ## Entries -/

theorem unknown_max_eq : dir.UNKNOWN_PROTOCOLS_MAX = 64#usize := by
  unfold dir.UNKNOWN_PROTOCOLS_MAX; rfl

/-- `push_unknown` counts an entry for an unrecognized keyword, or refuses past the limit. -/
theorem push_unknown_ok (self : dir.protover.Entries) (text : Str) (span : dir.args.Entry Unit)
    (mask : Std.U64) (x : core.result.Result Unit dir.protover.ProtocolsError × dir.protover.Entries)
    (h : dir.protover.Entries.push_unknown self text span mask = ok x) :
    x.2.strictness = self.strictness ∧
      if unknownMax ≤ self.pushed.val then x.1 = .Err .TooMany
      else x.1 = .Ok () ∧ x.2.pushed.val = self.pushed.val + 1 := by
  unfold dir.protover.Entries.push_unknown at h
  rw [unknown_max_eq] at h
  have h64 : (64#usize : Std.Usize).val = 64 := rfl
  by_cases hm : self.pushed ≥ 64#usize
  · rw [if_pos hm] at h
    simp only [ok.injEq] at h; subst h
    have : unknownMax ≤ self.pushed.val := by
      have := hm; simp only [ge_iff_le, UScalar.le_equiv, h64] at this; exact this
    exact ⟨rfl, by rw [if_pos this]⟩
  · rw [if_neg hm] at h
    have : ¬ unknownMax ≤ self.pushed.val := by
      have := hm; simp only [ge_iff_le, UScalar.le_equiv, h64] at this; exact this
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    have hiv : i.val = self.pushed.val + 1 := by
      have := post_of_eq (Usize.add_spec (x := self.pushed) (y := 1#usize) (by scalar_tac)) hi
      simpa using this
    obtain ⟨nm, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨b, idx⟩, -, h⟩ := bind_eq_ok h
    have hx : x.2.strictness = self.strictness ∧ x.1 = .Ok () ∧ x.2.pushed.val = self.pushed.val + 1 := by
      cases b
      · change (if false = true then _ else _) = ok x at h
        rw [if_neg (by decide)] at h
        obtain ⟨v, -, h⟩ := bind_eq_ok h
        obtain ⟨v1, -, h⟩ := bind_eq_ok h
        simp only [ok.injEq] at h; subst h; exact ⟨rfl, rfl, hiv⟩
      · change (if true = true then _ else _) = ok x at h
        rw [if_pos rfl] at h
        simp only [ok.injEq] at h; subst h; exact ⟨rfl, rfl, hiv⟩
    exact ⟨hx.1, by rw [if_neg this]; exact hx.2⟩

/-- An `Entries` reader after `n` counted entries, Tor-compatibly. -/
def EntRep (n : Nat) (e : dir.protover.Entries) : Prop :=
  e.strictness = .TorCompatible ∧ e.pushed.val = n

/-- The reader's error for a refusal. -/
def EntErr : ProtoRefusal → dir.protover.ProtocolsError → Prop
  | .invalid, e => e = .Invalid
  | .tooMany, e => e = .TooMany

theorem entries_piece_spec (text : Str) (ha : asciiBounded (nats text.val)) :
    PieceSpec dir.protover.Entries.Insts.Anon_rpc_torDirArgsPiecesAProtocolsError text entryStep
      EntRep EntErr := by
  intro n self st en ⟨hstr, hpush⟩ hse hen hb hbe x h
  change dir.protover.Entries.Insts.Anon_rpc_torDirArgsPiecesAProtocolsError.piece self text st en
    = ok x at h
  rw [dir.protover.Entries.Insts.Anon_rpc_torDirArgsPiecesAProtocolsError.piece] at h
  have hro : rangeOk text st.val en.val = true := by simp [rangeOk, hse, hb, hbe]
  simp only [core.str.Str.get, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get,
    hro, ite_true, bind_ok, lift, core.option.Option.unwrap_or, as_bytes_bind, hstr] at h
  have hpa : asciiBounded (nats (strRange text st.val en.val).val) :=
    asciiBounded_infix (strRange_infix _ _ _) ha
  have hpc : nats (strRange text st.val en.val).val =
      ((nats text.val).drop st.val).take (en.val - st.val) := by
    simp [strRange_val, nats, List.map_drop, List.map_take]
  generalize strRange text st.val en.val = pair at h hpa hpc
  rw [← hpc]
  obtain ⟨eq, heq, h⟩ := bind_eq_ok h
  simp only [core.str.Str.len, bind_ok] at h
  have hlen : (Slice.len pair).val = pair.val.length := by simp [Slice.len_val, Slice.length]
  unfold entryStep
  simp only []
  by_cases hq : eq = Slice.len pair
  · rw [if_pos hq] at h
    simp only [ok.injEq] at h; subst h
    obtain ⟨-, hel, hne', -⟩ := byte_from_ok pair 0#usize 61#u8 (by simp) eq heq
    have htw : ((nats pair.val).takeWhile (· != 61)).length = (nats pair.val).length := by
      apply takeWhile_len_of_index _ 61 _ (le_refl _)
      · intro k hk
        have : k < eq.val := by rw [hq, hlen]; simpa [nats] using hk
        exact nats_ne _ _ _ (hne' k (by simp) this)
      · intro hl; exact absurd hl (lt_irrefl _)
    rw [if_pos htw]
    exact ⟨.invalid, rfl, rfl⟩
  rw [if_neg hq] at h
  have hne : ¬ eq.val = pair.val.length := fun h' => hq (UScalar.eq_of_val_eq (by rw [hlen, h']))
  obtain ⟨htw, nm, hnm, hnmv, i1, hi1, hv, hvv⟩ := split_at_first pair hpa 61#u8 (by decide) eq heq hne
  have h61 : (61#u8 : Std.U8).val = 61 := rfl
  rw [h61] at htw hnmv
  simp only [hnm, bind_ok, hi1, hv] at h
  have hkl : ¬ ((nats pair.val).takeWhile (· != 61)).length = (nats pair.val).length := by
    rw [htw]; simpa [nats] using hne
  rw [if_neg hkl]
  have hvv' : nats (strFrom pair i1.val).val =
      (nats pair.val).drop (((nats pair.val).takeWhile (· != 61)).length + 1) := by rw [htw]; exact hvv
  rw [← hvv', ← hnmv]
  have hva : asciiBounded (nats (strFrom pair i1.val).val) := by
    apply asciiBounded_infix _ hpa
    simp only [strFrom, Slice.from_val]
    exact (List.drop_suffix _ _).isInfix
  obtain ⟨kind, hk, h⟩ := bind_eq_ok h
  have hkn := from_name_none nm kind hk
  cases kind with
  | none =>
    have hnk : nats nm.val ∉ knownProtos := hkn.mp rfl
    simp only [core.option.Option.is_none, Option.isNone_none, ite_true, valid_name_eq,
      bind_ok] at h
    by_cases hvn : validKeyword (nats nm.val) = true
    · rw [if_pos hvn] at h
      rw [if_neg (fun h' => by simp [hvn] at h')]
      obtain ⟨r, hr, h⟩ := bind_eq_ok h
      have hm := version_mask_ok _ hva r hr
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      cases r with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
        simp only at h
        obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
        obtain ⟨e', he', rfl⟩ := (from_residual_same _ _).mp hr1
        cases he'
        simp only [ok.injEq] at h; subst h
        obtain ⟨he, u, hu⟩ := hm
        rw [hu]
        exact ⟨.invalid, rfl, he⟩
      | Ok m =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
        simp only at h
        obtain ⟨rs, hrs, hbits⟩ := hm
        rw [hrs]
        simp only []
        by_cases hz : m = 0#u64
        · rw [if_pos hz] at h
          simp only [ok.injEq] at h; subst h
          rw [if_pos (Or.inr ((mask_zero m rs hbits).mp hz))]
          exact ⟨n, rfl, hstr, hpush⟩
        · rw [if_neg hz] at h
          have hl : ¬ (nats nm.val ∈ knownProtos ∨ listsCap rs = false) := by
            rintro (h' | h')
            · exact hnk h'
            · exact hz ((mask_zero m rs hbits).mpr h')
          rw [if_neg hl]
          obtain ⟨i2, -, h⟩ := bind_eq_ok h
          obtain ⟨hs', hpu⟩ := push_unknown_ok _ _ _ _ x h
          rw [hpush] at hpu
          by_cases hmax : unknownMax ≤ n
          · rw [if_pos hmax] at hpu ⊢
            rw [hpu]
            exact ⟨.tooMany, rfl, rfl⟩
          · rw [if_neg hmax] at hpu ⊢
            rw [hpu.1]
            exact ⟨n + 1, rfl, hs'.trans hstr, hpu.2⟩
    · rw [if_neg hvn] at h
      simp only [ok.injEq] at h; subst h
      rw [if_pos ⟨hnk, by simpa using hvn⟩]
      exact ⟨.invalid, rfl, rfl⟩
  | some kd =>
    have hkn' : nats nm.val ∈ knownProtos := by
      by_contra hc; exact absurd (hkn.mpr hc) (by simp)
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ite_false] at h
    rw [if_neg (fun h' => h'.1 hkn')]
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    have hm := version_mask_ok _ hva r hr
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
      simp only at h
      obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
      obtain ⟨e', he', rfl⟩ := (from_residual_same _ _).mp hr1
      cases he'
      simp only [ok.injEq] at h; subst h
      obtain ⟨he, u, hu⟩ := hm
      rw [hu]
      exact ⟨.invalid, rfl, he⟩
    | Ok m =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
      simp only at h
      obtain ⟨rs, hrs, -⟩ := hm
      rw [hrs]
      simp only []
      rw [if_pos (Or.inl hkn')]
      obtain ⟨i2, -, h⟩ := bind_eq_ok h
      obtain ⟨bit, -, h⟩ := bind_eq_ok h
      try simp only [bind_ok] at h
      split at h
      · rw [strict_ne] at h
        simp only [bind_ok, Bool.false_eq_true, ite_false, ok.injEq] at h; subst h
        exact ⟨n, rfl, hstr, hpush⟩
      · obtain ⟨⟨s1, back⟩, -, h⟩ := bind_eq_ok h
        have hx : x.1 = .Ok () ∧ x.2.strictness = .TorCompatible ∧ x.2.pushed = self.pushed := by
          cases s1 <;> (change ok _ = ok x at h; simp only [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl⟩)
        rw [hx.1]
        exact ⟨n, rfl, hx.2.1, by rw [hx.2.2, hpush]⟩

/-! ## The `pr` line -/

/-- `Protocols::parse`, Tor-compatibly, accepts exactly the lines `protoRead` reads, and refuses
the others with `protoRead`'s refusal. -/
theorem protocols_parse_tc (text : Str) (ha : asciiBounded (nats text.val))
    (r : core.result.Result dir.protover.Protocols dir.protover.ProtocolsError)
    (h : dir.protover.Protocols.parse text .TorCompatible = ok r) :
    match r with
    | .Ok _ => ∃ n, protoRead (nats text.val) = .ok n
    | .Err e => ∃ er, protoRead (nats text.val) = .error er ∧ EntErr er e := by
  unfold dir.protover.Protocols.parse at h
  obtain ⟨⟨r0, ent⟩, hsp, h⟩ := bind_eq_ok h
  have hs := split_spec _ text ha 32#u8 (by decide) true entryStep EntRep EntErr
    (entries_piece_spec text ha) 0 _ ⟨rfl, rfl⟩ _ hsp
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  unfold protoRead
  cases r0 with
  | Ok u =>
    cases u
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp only [strict_ne, bind_ok, Bool.false_eq_true, ite_false, ok.injEq] at h; subst h
    obtain ⟨n, hf, -⟩ := hs
    exact ⟨n, hf⟩
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    obtain ⟨e', he', rfl⟩ := (from_residual_same _ _).mp h
    cases he'
    exact hs

/-- `protocols`, Tor-compatibly, succeeds exactly on the lines `protoRead` reads. -/
theorem consensus_protocols_ok (text : Str) (ha : asciiBounded (nats text.val)) (field : Str)
    (r : core.result.Result Unit dir.ParseError)
    (h : dir.consensus.protocols text .TorCompatible field = ok r) :
    match r with
    | .Ok () => ∃ n, protoRead (nats text.val) = .ok n
    | .Err e => (e = .InvalidArgument field ∧ protoRead (nats text.val) = .error .invalid) ∨
        (e = .TooMany field ∧ protoRead (nats text.val) = .error .tooMany) := by
  unfold dir.consensus.protocols at h
  obtain ⟨r0, hp, h⟩ := bind_eq_ok h
  have hs := protocols_parse_tc text ha r0 hp
  cases r0 with
  | Ok _ => simp only [ok.injEq] at h; subst h; exact hs
  | Err e =>
    obtain ⟨er, hf, he⟩ := hs
    cases e <;> cases er <;> simp only [EntErr, reduceCtorEq] at he <;>
      simp only [ok.injEq] at h <;> subst h
    · exact Or.inl ⟨rfl, hf⟩
    · exact Or.inr ⟨rfl, hf⟩

/-- Every `pr` text a router scan keeps as checked is one `protoRead` reads. -/
def CacheOk (sc : dir.consensus.RouterScan) : Prop :=
  ∀ t ∈ sc.valid.val, ∃ n, protoRead (nats t.val) = .ok n

theorem contains_str_true (list : Slice Str) (text : Str)
    (h : dir.args.contains_str list text = ok true) :
    ∃ t ∈ list.val, nats t.val = nats text.val := by
  unfold dir.args.contains_str at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hf := spec_of_eq (first_hit_spec dir.args.Equal.Insts.Anon_rpc_torDirArgsProbe
    { list, text } (Slice.len list) (fun j => ∃ t, list.val[j]? = some t ∧ nats t.val = nats text.val)
    (by
      intro i hi
      simp only [dir.args.Equal.Insts.Anon_rpc_torDirArgsProbe,
        dir.args.Equal.Insts.Anon_rpc_torDirArgsProbe.hit, core.slice.Slice.get,
        core.slice.index.SliceIndexUsizeSlice, bind_ok]
      have hl : i.val < list.val.length := by simpa [Slice.len_val, Slice.length] using hi
      simp only [Slice.getElem?_Nat_eq, List.getElem?_eq_getElem hl, str_eq_ok]
      simp [List.getElem?_eq_getElem hl])) ho
  cases o with
  | none => simp [core.option.Option.is_some] at h
  | some k =>
    obtain ⟨-, ⟨t, ht, he⟩, -⟩ := hf
    exact ⟨t, List.mem_of_getElem? ht, he⟩

/-- `check` passes only a text `protoRead` reads, given a cache of such texts, and keeps the
cache that way. -/
theorem check_ok (s : dir.consensus.RouterScan) (text : Str) (ha : asciiBounded (nats text.val))
    (hc : CacheOk s) (r : core.result.Result Unit dir.ParseError) (s1 : dir.consensus.RouterScan)
    (h : dir.consensus.RouterScan.check s text = ok (r, s1)) :
    CacheOk s1 ∧ (r = .Ok () → ∃ n, protoRead (nats text.val) = .ok n) := by
  unfold dir.consensus.RouterScan.check at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    simp only [ite_true, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨t, ht, he⟩ := contains_str_true _ _ hb
    refine ⟨hc, fun _ => ?_⟩
    rw [← he]; exact hc t (by simpa [alloc.vec.Vec.deref] using ht)
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨r0, hp, h⟩ := bind_eq_ok h
    have hs := consensus_protocols_ok text ha _ r0 hp
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    cases r0 with
    | Ok u =>
      cases u
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
      simp only at h
      split at h
      · obtain ⟨v, hv, h⟩ := bind_eq_ok h
        simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨?_, fun _ => hs⟩
        intro t ht
        have hv' := post_of_eq (alloc.vec.Vec.push_spec s.valid text (by scalar_tac)) hv
        simp only at ht
        rw [hv'] at ht
        rcases List.mem_append.mp ht with ht | ht
        · exact hc t ht
        · simp at ht; subst ht; exact hs
      · simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hc, fun _ => hs⟩
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
      simp only at h
      obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
      obtain ⟨e', -, rfl⟩ := (from_residual_same _ _).mp hr1
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hc, fun h' => by cases h'⟩

set_option hygiene false in
/-- Take a returned value apart through its binds, `if`s and `match`es. -/
local macro "crunch" : tactic => `(tactic| (
  repeat' (first
    | (obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h)
    | (obtain ⟨_, _, h⟩ := bind_eq_ok h)
    | (split at h)
    | (dsimp only at h))))

/-- What `RouterScan`'s `item` leaves as the protocols and the checked cache: the ones before,
or, for a `pr` item, the cache `check` leaves for the item's text, and the text if it passed. -/
theorem router_item_protocols (s : dir.consensus.RouterScan) (i : dir.lex.Item)
    (r : core.result.Result Unit dir.ParseError) (s' : dir.consensus.RouterScan)
    (h : dir.consensus.RouterScan.Insts.Anon_rpc_torDirLexSection.item s i = ok (r, s')) :
    (s'.valid = s.valid ∧ s'.items.protocols = s.items.protocols) ∨
      nats i.keyword.val = [112, 114] ∧ ∃ (t : Str) (v1 : dir.lex.Args) (r1 : core.result.Result Unit dir.ParseError)
        (s1 : dir.consensus.RouterScan),
        dir.lex.Args.remaining { rest := i.args } = ok (t, v1) ∧
        dir.consensus.RouterScan.check s t = ok (r1, s1) ∧ s'.valid = s1.valid ∧
        (s'.items.protocols = s.items.protocols ∨ r1 = .Ok () ∧ s'.items.protocols = some t) := by
  unfold dir.consensus.RouterScan.Insts.Anon_rpc_torDirLexSection.item at h
  simp only [dir.lex.Item.impl.args, str_eq_ok, bind_ok, lit_m, lit_a, lit_s, lit_v, lit_pr,
    lit_w, lit_p, lit_id, lit_stats] at h
  by_cases hs : nats i.keyword.val = [112, 114]
  · simp only [hs, decide_true, ite_true] at h
    simp (config := { decide := true }) only [ite_false, decide_false, Bool.false_eq_true] at h
    obtain ⟨⟨t, v1⟩, hrem, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, s1⟩, hck, h⟩ := bind_eq_ok h
    have hit := check_items s t r1 s1 hck
    right
    refine ⟨hs, t, v1, r1, s1, hrem, hck, ?_⟩
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    cases r1 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
      simp only at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp only [ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      exact ⟨rfl, Or.inl (by rw [hit])⟩
    | Ok u =>
      cases u
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
      simp only at h
      obtain ⟨⟨r2, o⟩, honce, h⟩ := bind_eq_ok h
      have hv : s'.valid = s1.valid ∧ s'.items.protocols = o := by
        obtain ⟨cf1, hcf1, h⟩ := bind_eq_ok h
        cases r2 <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1 <;>
          subst hcf1 <;> simp only at h <;> obtain ⟨_, _, h⟩ := bind_eq_ok h <;>
          simp only [ok.injEq, Prod.mk.injEq] at h <;> rw [← h.2] <;> exact ⟨rfl, rfl⟩
      refine ⟨hv.1, ?_⟩
      rcases once_out _ _ _ _ _ honce with ho | ho
      · left; rw [hv.2, ho, hit]
      · right; exact ⟨rfl, by rw [hv.2, ho]⟩
  · left
    simp only [hs, decide_false, Bool.false_eq_true, ite_false] at h
    crunch
    all_goals (simp at h; obtain ⟨_, h⟩ := h; subst h)
    all_goals exact ⟨rfl, rfl⟩

theorem ascii_pr : ascii "pr" = [112, 114] := by decide

/-- The protocols a router scan holds are the text of a `pr` line of `T` after the keyword and its
spaces, one `protoRead` reads (dir-spec §3.4.1, server-descriptor-format `proto`); its checked
cache holds only such texts. -/
def ProtoFrom (T : Str) (sc : dir.consensus.RouterScan) : Prop :=
  CacheOk sc ∧ ∀ t : Str, sc.items.protocols = some t → ∃ i : dir.lex.Item, StrIn i.line T ∧
    nats i.keyword.val = ascii "pr" ∧ t.val = i.args.val.dropWhile (fun y => isWs y.val) ∧
    ∃ n, protoRead (nats t.val) = .ok n

theorem router_item_protocols_from (T : Str) (ha : asciiBounded (nats T.val))
    (s : dir.consensus.RouterScan) (i : dir.lex.Item) (hs : ProtoFrom T s)
    (hin : StrIn i.line T) (hk : KasShape i) :
    OkSpec (dir.consensus.RouterScan.Insts.Anon_rpc_torDirLexSection.item s i)
      (fun x => ProtoFrom T x.2) := by
  refine (okSpec_iff _ _).mpr ?_
  rintro ⟨r, s'⟩ hx
  rcases router_item_protocols s i r s' hx with ⟨hv, he⟩ | ⟨hkw, t, v1, r1, s1, hrem, hck, hv, he⟩
  · refine ⟨fun t ht => hs.1 t (by rw [← hv]; exact ht), fun t ht => ?_⟩
    rw [he] at ht; exact hs.2 t ht
  · have hargs := item_args_ascii ha hin hk
    have ht := okSpec_of_eq (remaining_spec { rest := i.args } hargs) hrem
    have hta : asciiBounded (nats t.val) := by
      rw [ht]
      exact asciiBounded_infix (List.dropWhile_suffix _).isInfix hargs
    obtain ⟨hc1, hok⟩ := check_ok s t hta hs.1 r1 s1 hck
    refine ⟨fun t' ht' => hc1 t' (by rw [← hv]; exact ht'), fun t' ht' => ?_⟩
    rcases he with he | ⟨hr1, he⟩
    · rw [he] at ht'; exact hs.2 t' ht'
    · rw [he] at ht'; simp only [Option.some.injEq] at ht'; subst ht'
      exact ⟨i, hin, by rw [ascii_pr]; exact hkw, ht, hok hr1⟩

/-- An entry `router_status` returns, from a scan whose checked cache holds only texts
`protoRead` reads, has the protocols of a `pr` line of the text: its text after the keyword and
its spaces, which `protoRead` reads (dir-spec §3.4.1, server-descriptor-format `proto`). -/
theorem router_status_protocols (lexer : dir.lex.Lexer) (scan : dir.consensus.RouterScan)
    (rs : dir.consensus.RouterStatus) (l : dir.lex.Lexer) (sc : dir.consensus.RouterScan)
    (ha : asciiBounded (nats lexer.text.val)) (hc : CacheOk scan)
    (h : dir.consensus.router_status lexer scan = ok (.Ok rs, l, sc)) :
    ∃ i : dir.lex.Item, StrIn i.line lexer.text ∧ nats i.keyword.val = ascii "pr" ∧
      rs.protocols.val = i.args.val.dropWhile (fun y => isWs y.val) ∧
      ∃ n, protoRead (nats rs.protocols.val) = .ok n := by
  obtain ⟨l1, l2, s0, s1, hl1, hval, -, -, hp0, -, -, hsec, -, -, -, hp1, -⟩ :=
    router_status_section lexer scan rs l sc h
  have hP := (okSpec_of_eq (section_kas _ (ProtoFrom lexer.text) l1
    (fun s i hs hin hk => router_item_protocols_from lexer.text ha s i hs (hl1 ▸ hin) hk) s0
    ⟨fun t ht => hc t (by rw [← hval]; exact ht), by intro t ht; rw [hp0] at ht; cases ht⟩) hsec).2
  exact hP.2 rs.protocols hp1

/-- The cache premise of `router_status_protocols` holds of an empty cache, as a scan starts. -/
example (it : dir.consensus.RouterItems) : CacheOk { valid := alloc.vec.Vec.new Str, items := it } := by
  intro t ht; simp [alloc.vec.Vec.new] at ht

end AnonRpcTor.Proofs.Dir
