/-
The block decoder against RFC 1951, one decoder step at a time, on the slow path (a symbol is read
one code at a time). `InvS I ocap T C σ inp out s` relates the decoder's state, the unread input
and the output to a state `s` of the specification run on `I` with output cap `ocap`, and to `T`,
where that run ends. `step_sim` says each step keeps the relation and lowers the measure `μ`, or
stops where the specification stops, or waits for input or room.
-/

import Inflate.Proofs.Basic
import Inflate.Spec
import Inflate.Proofs.Huffman
import Inflate.Proofs.Adler32

open Inflate.Spec

namespace inflate_decoder

/-! ## The spec's bit reader, run on a state -/

/-- Bit `k` of the input: bits fill each byte from its least significant (RFC 1951 3.1.1). -/
def bitAt (input : ByteArray) (k : Nat) : Nat := (input.get! (k / 8)).toNat >>> (k % 8) &&& 1

/-- The `n` bits of the input from bit `pos`, the first as the least significant. -/
def bitsAt (input : ByteArray) (pos : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => bitsAt input pos n + bitAt input (pos + n) * 2 ^ n

/-- The fault the spec raises when the input runs out with `out` written. -/
def starveF (env : Env) (out : ByteArray) : Fault :=
  match env.cap with
  | some cap => if out.size > cap then .outputCap else .truncated
  | none => .truncated

/-- Where a read that runs out of input stops: every remaining bit read. -/
def starve {α : Type} (env : Env) (s : St) : EStateM.Result Fault St α :=
  .error (starveF env s.out) { s with bits := max s.bits (8 * env.input.size) }

theorem bind_run {α β : Type} (x : M α) (f : α → M β) (env : Env) (s : St) :
    (x >>= f) env s = match x env s with
      | .ok a s' => f a env s'
      | .error e s' => .error e s' := by
  cases h : x env s <;> simp [bind, ReaderT.bind, EStateM.bind, h]

theorem read_run (env : Env) (s : St) : (read : M Env) env s = .ok env s := rfl
theorem get_run (env : Env) (s : St) : (get : M St) env s = .ok s s := rfl
theorem set_run (env : Env) (s s' : St) : (set s' : M PUnit) env s = .ok () s' := rfl
theorem modify_run (g : St → St) (env : Env) (s : St) :
    (modify g : M PUnit) env s = .ok () (g s) := rfl

theorem pure_run {α : Type} (a : α) (env : Env) (s : St) : (pure a : M α) env s = .ok a s := rfl

theorem throw_run {α : Type} (f : Fault) (env : Env) (s : St) :
    (throw f : M α) env s = .error f s := rfl

theorem starved_run {α : Type} (env : Env) (s : St) :
    (starved : M α) env s = .error (starveF env s.out) s := by
  unfold starved over starveF
  simp only [bind_run, read_run]
  cases h : env.cap with
  | none => simp only [pure_run]; rfl
  | some c =>
    simp only [bind_run, get_run, pure_run]
    by_cases hc : s.out.size > c
    · simp [hc]; rfl
    · simp [hc]; rfl

theorem bitAt_lt (input : ByteArray) (k : Nat) : bitAt input k < 2 := by
  unfold bitAt; exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

theorem bit_run (env : Env) (s : St) :
    bit env s = if s.bits < 8 * env.input.size
      then .ok (bitAt env.input s.bits) { s with bits := s.bits + 1 } else starve env s := by
  unfold bit
  simp only [bind_run, read_run, get_run]
  by_cases h : s.bits < 8 * env.input.size
  · simp only [if_pos h, bind_run, set_run, pure_run]; rfl
  · simp only [if_neg h]
    rw [starved_run]; unfold starve
    obtain ⟨b, o⟩ := s
    simp only at h ⊢
    congr; omega

theorem bitsAt_succ (input : ByteArray) (pos n : Nat) :
    bitsAt input pos (n + 1) = bitAt input pos + 2 * bitsAt input (pos + 1) n := by
  induction n with
  | zero => simp [bitsAt]
  | succ n ih =>
    rw [bitsAt, ih, bitsAt, show pos + (n + 1) = pos + 1 + n by omega, pow_succ]
    ring

theorem bitsAt_lt (input : ByteArray) (pos n : Nat) : bitsAt input pos n < 2 ^ n := by
  induction n with
  | zero => simp [bitsAt]
  | succ n ih =>
    have := bitAt_lt input (pos + n)
    rw [bitsAt, pow_succ]
    have : bitAt input (pos + n) * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
    omega

/-- `field`'s loop from index `a`. -/
theorem field_loop (env : Env) (n a v : Nat) (s : St) (hs : s.bits ≤ 8 * env.input.size) :
    forIn (m := M) (List.range' a n) v (fun i r => do
        let b ← bit
        pure (ForInStep.yield (r + b <<< i))) env s =
      if s.bits + n ≤ 8 * env.input.size
      then .ok (v + bitsAt env.input s.bits n * 2 ^ a) { s with bits := s.bits + n }
      else starve env s := by
  induction n generalizing a v s with
  | zero =>
    simp only [List.range'_zero, List.forIn_nil, bitsAt, Nat.zero_mul, Nat.add_zero]
    rw [if_pos (by omega)]; rfl
  | succ n ih =>
    rw [List.range'_succ, List.forIn_cons, bind_run, bind_run, bit_run]
    by_cases h : s.bits < 8 * env.input.size
    · rw [if_pos h]
      simp only [pure_run]
      rw [ih _ _ _ (by simp only; omega)]
      by_cases h2 : s.bits + 1 + n ≤ 8 * env.input.size
      · rw [if_pos h2, if_pos (by omega), bitsAt_succ, Nat.shiftLeft_eq, pow_succ]
        congr 1
        · ring
        · simp only; congr 1; omega
      · rw [if_neg h2, if_neg (by omega)]
        unfold starve; congr 2; simp only; omega
    · rw [if_neg h, if_neg (by omega)]
      unfold starve
      obtain ⟨b, o⟩ := s
      simp only at h ⊢

theorem field_run (env : Env) (n : Nat) (s : St) (hs : s.bits ≤ 8 * env.input.size) :
    field n env s = if s.bits + n ≤ 8 * env.input.size
      then .ok (bitsAt env.input s.bits n) { s with bits := s.bits + n } else starve env s := by
  unfold field
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  rw [bind_run]
  have := field_loop env n 0 0 s hs
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at this ⊢
  rw [this]
  by_cases h : s.bits + n ≤ 8 * env.input.size
  · rw [if_pos h, if_pos h]; simp; rfl
  · rw [if_neg h, if_neg h]; rfl

end inflate_decoder

open Inflate.Spec

namespace inflate_decoder

/-! ## `Code.decode` reads the code `find` finds in the next bits -/

theorem bitsAt_add (input : ByteArray) (p i m : Nat) :
    bitsAt input p (i + m) = bitsAt input p i + 2 ^ i * bitsAt input (p + i) m := by
  induction m with
  | zero => simp [bitsAt]
  | succ m ih =>
    rw [← Nat.add_assoc, bitsAt, ih, bitsAt, Nat.pow_add, Nat.add_assoc p i m]
    ring

theorem bitsAt_bit (input : ByteArray) (p L i : Nat) (hi : i < L) :
    bitsAt input p L >>> i &&& 1 = bitAt input (p + i) := by
  obtain ⟨m, rfl⟩ : ∃ m, L = i + (m + 1) := ⟨L - i - 1, by omega⟩
  rw [bitsAt_add, bitsAt_succ, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  have hA := bitsAt_lt input p i
  have hb := bitAt_lt input (p + i)
  have ht : 0 < 2 ^ i := Nat.two_pow_pos i
  rw [Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt hA]
  omega

theorem findStep_some (code : Code) (hold : Nat) (v f i : Nat) (r : Nat × Nat) (l : List Nat) :
    l.foldl (findStep code hold) (v, f, i, some r) = (v, f, i, some r) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.foldl_cons, findStep]; exact ih

theorem findStep_len (code : Code) (hold : Nat) (k n v f i sym len : Nat)
    (h : ((List.range' k n).foldl (findStep code hold) (v, f, i, none)).2.2.2 = some (sym, len)) :
    k + 1 ≤ len := by
  induction n generalizing k v f i with
  | zero => simp at h
  | succ n ih =>
    rw [List.range'_succ, List.foldl_cons] at h
    simp only [findStep] at h
    split at h
    · rw [findStep_some] at h; simp at h; omega
    · have := ih _ _ _ _ h; omega

/-- `Code.decode`'s loop body, as its `do` block elaborates. -/
def decodeBody (code : Code) (len : Nat) (r : Option (Option Nat) × Nat × Nat × Nat) :
    M (ForInStep (Option (Option Nat) × Nat × Nat × Nat)) := do
  let b ← bit
  let value := r.2.1 ||| b
  let count := code.counts[len]!
  if value < r.2.2.1 + count then
    pure (ForInStep.done (some (some code.symbols[r.2.2.2 + (value - r.2.2.1)]!), value, r.2.2.1, r.2.2.2))
  else pure (ForInStep.yield (none, value <<< 1, (r.2.2.1 + count) <<< 1, r.2.2.2 + count))

theorem decode_loop (code : Code) (env : Env) (p L : Nat) (k n : Nat) (v f i : Nat) (s : St)
    (hkn : k + n ≤ L) (hp : s.bits = p + k) (hs : s.bits ≤ 8 * env.input.size) :
    forIn (m := M) (List.range' (k + 1) n) (none, v, f, i) (decodeBody code) env s =
      match (List.range' k n).foldl (findStep code (bitsAt env.input p L)) (v, f, i, none) with
      | (v', f', i', some (sym, len)) =>
        if p + len ≤ 8 * env.input.size
        then .ok (some (some sym), v', f', i') { s with bits := p + len } else starve env s
      | (v', f', i', none) =>
        if p + k + n ≤ 8 * env.input.size
        then .ok (none, v', f', i') { s with bits := p + k + n } else starve env s := by
  induction n generalizing k v f i s with
  | zero =>
    simp only [List.range'_zero, List.forIn_nil, List.foldl_nil, Nat.add_zero]
    rw [if_pos (by omega)]
    obtain ⟨b, o⟩ := s
    simp only at hp ⊢
    subst hp; rfl
  | succ n ih =>
    rw [List.range'_succ, List.forIn_cons]
    unfold decodeBody
    rw [bind_run, bind_run, bit_run]
    by_cases hb : s.bits < 8 * env.input.size
    · rw [if_pos hb, List.range'_succ, List.foldl_cons]
      simp only
      have hbit : bitAt env.input s.bits = bitsAt env.input p L >>> k &&& 1 := by
        rw [bitsAt_bit _ _ _ _ (by omega), hp]
      rw [hbit]
      simp only [findStep]
      by_cases hc : v ||| (bitsAt env.input p L >>> k &&& 1) < f + code.counts[k + 1]!
      · rw [if_pos hc, if_pos hc, findStep_some]
        simp only [pure_run]
        rw [if_pos (by omega)]
        simp only [hp, Nat.add_assoc]
      · rw [if_neg hc, if_neg hc]
        simp only [pure_run]
        erw [ih (k + 1) _ _ _ _ (by omega) (by simp only; omega) (by simp only; omega)]
        generalize List.foldl _ _ _ = st
        obtain ⟨v', f', i', o⟩ := st
        cases o with
        | some r =>
          obtain ⟨sym, len⟩ := r
          simp only
          split
          · rfl
          · unfold starve; simp only; congr 2; omega
        | none =>
          simp only [show p + (k + 1) + n = p + k + (n + 1) by omega]
          split
          · rfl
          · unfold starve; simp only; congr 2; omega
    · rw [if_neg hb]
      generalize hst : List.foldl _ _ (List.range' k (n + 1)) = st
      obtain ⟨v', f', i', o⟩ := st
      cases o with
      | some r =>
        obtain ⟨sym, len⟩ := r
        have := findStep_len code _ k (n + 1) v f i sym len (by rw [hst])
        simp only; rw [if_neg (by omega)]; unfold starve; rfl
      | none =>
        simp only; rw [if_neg (by omega)]; unfold starve; rfl

/-- `Code.decode` from bit `p` reads the code `find` finds in the next bits: its symbol after
its bits, `none` after the longest length's bits when no code matches, and the input's end when
those bits run past it. -/
theorem decode_run (code : Code) (env : Env) (s : St) (hs : s.bits ≤ 8 * env.input.size) :
    code.decode env s =
      match find code (bitsAt env.input s.bits (max code.longest 1)) with
      | some (sym, len) =>
        if s.bits + len ≤ 8 * env.input.size
        then .ok (some sym) { s with bits := s.bits + len } else starve env s
      | none =>
        if s.bits + max code.longest 1 ≤ 8 * env.input.size
        then .ok none { s with bits := s.bits + max code.longest 1 } else starve env s := by
  unfold Code.decode
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  rw [bind_run]
  have hL := decode_loop code env s.bits (max code.longest 1) 0 (max code.longest 1) 0 0 0 s
    (by omega) (by omega) hs
  simp only [Nat.add_sub_cancel, Nat.div_one, Nat.zero_add] at hL ⊢
  erw [hL]
  rw [find_eq, ← List.range_eq_range']
  generalize List.foldl _ _ _ = st
  obtain ⟨v', f', i', o⟩ := st
  cases o with
  | some r =>
    obtain ⟨sym, len⟩ := r
    simp only
    by_cases h : s.bits + len ≤ 8 * env.input.size
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h]; rfl
  | none =>
    simp only [Nat.add_zero]
    by_cases h : s.bits + max code.longest 1 ≤ 8 * env.input.size
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h]; rfl

end inflate_decoder

open Inflate.Spec

namespace inflate_decoder

/-! ## The spec's loops, one round at a time -/

/-- `n` rounds of a loop whose body ignores the index. -/
def rep {β : Type} (n : Nat) (b : β) (f : β → M (ForInStep β)) : M β :=
  forIn (List.replicate n ()) b (fun _ r => f r)

theorem forIn_range'_rep {β : Type} (a n : Nat) (b : β) (f : β → M (ForInStep β)) :
    forIn (m := M) (List.range' a n) b (fun _ r => f r) = rep n b f := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    unfold rep at *
    rw [List.range'_succ, List.forIn_cons, List.replicate_succ, List.forIn_cons]
    congr 1; funext st
    cases st with
    | done _ => rfl
    | yield b' => exact ih (a + 1) b'

theorem forIn_range_rep {β : Type} (n : Nat) (b : β) (f : β → M (ForInStep β)) :
    forIn (m := M) [:n] b (fun _ r => f r) = rep n b f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  exact forIn_range'_rep 0 n b f

theorem rep_zero {β : Type} (b : β) (f : β → M (ForInStep β)) : rep 0 b f = pure b := rfl

theorem rep_succ {β : Type} (n : Nat) (b : β) (f : β → M (ForInStep β)) :
    rep (n + 1) b f = f b >>= fun st => match st with
      | .done b' => pure b'
      | .yield b' => rep n b' f := by
  unfold rep; rw [List.replicate_succ, List.forIn_cons]
  congr 1

/-! ## Writes -/

theorem put_run (b : UInt8) (env : Env) (s : St) :
    put b env s = (match env.cap with
      | some cap => if s.out.size > cap then .error .outputCap s
        else .ok () { s with out := s.out.push b }
      | none => .ok () { s with out := s.out.push b }) := by
  unfold put
  simp only [bind_run, get_run, read_run]
  cases env.cap with
  | none => rfl
  | some c =>
    simp only
    by_cases h : s.out.size > c
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h]; rfl

/-! ## A compressed block's symbols -/

/-- One round of `codes`' loop. -/
def codesBody (l d : Code) : M (ForInStep (Option Unit × Unit)) := do
  let x ← l.decode
  match x with
  | some symbol =>
    if symbol < 256 then do
      put symbol.toUInt8
      pure (ForInStep.yield (none, ()))
    else if (symbol == 256) = true then pure (ForInStep.done (some (), ()))
    else if symbol ≥ 286 then do
      throw Fault.literalLengthCode
      pure (ForInStep.yield (none, ()))
    else do
      copyMatch symbol d
      pure (ForInStep.yield (none, ()))
  | _ => do
    throw Fault.literalLengthCode
    pure (ForInStep.yield (none, ()))

/-- `codes` with `n` rounds of its loop left. -/
def codesK (l d : Code) (n : Nat) : M Unit := do
  let r ← rep n (none, ()) (fun _ => codesBody l d)
  match r.1 with
  | some r => pure r
  | none => starved

theorem codes_eq (l d : Code) : codes l d = (do
    let e ← read
    codesK l d (8 * e.input.size + 1)) := by
  unfold codes codesK
  simp only [forIn_range_rep]
  congr 1; funext e; congr 1
  funext r; rcases r with ⟨a, b⟩; cases a <;> rfl

theorem codesK_succ (l d : Code) (n : Nat) (env : Env) (s : St) :
    codesK l d (n + 1) env s = match l.decode env s with
      | .ok (some sym) s1 =>
        if sym < 256 then (do put sym.toUInt8; codesK l d n) env s1
        else if sym = 256 then .ok () s1
        else if sym ≥ 286 then .error .literalLengthCode s1
        else (do copyMatch sym d; codesK l d n) env s1
      | .ok none s1 => .error .literalLengthCode s1
      | .error e s1 => .error e s1 := by
  unfold codesK
  rw [rep_succ]
  unfold codesBody
  simp only [bind_run]
  cases h : l.decode env s with
  | error e s1 => rfl
  | ok x s1 =>
    cases x with
    | none => rfl
    | some sym =>
      simp only
      by_cases h1 : sym < 256
      · simp only [if_pos h1, bind_run]
        cases put sym.toUInt8 env s1 <;> rfl
      · simp only [if_neg h1]
        by_cases h2 : sym = 256
        · subst h2; rfl
        · have h2' : (sym == 256) = false := by simp [h2]
          simp only [h2', if_neg h2, Bool.false_eq_true, if_false]
          by_cases h3 : sym ≥ 286
          · simp only [if_pos h3]; rfl
          · simp only [if_neg h3, bind_run]
            cases copyMatch sym d env s1 <;> rfl

/-! ## The blocks -/

/-- A block after its header: the type's decoder. -/
def blockOf (t : Nat) : M Unit :=
  match t with
  | 0 => stored
  | 1 => codes fixedLiterals fixedDistances
  | 2 => do
    let (literals, distances) ← dynamicCodes
    codes literals distances
  | _ => throw Fault.blockType

/-- `blocks` with `n` rounds of its loop left. -/
def blocksK (n : Nat) : M Unit := do
  let r ← rep n (none, ()) (fun _ => do
    let final ← bit
    let t ← field 2
    blockOf t
    if (final == 1) = true then pure (ForInStep.done (some (), ())) else pure (ForInStep.yield (none, ())))
  match r.1 with
  | some r => pure r
  | none => starved

theorem blocks_eq : blocks = (do
    let e ← read
    blocksK (8 * e.input.size + 1)) := by
  unfold blocks blocksK
  simp only [forIn_range_rep]
  congr 1; funext e
  have hbody : ∀ r : Option Unit × Unit, ((fun (_ : Option Unit × Unit) => (do
      let final ← bit
      let t ← field 2
      blockOf t
      if (final == 1) = true then pure (ForInStep.done (some (), ())) else pure (ForInStep.yield (none, ()))
      : M (ForInStep (Option Unit × Unit)))) r : M _) = (do
      let final ← bit
      let __do_lift ← field 2
      match __do_lift with
        | 0 => do
          stored
          if (final == 1) = true then pure (ForInStep.done (some (), ())) else pure (ForInStep.yield (none, ()))
        | 1 => do
          codes fixedLiterals fixedDistances
          if (final == 1) = true then pure (ForInStep.done (some (), ())) else pure (ForInStep.yield (none, ()))
        | 2 => do
          let __x ← dynamicCodes
          codes __x.1 __x.2
          if (final == 1) = true then pure (ForInStep.done (some (), ())) else pure (ForInStep.yield (none, ()))
        | _ => do
          throw Fault.blockType
          if (final == 1) = true then pure (ForInStep.done (some (), ())) else pure (ForInStep.yield (none, ())) :
        M (ForInStep (Option Unit × Unit))) := by
    intro r
    simp only
    congr 1; funext final; congr 1; funext t
    rcases t with _ | _ | _ | t
    · rfl
    · rfl
    · simp only [blockOf, bind_assoc]
    · rfl
  rw [funext hbody]
  congr 1; funext r; rcases r with ⟨a, b⟩; cases a <;> rfl

/-- What follows a block: nothing after the final one, the next block otherwise. -/
def afterBlock (last : Bool) (n : Nat) : M Unit := if last then pure () else blocksK n

theorem blocksK_succ (n : Nat) (env : Env) (s : St) :
    blocksK (n + 1) env s = (do
      let final ← bit
      let t ← field 2
      blockOf t
      afterBlock (final == 1) n) env s := by
  unfold blocksK
  rw [rep_succ]
  simp only [bind_run]
  cases bit env s with
  | error e s1 => rfl
  | ok final s1 =>
    simp only
    cases field 2 env s1 with
    | error e s2 => rfl
    | ok t s2 =>
      simp only
      cases blockOf t env s2 with
      | error e s3 => rfl
      | ok u s3 =>
        simp only [afterBlock]
        by_cases hf : (final == 1) = true
        · simp only [hf, if_true]; rfl
        · simp only [hf, Bool.false_eq_true, if_false, pure_run]
          unfold blocksK; rw [bind_run]

/-! ## A match -/

/-- A match's bytes, each the byte `d` back. -/
def cmLoop (len d : Nat) : M Unit := do
  let _ ← rep len PUnit.unit (fun _ => do
    let s ← get
    put (s.out.get! (s.out.size - d))
    pure (ForInStep.yield PUnit.unit))
  pure ()

/-- A match's distance check, then its bytes. -/
def cmCheck (len d : Nat) : M Unit := do
  let s ← get
  if d > s.out.size then throw Fault.distanceTooFarBack else cmLoop len d

/-- A match's room check, then the rest. -/
def cmCopy (len d : Nat) : M Unit := do
  let e ← read
  match e.cap with
  | some cap => do
    let s ← get
    if s.out.size > cap then throw Fault.outputCap else cmCheck len d
  | none => cmCheck len d

/-- A match from its distance code on. -/
def cmDist (len : Nat) (dist : Code) : M Unit := do
  let x ← dist.decode
  match x with
  | some code =>
    if code ≥ 30 then throw Fault.distanceCode
    else do
      let e ← field distanceExtra[code]!
      cmCopy len (distanceBase[code]! + e)
  | none => throw Fault.distanceCode

theorem copyMatch_run (sym : Nat) (dist : Code) (env : Env) (s : St) :
    copyMatch sym dist env s = (do
      let e ← field lengthExtra[sym - 257]!
      cmDist (lengthBase[sym - 257]! + e) dist) env s := by
  unfold copyMatch cmDist cmCopy cmCheck cmLoop
  simp only [bind_run, forIn_range_rep]
  cases field lengthExtra[sym - 257]! env s with
  | error e s1 => rfl
  | ok x s1 =>
    simp only
    cases dist.decode env s1 with
    | error e s2 => rfl
    | ok c s2 =>
      cases c with
      | none => rfl
      | some code =>
        simp only
        by_cases h30 : code ≥ 30
        · simp only [if_pos h30]; rfl
        · simp only [if_neg h30, bind_run]
          cases field distanceExtra[code]! env s2 with
          | error e s3 => rfl
          | ok y s3 =>
            simp only [read_run]
            cases env.cap with
            | none =>
              simp only [bind_run, get_run]
              by_cases hd : distanceBase[code]! + y > s3.out.size
              · simp only [if_pos hd]; rfl
              · simp only [if_neg hd]
            | some cap =>
              simp only [bind_run, get_run]
              by_cases hc : s3.out.size > cap
              · simp only [if_pos hc]; rfl
              · simp only [if_neg hc, bind_run, get_run]
                by_cases hd : distanceBase[code]! + y > s3.out.size
                · simp only [if_pos hd]; rfl
                · simp only [if_neg hd]

/-! ## A stored block -/

/-- One stored byte, after the room check. -/
def storedByte : M (ForInStep PUnit) := do
  let b ← byte
  put b.toUInt8
  pure (ForInStep.yield PUnit.unit)

/-- One round of the stored block's copy. -/
def storedBody : M (ForInStep PUnit) := do
  let e ← read
  match e.cap with
  | some cap => do
    let s ← get
    if s.out.size > cap then do
      throw Fault.outputCap
      storedByte
    else storedByte
  | _ => storedByte

/-- A stored block's `L` bytes. -/
def storedCopy (L : Nat) : M Unit := do
  let _ ← rep L PUnit.unit (fun _ => storedBody)
  pure ()

theorem stored_run (env : Env) (s : St) :
    stored env s = (do
      align
      let length ← field 16
      let complement ← field 16
      if (length != complement ^^^ 65535) = true then throw Fault.storedLengths
      else storedCopy length) env s := by
  unfold stored storedCopy storedBody storedByte
  simp only [bind_run, forIn_range_rep]
  cases align env s with
  | error e s1 => rfl
  | ok u s1 =>
    simp only
    cases field 16 env s1 with
    | error e s2 => rfl
    | ok length s2 =>
      simp only
      cases field 16 env s2 with
      | error e s3 => rfl
      | ok comp s3 =>
        simp only
        by_cases h : (length != comp ^^^ 65535) = true
        · simp only [h, if_true]; rfl
        · simp only [h, Bool.false_eq_true, if_false]
          rfl

theorem storedCopy_zero (env : Env) (s : St) : storedCopy 0 env s = .ok () s := rfl

theorem storedCopy_succ (L : Nat) (env : Env) (s : St) :
    storedCopy (L + 1) env s = (match env.cap with
      | some cap => if s.out.size > cap then .error .outputCap s
        else (do let b ← byte; put b.toUInt8; storedCopy L) env s
      | none => (do let b ← byte; put b.toUInt8; storedCopy L) env s) := by
  unfold storedCopy
  rw [rep_succ]
  unfold storedBody storedByte
  simp only [bind_run, read_run]
  cases env.cap with
  | none =>
    simp only [bind_run]
    cases byte env s with
    | error e s1 => rfl
    | ok b s1 =>
      simp only
      cases put b.toUInt8 env s1 <;> rfl
  | some cap =>
    simp only [bind_run, get_run]
    by_cases hc : s.out.size > cap
    · simp only [if_pos hc]; rfl
    · simp only [if_neg hc, bind_run]
      cases byte env s with
      | error e s1 => rfl
      | ok b s1 =>
        simp only
        cases put b.toUInt8 env s1 <;> rfl

theorem cmLoop_zero (d : Nat) (env : Env) (s : St) : cmLoop 0 d env s = .ok () s := rfl

theorem cmLoop_succ (len d : Nat) (env : Env) (s : St) :
    cmLoop (len + 1) d env s = (do put (s.out.get! (s.out.size - d)); cmLoop len d) env s := by
  unfold cmLoop
  rw [rep_succ]
  simp only [bind_run, get_run]
  cases put (s.out.get! (s.out.size - d)) env s <;> rfl

/-! ## A dynamic block's codes -/

/-- One code length code length, the `i`th in `codeLengthOrder`. -/
def clcBody (i : Nat) (cl : Array Nat) : M (ForInStep (Array Nat)) := do
  let v ← field 3
  pure (ForInStep.yield (cl.set! codeLengthOrder[i]! v))

/-- The code length code lengths from the `i`th, `n` of them. -/
def clcFrom (i n : Nat) (cl : Array Nat) : M (Array Nat) := forIn (List.range' i n) cl clcBody

/-- One round of the code lengths' loop. -/
def lensBody (code : Code) (total : Nat) (L : Array Nat) : M (ForInStep (Array Nat)) :=
  if L.size < total then do
    let L' ← codeLengthRun code L total
    pure (ForInStep.yield L')
  else pure (ForInStep.yield L)

/-- The checks after the code lengths, and the two codes. -/
def lensBuild (lc total : Nat) (L : Array Nat) : M (Code × Code) :=
  match Code.build (L.extract 0 lc) true with
  | some literals =>
    match Code.build (L.extract lc total) true with
    | some distances => pure (literals, distances)
    | _ => throw Fault.distancesSet
  | _ => throw Fault.literalLengthsSet

def lensFinish (lc total : Nat) (L : Array Nat) : M (Code × Code) :=
  if (L[256]! == 0) = true then do
    throw Fault.missingEndOfBlock
    lensBuild lc total L
  else lensBuild lc total L

/-- The code lengths with `m` rounds left from `L`, then the checks. -/
def lensK (code : Code) (lc total m : Nat) (L : Array Nat) : M (Code × Code) := do
  let L' ← rep m L (fun L => lensBody code total L)
  lensFinish lc total L'

/-- A dynamic block's codes after its counts, from the `have`th code length code length. -/
def dynFrom (lc dc cc h : Nat) (cl : Array Nat) : M (Code × Code) := do
  let cl ← clcFrom h (cc - h) cl
  match Code.build cl false with
  | some code => lensK code lc (lc + dc) (lc + dc) #[]
  | _ => throw Fault.codeLengthsSet

theorem dynamicCodes_run (env : Env) (s : St) :
    dynamicCodes env s = (do
      let a ← field 5
      let b ← field 5
      let c ← field 4
      if 257 + a > 286 ∨ 1 + b > 30 then throw Fault.symbolCounts
      else dynFrom (257 + a) (1 + b) (4 + c) 0 (Array.replicate 19 0)) env s := by
  unfold dynamicCodes dynFrom lensK lensFinish lensBuild lensBody clcFrom clcBody
  simp only [bind_run, forIn_range_rep, Std.Legacy.Range.forIn_eq_forIn_range', forIn_range'_rep,
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  cases field 5 env s with
  | error e s1 => rfl
  | ok a s1 =>
    simp only
    cases field 5 env s1 with
    | error e s2 => rfl
    | ok b s2 =>
      simp only
      cases field 4 env s2 with
      | error e s3 => rfl
      | ok c s3 =>
        simp only
        by_cases h : 257 + a > 286 ∨ 1 + b > 30
        · simp only [if_pos h]; rfl
        · simp only [if_neg h]
          rfl

theorem clcFrom_zero (i : Nat) (cl : Array Nat) (env : Env) (s : St) :
    clcFrom i 0 cl env s = .ok cl s := rfl

theorem clcFrom_succ (i n : Nat) (cl : Array Nat) (env : Env) (s : St) :
    clcFrom i (n + 1) cl env s =
      (do let v ← field 3; clcFrom (i + 1) n (cl.set! codeLengthOrder[i]! v)) env s := by
  unfold clcFrom
  rw [List.range'_succ, List.forIn_cons]
  unfold clcBody
  simp only [bind_run]
  cases field 3 env s <;> rfl

theorem lensK_succ (code : Code) (lc total m : Nat) (L : Array Nat) (env : Env) (s : St) :
    lensK code lc total (m + 1) L env s =
      (if L.size < total then (do
        let L' ← codeLengthRun code L total
        lensK code lc total m L') else lensK code lc total m L) env s := by
  unfold lensK
  rw [rep_succ]
  unfold lensBody
  by_cases h : L.size < total
  · simp only [if_pos h, bind_run]
    cases codeLengthRun code L total env s <;> rfl
  · simp only [if_neg h, bind_run, pure_run]

end inflate_decoder

open Aeneas Aeneas.Std Result
open Inflate.Spec

namespace inflate_decoder

/-! ## The Rust bit buffer against the spec's bit position -/

/-- The decoder's bit buffer and input slice against the whole input `I`: the slice is `I`'s
bytes from `c` on, and `hold` holds the `bits` bits of `I` from the spec's position `pos`, the
bits before byte `c`, and nothing above them. -/
structure Rd (I : ByteArray) (pos c : Nat) (hold : Std.U64) (bits : Std.U32) (input : Slice Std.U8) :
    Prop where
  at_ : pos + bits.val = 8 * c
  held : hold.val = bitsAt I pos bits.val
  fits : c + input.length ≤ I.size
  bytes : ∀ j < input.length, (input.val[j]!).val = (I.get! (c + j)).toNat

theorem byte_bits : ∀ x < 256,
    (x >>> 0 &&& 1) + (x >>> 1 &&& 1) * 2 + (x >>> 2 &&& 1) * 4 + (x >>> 3 &&& 1) * 8 +
      (x >>> 4 &&& 1) * 16 + (x >>> 5 &&& 1) * 32 + (x >>> 6 &&& 1) * 64 +
      (x >>> 7 &&& 1) * 128 = x := by decide +kernel

/-- A whole byte's bits are the byte. -/
theorem bitsAt_byte (I : ByteArray) (c : Nat) : bitsAt I (8 * c) 8 = (I.get! c).toNat := by
  have hb : (I.get! c).toNat < 256 := (I.get! c).toNat_lt
  have h : ∀ j < 8, bitAt I (8 * c + j) = (I.get! c).toNat >>> j &&& 1 := by
    intro j hj; unfold bitAt
    rw [show (8 * c + j) / 8 = c by omega, show (8 * c + j) % 8 = j by omega]
  have h0 : bitAt I (8 * c) = (I.get! c).toNat >>> 0 &&& 1 := h 0 (by omega)
  simp only [bitsAt, Nat.add_zero, h0, h 1 (by omega), h 2 (by omega),
    h 3 (by omega), h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]
  have := byte_bits _ hb
  simp only [Nat.pow_zero, Nat.mul_one, Nat.zero_add] at this ⊢
  omega

theorem bitsAt_push (I : ByteArray) (pos bits c : Nat) (h : pos + bits = 8 * c) :
    bitsAt I pos (bits + 8) = bitsAt I pos bits + (I.get! c).toNat * 2 ^ bits := by
  rw [bitsAt_add, h, bitsAt_byte]; ring

theorem u64_val_ext (x y : Std.U64) (h : x.val = y.val) : x = y := by
  cases x; cases y; simp only [UScalar.val] at h; congr; exact BitVec.eq_of_toNat_eq h

/-- `need` loads whole bytes until `hold` has `count` bits or the slice runs out. -/
def NeedPost (I : ByteArray) (pos c : Nat) (self : inflate.Inflate) (input : Slice Std.U8)
    (count : Std.U32) (b : Bool) (self' : inflate.Inflate) (input' : Slice Std.U8) : Prop :=
  ∃ k, k ≤ input.length ∧ input'.val = input.val.drop k ∧
    self' = { self with hold := self'.hold, bits := self'.bits } ∧
    self'.bits.val = self.bits.val + 8 * k ∧
    Rd I pos (c + k) self'.hold self'.bits input' ∧
    (b = true ↔ count.val ≤ self'.bits.val) ∧ (b = false → input'.length = 0) ∧
    (self.bits.val < count.val → self'.bits.val < count.val + 8) ∧
    (count.val ≤ self.bits.val → k = 0)

/-- The tuple `need`'s loop ends with. -/
abbrev needOut (b : Bool) (s : inflate.Inflate) (input : Slice Std.U8) :=
  (b, s.wrapper, s.mode, s.hold, s.bits, s.flags, s.last, s.length, s.distance, s.check,
    s.produced, s.block_start, s.after_long, s.counts, s.have, s.lengths, s.fixed, s.literals,
    s.distances, s.pairs, input)

theorem need_spec (I : ByteArray) (pos c : Nat) (self : inflate.Inflate) (input : Slice Std.U8)
    (count : Std.U32) (hc : count.val ≤ 40) (hrd : Rd I pos c self.hold self.bits input) :
    self.need input count ⦃ r => NeedPost I pos c self input count r.1 r.2.1 r.2.2 ⦄ := by
  unfold inflate.Inflate.need inflate.Inflate.need_loop
  have hloop : loop (fun (x : inflate.Inflate × Slice Std.U8) =>
      inflate.Inflate.need_loop.body count x.1 x.2) (self, input) ⦃ y =>
        ∃ b s' inp', y = needOut b s' inp' ∧ NeedPost I pos c self input count b s' inp' ⦄ := by
    refine loop_run _ (fun x : inflate.Inflate × Slice Std.U8 => x.2.length)
      (fun x => ∃ k, k ≤ input.length ∧ x.2.val = input.val.drop k ∧
        x.1 = { self with hold := x.1.hold, bits := x.1.bits } ∧
        x.1.bits.val = self.bits.val + 8 * k ∧ Rd I pos (c + k) x.1.hold x.1.bits x.2 ∧
        (self.bits.val < count.val → x.1.bits.val < count.val + 8) ∧
        (count.val ≤ self.bits.val → k = 0))
      (fun x y => ∃ b s' inp', y = needOut b s' inp' ∧ NeedPost I pos c self input count b s' inp')
      ?_ (self, input) ⟨0, by omega, by simp, rfl, by simp, by simpa using hrd,
        fun h => by simp only at h ⊢; omega, fun _ => rfl⟩
    rintro ⟨s1, inp1⟩ ⟨k, hk, hinp, hs1, hb1, hrd1, hlt1, hge1⟩
    dsimp only at hk hinp hs1 hb1 hrd1 hlt1 hge1 ⊢
    unfold inflate.Inflate.need_loop.body
    by_cases hlt : s1.bits < count
    · simp only [hlt, if_true]
      unfold core.slice.Slice.split_first
      split
      · rename_i hnil
        simp only [bind_ok, WP.spec_ok, Steps]
        refine ⟨false, s1, inp1, rfl, k, hk, hinp, hs1, hb1, hrd1, ?_,
          fun _ => by simp [Slice.length, hnil], hlt1, hge1⟩
        simp only [Bool.false_eq_true, false_iff, not_le]; exact hlt
      · rename_i a l hcons
        have hlt' : s1.bits.val < count.val := hlt
        have hlen : 0 < inp1.length := by simp [Slice.length, hcons]
        have ha : a.val = (I.get! (c + k)).toNat := by
          have := hrd1.bytes 0 hlen; simp [hcons] at this; simpa using this
        have hbits : s1.bits.val < 40 := by omega
        have hheld := hrd1.held
        have hhl : s1.hold.val < 2 ^ s1.bits.val := by rw [hheld]; exact bitsAt_lt _ _ _
        simp only [lift, bind_ok]
        step*
        simp only [Steps]
        have ea : (core.convert.num.FromU64U8.from a).val = a.val := by
          exact core.convert.num.FromU64U8.from_val_eq a
        have ha256 : a.val < 256 := a.hBounds
        have e1 : i1.val = a.val * 2 ^ s1.bits.val := by
          rw [i1_post, ea, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
          have : 2 ^ s1.bits.val ≤ 2 ^ 39 := Nat.pow_le_pow_right (by omega) (by omega)
          have : a.val * 2 ^ s1.bits.val < 256 * 2 ^ 39 := by
            calc a.val * 2 ^ s1.bits.val < 256 * 2 ^ s1.bits.val :=
                  Nat.mul_lt_mul_of_pos_right ha256 (Nat.two_pow_pos _)
              _ ≤ 256 * 2 ^ 39 := Nat.mul_le_mul_left _ this
          exact lt_of_lt_of_le this (by simp [U64.size, U64.numBits])
        have e2 : (s1.hold ||| i1).val = s1.hold.val + a.val * 2 ^ s1.bits.val := by
          rw [UScalar.val_or, e1, Nat.add_comm, ← Nat.shiftLeft_eq,
            Nat.shiftLeft_add_eq_or_of_lt hhl, Nat.lor_comm]
        have hl : (Slice.from l (by have := inp1.property; rw [hcons] at this; simp at this; omega) :
            Slice Std.U8).length + 1 = inp1.length := by
          simp [Slice.length, hcons, Slice.from_val]
        refine ⟨⟨k + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · have : inp1.length ≤ input.length - k := by
            have := congrArg List.length hinp; simp [Slice.length] at this ⊢; omega
          omega
        · rw [Slice.from_val, List.drop_add_one_eq_tail_drop, ← hinp, hcons]; rfl
        · rw [hs1]
        · rw [i3_post, hb1]; ring
        · refine ⟨?_, ?_, ?_, ?_⟩
          · rw [i3_post]; have := hrd1.at_; omega
          · rw [e2, i3_post, hheld, ha, bitsAt_push _ _ _ _ hrd1.at_]
          · have := hrd1.fits; omega
          · intro j hj
            have := hrd1.bytes (j + 1) (by omega)
            simp only [hcons, Slice.from_val] at this ⊢
            rw [show c + (k + 1) + j = c + k + (j + 1) by omega]
            simpa using this
        · intro _; rw [i3_post]; omega
        · intro hge; omega
        · omega
        · intro y hy; exact hy
    · simp only [hlt, if_false, WP.spec_ok, Steps]
      have hge : count.val ≤ s1.bits.val := by
        have : ¬ s1.bits.val < count.val := hlt; omega
      refine ⟨true, s1, inp1, rfl, k, hk, hinp, hs1, hb1, hrd1, by simpa using hge, by simp,
        hlt1, hge1⟩
  step*
  subst_vars; exact b_post1

theorem bitsAt_mod (I : ByteArray) (pos n b : Nat) (h : n ≤ b) :
    bitsAt I pos b % 2 ^ n = bitsAt I pos n := by
  obtain ⟨m, rfl⟩ : ∃ m, b = n + m := ⟨b - n, by omega⟩
  rw [bitsAt_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bitsAt_lt _ _ _)]

theorem bitsAt_shift (I : ByteArray) (pos n b : Nat) (h : n ≤ b) :
    bitsAt I pos b >>> n = bitsAt I (pos + n) (b - n) := by
  obtain ⟨m, rfl⟩ : ∃ m, b = n + m := ⟨b - n, by omega⟩
  rw [bitsAt_add, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos n),
    Nat.div_eq_of_lt (bitsAt_lt _ _ _), Nat.zero_add, Nat.add_sub_cancel_left]

/-- `peek` is the low `count` bits. -/
theorem peek_spec (self : inflate.Inflate) (count : Std.U32) (hc : count.val ≤ 32) :
    self.peek count ⦃ r => r.val = self.hold.val % 2 ^ count.val ⦄ := by
  unfold inflate.Inflate.peek
  have hp : 2 ^ count.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hc
  have hpos := Nat.two_pow_pos count.val
  step*
  · have e : i1.val = 2 ^ count.val - 1 := by
      rw [i1_post, i_post, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]
      exact lt_of_le_of_lt hp (by simp [U64.size, U64.numBits])
    rw [i2_post, UScalar.val_and, e, Nat.and_two_pow_sub_one_eq_mod]
    have := Nat.mod_lt self.hold.val hpos
    omega
  · rw [r_post]; simp only [core.result.Result.unwrap_or]
    have e : i1.val = 2 ^ count.val - 1 := by
      rw [i1_post, i_post, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]
      exact lt_of_le_of_lt hp (by simp [U64.size, U64.numBits])
    rw [UScalar.cast_val_eq, i2_post, UScalar.val_and, e, Nat.and_two_pow_sub_one_eq_mod]
    have := Nat.mod_lt self.hold.val hpos
    simp only [UScalarTy.numBits]
    omega

/-- `drop_bits` moves the position on by the bits it drops. -/
theorem drop_spec (I : ByteArray) (pos c : Nat) (self : inflate.Inflate) (input : Slice Std.U8)
    (count : Std.U32) (hcb : count.val ≤ self.bits.val) (hc : count.val < 64)
    (hrd : Rd I pos c self.hold self.bits input) :
    self.drop_bits count ⦃ r => r = { self with hold := r.hold, bits := r.bits } ∧
      r.bits.val = self.bits.val - count.val ∧
      Rd I (pos + count.val) c r.hold r.bits input ⦄ := by
  unfold inflate.Inflate.drop_bits
  step*
  refine ⟨i1_post, ?_, ?_, hrd.fits, hrd.bytes⟩
  · have := hrd.at_; omega
  · rw [i_post, hrd.held, i1_post, bitsAt_shift _ _ _ _ hcb]

/-- `take`: the next `count` bits after the position, once `hold` has them, or the slice used up
and the position kept. -/
def TakePost (I : ByteArray) (pos c : Nat) (self : inflate.Inflate) (input : Slice Std.U8)
    (count : Std.U32) (o : Option Std.U32) (self' : inflate.Inflate) (input' : Slice Std.U8) : Prop :=
  ∃ k, k ≤ input.length ∧ input'.val = input.val.drop k ∧
    self' = { self with hold := self'.hold, bits := self'.bits } ∧
    (self.bits.val < count.val → self.bits.val + 8 * k < count.val + 8) ∧
    (count.val ≤ self.bits.val → k = 0) ∧
    match o with
    | some v => v.val = bitsAt I pos count.val ∧ self'.bits.val + count.val = self.bits.val + 8 * k ∧
      Rd I (pos + count.val) (c + k) self'.hold self'.bits input'
    | none => input'.length = 0 ∧ self'.bits.val = self.bits.val + 8 * k ∧
      self'.bits.val < count.val ∧ Rd I pos (c + k) self'.hold self'.bits input'

theorem take_spec (I : ByteArray) (pos c : Nat) (self : inflate.Inflate) (input : Slice Std.U8)
    (count : Std.U32) (hc : count.val ≤ 32) (hrd : Rd I pos c self.hold self.bits input) :
    self.take input count ⦃ r => TakePost I pos c self input count r.1 r.2.1 r.2.2 ⦄ := by
  unfold inflate.Inflate.take
  apply WP.spec_bind (need_spec I pos c self input count (by omega) hrd)
  rintro ⟨b, s1, inp1⟩ ⟨k, hk, hinp, hs1, hb1, hrd1, hbt, hbf, hlt, hge⟩
  dsimp only at hinp hs1 hb1 hrd1 hbt hbf hlt
  cases b with
  | true =>
    have hcb : count.val ≤ s1.bits.val := hbt.mp rfl
    apply WP.spec_bind (peek_spec s1 count hc)
    intro v hv
    apply WP.spec_bind (drop_spec I pos (c + k) s1 inp1 count hcb (by omega) hrd1)
    rintro s2 ⟨hs2, hb2, hrd2⟩
    simp only [WP.spec_ok]
    refine ⟨k, hk, hinp, ?_, fun h => by omega, hge, ?_, by omega, hrd2⟩
    · rw [hs2, hs1]
    · rw [hv, hrd1.held, bitsAt_mod _ _ _ _ hcb]
  | false =>
    refine (WP.spec_ok ((none : Option Std.U32), s1, inp1)).mpr ?_
    have hlt' : s1.bits.val < count.val := by
      by_contra h; exact absurd (hbt.mpr (by omega)) (by simp)
    refine ⟨k, hk, hinp, hs1, fun h => by omega, hge, hbf rfl, hb1, hlt', hrd1⟩

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder

/-! ## The output buffer -/

theorem resize_prefix (l : List Std.U8) (n i : Nat) (x : Std.U8) (hi : i < n) (hl : i < l.length) :
    (l.resize n x)[i]! = l[i]! := by
  unfold List.resize
  simp only [ge_iff_le, Nat.zero_le, if_true]
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_append_left
    (by simp; omega), List.getElem?_take, if_pos hi]

/-- `ready` makes room for `count` bytes past `at` and keeps the bytes before it. -/
theorem ready_spec (o : output.Output) (count : Std.Usize) (h : o.at.val + count.val ≤ o.end.val)
    (hs : o.start.val ≤ o.at.val) (hend : o.end.val + 4112 ≤ Usize.max) :
    o.ready count ⦃ r => r.1.start = o.start ∧ r.1.at = o.at ∧ r.1.end = o.end ∧
      o.at.val + count.val ≤ r.1.bytes.length ∧
      (∀ i < o.at.val, i < o.bytes.length → r.1.bytes.val[i]! = o.bytes.val[i]!) ∧
      (o.at.val ≤ o.bytes.length → o.at.val ≤ r.1.bytes.length) ∧
      r.1.bytes.length ≤ max o.bytes.length o.end.val ⦄ := by
  unfold output.Output.ready
  have hsl : output.SLACK_BYTES.val = 16 := by simp [output.SLACK_BYTES]
  have hah : output.AHEAD_MAX_BYTES.val = 4096 := by simp [output.AHEAD_MAX_BYTES]
  step*
  case h2 => exact ⟨by scalar_tac, fun _ _ _ => trivial, id, le_max_left _ _⟩
  have hmin : ∀ a b : Std.Usize, (core.cmp.impls.OrdUsize.min a b).val = min a.val b.val := by
    intro a b; unfold core.cmp.impls.OrdUsize.min; split <;> scalar_tac
  have hv : v.length = i5.val := by simp [alloc.vec.Vec.length, v_post]
  have hi5 : o.at.val + count.val ≤ i5.val := by
    rw [i5_post, hmin, length_post, i4_post, i1_post]; omega
  refine ⟨by omega, fun i hi hil => ?_, fun _ => by omega, ?_⟩
  · rw [v_post]; exact resize_prefix _ _ _ _ (by omega) hil
  · rw [hv, i5_post, hmin]; omega

theorem vec_from_val (l : List Std.U8) (h : l.length ≤ Usize.max) :
    (({ slice := Slice.from l h } : alloc.vec.Vec Std.U8)).val = l := by
  show (Slice.from l h).val = l
  exact Slice.from_val _ _

theorem set_opt_some (l : List Std.U8) (i : Nat) (x : Std.U8) : l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => rfl
  | cons hd tl ih =>
    unfold List.set_opt
    by_cases h : i = 0
    · subst h; simp
    · rw [if_neg h, ih]; obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩; simp

/-- `push` writes the byte at `at` and moves `at` on. -/
theorem push_spec (o : output.Output) (b : Std.U8) (h : o.at.val < o.bytes.length) :
    o.push b ⦃ r => r.1 = { o with bytes := r.1.bytes, «at» := r.1.at } ∧ r.1.at.val = o.at.val + 1 ∧
      r.1.bytes.length = o.bytes.length ∧ r.1.bytes.val = o.bytes.val.set o.at.val b ⦄ := by
  unfold output.Output.push
  simp only [lift, alloc.vec.Vec.deref_mut, bind_ok, core.slice.Slice.get_mut,
    core.slice.index.Usize.get_mut]
  have hget : o.bytes.slice[o.at]? = some (o.bytes.val[o.at.val]'h) := by
    rw [Slice.getElem?_Usize_eq]; exact List.getElem?_eq_getElem h
  have hv : ({ slice := o.bytes.slice.set_opt o.at (some b) } : alloc.vec.Vec Std.U8).val =
      o.bytes.val.set o.at.val b := by
    show (o.bytes.slice.set_opt o.at (some b)).val = _
    rw [Slice.set_opt_val_eq, set_opt_some]; rfl
  step*
  · rw [hget]
    step*

/-- `extend` writes the slice's bytes from `at` on and moves `at` past them. -/
theorem extend_spec (o : output.Output) (src : Slice Std.U8)
    (h : o.at.val + src.length ≤ o.end.val) (hs : o.start.val ≤ o.at.val)
    (hal : o.at.val ≤ o.bytes.length) (hend : o.end.val + 4112 ≤ Usize.max) :
    o.extend src ⦃ r => r.1.start = o.start ∧ r.1.end = o.end ∧ r.1.at.val = o.at.val + src.length ∧
      r.1.at.val ≤ r.1.bytes.length ∧
      (∀ i < o.at.val, r.1.bytes.val[i]! = o.bytes.val[i]!) ∧
      (∀ j < src.length, r.1.bytes.val[o.at.val + j]! = src.val[j]!) ∧
      r.1.bytes.length ≤ max o.bytes.length o.end.val ⦄ := by
  unfold output.Output.extend
  apply WP.spec_bind (ready_spec o src.len (by simpa using h) hs hend)
  rintro ⟨o1, back1⟩ ⟨h1s, h1a, h1e, h1l, h1p, h1al, h1m⟩
  dsimp only at h1s h1a h1e h1l h1p h1al h1m ⊢
  step*
  simp only [lift, alloc.vec.Vec.deref_mut, bind_ok, core.slice.Slice.get_mut,
    core.slice.index.SliceIndexRangeUsizeSlice.get_mut]
  step*
  have hlen : src.len.val = src.length := by simp
  have ha : o1.at.val = o.at.val := by rw [h1a]
  rw [hlen] at h1l end_post
  have hc : o1.at ≤ «end» ∧ «end».val ≤ o1.bytes.slice.length := by
    constructor
    · scalar_tac
    · show «end».val ≤ o1.bytes.length; omega
  rw [if_pos hc]
  simp only [bind_ok]
  have hsl : (Slice.from (List.slice ↑o1.at ↑«end» ↑o1.bytes.slice) (by scalar_tac) : Slice Std.U8).length =
      src.length := by
    have hvl : o1.bytes.slice.val.length = o1.bytes.length := rfl
    have h2 : (List.slice ↑o1.at ↑«end» o1.bytes.slice.val).length = min (o1.bytes.length - o1.at.val)
        («end».val - o1.at.val) := by rw [List.slice_length, hvl]
    simp only [Slice.length, Slice.from_val, h2]
    have : src.length = src.val.length := rfl
    omega
  step*
  all_goals try subst x
  all_goals
    have hsrc : src.length = («end».val - o1.at.val) := by omega
    simp only [dif_pos hsrc]
    have hl2 : ((o1.bytes.slice.val).setSlice! o1.at.val src.val).length = o1.bytes.length := by
      rw [List.length_setSlice!]; rfl
  · simp only [UScalar.le_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length, vec_from_val]
    omega
  · refine ⟨h1s, h1e, by omega, ?_, ?_, ?_, ?_⟩
    · simp only [alloc.vec.Vec.length, vec_from_val]
      omega
    · intro i hi
      simp only [vec_from_val]
      rw [List.getElem!_eq_getElem?_getD, List.setSlice!_getElem?_prefix _ _ _ _ (by omega),
        ← List.getElem!_eq_getElem?_getD]
      exact h1p i hi (by omega)
    · intro j hj
      simp only [vec_from_val]
      have : src.length = src.val.length := rfl
      rw [List.getElem!_eq_getElem?_getD, List.setSlice!_getElem?_middle _ _ _ _
        ⟨by omega, by omega, by
          have hvl : o1.bytes.slice.val.length = o1.bytes.length := rfl
          rw [hvl]; omega⟩, ← List.getElem!_eq_getElem?_getD]
      congr 1; omega
    · simp only [alloc.vec.Vec.length, vec_from_val] at h1m hl2 ⊢
      rw [hl2]; exact h1m

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder

/-! ## A match's copy in the output buffer

`CopyPost b r tt d e`: `r` is `b` with each byte from `tt` up to `e` the one `d` back, in
order, which is RFC 1951's "copy `len` bytes from `d` back", overlapping allowed.
`CP b r lo t d` is the loop invariant: below `lo + d` the bytes are `b`'s, and in `[lo, t)`
bytes `d` apart agree, so the copy can read from any whole multiple of `d` back. -/

def CopyPost (b r : List Std.U8) (tt d e : Nat) : Prop :=
  r.length = b.length ∧ (∀ x < tt, r[x]! = b[x]!) ∧ (∀ x, tt ≤ x → x < e → r[x]! = r[x - d]!)

def CP (b r : List Std.U8) (lo t d : Nat) : Prop :=
  r.length = b.length ∧ (∀ x < lo + d, r[x]! = b[x]!) ∧
    (∀ x y, lo ≤ x → x < t → lo ≤ y → y < t → x % d = y % d → r[x]! = r[y]!)

theorem mod_eq_lt (x y d : Nat) (hx : y ≤ x) (hl : x < y + d) (h : x % d = y % d) : x = y := by
  have h1 : (x - y) % d = 0 := Nat.sub_mod_eq_zero_of_mod_eq h
  have h2 : x - y = 0 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h1) (by omega)
  omega

theorem cp_init (b : List Std.U8) (lo d : Nat) : CP b b lo (lo + d) d := by
  refine ⟨rfl, fun _ _ => rfl, fun x y hx1 hx2 hy1 hy2 h => ?_⟩
  rcases Nat.le_total y x with hle | hle
  · rw [mod_eq_lt x y d hle (by omega) h]
  · rw [mod_eq_lt y x d hle (by omega) h.symm]

theorem cp_mono (b r : List Std.U8) (lo t t' d : Nat) (h : t' ≤ t) (hc : CP b r lo t d) :
    CP b r lo t' d :=
  ⟨hc.1, hc.2.1, fun x y hx1 hx2 hy1 hy2 hm => hc.2.2 x y hx1 (by omega) hy1 (by omega) hm⟩

theorem add_mod_of_dvd (a D d : Nat) (h : D % d = 0) : (a + D) % d = a % d := by
  rw [Nat.add_mod, h, Nat.add_zero, Nat.mod_mod]

/-- Writing `N` bytes at `t`, each the byte `D` back, with `D` a multiple of `d`. -/
theorem cp_write (b r r' : List Std.U8) (lo t d D N : Nat) (hd : 1 ≤ d) (hlod : lo + d ≤ t)
    (hloD : lo + D ≤ t) (hDd : D % d = 0) (hN : N ≤ D) (hl : r'.length = r.length)
    (hpre : ∀ x < t, r'[x]! = r[x]!) (hnew : ∀ j < N, r'[t + j]! = r[t - D + j]!)
    (hc : CP b r lo t d) : CP b r' lo (t + N) d := by
  obtain ⟨h1, h2, h3⟩ := hc
  have hf : ∀ z, lo ≤ z → z < t + N →
      ∃ w, lo ≤ w ∧ w < t ∧ w % d = z % d ∧ r'[z]! = r[w]! := by
    intro z hz1 hz2
    rcases Nat.lt_or_ge z t with hlt | hge
    · exact ⟨z, hz1, hlt, rfl, hpre z hlt⟩
    · refine ⟨z - D, by omega, by omega, ?_, ?_⟩
      · have := add_mod_of_dvd (z - D) D d hDd
        rw [Nat.sub_add_cancel (by omega)] at this
        exact this.symm
      · have := hnew (z - t) (by omega)
        rw [show t + (z - t) = z by omega, show t - D + (z - t) = z - D by omega] at this
        exact this
  refine ⟨by omega, fun x hx => by rw [hpre x (by omega)]; exact h2 x hx, ?_⟩
  intro x y hx1 hx2 hy1 hy2 hm
  obtain ⟨wx, hw1, hw2, hw3, hw4⟩ := hf x hx1 hx2
  obtain ⟨wy, hv1, hv2, hv3, hv4⟩ := hf y hy1 hy2
  rw [hw4, hv4]
  exact h3 wx wy hw1 hw2 hv1 hv2 (by rw [hw3, hv3, hm])

theorem getElem!_set_ne (l : List Std.U8) (i j : Nat) (v : Std.U8) (h : j ≠ i) :
    (l.set i v)[j]! = l[j]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega)]

theorem getElem!_set_eq (l : List Std.U8) (i : Nat) (v : Std.U8) (h : i < l.length) :
    (l.set i v)[i]! = v := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]; rfl

theorem cp_set (b r : List Std.U8) (lo t d D : Nat) (hd : 1 ≤ d) (hlod : lo + d ≤ t)
    (hloD : lo + D ≤ t) (hDd : D % d = 0) (hD : 1 ≤ D) (ht : t < r.length)
    (hc : CP b r lo t d) : CP b (r.set t r[t - D]!) lo (t + 1) d :=
  cp_write b r _ lo t d D 1 hd hlod hloD hDd hD (by simp)
    (fun x hx => getElem!_set_ne _ _ _ _ (by omega))
    (fun j hj => by
      have : j = 0 := by omega
      subst this; simp only [Nat.add_zero]; exact getElem!_set_eq _ _ _ ht) hc

theorem cp_setSlice (b r : List Std.U8) (lo t d D N : Nat) (hd : 1 ≤ d) (hlod : lo + d ≤ t)
    (hloD : lo + D ≤ t) (hDd : D % d = 0) (hN : N ≤ D) (ht : t + N ≤ r.length)
    (hc : CP b r lo t d) :
    CP b (r.setSlice! t (r.slice (t - D) (t - D + N))) lo (t + N) d := by
  have hsl : (r.slice (t - D) (t - D + N)).length = N := by
    rw [List.slice_length]; omega
  refine cp_write b r _ lo t d D N hd hlod hloD hDd hN (by simp [List.length_setSlice!])
    (fun x hx => ?_) (fun j hj => ?_) hc
  · rw [List.getElem!_eq_getElem?_getD, List.setSlice!_getElem?_prefix _ _ _ _ hx,
      ← List.getElem!_eq_getElem?_getD]
  · rw [List.getElem!_eq_getElem?_getD, List.setSlice!_getElem?_middle _ _ _ _
      ⟨by omega, by omega, by omega⟩, ← List.getElem!_eq_getElem?_getD,
      show t + j - t = j by omega, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]

theorem cp_final (b r : List Std.U8) (tt d e : Nat) (hd : 1 ≤ d) (hdt : d ≤ tt)
    (hc : CP b r (tt - d) e d) : CopyPost b r tt d e := by
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨h1, fun x hx => h2 x (by omega), fun x hx1 hx2 => ?_⟩
  refine h3 x (x - d) (by omega) hx2 (by omega) (by omega) ?_
  have := add_mod_of_dvd (x - d) d d (Nat.mod_self d)
  rw [Nat.sub_add_cancel (by omega)] at this
  exact this

/-! ### The three kinds of copy loop -/

theorem bytes_leaf (bytes : Slice Std.U8) (fr tt e : Std.Usize) (b : List Std.U8) (lo d : Nat)
    (hd : 1 ≤ d) (hft : fr.val ≤ tt.val) (hDd : (tt.val - fr.val) % d = 0) (hD : fr.val < tt.val)
    (hlod : lo + d ≤ tt.val) (hloD : lo + (tt.val - fr.val) ≤ tt.val)
    (he : e.val ≤ bytes.length) (hte : tt.val ≤ e.val) (hc : CP b bytes.val lo tt.val d) :
    output.copy_back_loop1 bytes fr tt e ⦃ r => CP b r.val lo e.val d ⦄ := by
  unfold output.copy_back_loop1
  have key := loop_run (α := Slice Std.U8 × Std.Usize × Std.Usize) (β := Slice Std.U8)
    (fun x => output.copy_back_loop1.body e x.1 x.2.1 x.2.2)
    (fun x => e.val - x.2.2.val)
    (fun x => x.2.1.val + (tt.val - fr.val) = x.2.2.val ∧ tt.val ≤ x.2.2.val ∧ x.2.2.val ≤ e.val ∧
      x.1.length = bytes.length ∧ CP b x.1.val lo x.2.2.val d)
    (fun _ r => CP b r.val lo e.val d) ?_ (bytes, fr, tt) ⟨show fr.val + _ = tt.val by omega, le_refl _, hte, rfl, hc⟩
  · have hf : (fun (x : Slice Std.U8 × Std.Usize × Std.Usize) =>
        output.copy_back_loop1.body e x.1 x.2.1 x.2.2) =
        (fun x => match x with
          | (bytes1, from1, to1) => output.copy_back_loop1.body e bytes1 from1 to1) := by
      funext ⟨a, b, c⟩; rfl
    rw [hf] at key; exact key
  rintro ⟨s0, f1, t1⟩ ⟨hf, ht0, hte, hl, hp⟩
  dsimp only at hf ht0 hte hl hp ⊢
  unfold output.copy_back_loop1.body
  split
  · rename_i hlt
    have hlt' : t1.val < e.val := hlt
    have hl0 : s0.val.length = s0.length := rfl
    have hlen : t1.val < s0.val.length := by omega
    step*
    have hsv : s.val = s0.val.set t1.val s0.val[t1.val - (tt.val - fr.val)]! := by
      rw [s_post, Slice.set_val_eq, i_post, List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]
      simp only [Option.getD_some]; congr 2; omega
    have hsl : s.length = s0.length := by
      show s.val.length = s0.val.length
      rw [hsv, List.length_set]
    simp only [Steps]
    refine ⟨⟨by omega, by omega, by omega, by omega, ?_⟩, by omega, fun y hy => hy⟩
    rw [hsv, to1_post]
    exact cp_set b s0.val lo t1.val d _ hd (by omega) (by omega) hDd (by omega) hlen hp
  · rename_i hge
    have hge' : ¬ t1.val < e.val := hge
    simp only [WP.spec_ok, Steps]
    have : t1.val = e.val := by omega
    rw [← this]; exact hp

theorem words_leaf (N : Std.Usize) (bytes : Slice Std.U8) (fr tt e : Std.Usize) (b : List Std.U8)
    (lo d : Nat) (hd : 1 ≤ d) (hN1 : 1 ≤ N.val) (hft : fr.val ≤ tt.val)
    (hDd : (tt.val - fr.val) % d = 0) (hN : N.val ≤ tt.val - fr.val)
    (hlod : lo + d ≤ tt.val) (hloD : lo + (tt.val - fr.val) ≤ tt.val)
    (he : e.val + N.val ≤ bytes.length) (hte : tt.val ≤ e.val) (hc : CP b bytes.val lo tt.val d) :
    output.copy_words N bytes fr tt e ⦃ r => CP b r.val lo e.val d ⦄ := by
  unfold output.copy_words output.copy_words_loop
  have key := loop_run (α := Slice Std.U8 × Std.Usize × Std.Usize) (β := Slice Std.U8)
    (fun x => output.copy_words_loop.body N e x.1 x.2.1 x.2.2)
    (fun x => e.val + N.val - x.2.2.val)
    (fun x => x.2.1.val + (tt.val - fr.val) = x.2.2.val ∧ tt.val ≤ x.2.2.val ∧
      x.2.2.val < e.val + N.val ∧
      x.1.length = bytes.length ∧ CP b x.1.val lo x.2.2.val d)
    (fun _ r => CP b r.val lo e.val d) ?_ (bytes, fr, tt)
    ⟨show fr.val + _ = tt.val by omega, le_refl _, show tt.val < e.val + N.val by omega, rfl, hc⟩
  · have hf : (fun (x : Slice Std.U8 × Std.Usize × Std.Usize) =>
        output.copy_words_loop.body N e x.1 x.2.1 x.2.2) =
        (fun x => match x with
          | (bytes1, from1, to1) => output.copy_words_loop.body N e bytes1 from1 to1) := by
      funext ⟨a, b, c⟩; rfl
    rw [hf] at key; exact key
  rintro ⟨s0, f1, t1⟩ ⟨hf, ht0, hte, hl, hp⟩
  dsimp only at hf ht0 hte hl hp ⊢
  unfold output.copy_words_loop.body
  split
  · rename_i hlt
    have hlt' : t1.val < e.val := hlt
    have hl0 : s0.val.length = s0.length := rfl
    step*
    all_goals
      have hw : word.val = s.val := by
        rcases r with a | ⟨⟩
        · simp only at r_post; rw [word_post, core.result.Result.unwrap_or_ok]; exact r_post.1
        · simp only at r_post
          exact absurd (by rw [s_post1, i_post]; omega) r_post
      have hs2 : s2.val = s.val := by rw [s2_post, Array.to_slice, Slice.from_val]; exact hw
      have hsl : s.val.length = N.val := by
        rw [s_post, List.slice_length]; omega
    · show s1.val.length = s2.val.length
      rw [s1_post, hs2, hsl, List.slice_length]; omega
    · simp only [Steps]
      have hD : f1.val = t1.val - (tt.val - fr.val) := by omega
      have hnv : (index_mut_back s3).val =
          s0.val.setSlice! t1.val (s0.val.slice (t1.val - (tt.val - fr.val))
            (t1.val - (tt.val - fr.val) + N.val)) := by
        rw [s1_post2, Slice.setSlice!_val, s3_post, hs2, s_post, i_post, hD]
      have hnl : (index_mut_back s3).length = s0.length := by
        show (index_mut_back s3).val.length = s0.val.length
        rw [hnv, List.length_setSlice!]
      refine ⟨⟨by omega, by omega, by omega, by omega, ?_⟩, by omega, fun y hy => hy⟩
      rw [hnv, i1_post]
      exact cp_setSlice b s0.val lo t1.val d _ N.val hd (by omega) (by omega) hDd hN
        (by omega) hp
  · rename_i hge
    have hge' : ¬ t1.val < e.val := hge
    simp only [WP.spec_ok, Steps]
    exact cp_mono b s0.val lo t1.val e.val d (by omega) hp

abbrev RangeBytes := core.ops.range.Range Std.Usize × Slice Std.U8

/-- The first word of a short-distance match, a byte at a time from `d` back. -/
@[local step] theorem head_leaf (bytes : Slice Std.U8) (tt e dist : Std.Usize)
    (hd : 1 ≤ dist.val) (hdt : dist.val ≤ tt.val) (he : e.val ≤ bytes.length) (hte : tt.val ≤ e.val) :
    output.copy_back_loop0 { start := tt, «end» := e } bytes dist
      ⦃ r => r.length = bytes.length ∧ CP bytes.val r.val (tt.val - dist.val) e.val dist.val ⦄ := by
  unfold output.copy_back_loop0
  have hc := cp_init bytes.val (tt.val - dist.val) dist.val
  rw [Nat.sub_add_cancel hdt] at hc
  have key := loop_run (α := RangeBytes) (β := Slice Std.U8)
    (fun x => output.copy_back_loop0.body dist x.1 x.2)
    (fun x => e.val - x.1.start.val)
    (fun x => x.1.end = e ∧ tt.val ≤ x.1.start.val ∧ x.1.start.val ≤ e.val ∧
      x.2.length = bytes.length ∧ CP bytes.val x.2.val (tt.val - dist.val) x.1.start.val dist.val)
    (fun _ r => r.length = bytes.length ∧ CP bytes.val r.val (tt.val - dist.val) e.val dist.val)
    ?_ ({ start := tt, «end» := e }, bytes) ⟨rfl, le_refl _, hte, rfl, hc⟩
  · have hf : (fun (x : RangeBytes) => output.copy_back_loop0.body dist x.1 x.2) =
        (fun x => match x with | (iter1, bytes1) => output.copy_back_loop0.body dist iter1 bytes1) := by
      funext ⟨a, b⟩; rfl
    rw [hf] at key; exact key
  rintro ⟨it, s0⟩ ⟨hie, hts, hse, hl, hp⟩
  dsimp only at hie hts hse hl hp ⊢
  unfold output.copy_back_loop0.body
  step with core.iter.range.IteratorRange.next_UScalar_spec
    (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
    (by intro x; rfl) (by intro a b; rfl) it as ⟨o, it1, ho, he1⟩
  split
  · simp only [WP.spec_ok, Steps]
    have : ¬ it.start.val < it.end.val := by
      intro h; rw [ite_eq_left h] at ho; exact absurd ho.1 (by simp)
    rw [hie] at this
    have : it.start.val = e.val := by omega
    rw [← this]; exact ⟨hl, hp⟩
  · rename_i k
    have hlt : it.start.val < it.end.val := by
      by_contra h; rw [ite_eq_right h] at ho; exact absurd ho.1 (by simp)
    rw [ite_eq_left hlt] at ho
    obtain ⟨hk', hs1⟩ := ho
    simp only [Option.some.injEq] at hk'
    subst hk'
    rw [hie] at hlt
    have hl0 : s0.val.length = s0.length := rfl
    have hlen : it.start.val < s0.val.length := by omega
    step*
    have hsv : s.val = s0.val.set it.start.val s0.val[it.start.val - dist.val]! := by
      rw [s_post, Slice.set_val_eq, i1_post, List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]
      simp only [Option.getD_some]; congr 2
    have hsl : s.length = s0.length := by
      show s.val.length = s0.val.length
      rw [hsv, List.length_set]
    simp only [Steps]
    refine ⟨⟨by rw [he1, hie], by omega, by omega, by omega, ?_⟩, by omega, fun y hy => hy⟩
    rw [hsv, hs1]
    exact cp_set bytes.val s0.val _ it.start.val dist.val dist.val hd (by omega) (by omega)
      (Nat.mod_self _) hd hlen hp

theorem loop2_eq : output.copy_back_loop2 = output.copy_back_loop1 := by
  funext a b c e; rfl

theorem loop3_eq : output.copy_back_loop3 = output.copy_back_loop1 := by
  funext a b c e; rfl

theorem loop4_eq : output.copy_back_loop4 = output.copy_back_loop1 := by
  funext a b c e; rfl

theorem loop5_eq : output.copy_back_loop5 = output.copy_back_loop1 := by
  funext a b c e; rfl

theorem loop6_eq : output.copy_back_loop6 = output.copy_back_loop1 := by
  funext a b c e; rfl

theorem loop7_eq : output.copy_back_loop7 = output.copy_back_loop1 := by
  funext a b c e; rfl

theorem loop8_eq : output.copy_back_loop8 = output.copy_back_loop1 := by
  funext a b c e; rfl

theorem loop9_eq : output.copy_back_loop9 = output.copy_back_loop1 := by
  funext a b c e; rfl

theorem loop10_eq : output.copy_back_loop10 = output.copy_back_loop1 := by
  funext a b c e; rfl

theorem loop11_eq : output.copy_back_loop11 = output.copy_back_loop1 := by
  funext a b c e; rfl

theorem loop12_eq : output.copy_back_loop12 = output.copy_back_loop1 := by
  funext a b c e; rfl

theorem loop13_eq : output.copy_back_loop13 = output.copy_back_loop1 := by
  funext a b c e; rfl

theorem loop14_eq : output.copy_back_loop14 = output.copy_back_loop1 := by
  funext a b c e; rfl

theorem loop15_eq : output.copy_back_loop15 = output.copy_back_loop1 := by
  funext a b c e; rfl

theorem loop16_eq : output.copy_back_loop16 = output.copy_back_loop1 := by
  funext a b c e; rfl

theorem mod_of_eq (a b d : Nat) (h : a = b) (hb : b % d = 0) : a % d = 0 := by rw [h]; exact hb

@[local step] theorem nmo_spec (d : Std.Usize) (hd : 1 ≤ d.val) (hd8 : d.val < 8) :
    core.num.Usize.next_multiple_of 8#usize d ⦃ r => r.val % d.val = 0 ∧ 8 ≤ r.val ∧ r.val < 8 + d.val ⦄ := by
  unfold core.num.Usize.next_multiple_of
  rw [if_neg (by omega)]
  have h8 : (8#usize : Std.Usize).val = 8 := rfl
  simp only [h8]
  have hm : 8 % d.val < d.val := Nat.mod_lt _ (by omega)
  split
  · rename_i h0
    rw [if_pos (by scalar_tac)]
    simp only [WP.spec_ok]
    have hv : (⟨BitVec.ofNat _ 8⟩ : Std.Usize).val = 8 := by
      show (BitVec.ofNat _ 8).toNat = 8
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by scalar_tac)]
    rw [hv]; omega
  · rename_i h0
    rw [if_pos (by scalar_tac)]
    simp only [WP.spec_ok]
    have hv : (⟨BitVec.ofNat _ (8 + (d.val - 8 % d.val))⟩ : Std.Usize).val = 8 + (d.val - 8 % d.val) := by
      show (BitVec.ofNat _ _).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by scalar_tac)]
    rw [hv]
    refine ⟨?_, by omega, by omega⟩
    rw [show 8 + (d.val - 8 % d.val) = (8 - 8 % d.val) + d.val by omega, add_mod_of_dvd _ _ _ (Nat.mod_self _)]
    have := Nat.mod_add_div 8 d.val
    rw [show 8 - 8 % d.val = d.val * (8 / d.val) by omega, Nat.mul_mod_right]

set_option maxHeartbeats 4000000 in
/-- `copy_back` copies `count` bytes from `distance` back, overlap allowed (RFC 1951 3.2.3). -/
theorem copy_back_spec (bytes : Slice Std.U8) (tt dist count : Std.Usize) (hd : 1 ≤ dist.val)
    (hdt : dist.val ≤ tt.val) (hl : tt.val + count.val ≤ bytes.length)
    (hmax : bytes.length + 16 ≤ Usize.max) :
    output.copy_back bytes tt dist count ⦃ r => r.1.val = tt.val + count.val ∧
      CopyPost bytes.val r.2.val tt.val dist.val (tt.val + count.val) ⦄ := by
  unfold output.copy_back
  simp only [loop2_eq, loop3_eq, loop4_eq, loop5_eq, loop6_eq, loop7_eq, loop8_eq, loop9_eq, loop10_eq, loop11_eq, loop12_eq, loop13_eq, loop14_eq, loop15_eq, loop16_eq]
  have hW : output.WORD_BYTES = 8#usize := by unfold output.WORD_BYTES; rfl
  have hS : output.SLACK_BYTES = 16#usize := by unfold output.SLACK_BYTES; rfl
  simp only [hW, hS]
  have hc0 : CP bytes.val bytes.val (tt.val - dist.val) tt.val dist.val := by
    have := cp_init bytes.val (tt.val - dist.val) dist.val
    rwa [Nat.sub_add_cancel hdt] at this
  step*
  all_goals first
    | refine WP.spec_bind (words_leaf _ _ _ _ _ bytes.val (tt.val - dist.val) dist.val hd
        (by scalar_tac) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
    | refine WP.spec_bind (bytes_leaf _ _ _ _ bytes.val (tt.val - dist.val) dist.val hd
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  all_goals first
    | (intro r hr; simp only [WP.spec_ok]; exact ⟨by omega, cp_final _ _ _ _ _ hd hdt
        (by rw [show tt.val + count.val = i.val by omega]; exact hr)⟩)
    | exact mod_of_eq _ dist.val _ (by omega) (Nat.mod_self _)
    | exact mod_of_eq _ i5.val _ (by omega) i5_post
    | exact hc0
    | (have h := bytes1_post.2; rwa [show i4.val = to1.val by omega] at h)
    | scalar_tac

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## The Rust symbol decoder against `find` -/

theorem find_len_le (code : Code) (x s len : Nat) (h : find code x = some (s, len)) :
    len ≤ max code.longest 1 := by
  rw [find_fm, fm_some] at h
  obtain ⟨m, rfl, hm, -⟩ := h
  omega

/-- What `decodedOf` says with `b` bits held, from the code's match on the next
`max longest 1` bits. -/
theorem decodedOf_mod (code : Code) (H b : Nat) :
    decodedOf code (H % 2 ^ b) b =
      match find code (H % 2 ^ (max code.longest 1)) with
      | some (s, len) => if len ≤ b then .Symbol ⟨BitVec.ofNat _ s⟩ ⟨BitVec.ofNat _ len⟩ else .More
      | none => if max code.longest 1 ≤ b then .Invalid ⟨BitVec.ofNat _ (max code.longest 1)⟩
        else .More := by
  have hL : ∀ s len, find code (H % 2 ^ (max code.longest 1)) = some (s, len) ↔
      find code H = some (s, len) := by
    intro s len
    constructor
    · intro h; exact (find_mod code H _ s len (find_len_le code _ s len h)).mp h
    · intro h; exact (find_mod code H _ s len (find_len_le code _ s len h)).mpr h
  unfold decodedOf
  cases hH : find code H with
  | some p =>
    obtain ⟨s, len⟩ := p
    have h1 : find code (H % 2 ^ (max code.longest 1)) = some (s, len) := (hL s len).mpr hH
    rw [h1]
    have hlen := find_len_le code H s len hH
    by_cases hb : len ≤ b
    · rw [(find_mod code H b s len hb).mpr hH]
    · simp only []
      rw [if_neg hb]
      cases h2 : find code (H % 2 ^ b) with
      | none => simp only []; rw [if_neg (by omega)]
      | some q =>
        obtain ⟨s', len'⟩ := q
        simp only []
        rw [if_neg]
        intro hb'
        have := (find_mod code H b s' len' hb').mp h2
        rw [hH] at this
        simp only [Option.some.injEq, Prod.mk.injEq] at this
        omega
  | none =>
    have h1 : find code (H % 2 ^ (max code.longest 1)) = none := by
      cases h : find code (H % 2 ^ (max code.longest 1)) with
      | none => rfl
      | some q =>
        obtain ⟨s, len⟩ := q
        rw [(hL s len).mp h] at hH; cases hH
    rw [h1]
    cases h2 : find code (H % 2 ^ b) with
    | none => rfl
    | some q =>
      obtain ⟨s', len'⟩ := q
      simp only []
      have hb' : ¬ len' ≤ b := by
        intro hb'
        have := (find_mod code H b s' len' hb').mp h2
        rw [hH] at this; cases this
      rw [if_neg hb']
      have := find_len_le code _ s' len' h2
      rw [if_neg (by omega)]

/-- The table `decode` reads, and the error for a code that matches no symbol. -/
def tabOf : inflate.Table → inflate.Inflate → huffman.Huffman
  | .Literals, self => self.literals
  | .Distances, self => self.distances

def errOf : inflate.Table → Error
  | .Literals => .LiteralLengthCode
  | .Distances => .DistanceCode

def alphOf : inflate.Table → huffman.Alphabet
  | .Literals => .Literals
  | .Distances => .Distances

/-- `decode`'s result: the symbol of the next code when the held and given bits reach its end,
the table's error when they reach the longest length with no match, and otherwise `None` with
the input used up and the bits kept. -/
def DecPost (I : ByteArray) (pos c : Nat) (code : Code) (table : inflate.Table)
    (self : inflate.Inflate) (input : Slice Std.U8)
    (r : core.result.Result (Option Std.U16) Error) (self' : inflate.Inflate)
    (input' : Slice Std.U8) : Prop :=
  ∃ k, k ≤ input.length ∧ input'.val = input.val.drop k ∧
    self' = { self with hold := self'.hold, bits := self'.bits } ∧ self'.bits.val < 32 ∧
    match find code (bitsAt I pos (max code.longest 1)) with
    | some (s, len) =>
      if pos + len ≤ 8 * (c + input.length) then
        r = .Ok (some ⟨BitVec.ofNat _ s⟩) ∧ Rd I (pos + len) (c + k) self'.hold self'.bits input' ∧
          (k = 0 ∨ self'.bits.val < 8)
      else r = .Ok none ∧ input'.length = 0 ∧ Rd I pos (c + k) self'.hold self'.bits input'
    | none =>
      if pos + max code.longest 1 ≤ 8 * (c + input.length) then r = .Err (errOf table)
      else r = .Ok none ∧ input'.length = 0 ∧ Rd I pos (c + k) self'.hold self'.bits input'

abbrev DecState := inflate.Table × inflate.Inflate × Slice Std.U8

def DecInv (I : ByteArray) (pos c : Nat) (code : Code) (table : inflate.Table) (self : inflate.Inflate)
    (input : Slice Std.U8) (x : DecState) : Prop :=
  x.1 = table ∧ ∃ k, k ≤ input.length ∧ x.2.2.val = input.val.drop k ∧
    x.2.1 = { self with hold := x.2.1.hold, bits := x.2.1.bits } ∧ x.2.1.bits.val < 32 ∧
    Rd I pos (c + k) x.2.1.hold x.2.1.bits x.2.2 ∧
    (k = 0 ∨ ∀ s len, find code (bitsAt I pos (max code.longest 1)) = some (s, len) → x.2.1.bits.val < len + 8)

theorem decode_loop_spec (I : ByteArray) (pos c : Nat) (code : Code) (table : inflate.Table)
    (self : inflate.Inflate) (input : Slice Std.U8) (hb : self.bits.val < 32)
    (hlong : code.longest ≤ 15) (hbuilt : Built (tabOf table self) code (alphOf table))
    (hrd : Rd I pos c self.hold self.bits input) :
    inflate.Inflate.decode_loop table self input ⦃ r =>
      DecPost I pos c code table self input r.1 r.2.1 r.2.2 ⦄ := by
  have hdec : ∀ (hold : Std.U64) (bits : Std.U32),
      (tabOf table self).decode hold bits = ok (decodedOf code hold.val bits.val) :=
    fun hold bits => hbuilt.2.1 hold bits (by cases table <;> simp [alphOf])
  unfold inflate.Inflate.decode_loop
  have key := loop_run (α := DecState)
    (β := core.result.Result (Option Std.U16) Error × inflate.Inflate × Slice Std.U8)
    (fun x => inflate.Inflate.decode_loop.body x.1 x.2.1 x.2.2)
    (fun x => x.2.2.length)
    (DecInv I pos c code table self input)
    (fun _ r => DecPost I pos c code table self input r.1 r.2.1 r.2.2) ?_ (table, self, input)
    ⟨rfl, 0, by omega, by simp, by simp, hb, by simpa using hrd, Or.inl rfl⟩
  · have hf : (fun (x : DecState) => inflate.Inflate.decode_loop.body x.1 x.2.1 x.2.2) =
        (fun x => match x with
          | (table1, self1, input1) => inflate.Inflate.decode_loop.body table1 self1 input1) := by
      funext ⟨a, b, c⟩; rfl
    rw [hf] at key; exact key
  rintro ⟨t, σ, inp⟩ ⟨ht, k, hk, hinp, hσ, hbσ, hrdσ, hkz⟩
  dsimp only at ht hk hinp hσ hbσ hrdσ hkz ⊢
  subst ht
  have hil : inp.length = input.length - k := by
    have : inp.val.length = input.val.length - k := by rw [hinp, List.length_drop]
    exact this
  have hpos := hrdσ.at_
  have htab : tabOf t σ = tabOf t self := by rw [hσ]; cases t <;> rfl
  have hD : decodedOf code σ.hold.val σ.bits.val =
      match find code (bitsAt I pos (max code.longest 1)) with
      | some (s, len) => if len ≤ σ.bits.val then
          .Symbol ⟨BitVec.ofNat _ s⟩ ⟨BitVec.ofNat _ len⟩ else .More
      | none => if max code.longest 1 ≤ σ.bits.val then
          .Invalid ⟨BitVec.ofNat _ (max code.longest 1)⟩ else .More := by
    rw [hrdσ.held, ← bitsAt_mod I pos σ.bits.val (σ.bits.val + max code.longest 1) (by omega),
      decodedOf_mod, bitsAt_mod I pos _ _ (by omega)]
  have hdσ : (tabOf t σ).decode σ.hold σ.bits = ok (decodedOf code σ.hold.val σ.bits.val) := by
    rw [htab]; exact hdec _ _
  -- the `More` case: one more byte, or the input is used up
  have hmore : ∀ (need : Nat), σ.bits.val < need → need ≤ max code.longest 1 →
      (∀ s len, find code (bitsAt I pos (max code.longest 1)) = some (s, len) → need = len) →
      (find code (bitsAt I pos (max code.longest 1)) = none → need = max code.longest 1) →
      (do
        let i ← σ.bits + 1#u32
        let (b, self1, input1) ← σ.need inp i
        if b then ok (ControlFlow.cont (t, self1, input1))
        else ok (ControlFlow.done (core.result.Result.Ok none, self1, input1)))
        ⦃ cf => Steps (DecInv I pos c code t self input) (fun x => x.2.2.length)
          (fun x r => DecPost I pos c code t self input r.1 r.2.1 r.2.2) (t, σ, inp) cf ⦄ := by
    intro need hlt hle hs hn
    step*
    apply WP.spec_bind (need_spec I pos (c + k) σ inp i (by omega) hrdσ)
    rintro ⟨b, σ1, inp1⟩ ⟨k1, hk1, hinp1, hσ1, hb1, hrd1, hbt, hbf, hlt1, hge1⟩
    dsimp only at hk1 hinp1 hσ1 hb1 hrd1 hbt hbf hlt1 hge1
    have hil1 : inp1.length = inp.length - k1 := by
      have : inp1.val.length = inp.val.length - k1 := by rw [hinp1, List.length_drop]
      exact this
    cases b with
    | true =>
      have hc1 : i.val ≤ σ1.bits.val := hbt.mp rfl
      show (ok (ControlFlow.cont (t, σ1, inp1))) ⦃ _ ⦄
      simp only [WP.spec_ok, Steps]
      have hb1' : σ1.bits.val < 32 := by have := hlt1 (by omega); omega
      refine ⟨⟨rfl, k + k1, by omega, ?_, ?_, hb1', ?_,
        Or.inr (fun s' len' h => by show σ1.bits.val < len' + 8; have := hs s' len' h; have := hlt1 (by omega); omega)⟩, by
        show inp1.length < inp.length; omega, fun y hy => hy⟩
      · rw [hinp1, hinp, List.drop_drop]
      · rw [hσ1]; conv_lhs => rw [hσ]
      · rw [← Nat.add_assoc]; exact hrd1
    | false =>
      have hz := hbf rfl
      have hk0 : k1 = 0 := by
        have h1 : ¬ i.val ≤ σ1.bits.val := fun h => by cases hbt.mpr h
        omega
      subst hk0
      show (ok (ControlFlow.done (core.result.Result.Ok none, σ1, inp1))) ⦃ _ ⦄
      simp only [WP.spec_ok, Steps]
      refine ⟨k, by omega, by rw [hinp1, hinp, List.drop_zero], ?_, ?_, ?_⟩
      · rw [hσ1]; conv_lhs => rw [hσ]
      · have := hlt1 (by omega); omega
      · cases hf : find code (bitsAt I pos (max code.longest 1)) with
        | some p =>
          obtain ⟨s, len⟩ := p
          have := hs s len hf
          simp only []
          rw [if_neg (by omega)]
          exact ⟨by first | rfl | trivial, hz, by simpa using hrd1⟩
        | none =>
          have := hn hf
          simp only []
          rw [if_neg (by omega)]
          exact ⟨by first | rfl | trivial, hz, by simpa using hrd1⟩
  have hbody : inflate.Inflate.decode_loop.body t σ inp = (do
      match decodedOf code σ.hold.val σ.bits.val with
      | huffman.Decoded.Symbol symbol used =>
        let self1 ← inflate.Inflate.drop_bits σ used
        ok (ControlFlow.done (core.result.Result.Ok (some symbol), self1, inp))
      | huffman.Decoded.Invalid _ =>
        ok (ControlFlow.done (core.result.Result.Err (errOf t), σ, inp))
      | huffman.Decoded.More =>
        let i ← σ.bits + 1#u32
        let (b, self1, input1) ← inflate.Inflate.need σ inp i
        if b then ok (ControlFlow.cont (t, self1, input1))
        else ok (ControlFlow.done (core.result.Result.Ok none, self1, input1))) := by
    unfold inflate.Inflate.decode_loop.body
    cases t <;> simp only [tabOf] at hdσ <;> rw [hdσ, bind_ok] <;> rfl
  rw [hbody, hD]
  cases hf : find code (bitsAt I pos (max code.longest 1)) with
  | some p =>
    obtain ⟨s, len⟩ := p
    have hlenL := find_len_le code _ s len hf
    have hlen1 := find_pos code _ s len hf
    simp only []
    by_cases hlb : len ≤ σ.bits.val
    · rw [if_pos hlb]
      simp only []
      have hu : (⟨BitVec.ofNat _ len⟩ : Std.U32).val = len := by
        simp only [UScalar.val, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
      apply WP.spec_bind (drop_spec I pos (c + k) σ inp _ (by rw [hu]; exact hlb) (by rw [hu]; omega) hrdσ)
      rintro σ1 ⟨hσ1, hb1, hrd1⟩
      simp only [WP.spec_ok, Steps]
      rw [hu] at hb1
      refine ⟨k, hk, hinp, ?_, by omega, ?_⟩
      · rw [hσ1]; conv_lhs => rw [hσ]
      · rw [hf]
        simp only []
        rw [if_pos (by omega)]
        rw [hu] at hrd1
        exact ⟨trivial, hrd1, hkz.imp id (fun h => by have := h s len hf; omega)⟩
    · rw [if_neg hlb]
      exact hmore len (by omega) hlenL (fun s' len' h => by rw [hf] at h; cases h; rfl)
        (fun h => by rw [hf] at h; cases h)
  | none =>
    simp only []
    by_cases hlb : max code.longest 1 ≤ σ.bits.val
    · rw [if_pos hlb]
      simp only [WP.spec_ok, Steps]
      refine ⟨k, hk, hinp, hσ, hbσ, ?_⟩
      rw [hf]
      simp only []
      rw [if_pos (by omega)]
      trivial
    · rw [if_neg hlb]
      exact hmore (max code.longest 1) (by omega) (le_refl _)
        (fun s' len' h => by rw [hf] at h; cases h) (fun _ => rfl)

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## The relation between the decoder and the spec

The spec runs on the whole input `I` with no cap. The decoder has been given the input up to
byte `C`; `inp` is what is left of the last chunk, so it starts at byte `C - inp.length`. -/

abbrev envOf (I : ByteArray) (ocap : Option Nat) : Env := { input := I, cap := ocap }

def errF : Error → Fault
  | .HeaderCheck => .headerCheck | .Method => .method | .WindowSize => .windowSize
  | .Dictionary => .dictionary | .HeaderFlags => .headerFlags | .HeaderCrc => .headerCrc
  | .BlockType => .blockType | .StoredLengths => .storedLengths
  | .SymbolCounts => .symbolCounts | .CodeLengthsSet => .codeLengthsSet
  | .BitLengthRepeat => .bitLengthRepeat | .MissingEndOfBlock => .missingEndOfBlock
  | .LiteralLengthsSet => .literalLengthsSet | .DistancesSet => .distancesSet
  | .LiteralLengthCode => .literalLengthCode | .DistanceCode => .distanceCode
  | .DistanceTooFarBack => .distanceTooFarBack | .DataCheck => .dataCheck
  | .LengthCheck => .lengthCheck | .Truncated => .truncated | .OutputCap => .outputCap

/-- The output buffer against the spec's output `O`: the bytes below `at` end with `O`, at
least its last window of them. -/
structure OutRel (ocap : Option Nat) (B : Nat) (E : Nat × Nat) (out : output.Output) (produced : Std.U64) (O : ByteArray) : Prop where
  sa : out.start.val ≤ out.at.val
  ae : out.at.val ≤ out.end.val
  al : out.at.val ≤ out.bytes.length
  em : out.end.val + 8192 ≤ Usize.max
  lm : out.bytes.length + 16 ≤ Usize.max
  prod : produced.val = O.size
  win : min O.size 32768 ≤ out.at.val
  pr : O.size + (out.end.val - out.at.val) < 2 ^ 63
  cp : ∀ k, ocap = some k → O.size + (out.end.val - out.at.val) ≤ k + 1
  suf : ∀ x < out.at.val, out.at.val ≤ x + O.size → out.bytes.val[x]!.val = (O.get! (x + O.size - out.at.val)).toNat
  /-- `B` is how many bytes of the output precede the buffer's `at`: `at` and the output move
  together. -/
  ab : out.at.val + B = O.size
  /-- `E` is where the room starts and ends: no step moves them. -/
  en : out.end.val = E.2
  st : out.start.val = E.1

/-- Enough rounds left in a spec loop that it ends by input, not by rounds. -/
abbrev Fuel (I : ByteArray) (n : Nat) (s : St) : Prop := 8 * I.size < n + s.bits

/-- Every symbol a code decodes is below 288. -/
def SymLt (code : Code) : Prop := ∀ x sym len, find code x = some (sym, len) → sym < 288

theorem symbolsOf_lt (L : _root_.Array Nat) : ∀ x ∈ (symbolsOf L).toList, x < L.size := by
  have key : ∀ (ls : List Nat) (acc : _root_.Array Nat), (∀ x ∈ acc.toList, x < L.size) →
      ∀ x ∈ (ls.foldl (fun acc len => acc ++
        (List.filter (fun s => decide (len > 0 ∧ (L[s]! == len) = true)) (List.range L.size)).toArray)
        acc).toList, x < L.size := by
    intro ls
    induction ls with
    | nil => intro acc h; exact h
    | cons l ls ih =>
      intro acc h
      apply ih
      intro x hx
      simp only [_root_.Array.toList_append, List.mem_append, List.toList_toArray, List.mem_filter,
        List.mem_range] at hx
      rcases hx with hx | hx
      · exact h x hx
      · exact hx.1
  exact key _ _ (by simp)

/-- Every symbol a distance code decodes is below 32. -/
def DistLt (code : Code) : Prop := ∀ x sym len, find code x = some (sym, len) → sym < 32

theorem symLt_codeOf_le (L : _root_.Array Nat) (N : Nat) (hN : 0 < N) (h : L.size ≤ N) :
    ∀ x sym len, find (codeOf L) x = some (sym, len) → sym < N := by
  intro x sym len hf
  rw [find_fm, fm_some] at hf
  obtain ⟨m, -, -, -, -, rfl⟩ := hf
  unfold symAt
  simp only [codeOf]
  rw [getElem!_def]
  split
  · rename_i v hv
    have := symbolsOf_lt L v (by
      rw [_root_.Array.getElem?_eq_some_iff] at hv
      obtain ⟨hi, rfl⟩ := hv
      exact _root_.Array.getElem_mem_toList _)
    omega
  · show (0 : Nat) < N; omega

theorem symLt_codeOf (L : _root_.Array Nat) (h : L.size ≤ 288) : SymLt (codeOf L) :=
  symLt_codeOf_le L 288 (by omega) h

/-- Every string of bits starts with a code, or the code is at most one bit long: what
`Code.build` accepts. -/
def Cov (code : Code) : Prop := code.longest ≤ 1 ∨ ∀ x, ∃ s l, find code x = some (s, l)

/-- The two tables decode the two codes, and the pair table, when in use, the literal code. -/
def Lits (σ : inflate.Inflate) (lit dist : Code) : Prop :=
  Built σ.literals lit .Literals ∧ Built σ.distances dist .Distances ∧
    lit.longest ≤ 15 ∧ dist.longest ≤ 15 ∧ (SymLt lit ∧ Cov lit) ∧ DistLt dist ∧
    (σ.pairs.useful = true → PairsOf σ.pairs lit)

/-- A code length code as `Code.build` accepts it without the one-bit code: no codes, or every
string of bits starts with a code. -/
def ClComplete (code : Code) : Prop :=
  SymLt code ∧
    ((code.longest = 0 ∧ ∀ x, find code x = none) ∨
      (code.longest ≠ 0 ∧ ∀ x, ∃ s l, find code x = some (s, l)))

/-- The rest of the spec after the current block. -/
abbrev Aft (σ : inflate.Inflate) (n : Nat) : Unit → M Unit := fun _ => afterBlock σ.last n

/-- The rest of a compressed block after its current symbol. -/
abbrev Sym (σ : inflate.Inflate) (lit dist : Code) (m n : Nat) : Unit → M Unit :=
  fun _ => (codesK lit dist m >>= Aft σ n)

/-- The bits a table decode at `x` needs: the code's length, or the longest when none matches. -/
def needOf (code : Code) (x : Nat) : Nat :=
  match find code x with
  | some (_, len) => len
  | none => max code.longest 1

/-- What the spec has left to do, mode by mode; `T` is where it ends. -/
def ModeInv (I : ByteArray) (ocap : Option Nat) (T : EStateM.Result Fault St Unit) (σ : inflate.Inflate) (s : St) :
    Prop :=
  match σ.mode with
  | .Block => ∃ n, Fuel I n s ∧ T = afterBlock σ.last n (envOf I ocap) s
  | .Stored => ∃ n, Fuel I n s ∧ T = (stored >>= Aft σ n) (envOf I ocap) s
  | .Copy => ∃ n, Fuel I n s ∧ σ.bits.val = 0 ∧
      T = (storedCopy σ.length.val >>= Aft σ n) (envOf I ocap) s
  | .Table => ∃ n, Fuel I n s ∧ ¬ σ.fixed ∧
      T = (dynamicCodes >>= fun p => codes p.1 p.2 >>= Aft σ n) (envOf I ocap) s
  | .CodeLengthCodes => ∃ (n : Nat) (cl : _root_.Array Nat), Fuel I n s ∧ ¬ σ.fixed ∧
      257 ≤ σ.counts.literals.val ∧ σ.counts.literals.val ≤ 286 ∧
      1 ≤ σ.counts.distances.val ∧ σ.counts.distances.val ≤ 30 ∧
      4 ≤ σ.counts.codes.val ∧ σ.counts.codes.val ≤ 19 ∧ σ.have.val ≤ σ.counts.codes.val ∧
      cl.size = 19 ∧ (∀ j < 19, σ.lengths.val[j]!.val = cl[j]! ∧ cl[j]! < 8) ∧
      T = (dynFrom σ.counts.literals.val σ.counts.distances.val σ.counts.codes.val σ.have.val cl
        >>= fun p => codes p.1 p.2 >>= Aft σ n) (envOf I ocap) s
  | .CodeLengths => ∃ (n : Nat) (code : Code) (m : Nat) (L : _root_.Array Nat), Fuel I n s ∧ ¬ σ.fixed ∧
      257 ≤ σ.counts.literals.val ∧ σ.counts.literals.val ≤ 286 ∧
      1 ≤ σ.counts.distances.val ∧ σ.counts.distances.val ≤ 30 ∧
      Built σ.distances code .CodeLengths ∧ code.longest ≤ 7 ∧ ClComplete code ∧
      L.size = σ.have.val ∧ L.size ≤ σ.counts.literals.val + σ.counts.distances.val ∧
      (∀ j < L.size, σ.lengths.val[j]!.val = L[j]! ∧ L[j]! ≤ 15) ∧
      σ.counts.literals.val + σ.counts.distances.val ≤ m + L.size ∧
      (σ.bits.val < 8 ∨ (L.size < σ.counts.literals.val + σ.counts.distances.val ∧
        σ.bits.val < needOf code (bitsAt I s.bits (max code.longest 1)) + 8)) ∧
      T = (lensK code σ.counts.literals.val (σ.counts.literals.val + σ.counts.distances.val) m L
        >>= fun p => codes p.1 p.2 >>= Aft σ n) (envOf I ocap) s
  | .Symbol => ∃ n lit dist m, Fuel I n s ∧ Fuel I m s ∧ Lits σ lit dist ∧
      T = (codesK lit dist m >>= Aft σ n) (envOf I ocap) s
  | .Literal b => ∃ n lit dist m, Fuel I n s ∧ Fuel I m s ∧ Lits σ lit dist ∧
      T = (put (UInt8.ofNat b.val) >>= Sym σ lit dist m n) (envOf I ocap) s
  | .LengthExtra e => ∃ n lit dist m, Fuel I n s ∧ Fuel I m s ∧ Lits σ lit dist ∧
      e.val < 16 ∧ 3 ≤ σ.length.val ∧ σ.length.val + 2 ^ e.val ≤ 259 ∧
      T = (field e.val >>= fun x => cmDist (σ.length.val + x) dist >>= Sym σ lit dist m n)
        (envOf I ocap) s
  | .Distance => ∃ n lit dist m, Fuel I n s ∧ Fuel I m s ∧ Lits σ lit dist ∧
      3 ≤ σ.length.val ∧ σ.length.val ≤ 258 ∧
      T = (cmDist σ.length.val dist >>= Sym σ lit dist m n) (envOf I ocap) s
  | .DistanceExtra e => ∃ n lit dist m, Fuel I n s ∧ Fuel I m s ∧ Lits σ lit dist ∧
      3 ≤ σ.length.val ∧ σ.length.val ≤ 258 ∧ e.val < 16 ∧ 1 ≤ σ.distance.val ∧
      σ.distance.val + 2 ^ e.val ≤ 32769 ∧
      T = (field e.val >>= fun x => cmCopy σ.length.val (σ.distance.val + x)
        >>= Sym σ lit dist m n) (envOf I ocap) s
  | .Match => ∃ n lit dist m, Fuel I n s ∧ Fuel I m s ∧ Lits σ lit dist ∧
      1 ≤ σ.length.val ∧ σ.length.val ≤ 258 ∧ 1 ≤ σ.distance.val ∧ σ.distance.val ≤ 32768 ∧
      T = (cmCopy σ.length.val σ.distance.val >>= Sym σ lit dist m n) (envOf I ocap) s
  | _ => False

/-- Fewer than eight bits are held unless the decoder waits inside an item: a code it lacks bits
for, or extra bits. The fast path, which starts from the byte boundary at or before the held
bits, needs it. The code lengths' wait is in `ModeInv`, which names their code. -/
def Lo (σ : inflate.Inflate) : Prop :=
  σ.bits.val < 8 ∨
  match σ.mode with
  | .Symbol => σ.literals.decode σ.hold σ.bits = ok .More
  | .Distance => σ.distances.decode σ.hold σ.bits = ok .More
  | .LengthExtra e => σ.bits.val < e.val
  | .DistanceExtra e => σ.bits.val < e.val
  | .Table => σ.bits.val < 14
  | .Block | .CodeLengthCodes | .Literal _ | .Match => False
  | _ => True

/-- The checksum and the wrapper, which only the header, the trailer and the checksum pass
change, are those of `Kd`. -/
abbrev Ck (Kd σ : inflate.Inflate) : Prop := σ.check = Kd.check ∧ σ.wrapper = Kd.wrapper

/-- The whole relation, with the spec state `s` named. -/
structure InvS (I : ByteArray) (ocap : Option Nat) (B : Nat) (E : Nat × Nat) (Kd : inflate.Inflate) (T : EStateM.Result Fault St Unit) (C : Nat)
    (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output) (s : St) : Prop where
  len : inp.length ≤ C
  fits : C ≤ I.size
  rd : Rd I s.bits (C - inp.length) σ.hold σ.bits inp
  bits : σ.bits.val < 32
  out : OutRel ocap B E out σ.produced s.out
  fixed : σ.fixed = true → Lits σ fixedLiterals fixedDistances
  mode : ModeInv I ocap T σ s
  lo : Lo σ
  ck : Ck Kd σ

def rank : inflate.Mode → Nat
  | .LengthExtra _ | .DistanceExtra _ | .Copy | .CodeLengths => 1
  | .CodeLengthCodes => 2
  | _ => 0

/-- Each step that does not stop lowers this: it reads a bit, writes a byte, or moves down. -/
def μ (I : ByteArray) (σ : inflate.Inflate) (out : output.Output) (s : St) : Nat :=
  3 * (8 * I.size - s.bits) + 3 * (out.end.val - out.at.val) + rank σ.mode

/-- What one step of the decoder does to the relation. -/
def After (I : ByteArray) (ocap : Option Nat) (B : Nat) (E : Nat × Nat) (Kd : inflate.Inflate) (T : EStateM.Result Fault St Unit) (C : Nat)
    (σ : inflate.Inflate) (out : output.Output) (s : St)
    (r : core.result.Result inflate.Step Error) (σ' : inflate.Inflate) (inp' : Slice Std.U8)
    (out' : output.Output) : Prop :=
  match r with
  | .Err e => ∃ s', T = .error (errF e) s'
  | .Ok .Wait => ∃ s', InvS I ocap B E Kd T C σ' inp' out' s' ∧ σ'.mode = σ.mode ∧
      ((inp'.length = 0 ∧ (C = I.size → ∃ s'', T = .error (starveF (envOf I ocap) s'.out) s'')) ∨
        (out'.at = out'.end ∧ ∀ k, ocap = some k → k < s'.out.size → ∃ s'', T = .error .outputCap s''))
  | .Ok (.Next .Check) => ∃ s', T = .ok () s' ∧ s'.bits ≤ 8 * I.size ∧
      Rd I ((s'.bits + 7) / 8 * 8) (C - inp'.length) σ'.hold σ'.bits inp' ∧
      σ'.bits.val = 0 ∧ inp'.length ≤ C ∧ OutRel ocap B E out' σ'.produced s'.out ∧ Ck Kd σ'
  | .Ok (.Next m) => ∃ s', InvS I ocap B E Kd T C { σ' with mode := m } inp' out' s' ∧
      μ I { σ' with mode := m } out' s' < μ I σ out s

/-- What a code's table decodes from held bits, by the code's match on the bits at the position. -/
theorem decodedOf_rd (code : Code) (I : ByteArray) (P c : Nat) (hold : Std.U64) (bits : Std.U32)
    (inp : Slice Std.U8) (hrd : Rd I P c hold bits inp) :
    decodedOf code hold.val bits.val =
      match find code (bitsAt I P (max code.longest 1)) with
      | some (s, len) => if len ≤ bits.val then .Symbol ⟨BitVec.ofNat _ s⟩ ⟨BitVec.ofNat _ len⟩ else .More
      | none => if max code.longest 1 ≤ bits.val then .Invalid ⟨BitVec.ofNat _ (max code.longest 1)⟩
        else .More := by
  rw [hrd.held, ← bitsAt_mod I P bits.val (bits.val + max code.longest 1) (by omega),
    decodedOf_mod, bitsAt_mod I P _ _ (by omega)]
  try rfl

/-- Fewer bits held than the code at the position has. -/
def Pend (I : ByteArray) (P : Nat) (code : Code) (b : Nat) : Prop :=
  match find code (bitsAt I P (max code.longest 1)) with
  | some (_, len) => b < len
  | none => b < max code.longest 1

theorem more_iff (code : Code) (I : ByteArray) (P c : Nat) (hold : Std.U64) (bits : Std.U32)
    (inp : Slice Std.U8) (hrd : Rd I P c hold bits inp) :
    decodedOf code hold.val bits.val = .More ↔ Pend I P code bits.val := by
  rw [decodedOf_rd code I P c hold bits inp hrd]
  unfold Pend
  cases find code (bitsAt I P (max code.longest 1)) with
  | some p =>
    obtain ⟨_, len⟩ := p
    by_cases h : len ≤ bits.val
    · simp only [if_pos h]; constructor <;> intro h' <;> first | omega | cases h'
    · simp only [if_neg h]; constructor <;> intro <;> first | trivial | omega
  | none =>
    by_cases h : max code.longest 1 ≤ bits.val
    · simp only [if_pos h]; constructor <;> intro h' <;> first | omega | cases h'
    · simp only [if_neg h]; constructor <;> intro <;> first | trivial | omega

/-- A table that waits for more bits, against the code it decodes. -/
theorem tab_more_iff (h : huffman.Huffman) (code : Code) (a : huffman.Alphabet) (hb : Built h code a)
    (ha : a ≠ .CodeLengths) (I : ByteArray) (P c : Nat) (hold : Std.U64) (bits : Std.U32)
    (inp : Slice Std.U8) (hrd : Rd I P c hold bits inp) :
    h.decode hold bits = ok .More ↔ Pend I P code bits.val := by
  rw [hb.2.1 hold bits (fun h' => absurd h' ha), ← more_iff code I P c hold bits inp hrd]
  constructor
  · intro h'; simpa using h'
  · intro h'; rw [h']

set_option hygiene false in
/-- `Lo` from the bits held, or for a mode that does not ask it. -/
macro "lo_tac" : tactic => `(tactic| first
  | (left; dsimp only; omega) | (right; trivial) | (left; omega) | (right; dsimp only; omega)
  | (unfold Lo; dsimp only; simp only [hm]; omega) | (unfold Lo; dsimp only; simp [hm]))

set_option hygiene false in
/-- `Ck` of a decoder state whose checksum and wrapper are an earlier one's. -/
macro "ck_tac" : tactic => `(tactic| first
  | assumption | exact h.ck | exact hI.ck | exact hI'.ck | exact hck
  | (rw [hσ]; assumption) | (rw [hσ1]; assumption) | (rw [hσ]; exact hI.ck) | (rw [hσ1]; exact hI.ck))

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## Spec facts for the block header -/

theorem afterBlock_true (n : Nat) (env : Env) (s : St) : afterBlock true n env s = .ok () s := rfl

theorem afterBlock_false (n : Nat) : afterBlock false n = blocksK n := rfl

theorem starve_truncated {α : Type} (I : ByteArray) (s : St) :
    ∃ s', (starve (envOf I ocap) s : EStateM.Result Fault St α) = .error (starveF (envOf I ocap) s.out) s' :=
  ⟨_, rfl⟩

theorem blocksK_short (I : ByteArray) (n : Nat) (s : St) (hs : s.bits ≤ 8 * I.size)
    (h3 : 8 * I.size < s.bits + 3) :
    ∃ s', blocksK (n + 1) (envOf I ocap) s = .error (starveF (envOf I ocap) s.out) s' := by
  rw [blocksK_succ]
  simp only [bind_run, bit_run]
  by_cases hb : s.bits < 8 * (envOf I ocap).input.size
  · rw [if_pos hb]
    dsimp only
    rw [field_run (envOf I ocap) 2 { bits := s.bits + 1, out := s.out } (by simp only [envOf] at hb ⊢; omega),
      if_neg (by first | omega | (simp only [envOf]; omega))]
    exact ⟨_, rfl⟩
  · rw [if_neg hb]; exact ⟨_, rfl⟩

theorem blocksK_header (I : ByteArray) (n : Nat) (s : St) (h3 : s.bits + 3 ≤ 8 * I.size) :
    blocksK (n + 1) (envOf I ocap) s =
      (blockOf (bitsAt I (s.bits + 1) 2) >>= fun _ => afterBlock (bitAt I s.bits == 1) n)
        (envOf I ocap) { s with bits := s.bits + 3 } := by
  rw [blocksK_succ]
  simp only [bind_run, bit_run]
  rw [if_pos (by first | omega | (simp only [envOf]; omega))]
  dsimp only
  rw [field_run (envOf I ocap) 2 { bits := s.bits + 1, out := s.out } (by first | omega | (simp only [envOf]; omega)),
    if_pos (by first | omega | (simp only [envOf]; omega))]
  try simp only [Nat.add_assoc]

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

theorem huffman_clone (h : huffman.Huffman) : huffman.Huffman.Insts.CoreCloneClone.clone h = ok h := by
  unfold huffman.Huffman.Insts.CoreCloneClone.clone huffman.Alphabet.Insts.CoreCloneClone.clone
  have hc : ∀ {T : Type} {N : Std.Usize} (inst : core.clone.Clone T) (a : Std.Array T N),
      (∀ x, inst.clone x = ok x) → core.array.CloneArray.clone inst a = ok a := by
    intro T N inst a hx
    have := core.array.CloneArray.clone_spec inst a (fun x _ => hx x)
    obtain ⟨a', ha', h'⟩ := ok_of_spec this
    rw [ha', ← h']
  rw [hc _ _ (fun _ => rfl), hc _ _ (fun _ => rfl), hc _ _ (fun _ => rfl), hc _ _ (fun _ => rfl),
    hc _ _ (fun _ => rfl)]
  simp [lift]

theorem fixedLiterals_longest : fixedLiterals.longest ≤ 15 := by
  rw [fixedLiterals_codeOf, longest_codeOf]
  exact (longestOf_spec Lfix (L_le Lfix (fun t ht => (Lfix_bounds t ht).2))).1

theorem fixedDistances_longest : fixedDistances.longest ≤ 15 := by
  rw [fixedDistances_codeOf, longest_codeOf]
  exact (longestOf_spec _ (L_le _ (fun t ht => by
    rw [Ldist_get t (by simpa using ht)]; omega))).1

def FixedPost (σ r : inflate.Inflate) : Prop :=
  r = { σ with fixed := true, literals := r.literals, distances := r.distances, pairs := r.pairs } ∧
    Lits r fixedLiterals fixedDistances

theorem fixed_spec (σ : inflate.Inflate) (h : σ.fixed = true → Lits σ fixedLiterals fixedDistances) :
    inflate.Inflate.impl.fixed σ ⦃ r => FixedPost σ r ⦄ := by
  unfold FixedPost
  unfold inflate.Inflate.impl.fixed
  split
  · rename_i hf
    simp only [WP.spec_ok]
    exact ⟨by cases σ; simp_all, h hf⟩
  · obtain ⟨hl, hle, hlb⟩ := fixed_literal_code_ok
    obtain ⟨hd, hde, hdb⟩ := fixed_distance_code_ok
    simp only [hle, hde, bind_ok, core.clone.Clone.clone_from.default, huffman_clone, huffman.Pairs.stale, WP.spec_ok]
    exact ⟨trivial, hlb, hdb, fixedLiterals_longest, fixedDistances_longest,
      ⟨fixedLiterals_codeOf ▸ symLt_codeOf _ (by simp [Lfix]),
        Or.inr (fixedLiterals_codeOf ▸ find_complete Lfix (L_le Lfix (fun t ht => (Lfix_bounds t ht).2)) Lfix_K)⟩,
      fixedDistances_codeOf ▸ (show DistLt (codeOf _) from symLt_codeOf_le _ 32 (by omega) (by simp)), fun h => by simp at h⟩

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

theorem bitAt_cases (I : ByteArray) (k : Nat) : bitAt I k = 0 ∨ bitAt I k = 1 := by
  have := bitAt_lt I k; omega

theorem produced_low_spec (σ : inflate.Inflate) : inflate.Inflate.produced_low σ ⦃ _ => True ⦄ := by
  unfold inflate.Inflate.produced_low
  step*

theorem block_shown_spec (σ : inflate.Inflate) : inflate.Inflate.block_shown σ ⦃ _ => True ⦄ := by
  unfold inflate.Inflate.block_shown
  apply WP.spec_bind (produced_low_spec σ)
  intro v _
  step*

theorem rd_shift (I : ByteArray) (pos c c' k : Nat) (hold : Std.U64) (bits : Std.U32)
    (inp : Slice Std.U8) (h : c' = c + k) (hrd : Rd I pos (c + k) hold bits inp) :
    Rd I pos c' hold bits inp := by subst h; exact hrd

theorem fuel_pos (I : ByteArray) (n : Nat) (s : St) (hn : Fuel I n s) (hs : s.bits ≤ 8 * I.size) :
    ∃ n', n = n' + 1 := ⟨n - 1, by unfold Fuel at hn; omega⟩

theorem modeInv_congr (I : ByteArray) (T : EStateM.Result Fault St Unit) (σ σ' : inflate.Inflate)
    (s : St) (hm : σ'.mode = σ.mode) (hl : σ'.last = σ.last) (hlen : σ'.length = σ.length)
    (hd : σ'.distance = σ.distance) (hc : σ'.counts = σ.counts) (hh : σ'.have = σ.have)
    (hls : σ'.lengths = σ.lengths) (hf : σ'.fixed = σ.fixed) (hlit : σ'.literals = σ.literals)
    (hdist : σ'.distances = σ.distances) (hp : σ'.pairs = σ.pairs) (hb : σ.mode = .Copy ∨ σ.mode = .CodeLengths → σ'.bits = σ.bits)
    (h : ModeInv I ocap T σ s) : ModeInv I ocap T σ' s := by
  unfold ModeInv at h ⊢
  unfold Lits Sym Aft at *
  cases hσ : σ.mode <;> simp only [hσ] at h <;>
    simp only [hm, hσ, hl, hlen, hd, hc, hh, hls, hf, hlit, hdist, hp] <;>
    first | exact h | exact absurd h id | (rw [hb (Or.inl hσ)]; exact h) | (rw [hb (Or.inr hσ)]; exact h)

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

theorem block_sim (I : ByteArray) (T : EStateM.Result Fault St Unit) (C : Nat)
    (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output) (s : St)
    (h : InvS I ocap B E Kd T C σ inp out s) (hm : σ.mode = .Block) :
    inflate.Inflate.block σ inp ⦃ r => After I ocap B E Kd T C σ out s r.1 r.2.1 r.2.2 out ⦄ := by
  obtain ⟨hlen, hfits, hrd, hbits, hout, hfix, hmode, hlo, hck⟩ := h
  have hlo' : σ.bits.val < 8 := by simpa [Lo, hm] using hlo
  have hmode' := hmode
  simp only [ModeInv, hm] at hmode'
  obtain ⟨n, hn, hT⟩ := hmode'
  have hpos := hrd.at_
  have hsI : s.bits ≤ 8 * I.size := by omega
  unfold inflate.Inflate.block
  split
  · rename_i hl
    rw [hl, afterBlock_true] at hT
    step as ⟨i, hi⟩
    apply WP.spec_bind (drop_spec I s.bits (C - inp.length) σ inp i (by rw [hi]; omega)
      (by rw [hi]; omega) hrd)
    rintro σ1 ⟨hσ1, hb1, hrd1⟩
    simp only [WP.spec_ok, After]
    refine ⟨s, hT, hsI, ?_, by rw [hb1, hi]; omega, hlen, ?_⟩
    · have : (s.bits + 7) / 8 * 8 = s.bits + i.val := by rw [hi]; omega
      rw [this]; exact hrd1
    · rw [hσ1]; exact ⟨hout, hck⟩
  · rename_i hl
    have hl' : σ.last = false := by simpa using hl
    rw [hl', afterBlock_false] at hT
    obtain ⟨n', rfl⟩ := fuel_pos I n s hn hsI
    apply WP.spec_bind (take_spec I s.bits (C - inp.length) σ inp 3#u32 (by decide) hrd)
    rintro ⟨o, σ1, inp1⟩ ⟨k, hk, hinp1, hσ1, hlt, hge, hmatch⟩
    dsimp only at hk hinp1 hσ1 hlt hge hmatch
    obtain ⟨h1, b1, rfl⟩ : ∃ h1 b1, σ1 = { σ with hold := h1, bits := b1 } := ⟨_, _, hσ1⟩
    have hil1 : inp1.length = inp.length - k := by
      have : inp1.val.length = inp.val.length - k := by rw [hinp1, List.length_drop]
      exact this
    have h3 : (3#u32 : Std.U32).val = 3 := rfl
    rw [h3] at hlt hge hmatch
    cases o with
    | none =>
      obtain ⟨hz, hb1, hb3, hrd1⟩ := hmatch
      dsimp only at hb1 hb3 hrd1
      refine (WP.spec_ok _).mpr ?_
      unfold After
      have hk' : k = inp.length := by omega
      refine ⟨s, ⟨by dsimp only; omega, hfits, rd_shift I _ _ _ _ _ _ _ (by dsimp only; omega) hrd1,
        by dsimp only; omega, hout, hfix,
        modeInv_congr I T σ _ s rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun h => by
          rw [hm] at h; rcases h with h | h <;> cases h) hmode, by lo_tac, by ck_tac⟩, rfl, Or.inl ⟨hz, fun hC => ?_⟩⟩
      rw [hT]; exact blocksK_short I n' s hsI (by omega)
    | some v =>
      obtain ⟨hv, hb1, hrd1⟩ := hmatch
      dsimp only at hv hb1 hrd1
      have h3I : s.bits + 3 ≤ 8 * I.size := by have := hrd1.at_; have := hrd1.fits; omega
      rw [blocksK_header I n' s h3I] at hT
      have hvs : v.val = bitAt I s.bits + 2 * bitsAt I (s.bits + 1) 2 := by
        rw [hv, bitsAt_succ]
      have ht2 := bitsAt_lt I (s.bits + 1) 2
      step as ⟨i, hi⟩
      apply WP.spec_bind (block_shown_spec _); intro i1 _
      apply WP.spec_bind (produced_low_spec _); intro i2 _
      step as ⟨i3, hi3⟩
      have ha := bitAt_lt I s.bits
      have hone : (1#u32 : Std.U32).val = 1 := rfl
      have hiv : i.val = bitAt I s.bits := by
        rw [hi, UScalar.val_and, hone, hvs, Nat.and_one_is_mod]; omega
      have hi3v : i3.val = bitsAt I (s.bits + 1) 2 := by
        rw [hi3, hvs, Nat.shiftRight_eq_div_pow]; omega
      have hlast : (i != 0#u32) = (bitAt I s.bits == 1) := by
        by_cases hz : i = 0#u32
        · have : bitAt I s.bits = 0 := by rw [← hiv, hz]; rfl
          simp [hz, this]
        · have h1 : bitAt I s.bits = 1 := by
            rcases bitAt_cases I s.bits with h | h
            · exact absurd (u32_ext _ _ (by rw [hiv, h]; rfl)) hz
            · exact h
          simp [hz, h1]
      have hb1' : b1.val < 32 := by omega
      have hk' : C - inp1.length = C - inp.length + k := by omega
      have hμ : ∀ m : inflate.Mode, rank m = 0 → ∀ σ' : inflate.Inflate, σ'.mode = m →
          μ I σ' out { s with bits := s.bits + 3 } < μ I σ out s := by
        intro m hr σ' hσ'
        unfold μ; rw [hσ', hr, hm]; dsimp only; simp only [rank]; omega
      split
      · -- a stored block
        have ht : bitsAt I (s.bits + 1) 2 = 0 := by
          first | (rw [← hi3v]; rfl) | (rename_i heq; rw [← hi3v, heq]; rfl)
        refine (WP.spec_ok _).mpr ?_
        unfold After
        refine ⟨{ s with bits := s.bits + 3 }, ⟨by dsimp only; omega, hfits,
          rd_shift I _ _ _ _ _ _ _ hk' hrd1, hb1', hout, hfix, ?_, by lo_tac, by ck_tac⟩, hμ .Stored rfl _ rfl⟩
        simp only [ModeInv]
        refine ⟨n', by unfold Fuel at hn ⊢; dsimp only; omega, ?_⟩
        rw [hT, ht, hlast]; rfl
      · -- fixed codes
        have ht : bitsAt I (s.bits + 1) 2 = 1 := by
          first | (rw [← hi3v]; rfl) | (rename_i heq; rw [← hi3v, heq]; rfl)
        refine WP.spec_bind (fixed_spec _ ?_) ?_
        · exact hfix
        rintro σ3 ⟨hσ3, hlits⟩
        obtain ⟨l3, d3, p3, rfl⟩ : ∃ l3 d3 p3, σ3 = _ := ⟨_, _, _, hσ3⟩
        refine (WP.spec_ok _).mpr ?_
        unfold After
        refine ⟨{ s with bits := s.bits + 3 }, ⟨by dsimp only; omega, hfits,
          rd_shift I _ _ _ _ _ _ _ hk' hrd1, hb1', hout, fun _ => hlits, ?_, by lo_tac, by ck_tac⟩, hμ .Symbol rfl _ rfl⟩
        simp only [ModeInv]
        refine ⟨n', fixedLiterals, fixedDistances, 8 * I.size + 1, by unfold Fuel at hn ⊢; dsimp only; omega,
          by unfold Fuel; dsimp only; omega, hlits, ?_⟩
        rw [hT, ht]
        simp only [blockOf, codes_eq, Aft, hlast, bind_run, read_run]
      · -- dynamic codes
        have ht : bitsAt I (s.bits + 1) 2 = 2 := by
          first | (rw [← hi3v]; rfl) | (rename_i heq; rw [← hi3v, heq]; rfl)
        refine (WP.spec_ok _).mpr ?_
        unfold After
        refine ⟨{ s with bits := s.bits + 3 }, ⟨by dsimp only; omega, hfits,
          rd_shift I _ _ _ _ _ _ _ hk' hrd1, hb1', hout, (fun h => by cases h), ?_, by lo_tac, by ck_tac⟩, hμ .Table rfl _ rfl⟩
        simp only [ModeInv]
        refine ⟨n', by unfold Fuel at hn ⊢; dsimp only; omega, by simp, ?_⟩
        rw [hT, ht]
        simp only [blockOf, Aft, hlast, bind_assoc]
        try (congr 1; funext ⟨a, b⟩; rfl)
      · -- block type 3
        rename_i h0 h1' h2
        have ht : bitsAt I (s.bits + 1) 2 = 3 := by
          have hn0 : bitsAt I (s.bits + 1) 2 ≠ 0 := fun h => h0 (u32_ext _ _ (by rw [hi3v, h]; rfl))
          have hn1 : bitsAt I (s.bits + 1) 2 ≠ 1 := fun h => h1' (u32_ext _ _ (by rw [hi3v, h]; rfl))
          have hn2 : bitsAt I (s.bits + 1) 2 ≠ 2 := fun h => h2 (u32_ext _ _ (by rw [hi3v, h]; rfl))
          have : bitsAt I (s.bits + 1) 2 < 4 := ht2
          omega
        refine (WP.spec_ok _).mpr ?_
        unfold After
        refine ⟨{ s with bits := s.bits + 3 }, ?_⟩
        rw [hT, ht]; rfl

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## Appending to the spec's output -/

theorem get!_push (O : ByteArray) (x : UInt8) (i : Nat) :
    (O.push x).get! i = if i = O.size then x else O.get! i := by
  cases O with
  | mk d =>
    show (d.push x)[i]! = if i = d.size then x else d[i]!
    by_cases h : i = d.size <;> simp [h, getElem!_def, Array.getElem?_push]

def pushL (O : ByteArray) : List UInt8 → ByteArray
  | [] => O
  | b :: l => pushL (O.push b) l

theorem pushL_size (O : ByteArray) (l : List UInt8) : (pushL O l).size = O.size + l.length := by
  induction l generalizing O with
  | nil => rfl
  | cons b l ih => simp only [pushL, ih, ByteArray.size_push, List.length_cons]; omega

theorem pushL_get (O : ByteArray) (l : List UInt8) (i : Nat) :
    (pushL O l).get! i = if i < O.size then O.get! i else l[i - O.size]! := by
  induction l generalizing O with
  | nil =>
    simp only [pushL]
    split
    · rfl
    · simp only [List.getElem!_nil]
      cases O with
      | mk d =>
        show d[i]! = default
        rw [getElem!_def, Array.getElem?_eq_none (by simp [ByteArray.size] at *; omega)]
  | cons b l ih =>
    simp only [pushL, ih, ByteArray.size_push, get!_push]
    by_cases h1 : i < O.size
    · rw [if_pos (by omega), if_neg (by omega), if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : i = O.size
      · subst h2; rw [if_pos (by omega), if_pos rfl]; simp
      · rw [if_neg (by omega), show i - O.size = (i - (O.size + 1)) + 1 by omega]
        simp

theorem pushL_append (O : ByteArray) (l l' : List UInt8) : pushL O (l ++ l') = pushL (pushL O l) l' := by
  induction l generalizing O with
  | nil => rfl
  | cons b l ih => simp only [List.cons_append, pushL, ih]

/-- The output relation after bytes `l` land at `at`. -/
theorem outRel_append (out out' : output.Output) (produced produced' : Std.U64) (O : ByteArray)
    (l : List UInt8) (h : OutRel ocap B E out produced O)
    (hs : out'.start = out.start) (he : out'.end = out.end) (ha : out'.at.val = out.at.val + l.length)
    (hroom : out.at.val + l.length ≤ out.end.val)
    (hal : out'.at.val ≤ out'.bytes.length) (hlm : out'.bytes.length ≤ max out.bytes.length out.end.val)
    (hpre : ∀ i < out.at.val, out'.bytes.val[i]! = out.bytes.val[i]!)
    (hnew : ∀ j < l.length, (out'.bytes.val[out.at.val + j]!).val = (l[j]!).toNat)
    (hp : produced'.val = produced.val + l.length) :
    OutRel ocap B E out' produced' (pushL O l) := by
  obtain ⟨hsa, hae, hal0, hem, hlm0, hprod, hwin, hpr, hcp, hsuf, hab, hen, hst⟩ := h
  have hsz := pushL_size O l
  refine ⟨by rw [hs]; omega, by rw [he]; omega, hal, by rw [he]; exact hem, ?_, by omega, ?_, ?_,
    fun k' hk' => by have := hcp k' hk'; rw [hsz, he]; omega, ?_, by rw [hsz]; omega, by rw [he]; exact hen, by rw [hs]; exact hst⟩
  · have := le_max_iff.mp (le_refl (max out.bytes.length out.end.val))
    rcases Nat.le_total out.bytes.length out.end.val with h1 | h1
    · rw [max_eq_right h1] at hlm; omega
    · rw [max_eq_left h1] at hlm; omega
  · rw [hsz]; omega
  · rw [hsz, he]; omega
  · intro x hx hx2
    rw [hsz] at hx2 ⊢
    rw [pushL_get]
    by_cases hxa : x < out.at.val
    · rw [hpre x hxa, if_pos (by omega)]
      rw [show x + (O.size + l.length) - out'.at.val = x + O.size - out.at.val by omega]
      exact hsuf x hxa (by omega)
    · rw [if_neg (by omega)]
      have := hnew (x - out.at.val) (by omega)
      rw [show out.at.val + (x - out.at.val) = x by omega] at this
      rw [this, show x + (O.size + l.length) - out'.at.val - O.size = x - out.at.val by omega]

/-- Past the cap, a write is `outputCap`: a literal, a match, a stored byte. -/
theorem put_over (I : ByteArray) (k : Nat) (b : UInt8) (f : Unit → M Unit) (s : St) (hk : k < s.out.size) :
    ∃ s', (put b >>= f) (envOf I (some k)) s = .error .outputCap s' := by
  refine ⟨s, ?_⟩
  rw [bind_run]
  unfold put
  simp only [bind_run, get_run, read_run, envOf]
  rw [if_pos hk]; rfl

theorem cmCopy_over (I : ByteArray) (k : Nat) (len d : Nat) (f : Unit → M Unit) (s : St) (hk : k < s.out.size) :
    ∃ s', (cmCopy len d >>= f) (envOf I (some k)) s = .error .outputCap s' := by
  refine ⟨s, ?_⟩
  rw [bind_run]
  unfold cmCopy
  simp only [bind_run, get_run, read_run, envOf]
  rw [if_pos hk]; rfl

theorem storedCopy_over (I : ByteArray) (k : Nat) (L : Nat) (f : Unit → M Unit) (s : St) (hk : k < s.out.size) :
    ∃ s', (storedCopy (L + 1) >>= f) (envOf I (some k)) s = .error .outputCap s' := by
  refine ⟨s, ?_⟩
  rw [bind_run, storedCopy_succ]
  simp only [envOf]
  rw [if_pos hk]

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

theorem room_spec (o : output.Output) (h : o.at.val ≤ o.end.val) :
    output.Output.room o ⦃ r => r.val = o.end.val - o.at.val ⦄ := by
  unfold output.Output.room; step*

theorem put_none (b : UInt8) (I : ByteArray) (s : St) (hc : ∀ k, ocap = some k → s.out.size ≤ k) :
    put b (envOf I ocap) s = .ok () { s with out := s.out.push b } := by
  rw [put_run]
  cases ocap with
  | none => rfl
  | some k => simp only [envOf]; rw [if_neg (by have := hc k rfl; omega)]

/-- A literal byte: room, then one byte out. -/
theorem literal_sim (I : ByteArray) (T : EStateM.Result Fault St Unit) (C : Nat)
    (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output) (s : St) (b : Std.U8)
    (h : InvS I ocap B E Kd T C σ inp out s) (hm : σ.mode = .Literal b) :
    inflate.Inflate.literal σ b out ⦃ r => After I ocap B E Kd T C σ out s (.Ok r.1) r.2.1 inp r.2.2.1 ⦄ := by
  obtain ⟨hlen, hfits, hrd, hbits, hout, hfix, hmode, hlo, hck⟩ := h
  have hlo' : σ.bits.val < 8 := by simpa [Lo, hm] using hlo
  unfold ModeInv at hmode; rw [hm] at hmode
  obtain ⟨n, lit, dist, m, hn, hmm, hlits, hT⟩ := hmode
  unfold inflate.Inflate.literal
  have hae := hout.ae
  apply WP.spec_bind (room_spec out hae); intro i hi
  split
  · rename_i h0
    refine (WP.spec_ok _).mpr ?_
    unfold After
    refine ⟨s, ⟨hlen, hfits, hrd, hbits, hout, hfix, ?_, hlo, by ck_tac⟩, rfl, Or.inr ?_⟩
    · unfold ModeInv; rw [hm]; exact ⟨n, lit, dist, m, hn, hmm, hlits, hT⟩
    · have : i.val = 0 := by rw [h0]; rfl
      refine ⟨usize_ext out.at out.end (by omega), fun k hk hlt => ?_⟩
      subst hk
      rw [hT]; exact put_over I k _ _ s hlt
  · rename_i h0
    have hroom : 0 < out.end.val - out.at.val := by
      rcases Nat.eq_zero_or_pos (out.end.val - out.at.val) with h' | h'
      · exact absurd (usize_ext _ _ (by rw [hi, h']; rfl)) h0
      · exact h'
    apply WP.spec_bind (ready_spec out 1#usize (by simp; omega) hout.sa (by have := hout.em; omega))
    rintro ⟨o1, rb⟩ ⟨h1s, h1a, h1e, h1l, h1p, h1al, h1m⟩
    dsimp only at h1s h1a h1e h1l h1p h1al h1m
    apply WP.spec_bind (push_spec o1 b (by rw [h1a]; simpa using h1l))
    rintro ⟨o2, pb⟩ ⟨h2o, h2a, h2l, h2v⟩
    dsimp only at h2o h2a h2l h2v
    have hpr := hout.pr
    have hprod := hout.prod
    step as ⟨i1, hi1⟩
    unfold After
    have hbv : (UInt8.ofNat b.val).toNat = b.val := by
      have : b.val < 256 := b.bv.isLt
      exact UInt8.toNat_ofNat_of_lt' this
    refine ⟨{ s with out := s.out.push (UInt8.ofNat b.val) }, ⟨hlen, hfits, hrd, hbits, ?_, hfix, ?_, by lo_tac, by ck_tac⟩, ?_⟩
    · have := outRel_append out o2 σ.produced i1 s.out [UInt8.ofNat b.val] hout
        (by rw [h2o, h1s]) (by rw [h2o, h1e]) (by rw [h2a, h1a]; rfl) (by simp; omega)
        (by rw [h2l, h2a, h1a]; simpa using h1l) (by rw [h2l]; exact h1m)
        (fun i hi => by
          rw [h2v, getElem!_set_ne _ _ _ _ (by rw [h1a]; omega)]
          exact h1p i hi (by have := hout.al; omega))
        (fun j hj => by
          simp only [List.length_singleton] at hj
          obtain rfl : j = 0 := by omega
          rw [h2v, h1a, Nat.add_zero, getElem!_set_eq _ _ _ (by simpa using h1l)]
          simp [hbv])
        (by simp; omega)
      exact this
    · unfold ModeInv
      refine ⟨n, lit, dist, m, hn, hmm, hlits, ?_⟩
      rw [hT, bind_run, put_none _ _ _ (fun k hk => by have := hout.cp k hk; omega)]
    · unfold μ
      simp only [rank, hm]
      have := hout.ae
      have he2 : o2.end = out.end := by rw [h2o, h1e]
      simp only [h2a, h1a, he2]; omega

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-- Arithmetic through record projections and `Fuel`. -/
macro "om" : tactic => `(tactic| first | omega | (dsimp only at *; omega) | (simp only [Fuel] at *; omega))

theorem field_bind_short {α : Type} (I : ByteArray) (n : Nat) (f : Nat → M α) (s : St)
    (hs : s.bits ≤ 8 * I.size) (h : 8 * I.size < s.bits + n) :
    ∃ s', (field n >>= f) (envOf I ocap) s = .error (starveF (envOf I ocap) s.out) s' := by
  rw [bind_run, field_run (envOf I ocap) n s hs, if_neg (by show ¬ (s.bits + n ≤ 8 * I.size); omega)]
  exact ⟨_, rfl⟩

theorem field_bind_ok {α : Type} (I : ByteArray) (n : Nat) (f : Nat → M α) (s : St)
    (h : s.bits + n ≤ 8 * I.size) :
    (field n >>= f) (envOf I ocap) s = f (bitsAt I s.bits n) (envOf I ocap) { s with bits := s.bits + n } := by
  rw [bind_run, field_run (envOf I ocap) n s (by show s.bits ≤ 8 * I.size; omega),
    if_pos (by show s.bits + n ≤ 8 * I.size; omega)]

/-- What a `take` that comes back empty leaves: the spec runs out exactly when the input ends. -/
theorem take_none_trunc (I : ByteArray) (C : Nat) (pos k : Nat) (inp inp1 : Slice Std.U8)
    (b1 : Std.U32) (count : Nat) (hlen : inp.length ≤ C) (hk : k ≤ inp.length)
    (hil : inp1.length = inp.length - k) (hz : inp1.length = 0) (hb : b1.val < count)
    (hat : pos + b1.val = 8 * (C - inp.length + k)) (hC : C = I.size) :
    8 * I.size < pos + count := by omega

theorem inp_len_drop (inp inp1 : Slice Std.U8) (k : Nat) (h : inp1.val = inp.val.drop k) :
    inp1.length = inp.length - k := by
  have : inp1.val.length = inp.val.length - k := by rw [h, List.length_drop]
  exact this

/-- A length's extra bits. -/
theorem lengthExtra_sim (I : ByteArray) (T : EStateM.Result Fault St Unit) (C : Nat)
    (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output) (s : St) (e : Std.U8)
    (h : InvS I ocap B E Kd T C σ inp out s) (hm : σ.mode = .LengthExtra e) :
    inflate.Inflate.extra σ inp e .Distance ⦃ r => After I ocap B E Kd T C σ out s (.Ok r.1) r.2.1 r.2.2 out ⦄ := by
  obtain ⟨hlen, hfits, hrd, hbits, hout, hfix, hmode, hlo, hck⟩ := h
  have hlo' : σ.bits.val < 8 ∨ σ.bits.val < e.val := by simpa [Lo, hm] using hlo
  have hmode' := hmode
  unfold ModeInv at hmode'; rw [hm] at hmode'
  obtain ⟨n, lit, dist, m, hn, hmm, hlits, he, hl3, hl2, hT⟩ := hmode'
  have hpos := hrd.at_
  have hsI : s.bits ≤ 8 * I.size := by have := hrd.fits; omega
  unfold inflate.Inflate.extra
  step as ⟨i, hi⟩
  have hie : i.val = e.val := by rw [hi]
  apply WP.spec_bind (take_spec I s.bits (C - inp.length) σ inp i (by omega) hrd)
  rintro ⟨o, σ1, inp1⟩ ⟨k, hk, hinp1, hσ1, hlt, hge, hmatch⟩
  dsimp only at hk hinp1 hσ1 hlt hge hmatch
  obtain ⟨h1, b1, rfl⟩ : ∃ h1 b1, σ1 = { σ with hold := h1, bits := b1 } := ⟨_, _, hσ1⟩
  have hil1 := inp_len_drop inp inp1 k hinp1
  rw [hie] at hlt hge hmatch
  cases o with
  | none =>
    obtain ⟨hz, hb1, hb3, hrd1⟩ := hmatch
    dsimp only at hb1 hb3 hrd1
    refine (WP.spec_ok _).mpr ?_
    unfold After
    refine ⟨s, ⟨by om, hfits, rd_shift I _ _ _ _ _ _ _ (by om) hrd1,
      by om, hout, hfix,
      modeInv_congr I T σ _ s rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun h => by
        rw [hm] at h; rcases h with h | h <;> cases h) hmode, by lo_tac, by ck_tac⟩, rfl, Or.inl ⟨hz, fun hC => ?_⟩⟩
    rw [hT]
    exact field_bind_short I _ _ s hsI
      (take_none_trunc I C s.bits k inp inp1 b1 e.val hlen hk hil1 hz hb3 hrd1.at_ hC)
  | some v =>
    obtain ⟨hv, hb1, hrd1⟩ := hmatch
    dsimp only at hv hb1 hrd1
    have heI : s.bits + e.val ≤ 8 * I.size := by have := hrd1.at_; have := hrd1.fits; omega
    rw [field_bind_ok I _ _ s heI] at hT
    have hvl := bitsAt_lt I s.bits e.val
    rw [← hv] at hT hvl
    step as ⟨i1, hi1⟩
    unfold After
    refine ⟨{ s with bits := s.bits + e.val }, ⟨by om, hfits,
      rd_shift I _ _ _ _ _ _ _ (by om) hrd1, by om, hout, hfix, ?_, by lo_tac, by ck_tac⟩, ?_⟩
    · unfold ModeInv
      refine ⟨n, lit, dist, m, by om, by om, hlits,
        by om, by om, ?_⟩
      rw [hT]; dsimp only; rw [hi1]
    · unfold μ; simp only [hm, rank]; omega

/-- A distance's extra bits. -/
theorem distanceExtra_sim (I : ByteArray) (T : EStateM.Result Fault St Unit) (C : Nat)
    (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output) (s : St) (e : Std.U8)
    (h : InvS I ocap B E Kd T C σ inp out s) (hm : σ.mode = .DistanceExtra e) :
    inflate.Inflate.extra σ inp e .Match ⦃ r => After I ocap B E Kd T C σ out s (.Ok r.1) r.2.1 r.2.2 out ⦄ := by
  obtain ⟨hlen, hfits, hrd, hbits, hout, hfix, hmode, hlo, hck⟩ := h
  have hlo' : σ.bits.val < 8 ∨ σ.bits.val < e.val := by simpa [Lo, hm] using hlo
  have hmode' := hmode
  unfold ModeInv at hmode'; rw [hm] at hmode'
  obtain ⟨n, lit, dist, m, hn, hmm, hlits, hl3, hl2, he, hd1, hd2, hT⟩ := hmode'
  have hpos := hrd.at_
  have hsI : s.bits ≤ 8 * I.size := by have := hrd.fits; omega
  unfold inflate.Inflate.extra
  step as ⟨i, hi⟩
  have hie : i.val = e.val := by rw [hi]
  apply WP.spec_bind (take_spec I s.bits (C - inp.length) σ inp i (by omega) hrd)
  rintro ⟨o, σ1, inp1⟩ ⟨k, hk, hinp1, hσ1, hlt, hge, hmatch⟩
  dsimp only at hk hinp1 hσ1 hlt hge hmatch
  obtain ⟨h1, b1, rfl⟩ : ∃ h1 b1, σ1 = { σ with hold := h1, bits := b1 } := ⟨_, _, hσ1⟩
  have hil1 := inp_len_drop inp inp1 k hinp1
  rw [hie] at hlt hge hmatch
  cases o with
  | none =>
    obtain ⟨hz, hb1, hb3, hrd1⟩ := hmatch
    dsimp only at hb1 hb3 hrd1
    refine (WP.spec_ok _).mpr ?_
    unfold After
    refine ⟨s, ⟨by om, hfits, rd_shift I _ _ _ _ _ _ _ (by om) hrd1,
      by om, hout, hfix,
      modeInv_congr I T σ _ s rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun h => by
        rw [hm] at h; rcases h with h | h <;> cases h) hmode, by lo_tac, by ck_tac⟩, rfl, Or.inl ⟨hz, fun hC => ?_⟩⟩
    rw [hT]
    exact field_bind_short I _ _ s hsI
      (take_none_trunc I C s.bits k inp inp1 b1 e.val hlen hk hil1 hz hb3 hrd1.at_ hC)
  | some v =>
    obtain ⟨hv, hb1, hrd1⟩ := hmatch
    dsimp only at hv hb1 hrd1
    have heI : s.bits + e.val ≤ 8 * I.size := by have := hrd1.at_; have := hrd1.fits; omega
    rw [field_bind_ok I _ _ s heI] at hT
    have hvl := bitsAt_lt I s.bits e.val
    rw [← hv] at hT hvl
    step as ⟨i1, hi1⟩
    unfold After
    refine ⟨{ s with bits := s.bits + e.val }, ⟨by om, hfits,
      rd_shift I _ _ _ _ _ _ _ (by om) hrd1, by om, hout, hfix, ?_, by lo_tac, by ck_tac⟩, ?_⟩
    · unfold ModeInv
      refine ⟨n, lit, dist, m, by om, by om, hlits,
        by om, by om, by om, by om, ?_⟩
      rw [hT, bind_run, ← bind_run]; dsimp only; rw [hi1]
    · unfold μ; simp only [hm, rank]; omega

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## A match on the spec's side -/

/-- The output after `k` bytes of a match `d` back. -/
def cmOut (O : ByteArray) (d : Nat) : Nat → ByteArray
  | 0 => O
  | k + 1 => cmOut (O.push (O.get! (O.size - d))) d k

theorem cmOut_size (O : ByteArray) (d k : Nat) : (cmOut O d k).size = O.size + k := by
  induction k generalizing O with
  | zero => rfl
  | succ k ih => simp only [cmOut, ih, ByteArray.size_push]; omega

theorem cmOut_pre (O : ByteArray) (d k i : Nat) (hi : i < O.size) :
    (cmOut O d k).get! i = O.get! i := by
  induction k generalizing O with
  | zero => rfl
  | succ k ih =>
    simp only [cmOut]
    rw [ih _ (by rw [ByteArray.size_push]; omega), get!_push, if_neg (by omega)]

theorem cmOut_back (O : ByteArray) (d k x : Nat) (hd : 1 ≤ d) (hdO : d ≤ O.size)
    (hx : O.size ≤ x) (hx2 : x < O.size + k) :
    (cmOut O d k).get! x = (cmOut O d k).get! (x - d) := by
  induction k generalizing O with
  | zero => omega
  | succ k ih =>
    simp only [cmOut]
    by_cases hxe : x = O.size
    · subst hxe
      rw [cmOut_pre _ _ _ _ (by rw [ByteArray.size_push]; omega),
        cmOut_pre _ _ _ _ (by rw [ByteArray.size_push]; omega), get!_push, get!_push,
        if_pos rfl, if_neg (by omega)]
    · exact ih _ (by rw [ByteArray.size_push]; omega) (by rw [ByteArray.size_push]; omega)
        (by rw [ByteArray.size_push]; omega)

theorem cmLoop_out (I : ByteArray) (d k : Nat) (s : St)
    (hc : ∀ c, ocap = some c → s.out.size + k ≤ c + 1) :
    cmLoop k d (envOf I ocap) s = .ok () { s with out := cmOut s.out d k } := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [cmLoop_succ, bind_run, put_none _ _ _ (fun c hc' => by have := hc c hc'; omega)]
    dsimp only
    rw [ih _ (fun c hc' => by have := hc c hc'; rw [ByteArray.size_push]; omega)]; rfl

theorem cmLoop_add (I : ByteArray) (d a b : Nat) (s : St) (f : Unit → M Unit)
    (hc : ∀ c, ocap = some c → s.out.size + a ≤ c + 1) :
    (cmLoop (a + b) d >>= f) (envOf I ocap) s =
      (cmLoop b d >>= f) (envOf I ocap) { s with out := cmOut s.out d a } := by
  induction a generalizing s with
  | zero => simp only [Nat.zero_add]; rfl
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, bind_run, cmLoop_succ, bind_run,
      put_none _ _ _ (fun c hc' => by have := hc c hc'; omega)]
    dsimp only
    rw [← bind_run, ih _ (fun c hc' => by have := hc c hc'; rw [ByteArray.size_push]; omega)]; rfl

/-- Under the cap, a match's room check passes. -/
theorem cmCopy_le (I : ByteArray) (len d : Nat) (s : St) (f : Unit → M Unit)
    (hc : ∀ c, ocap = some c → s.out.size ≤ c) :
    (cmCopy len d >>= f) (envOf I ocap) s = (cmCheck len d >>= f) (envOf I ocap) s := by
  rw [bind_run, bind_run]; congr 1
  unfold cmCopy
  simp only [bind_run, read_run]
  cases ocap with
  | none => rfl
  | some c =>
    simp only [envOf, bind_run, get_run]
    rw [if_neg (by have := hc c rfl; omega)]

/-- Inside a match, its room check and its next byte stop alike. -/
theorem cmCopy_of_loop (I : ByteArray) (len d : Nat) (s : St) (f : Unit → M Unit)
    (hd : d ≤ s.out.size) (hl : 1 ≤ len) :
    (cmCopy len d >>= f) (envOf I ocap) s = (cmLoop len d >>= f) (envOf I ocap) s := by
  rw [bind_run, bind_run]; congr 1
  unfold cmCopy
  simp only [bind_run, read_run]
  have hck : cmCheck len d (envOf I ocap) s = cmLoop len d (envOf I ocap) s := by
    unfold cmCheck; simp only [bind_run, get_run]; rw [if_neg (by omega)]
  cases ocap with
  | none => exact hck
  | some c =>
    simp only [envOf, bind_run, get_run]
    by_cases hgt : s.out.size > c
    · rw [if_pos hgt]
      obtain ⟨l, rfl⟩ : ∃ l, len = l + 1 := ⟨len - 1, by omega⟩
      rw [cmLoop_succ, bind_run, put_run]
      simp only [envOf]; rw [if_pos hgt]; rfl
    · rw [if_neg hgt]; exact hck

theorem cmCheck_ok (I : ByteArray) (len d : Nat) (s : St) (h : d ≤ s.out.size) (f : Unit → M Unit) :
    (cmCheck len d >>= f) (envOf I ocap) s = (cmLoop len d >>= f) (envOf I ocap) s := by
  unfold cmCheck
  simp only [bind_run, get_run]
  rw [if_neg (by omega)]

theorem cmCheck_far (I : ByteArray) (len d : Nat) (s : St) (h : s.out.size < d) (f : Unit → M Unit) :
    ∃ s', (cmCheck len d >>= f) (envOf I ocap) s = .error .distanceTooFarBack s' := by
  unfold cmCheck
  simp only [bind_run, get_run]
  rw [if_pos (by omega)]
  exact ⟨_, rfl⟩

/-- The output relation after the spec's output grows by `k` bytes that land at `at`. -/
theorem outRel_ext (out out' : output.Output) (produced produced' : Std.U64) (O O' : ByteArray)
    (k : Nat) (h : OutRel ocap B E out produced O) (hsz : O'.size = O.size + k)
    (hpreO : ∀ i < O.size, O'.get! i = O.get! i)
    (hs : out'.start = out.start) (he : out'.end = out.end) (ha : out'.at.val = out.at.val + k)
    (hroom : out.at.val + k ≤ out.end.val)
    (hal : out'.at.val ≤ out'.bytes.length) (hlm : out'.bytes.length ≤ max out.bytes.length out.end.val)
    (hpre : ∀ i < out.at.val, out'.bytes.val[i]! = out.bytes.val[i]!)
    (hnew : ∀ j < k, (out'.bytes.val[out.at.val + j]!).val = (O'.get! (O.size + j)).toNat)
    (hp : produced'.val = produced.val + k) :
    OutRel ocap B E out' produced' O' := by
  obtain ⟨hsa, hae, hal0, hem, hlm0, hprod, hwin, hpr, hcp, hsuf, hab, hen, hst⟩ := h
  refine ⟨by rw [hs]; omega, by rw [he]; omega, hal, by rw [he]; exact hem, ?_, by omega, ?_, ?_,
    fun k' hk' => by have := hcp k' hk'; rw [hsz, he]; omega, ?_, by rw [hsz]; omega, by rw [he]; exact hen, by rw [hs]; exact hst⟩
  · rcases Nat.le_total out.bytes.length out.end.val with h1 | h1
    · rw [max_eq_right h1] at hlm; omega
    · rw [max_eq_left h1] at hlm; omega
  · rw [hsz]; omega
  · rw [hsz, he]; omega
  · intro x hx hx2
    rw [hsz] at hx2 ⊢
    by_cases hxa : x < out.at.val
    · rw [hpre x hxa, show x + (O.size + k) - out'.at.val = x + O.size - out.at.val by omega,
        hpreO _ (by omega)]
      exact hsuf x hxa (by omega)
    · have := hnew (x - out.at.val) (by omega)
      rw [show out.at.val + (x - out.at.val) = x by omega] at this
      rw [this, show x + (O.size + k) - out'.at.val = O.size + (x - out.at.val) by omega]

/-- The bytes a `copy_back` writes are the spec's match bytes. -/
theorem copy_matches (out : output.Output) (r : List Std.U8) (O : ByteArray) (d count : Nat)
    (hd : 1 ≤ d) (hdO : d ≤ O.size) (hda : d ≤ out.at.val)
    (hsuf : ∀ x < out.at.val, out.at.val ≤ x + O.size →
      out.bytes.val[x]!.val = (O.get! (x + O.size - out.at.val)).toNat)
    (hpre : ∀ x < out.at.val, r[x]! = out.bytes.val[x]!)
    (hback : ∀ x, out.at.val ≤ x → x < out.at.val + count → r[x]! = r[x - d]!) :
    ∀ j < count, (r[out.at.val + j]!).val = ((cmOut O d count).get! (O.size + j)).toNat := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rw [hback _ (by omega) (by omega), cmOut_back O d count (O.size + j) hd hdO (by omega) (by omega)]
    by_cases hb : out.at.val + j - d < out.at.val
    · have e1 : out.at.val + j - d + O.size = out.at.val + (O.size + j - d) := by omega
      rw [hpre _ hb, hsuf _ hb (by rw [e1]; omega), cmOut_pre _ _ _ _ (by omega),
        show out.at.val + j - d + O.size - out.at.val = O.size + j - d by omega]
    · have := ih (j - d) (by omega) (by omega)
      rw [show out.at.val + j - d = out.at.val + (j - d) by omega, this,
        show O.size + (j - d) = O.size + j - d by omega]

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

theorem min_usize (a b : Std.Usize) :
    lift (core.cmp.impls.OrdUsize.min a b) ⦃ r => r.val = min a.val b.val ⦄ := by
  unfold core.cmp.impls.OrdUsize.min; split <;> simp [lift] <;> scalar_tac

theorem u32_max_big : (258 : Nat) ≤ U32.max := by
  simp [U32.max, U32.numBits]

theorem mu_step (x e a k r : Nat) (h1 : 1 ≤ k) (h2 : a + k ≤ e) :
    3 * x + 3 * (e - (a + k)) + r < 3 * x + 3 * (e - a) + r := by omega

theorem out_copy_back_spec (o : output.Output) (dist count : Std.Usize) (hd : 1 ≤ dist.val)
    (hdt : dist.val ≤ o.at.val) (hl : o.at.val + count.val ≤ o.bytes.length)
    (hmax : o.bytes.length + 16 ≤ Usize.max) :
    output.Output.copy_back o dist count ⦃ r => r.1 = { o with bytes := r.1.bytes, «at» := r.1.at } ∧
      r.1.at.val = o.at.val + count.val ∧
      CopyPost o.bytes.val r.1.bytes.val o.at.val dist.val (o.at.val + count.val) ⦄ := by
  unfold output.Output.copy_back
  simp only [lift, alloc.vec.Vec.deref_mut, bind_ok]
  apply WP.spec_bind (copy_back_spec o.bytes.slice o.at dist count hd hdt hl hmax)
  rintro ⟨i, s1⟩ ⟨hi, hcp⟩
  refine (WP.spec_ok _).mpr ?_
  exact ⟨rfl, hi, hcp⟩

/-- A match's bytes, as many as there is room for. -/
theorem match_sim (I : ByteArray) (T : EStateM.Result Fault St Unit) (C : Nat)
    (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output) (s : St)
    (h : InvS I ocap B E Kd T C σ inp out s) (hm : σ.mode = .Match) :
    inflate.Inflate.copy_match σ out ⦃ r => After I ocap B E Kd T C σ out s r.1 r.2.1 inp r.2.2.1 ⦄ := by
  obtain ⟨hlen, hfits, hrd, hbits, hout, hfix, hmode, hlo, hck⟩ := h
  have hlo' : σ.bits.val < 8 := by simpa [Lo, hm] using hlo
  have hmode' := hmode
  unfold ModeInv at hmode'; rw [hm] at hmode'
  obtain ⟨n, lit, dist, m, hn, hmm, hlits, hl1, hl2, hd1, hd2, hT⟩ := hmode'
  unfold inflate.Inflate.copy_match
  have hae := hout.ae
  apply WP.spec_bind (room_spec out hae); intro room hroomv
  split
  · rename_i h0
    refine (WP.spec_ok _).mpr ?_
    unfold After
    refine ⟨s, ⟨hlen, hfits, hrd, hbits, hout, hfix, hmode, hlo, by ck_tac⟩, rfl, Or.inr ?_⟩
    have : room.val = 0 := by rw [h0]; rfl
    refine ⟨usize_ext out.at out.end (by omega), fun k hk hlt => ?_⟩
    subst hk
    rw [hT]; exact cmCopy_over I k _ _ _ s hlt
  · rename_i h0
    have hroom : 0 < out.end.val - out.at.val := by
      rcases Nat.eq_zero_or_pos (out.end.val - out.at.val) with h' | h'
      · exact absurd (usize_ext _ _ (by rw [hroomv, h']; rfl)) h0
      · exact h'
    rw [cmCopy_le I _ _ s _ (fun k hk => by have := hout.cp k hk; omega)] at hT
    step as ⟨i, hi⟩
    have hprod := hout.prod
    split
    · rename_i hfar
      refine (WP.spec_ok _).mpr ?_
      unfold After
      rw [hT]
      exact cmCheck_far I σ.length.val σ.distance.val s (by scalar_tac) _
    · rename_i hnear
      have hdO : σ.distance.val ≤ s.out.size := by scalar_tac
      rw [cmCheck_ok I _ _ s hdO] at hT
      apply WP.spec_bind (index_spec σ.length); intro i1 hi1
      apply WP.spec_bind (min_usize i1 room); intro count hcount
      rw [hi1, hroomv] at hcount
      have hc1 : 1 ≤ count.val := by
        rw [hcount]; omega
      have hcl : count.val ≤ σ.length.val := by rw [hcount]; omega
      have hcr : count.val ≤ out.end.val - out.at.val := by rw [hcount]; omega
      clear hcount
      have hace : out.at.val + count.val ≤ out.end.val := by omega
      apply WP.spec_bind (ready_spec out count (by omega) hout.sa (by have := hout.em; omega))
      rintro ⟨o1, rb⟩ ⟨h1s, h1a, h1e, h1l, h1p, h1al, h1m⟩
      dsimp only at h1s h1a h1e h1l h1p h1al h1m
      apply WP.spec_bind (index_spec σ.distance); intro i2 hi2
      have hwin := hout.win
      have hlm := hout.lm
      have hem := hout.em
      have hda : σ.distance.val ≤ out.at.val := by omega
      have hmax1 : o1.bytes.length + 16 ≤ Usize.max := by
        rcases Nat.le_total out.bytes.length out.end.val with h' | h'
        · rw [max_eq_right h'] at h1m; omega
        · rw [max_eq_left h'] at h1m; omega
      apply WP.spec_bind (out_copy_back_spec o1 i2 count (by omega) (by rw [h1a]; omega)
        (by rw [h1a]; omega) hmax1)
      rintro ⟨o2, cb⟩ ⟨h2o, h2a, h2cp⟩
      dsimp only at h2o h2a h2cp
      obtain ⟨hcpl, hcpp, hcpb⟩ := h2cp
      have hpr := hout.pr
      step as ⟨r, hr1, hr2⟩
      obtain ⟨x3, rfl, hx3⟩ := hr1 (by have := u32_max_big; omega)
      simp only [core.result.Result.unwrap_or_ok, lift, bind_ok]
      step as ⟨i4, hi4, hi4'⟩
      step as ⟨r1, x5, hr1e, hx5⟩
      subst hr1e
      simp only [core.result.Result.unwrap_or_ok, lift, bind_ok]
      step as ⟨i6, hi6⟩
      rw [hx5] at hi6
      rw [hx3] at hi4
      have hi2d : i2.val = σ.distance.val := hi2
      rw [hi2d] at hcpb
      rw [h1a] at hcpp hcpb
      -- the spec after the bytes this call copies
      have hT' : T = (cmLoop (σ.length.val - count.val) σ.distance.val >>= Sym σ lit dist m n) (envOf I ocap)
          { s with out := cmOut s.out σ.distance.val count.val } := by
        obtain ⟨b, hb⟩ : ∃ b, σ.length.val = count.val + b := ⟨_, (Nat.add_sub_cancel' hcl).symm⟩
        rw [hT, hb, cmLoop_add _ _ _ _ _ _ (fun k hk => by have := hout.cp k hk; omega), Nat.add_sub_cancel_left]
      have hal0 := hout.al
      have hO : OutRel ocap B E o2 i6 (cmOut s.out σ.distance.val count.val) := by
        refine outRel_ext out o2 σ.produced i6 s.out _ count.val hout (cmOut_size _ _ _)
          (fun i hi => cmOut_pre _ _ _ _ hi) (by rw [h2o, h1s]) (by rw [h2o, h1e]) (by rw [h2a, h1a])
          hace (by have : o2.bytes.length = o1.bytes.length := hcpl; rw [h2a, h1a, this]; exact h1l)
          (by have : o2.bytes.length = o1.bytes.length := hcpl; rw [this]; exact h1m) ?_ ?_ (by rw [hi6])
        · intro i hi
          rw [hcpp i hi]; exact h1p i hi (lt_of_lt_of_le hi hal0)
        · exact copy_matches out o2.bytes.val s.out σ.distance.val count.val hd1 hdO hda hout.suf
            (fun x hx => by rw [hcpp x hx]; exact h1p x hx (lt_of_lt_of_le hx hal0)) hcpb
      have hμ : ∀ md : inflate.Mode, rank md = 0 → ∀ σ' : inflate.Inflate, σ'.mode = md →
          μ I σ' o2 { s with out := cmOut s.out σ.distance.val count.val } < μ I σ out s := by
        intro md hr σ' hσ'
        unfold μ; rw [hσ', hr, hm]
        have he2 : o2.end = out.end := by rw [h2o, h1e]
        simp only [rank, he2, h2a, h1a]; exact mu_step _ _ _ _ _ hc1 hace
      split
      · rename_i hz
        have hz' : σ.length.val - count.val = 0 := by
          have : i4.val = 0 := by rw [hz]; rfl
          omega
        refine (WP.spec_ok _).mpr ?_
        dsimp only
        unfold After
        refine ⟨{ s with out := cmOut s.out σ.distance.val count.val }, ⟨hlen, hfits, hrd, hbits, hO, hfix, ?_, by lo_tac, by ck_tac⟩, hμ .Symbol rfl _ rfl⟩
        unfold ModeInv
        refine ⟨n, lit, dist, m, hn, hmm, hlits, ?_⟩
        rw [hT', hz', bind_run, cmLoop_zero]
      · rename_i hz
        have hz' : 0 < σ.length.val - count.val := by
          rcases Nat.eq_zero_or_pos (σ.length.val - count.val) with h' | h'
          · exact absurd (u32_ext _ _ (by rw [hi4]; simpa using h')) hz
          · exact h'
        refine (WP.spec_ok _).mpr ?_
        dsimp only
        unfold After
        refine ⟨{ s with out := cmOut s.out σ.distance.val count.val }, ⟨hlen, hfits, hrd, hbits, hO, hfix, ?_, by lo_tac, by ck_tac⟩, hμ .Match rfl _ rfl⟩
        unfold ModeInv
        refine ⟨n, lit, dist, m, hn, hmm, hlits, by om, by om, hd1, hd2, ?_⟩
        rw [hT']; dsimp only; rw [hi4, cmCopy_of_loop I _ _ _ _ (by rw [cmOut_size]; omega) (by omega)]

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## A stored block's bytes on the spec's side -/

/-- `k` input bytes from byte `c`. -/
def inBytes (I : ByteArray) (c : Nat) : Nat → List UInt8
  | 0 => []
  | k + 1 => I.get! c :: inBytes I (c + 1) k

theorem inBytes_length (I : ByteArray) (c k : Nat) : (inBytes I c k).length = k := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => simp [inBytes, ih]

theorem inBytes_get (I : ByteArray) (c k j : Nat) (hj : j < k) : (inBytes I c k)[j]! = I.get! (c + j) := by
  induction k generalizing c j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [inBytes]
    | succ j =>
      simp only [inBytes, List.getElem!_cons_succ]
      rw [ih (c + 1) j (by omega)]; congr 1; omega

theorem storedCopy_succ_le (I : ByteArray) (L : Nat) (s : St) (hc : ∀ k, ocap = some k → s.out.size ≤ k) :
    storedCopy (L + 1) (envOf I ocap) s = (do let b ← byte; put b.toUInt8; storedCopy L) (envOf I ocap) s := by
  rw [storedCopy_succ]
  cases ocap with
  | none => rfl
  | some k => simp only [envOf]; rw [if_neg (by have := hc k rfl; omega)]

theorem storedCopy_out (I : ByteArray) (c k : Nat) (s : St) (hs : s.bits = 8 * c)
    (hk : c + k ≤ I.size) (hc : ∀ q, ocap = some q → s.out.size + k ≤ q + 1) :
    storedCopy k (envOf I ocap) s = .ok () { bits := s.bits + 8 * k, out := pushL s.out (inBytes I c k) } := by
  induction k generalizing c s with
  | zero => rfl
  | succ k ih =>
    rw [storedCopy_succ_le _ _ _ (fun q hq => by have := hc q hq; omega)]
    rw [bind_run]
    unfold byte
    rw [field_run _ 8 s (by show s.bits ≤ 8 * I.size; omega),
      if_pos (by show s.bits + 8 ≤ 8 * I.size; omega)]
    dsimp only
    rw [bind_run, put_none _ _ _ (fun q hq => by have := hc q hq; show s.out.size ≤ q; omega)]
    dsimp only
    rw [ih (c + 1) _ (by show s.bits + 8 = 8 * (c + 1); omega) (by omega)
      (fun q hq => by have := hc q hq; show (s.out.push _).size + k ≤ q + 1; rw [ByteArray.size_push]; omega)]
    have hb : (bitsAt I s.bits 8).toUInt8 = I.get! c := by
      rw [hs, bitsAt_byte]; exact UInt8.ofNat_toNat
    simp only [hb, inBytes, pushL]
    rw [show s.bits + 8 + 8 * k = s.bits + 8 * (k + 1) by omega]

theorem storedCopy_add (I : ByteArray) (c a b : Nat) (s : St) (f : Unit → M Unit)
    (hs : s.bits = 8 * c) (hk : c + a ≤ I.size) (hc : ∀ q, ocap = some q → s.out.size + a ≤ q + 1) :
    (storedCopy (a + b) >>= f) (envOf I ocap) s =
      (storedCopy b >>= f) (envOf I ocap) { bits := s.bits + 8 * a, out := pushL s.out (inBytes I c a) } := by
  induction a generalizing c s with
  | zero => simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero, inBytes, pushL]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, bind_run,
      storedCopy_succ_le _ _ _ (fun q hq => by have := hc q hq; omega)]
    rw [bind_run]
    unfold byte
    rw [field_run _ 8 s (by show s.bits ≤ 8 * I.size; omega),
      if_pos (by show s.bits + 8 ≤ 8 * I.size; omega)]
    dsimp only
    rw [bind_run, put_none _ _ _ (fun q hq => by have := hc q hq; show s.out.size ≤ q; omega)]
    dsimp only
    rw [← bind_run, ih (c + 1) _ (by show s.bits + 8 = 8 * (c + 1); omega) (by omega)
      (fun q hq => by have := hc q hq; show (s.out.push _).size + a ≤ q + 1; rw [ByteArray.size_push]; omega)]
    have hb : (bitsAt I s.bits 8).toUInt8 = I.get! c := by
      rw [hs, bitsAt_byte]; exact UInt8.ofNat_toNat
    simp only [hb, inBytes, pushL]
    rw [show s.bits + 8 + 8 * a = s.bits + 8 * (a + 1) by omega]

theorem storedCopy_short (I : ByteArray) (L : Nat) (s : St) (f : Unit → M Unit)
    (hs : s.bits ≤ 8 * I.size) (h : 8 * I.size < s.bits + 8) (hc : ∀ q, ocap = some q → s.out.size ≤ q) :
    ∃ s', (storedCopy (L + 1) >>= f) (envOf I ocap) s = .error (starveF (envOf I ocap) s.out) s' := by
  rw [bind_run, storedCopy_succ_le _ _ _ hc]
  rw [bind_run]
  unfold byte
  rw [field_run _ 8 s (by show s.bits ≤ 8 * I.size; omega),
    if_neg (by show ¬ (s.bits + 8 ≤ 8 * I.size); omega)]
  exact ⟨_, rfl⟩

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

theorem u32_le_max (x : Std.U32) : x.val ≤ U32.max := by scalar_tac

theorem u64_max_big : 2 ^ 63 ≤ U64.max := by simp [U64.max, U64.numBits]

theorem getElem!_take_lt (l : List Std.U8) (n j : Nat) (h : j < n) : (l.take n)[j]! = l[j]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take, if_pos h]

theorem mu_copy (x e a k b r : Nat) (h1 : 1 ≤ k) (h2 : a + k ≤ e) (h3 : b + 8 * k ≤ x) :
    3 * (x - (b + 8 * k)) + 3 * (e - (a + k)) + r < 3 * (x - b) + 3 * (e - a) + r := by omega

/-- A stored block's bytes, as many as both the input and the room allow. -/
theorem copy_sim (I : ByteArray) (T : EStateM.Result Fault St Unit) (C : Nat)
    (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output) (s : St)
    (h : InvS I ocap B E Kd T C σ inp out s) (hm : σ.mode = .Copy) :
    inflate.Inflate.copy σ inp out ⦃ r => After I ocap B E Kd T C σ out s (.Ok r.1) r.2.1 r.2.2.1 r.2.2.2.1 ⦄ := by
  obtain ⟨hlen, hfits, hrd, hbits, hout, hfix, hmode, hlo, hck⟩ := h
  have hmode' := hmode
  unfold ModeInv at hmode'; rw [hm] at hmode'
  obtain ⟨n, hn, hb0, hT⟩ := hmode'
  have hpos0 := hrd.at_
  rw [hb0] at hpos0
  set c := C - inp.length with hc
  have hsc : s.bits = 8 * c := by omega
  have hae := hout.ae
  unfold inflate.Inflate.copy
  apply WP.spec_bind (index_spec σ.length); intro i hi
  apply WP.spec_bind (room_spec out hae); intro i1 hi1
  apply WP.spec_bind (min_usize i i1); intro i2 hi2
  apply WP.spec_bind (min_usize i2 (Slice.len inp)); intro taken ht
  rw [hi2, hi, hi1, Slice.len_val] at ht
  have htl : taken.val ≤ σ.length.val := by rw [ht]; omega
  have htr : taken.val ≤ out.end.val - out.at.val := by rw [ht]; omega
  have hti : taken.val ≤ inp.length := by rw [ht]; omega
  have htm : taken.val = min (min σ.length.val (out.end.val - out.at.val)) inp.length := ht
  clear ht hi2
  have hp64 : σ.produced.val + taken.val ≤ U64.max := by
    have := hout.pr; have := hout.prod; have := u64_max_big; omega
  split
  · rename_i hl0
    split
    · rename_i ht0
      have ht0' : taken.val = 0 := by rw [ht0]; rfl
      refine (WP.spec_ok _).mpr ?_
      dsimp only
      unfold After
      refine ⟨s, ⟨hlen, hfits, hrd, hbits, hout, hfix, hmode, hlo, by ck_tac⟩, rfl, ?_⟩
      have hl0' : σ.length.val ≠ 0 := by
        intro h0; apply absurd hl0; simp [u32_ext σ.length 0#u32 (by rw [h0]; rfl)]
      by_cases hr0 : out.end.val - out.at.val = 0
      · refine Or.inr ⟨usize_ext out.at out.end (by omega), fun k hk hlt => ?_⟩
        subst hk
        obtain ⟨L, hL⟩ : ∃ L, σ.length.val = L + 1 := ⟨σ.length.val - 1, by omega⟩
        rw [hT, hL]; exact storedCopy_over I k L _ s hlt
      · have hi0 : inp.length = 0 := by
          rcases Nat.eq_zero_or_pos inp.length with h' | h'
          · exact h'
          · exfalso; rw [ht0'] at htm; omega
        refine Or.inl ⟨hi0, fun hC => ?_⟩
        obtain ⟨L, hL⟩ : ∃ L, σ.length.val = L + 1 := ⟨σ.length.val - 1, by omega⟩
        rw [hT, hL]
        exact storedCopy_short I L s _ (by rw [hsc]; omega) (by rw [hsc]; omega)
          (fun q hq => by have := hout.cp q hq; omega)
    · rename_i ht0
      have hpos : σ.length.val ≠ 0 → 1 ≤ taken.val := fun _ => by
        rcases Nat.eq_zero_or_pos taken.val with h' | h'
        · exact absurd (usize_ext _ _ (by rw [h']; rfl)) ht0
        · exact h'
      step as ⟨bytes, rest, hb1, hb2, hb3, hb4⟩
      apply WP.spec_bind (extend_spec out bytes (by first | omega | (simp only [Slice.len_val] at *; omega)) hout.sa hout.al (by have := hout.em; omega))
      rintro ⟨o1, eb⟩ ⟨h1s, h1e, h1a, h1al, h1p, h1n, h1m⟩
      dsimp only at h1s h1e h1a h1al h1p h1n h1m
      step as ⟨r, hr1, hr2⟩
      obtain ⟨x3, rfl, hx3⟩ := hr1 (le_trans htl (u32_le_max _))
      simp only [core.result.Result.unwrap_or_ok, lift, bind_ok]
      step as ⟨i5, hi5, hi5'⟩
      apply WP.spec_bind (u64_try_from_spec taken)
      rintro r1 ⟨x5, rfl, hx5⟩
      try simp only [core.result.Result.unwrap_or_ok, lift, bind_ok]
      step as ⟨i7, hi7⟩
      rw [hx3] at hi5 hi5'; rw [hx5] at hi7
      clear hx3 hx5 hr1 hr2
      try clear x3
      try clear x5
      have hrl : rest.length = inp.length - taken.val := hb2
      have hck : c + taken.val ≤ I.size := by have := hrd.fits; omega
      have hT' : T = (storedCopy (σ.length.val - taken.val) >>= Aft σ n) (envOf I ocap)
          { bits := s.bits + 8 * taken.val, out := pushL s.out (inBytes I c taken.val) } := by
        obtain ⟨b, hb⟩ : ∃ b, σ.length.val = taken.val + b := ⟨_, (Nat.add_sub_cancel' htl).symm⟩
        rw [hT, hb, storedCopy_add I c _ _ s _ hsc hck (fun q hq => by have := hout.cp q hq; omega), Nat.add_sub_cancel_left]
      have hrd' : Rd I (s.bits + 8 * taken.val) (C - rest.length) σ.hold σ.bits rest := by
        refine ⟨by rw [hb0]; omega, by rw [hrd.held, hb0]; rfl, by omega, fun j hj => ?_⟩
        rw [hb4, List.getElem!_drop]
        rw [hrd.bytes (taken.val + j) (by omega)]
        congr 2; omega
      have hO : OutRel ocap B E o1 i7 (pushL s.out (inBytes I c taken.val)) := by
        refine outRel_append out o1 σ.produced i7 s.out _ hout h1s h1e
          (by rw [h1a, inBytes_length, hb1]) (by rw [inBytes_length]; omega) h1al h1m h1p ?_
          (by rw [hi7, inBytes_length])
        intro j hj
        rw [inBytes_length] at hj
        have hjb : j < bytes.length := by omega
        rw [h1n j hjb, hb3, getElem!_take_lt _ _ _ (by omega), hrd.bytes j (by omega),
          inBytes_get I c _ j hj]
      split
      · rename_i hz
        have hz' : σ.length.val - taken.val = 0 := by
          have : i5.val = 0 := by rw [hz]; rfl
          omega
        refine (WP.spec_ok _).mpr ?_
        dsimp only
        unfold After
        refine ⟨{ bits := s.bits + 8 * taken.val, out := pushL s.out (inBytes I c taken.val) },
          ⟨by omega, hfits, hrd', hbits, hO, hfix, ?_, by lo_tac, by ck_tac⟩, ?_⟩
        · unfold ModeInv
          refine ⟨n, by om, ?_⟩
          rw [hT', hz', bind_run, storedCopy_zero]
        · unfold μ; simp only [hm, rank]
          have hae1 : o1.end = out.end := h1e
          rw [hae1, h1a, hb1]
          try simp only [Slice.len_val]
          omega
      · rename_i hz
        have hz' : 0 < σ.length.val - taken.val := by
          rcases Nat.eq_zero_or_pos (σ.length.val - taken.val) with h' | h'
          · exact absurd (u32_ext _ _ (by rw [hi5]; simpa using h')) hz
          · exact h'
        have ht1 : 1 ≤ taken.val := hpos (by omega)
        refine (WP.spec_ok _).mpr ?_
        dsimp only
        unfold After
        refine ⟨{ bits := s.bits + 8 * taken.val, out := pushL s.out (inBytes I c taken.val) },
          ⟨by omega, hfits, hrd', hbits, hO, hfix, ?_, by lo_tac, by ck_tac⟩, ?_⟩
        · unfold ModeInv
          refine ⟨n, by om, hb0, ?_⟩
          dsimp only; rw [hT', hi5]
        · unfold μ; simp only [hm, rank]
          have hae1 : o1.end = out.end := h1e
          rw [hae1, h1a, hb1]
          try simp only [Slice.len_val]
          exact mu_copy _ _ _ _ _ _ ht1 (by omega) (by rw [hsc]; omega)
  · rename_i hl0
    have hpos : σ.length.val ≠ 0 → 1 ≤ taken.val := fun h => absurd (by simpa using hl0) h
    step as ⟨bytes, rest, hb1, hb2, hb3, hb4⟩
    apply WP.spec_bind (extend_spec out bytes (by first | omega | (simp only [Slice.len_val] at *; omega)) hout.sa hout.al (by have := hout.em; omega))
    rintro ⟨o1, eb⟩ ⟨h1s, h1e, h1a, h1al, h1p, h1n, h1m⟩
    dsimp only at h1s h1e h1a h1al h1p h1n h1m
    step as ⟨r, hr1, hr2⟩
    obtain ⟨x3, rfl, hx3⟩ := hr1 (le_trans htl (u32_le_max _))
    simp only [core.result.Result.unwrap_or_ok, lift, bind_ok]
    step as ⟨i5, hi5, hi5'⟩
    apply WP.spec_bind (u64_try_from_spec taken)
    rintro r1 ⟨x5, rfl, hx5⟩
    try simp only [core.result.Result.unwrap_or_ok, lift, bind_ok]
    step as ⟨i7, hi7⟩
    rw [hx3] at hi5 hi5'; rw [hx5] at hi7
    clear hx3 hx5 hr1 hr2
    try clear x3
    try clear x5
    have hrl : rest.length = inp.length - taken.val := hb2
    have hck : c + taken.val ≤ I.size := by have := hrd.fits; omega
    have hT' : T = (storedCopy (σ.length.val - taken.val) >>= Aft σ n) (envOf I ocap)
        { bits := s.bits + 8 * taken.val, out := pushL s.out (inBytes I c taken.val) } := by
      obtain ⟨b, hb⟩ : ∃ b, σ.length.val = taken.val + b := ⟨_, (Nat.add_sub_cancel' htl).symm⟩
      rw [hT, hb, storedCopy_add I c _ _ s _ hsc hck (fun q hq => by have := hout.cp q hq; omega), Nat.add_sub_cancel_left]
    have hrd' : Rd I (s.bits + 8 * taken.val) (C - rest.length) σ.hold σ.bits rest := by
      refine ⟨by rw [hb0]; omega, by rw [hrd.held, hb0]; rfl, by omega, fun j hj => ?_⟩
      rw [hb4, List.getElem!_drop]
      rw [hrd.bytes (taken.val + j) (by omega)]
      congr 2; omega
    have hO : OutRel ocap B E o1 i7 (pushL s.out (inBytes I c taken.val)) := by
      refine outRel_append out o1 σ.produced i7 s.out _ hout h1s h1e
        (by rw [h1a, inBytes_length, hb1]) (by rw [inBytes_length]; omega) h1al h1m h1p ?_
        (by rw [hi7, inBytes_length])
      intro j hj
      rw [inBytes_length] at hj
      have hjb : j < bytes.length := by omega
      rw [h1n j hjb, hb3, getElem!_take_lt _ _ _ (by omega), hrd.bytes j (by omega),
        inBytes_get I c _ j hj]
    split
    · rename_i hz
      have hz' : σ.length.val - taken.val = 0 := by
        have : i5.val = 0 := by rw [hz]; rfl
        omega
      refine (WP.spec_ok _).mpr ?_
      dsimp only
      unfold After
      refine ⟨{ bits := s.bits + 8 * taken.val, out := pushL s.out (inBytes I c taken.val) },
        ⟨by omega, hfits, hrd', hbits, hO, hfix, ?_, by lo_tac, by ck_tac⟩, ?_⟩
      · unfold ModeInv
        refine ⟨n, by om, ?_⟩
        rw [hT', hz', bind_run, storedCopy_zero]
      · unfold μ; simp only [hm, rank]
        have hae1 : o1.end = out.end := h1e
        rw [hae1, h1a, hb1]
        try simp only [Slice.len_val]
        omega
    · rename_i hz
      have hz' : 0 < σ.length.val - taken.val := by
        rcases Nat.eq_zero_or_pos (σ.length.val - taken.val) with h' | h'
        · exact absurd (u32_ext _ _ (by rw [hi5]; simpa using h')) hz
        · exact h'
      have ht1 : 1 ≤ taken.val := hpos (by omega)
      refine (WP.spec_ok _).mpr ?_
      dsimp only
      unfold After
      refine ⟨{ bits := s.bits + 8 * taken.val, out := pushL s.out (inBytes I c taken.val) },
        ⟨by omega, hfits, hrd', hbits, hO, hfix, ?_, by lo_tac, by ck_tac⟩, ?_⟩
      · unfold ModeInv
        refine ⟨n, by om, hb0, ?_⟩
        dsimp only; rw [hT', hi5]
      · unfold μ; simp only [hm, rank]
        have hae1 : o1.end = out.end := h1e
        rw [hae1, h1a, hb1]
        try simp only [Slice.len_val]
        exact mu_copy _ _ _ _ _ _ ht1 (by omega) (by rw [hsc]; omega)

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## A stored block's header on the spec's side -/

theorem align_bits (pos b c : Nat) (h : pos + b = 8 * c) : (pos + 7) / 8 * 8 = pos + b % 8 := by
  omega

theorem stored_align (I : ByteArray) (s : St) (f : Unit → M Unit) :
    (stored >>= f) (envOf I ocap) s = (stored >>= f) (envOf I ocap) { s with bits := (s.bits + 7) / 8 * 8 } := by
  rw [bind_run, bind_run, stored_run, stored_run]
  simp only [bind_run]
  have ha : ∀ t : St, align (envOf I ocap) t = .ok () { t with bits := (t.bits + 7) / 8 * 8 } := fun t => rfl
  rw [ha, ha]
  dsimp only
  rw [show ((s.bits + 7) / 8 * 8 + 7) / 8 * 8 = (s.bits + 7) / 8 * 8 by omega]

/-- A stored block's two lengths, then its bytes. -/
theorem stored_ok (I : ByteArray) (s : St) (f : Unit → M Unit) (h8 : s.bits % 8 = 0)
    (h32 : s.bits + 32 ≤ 8 * I.size) :
    (stored >>= f) (envOf I ocap) s =
      if (bitsAt I s.bits 16 != bitsAt I (s.bits + 16) 16 ^^^ 65535) = true then
        .error .storedLengths { s with bits := s.bits + 32 }
      else (storedCopy (bitsAt I s.bits 16) >>= f) (envOf I ocap) { s with bits := s.bits + 32 } := by
  have ha : ∀ t : St, align (envOf I ocap) t = .ok () { t with bits := (t.bits + 7) / 8 * 8 } := fun t => rfl
  rw [bind_run, stored_run]
  simp only [bind_run, ha]
  rw [show (s.bits + 7) / 8 * 8 = s.bits by omega]
  rw [field_run _ 16 _ (by show s.bits ≤ 8 * I.size; omega), if_pos (by show s.bits + 16 ≤ 8 * I.size; omega)]
  dsimp only
  rw [field_run _ 16 _ (by show s.bits + 16 ≤ 8 * I.size; omega),
    if_pos (by show s.bits + 16 + 16 ≤ 8 * I.size; omega)]
  dsimp only
  rw [show s.bits + 16 + 16 = s.bits + 32 by omega]
  by_cases hc : (bitsAt I s.bits 16 != bitsAt I (s.bits + 16) 16 ^^^ 65535) = true
  · rw [if_pos hc, if_pos hc]; rfl
  · rw [if_neg hc, if_neg hc, ← bind_run]

theorem stored_short (I : ByteArray) (s : St) (f : Unit → M Unit) (h8 : s.bits % 8 = 0)
    (hs : s.bits ≤ 8 * I.size) (h32 : 8 * I.size < s.bits + 32) :
    ∃ s', (stored >>= f) (envOf I ocap) s = .error (starveF (envOf I ocap) s.out) s' := by
  have ha : ∀ t : St, align (envOf I ocap) t = .ok () { t with bits := (t.bits + 7) / 8 * 8 } := fun t => rfl
  rw [bind_run, stored_run]
  simp only [bind_run, ha]
  rw [show (s.bits + 7) / 8 * 8 = s.bits by omega]
  rw [field_run _ 16 _ (by show s.bits ≤ 8 * I.size; omega)]
  by_cases h16 : s.bits + 16 ≤ 8 * I.size
  · rw [if_pos (by show s.bits + 16 ≤ 8 * I.size; omega)]
    dsimp only
    rw [field_run _ 16 _ (by show s.bits + 16 ≤ 8 * I.size; omega),
      if_neg (by show ¬ (s.bits + 16 + 16 ≤ 8 * I.size); omega)]
    exact ⟨_, rfl⟩
  · rw [if_neg (by show ¬ (s.bits + 16 ≤ 8 * I.size); omega)]
    exact ⟨_, rfl⟩

/-- The complement check, on 32 bits read least significant first. -/
theorem stored_check (v : Std.U32) (i2 i3 i4 : Std.U32) (h2 : i2.bv = v.bv >>> 16)
    (h3 : i3.bv = ~~~ i2.bv) (h4 : i4.bv = i3.bv &&& 65535#32) :
    i4.val = (v.val / 65536 % 65536) ^^^ 65535 := by
  have hb : i4.bv = (i2.bv &&& 65535#32) ^^^ 65535#32 := by
    rw [h4, h3]; ext j hj
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_xor]
    cases (65535#32)[j] <;> cases i2.bv[j] <;> rfl
  have : i4.val = i4.bv.toNat := rfl
  rw [this, hb, BitVec.toNat_xor, BitVec.toNat_and, h2, BitVec.toNat_ushiftRight]
  have e : (65535#32).toNat = 2 ^ 16 - 1 := rfl
  rw [e, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  rfl

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-- A stored block's header: to a byte boundary, then its length and the length's complement. -/
theorem stored_sim (I : ByteArray) (T : EStateM.Result Fault St Unit) (C : Nat)
    (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output) (s : St)
    (h : InvS I ocap B E Kd T C σ inp out s) (hm : σ.mode = .Stored) :
    inflate.Inflate.stored σ inp ⦃ r => After I ocap B E Kd T C σ out s r.1 r.2.1 r.2.2 out ⦄ := by
  obtain ⟨hlen, hfits, hrd, hbits, hout, hfix, hmode, hlo, hck⟩ := h
  have hmode' := hmode
  unfold ModeInv at hmode'; rw [hm] at hmode'
  obtain ⟨n, hn, hT⟩ := hmode'
  have hpos := hrd.at_
  have hsI : s.bits ≤ 8 * I.size := by have := hrd.fits; omega
  unfold inflate.Inflate.stored
  step as ⟨i, hi⟩
  have hi' : i.val = σ.bits.val % 8 := by first | (rw [hi]; done) | (rw [hi]; rfl)
  apply WP.spec_bind (drop_spec I s.bits (C - inp.length) σ inp i (by omega) (by omega) hrd)
  rintro σ1 ⟨hσ1, hb1, hrd1⟩
  obtain ⟨h1, b1, rfl⟩ : ∃ h1 b1, σ1 = { σ with hold := h1, bits := b1 } := ⟨_, _, hσ1⟩
  dsimp only at hb1 hrd1
  have hal : (s.bits + 7) / 8 * 8 = s.bits + i.val := by rw [hi']; exact align_bits _ _ _ hpos
  rw [stored_align I s _, hal] at hT
  have h8 : (s.bits + i.val) % 8 = 0 := by omega
  apply WP.spec_bind (take_spec I (s.bits + i.val) (C - inp.length) _ inp 32#u32 (by decide) hrd1)
  rintro ⟨o, σ2, inp1⟩ ⟨k, hk, hinp1, hσ2, hlt, hge, hmatch⟩
  dsimp only at hk hinp1 hσ2 hlt hge hmatch
  obtain ⟨h2, b2, rfl⟩ : ∃ h2 b2, σ2 = { σ with hold := h2, bits := b2 } := ⟨_, _, hσ2⟩
  have hil1 := inp_len_drop inp inp1 k hinp1
  have h32 : (32#u32 : Std.U32).val = 32 := rfl
  rw [h32] at hlt hge hmatch
  cases o with
  | none =>
    obtain ⟨hz, hb2, hb3, hrd2⟩ := hmatch
    dsimp only at hb2 hb3 hrd2
    refine (WP.spec_ok _).mpr ?_
    dsimp only
    unfold After
    refine ⟨{ s with bits := s.bits + i.val }, ⟨by om, hfits, rd_shift I _ _ _ _ _ _ _ (by om) hrd2,
      by om, hout, hfix, ?_, by lo_tac, by ck_tac⟩, rfl, Or.inl ⟨hz, fun hC => ?_⟩⟩
    · unfold ModeInv; dsimp only; rw [hm]
      exact ⟨n, by om, hT⟩
    · rw [hT]
      exact stored_short I _ _ h8 (by om) (by have := hrd2.at_; om)
  | some v =>
    obtain ⟨hv, hb2, hrd2⟩ := hmatch
    dsimp only at hv hb2 hrd2
    have hb20 : b2.val = 0 := by omega
    have hfit := hrd2.fits
    have hat2 := hrd2.at_
    have h32I : s.bits + i.val + 32 ≤ 8 * I.size := by om
    rw [stored_ok I _ _ h8 (by om)] at hT
    dsimp only at hT
    have hsplit := bitsAt_add I (s.bits + i.val) 16 16
    have hlo := bitsAt_lt I (s.bits + i.val) 16
    have hhi := bitsAt_lt I (s.bits + i.val + 16) 16
    have hvs : v.val = bitsAt I (s.bits + i.val) 16 + 2 ^ 16 * bitsAt I (s.bits + i.val + 16) 16 := by
      rw [hv]; exact hsplit
    clear hsplit
    have hmask : ∀ x : Std.U32, (x &&& 65535#u32).val = x.val % 65536 := by
      intro x
      rw [UScalar.val_and, show (65535#u32 : Std.U32).val = 2 ^ 16 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2, hi2'⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4, hi4'⟩
    have hi1v : i1.val = bitsAt I (s.bits + i.val) 16 := by
      rw [hi1, hmask, hvs]; omega
    have hi4v : i4.val = bitsAt I (s.bits + i.val + 16) 16 ^^^ 65535 := by
      rw [stored_check v i2 i3 i4 hi2' (by rw [hi3]; rfl) hi4', hvs]
      congr 1; omega
    have hcond : ((i1 != i4) = true) ↔
        ((bitsAt I (s.bits + i.val) 16 != bitsAt I (s.bits + i.val + 16) 16 ^^^ 65535) = true) := by
      rw [← hi1v, ← hi4v]
      simp only [bne_iff_ne, ne_eq]
      exact ⟨fun h e => h (u32_ext _ _ e), fun h e => h (by rw [e])⟩
    split
    · rename_i hne
      refine (WP.spec_ok _).mpr ?_
      dsimp only
      unfold After
      rw [hT, if_pos (hcond.mp hne)]
      exact ⟨_, rfl⟩
    · rename_i hne
      rw [if_neg (fun h => hne (hcond.mpr h))] at hT
      step as ⟨i5, hi5⟩
      have hi5v : i5.val = bitsAt I (s.bits + i.val) 16 := by rw [hi5, hmask, hvs]; omega
      unfold After
      refine ⟨{ s with bits := s.bits + i.val + 32 }, ⟨by om, hfits,
        rd_shift I _ _ _ _ _ _ _ (by om) hrd2, by om, hout, hfix, ?_, by lo_tac, by ck_tac⟩, ?_⟩
      · unfold ModeInv
        refine ⟨n, by om, hb20, ?_⟩
        dsimp only; rw [hT, hi5v]
      · unfold μ; simp only [hm, rank]; om

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

theorem lbase_ge : ∀ i < 29, 3 ≤ lengthBase[i]! := by decide +kernel
theorem lbase_ext : ∀ i < 29, lengthBase[i]! + 2 ^ lengthExtra[i]! ≤ 259 := by decide +kernel
theorem dbase_ge : ∀ i < 30, 1 ≤ distanceBase[i]! := by decide +kernel
theorem dbase_ext : ∀ i < 30, distanceBase[i]! + 2 ^ distanceExtra[i]! ≤ 32769 := by decide +kernel

theorem slice_get_lt {T : Type} [Inhabited T] (s : Slice T) (i : Std.Usize) (h : i.val < s.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s i = ok (some s.val[i.val]!) := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq]
  rw [List.getElem?_eq_getElem h, getElem!_pos s.val i.val h]

theorem slice_get_ge {T : Type} [Inhabited T] (s : Slice T) (i : Std.Usize) (h : s.length ≤ i.val) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s i = ok none := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq]
  rw [List.getElem?_eq_none h]

/-- One round of a block's symbols, bound to the rest of the spec. -/
theorem codesK_bind_succ (l d : Code) (n : Nat) (f : Unit → M Unit) (env : Env) (s : St) :
    (codesK l d (n + 1) >>= f) env s = match l.decode env s with
      | .ok (some sym) s1 =>
        if sym < 256 then (put sym.toUInt8 >>= fun _ => codesK l d n >>= f) env s1
        else if sym = 256 then f () env s1
        else if sym ≥ 286 then .error .literalLengthCode s1
        else (field lengthExtra[sym - 257]! >>= fun e =>
          cmDist (lengthBase[sym - 257]! + e) d >>= fun _ => codesK l d n >>= f) env s1
      | .ok none s1 => .error .literalLengthCode s1
      | .error e s1 => .error e s1 := by
  rw [bind_run, codesK_succ]
  cases h : l.decode env s with
  | error e s1 => rfl
  | ok x s1 =>
    cases x with
    | none => rfl
    | some sym =>
      dsimp only
      by_cases h1 : sym < 256
      · simp only [if_pos h1, bind_run]
        cases put sym.toUInt8 env s1 <;> rfl
      · simp only [if_neg h1]
        by_cases h2 : sym = 256
        · simp only [if_pos h2]
        · simp only [if_neg h2]
          by_cases h3 : sym ≥ 286
          · simp only [if_pos h3]
          · simp only [if_neg h3, bind_run, copyMatch_run]
            cases field lengthExtra[sym - 257]! env s1 with
            | error e s2 => rfl
            | ok e s2 =>
              dsimp only
              cases cmDist (lengthBase[sym - 257]! + e) d env s2 <;> rfl

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

theorem starve_match (I : ByteArray) (s : St) (g : Option Nat → St → EStateM.Result Fault St Unit) :
    ∃ s', (match (starve (envOf I ocap) s : EStateM.Result Fault St (Option Nat)) with
      | .ok a s' => g a s' | .error e s' => .error e s') = .error (starveF (envOf I ocap) s.out) s' := ⟨_, rfl⟩

theorem from_res (e : Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual inflate.Step
      (core.convert.FromSame Error) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
    core.convert.FromSame.from]

theorem u16_of_lt (x : Nat) (h : x < 288) : (⟨BitVec.ofNat _ x⟩ : Std.U16).val = x := by
  show (BitVec.ofNat 16 x).toNat = x
  rw [BitVec.toNat_ofNat]; omega

theorem u8_max : UScalar.max .U8 = 255 := by simp [U8.max, U8.numBits]

/-- A literal/length symbol: a literal, the end of the block, or a length's base and extra bits. -/
theorem symbol_sim (I : ByteArray) (T : EStateM.Result Fault St Unit) (C : Nat)
    (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output) (s : St)
    (h : InvS I ocap B E Kd T C σ inp out s) (hm : σ.mode = .Symbol) :
    inflate.Inflate.symbol σ inp ⦃ r => After I ocap B E Kd T C σ out s r.1 r.2.1 r.2.2 out ⦄ := by
  obtain ⟨hlen, hfits, hrd, hbits, hout, hfix, hmode, hlo, hck⟩ := h
  have hmode' := hmode
  unfold ModeInv at hmode'; rw [hm] at hmode'
  obtain ⟨n, lit, dist, m, hn, hmm, hlits, hT⟩ := hmode'
  have hlits' := hlits
  obtain ⟨hbl, hbd, hll, hld, ⟨hsl, hcov⟩, hsd, -⟩ := hlits'
  have hpos := hrd.at_
  have hsI : s.bits ≤ 8 * I.size := by have := hrd.fits; omega
  have hloS : σ.bits.val < 8 ∨ Pend I s.bits lit σ.bits.val := by
    rcases hlo with h | h
    · exact Or.inl h
    · simp only [hm] at h
      exact Or.inr ((tab_more_iff _ lit .Literals hbl (by intro h; cases h) I s.bits _ _ _ inp hrd).mp h)
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by unfold Fuel at hmm; omega⟩
  rw [codesK_bind_succ, decode_run lit (envOf I ocap) s hsI] at hT
  unfold inflate.Inflate.symbol inflate.Inflate.decode
  obtain ⟨⟨r, σ1, inp1⟩, hdeq, k, hk, hinp1, hσ1, hb1, hmatch⟩ :=
    ok_of_spec (decode_loop_spec I s.bits (C - inp.length) lit .Literals σ inp hbits hll hbl hrd)
  rw [hdeq, bind_ok]
  dsimp only at hk hinp1 hσ1 hb1 hmatch
  obtain ⟨h1, b1, rfl⟩ : ∃ h1 b1, σ1 = { σ with hold := h1, bits := b1 } := ⟨_, _, hσ1⟩
  have hil1 := inp_len_drop inp inp1 k hinp1
  have hC8 : 8 * (C - inp.length + inp.length) = 8 * C := by omega
  rw [hC8] at hmatch
  cases hf : find lit (bitsAt I s.bits (max lit.longest 1)) with
  | none =>
    rw [hf] at hmatch hT
    dsimp only at hmatch hT
    by_cases hfit : s.bits + max lit.longest 1 ≤ 8 * C
    · rw [if_pos hfit] at hmatch
      rw [if_pos (show s.bits + max lit.longest 1 ≤ 8 * (envOf I ocap).input.size by
        show _ ≤ 8 * I.size; omega)] at hT
      subst hmatch
      step as ⟨cf, hcf⟩
      try simp only at hcf
      subst hcf
      simp only [from_res, bind_ok, WP.spec_ok, errOf]
      unfold After
      rw [hT]
      exact ⟨_, rfl⟩
    · rw [if_neg hfit] at hmatch
      obtain ⟨rfl, hz, hrd1⟩ := hmatch
      step as ⟨cf, hcf⟩
      try simp only at hcf
      subst hcf
      simp only [bind_ok, WP.spec_ok]
      unfold After
      refine ⟨s, ⟨by om, hfits, rd_shift I _ _ _ _ _ _ _ (by om) hrd1, by om, hout, hfix,
        modeInv_congr I T σ _ s rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun h => by
          rw [hm] at h; rcases h with h | h <;> cases h) hmode, ?_, by ck_tac⟩, rfl, Or.inl ⟨hz, fun hC => ?_⟩⟩
      · unfold Lo; right; dsimp only; rw [hm]
        refine (tab_more_iff _ lit .Literals hbl (by intro h; cases h) I s.bits _ _ _ _ hrd1).mpr ?_
        have := hrd1.at_
        unfold Pend; rw [hf]; dsimp only at this ⊢; omega
      rw [hT, if_neg (show ¬ (s.bits + max lit.longest 1 ≤ 8 * (envOf I ocap).input.size) by
        show ¬ (_ ≤ 8 * I.size); omega)]
      exact ⟨_, rfl⟩
  | some p =>
    obtain ⟨sym, len⟩ := p
    rw [hf] at hmatch hT
    dsimp only at hmatch hT
    have hsym := hsl _ _ _ hf
    have hlen1 := find_pos lit _ sym len hf
    by_cases hfit : s.bits + len ≤ 8 * C
    · rw [if_pos hfit] at hmatch
      rw [if_pos (show s.bits + len ≤ 8 * (envOf I ocap).input.size by show _ ≤ 8 * I.size; omega)] at hT
      dsimp only at hT
      obtain ⟨rfl, hrd1, hk0⟩ := hmatch
      have hb18 : b1.val < 8 := by
        have := hrd1.at_
        try dsimp only at this
        rcases hk0 with rfl | h
        · rcases hloS with h | h
          · omega
          · unfold Pend at h; rw [hf] at h; dsimp only at h; omega
        · exact h
      step as ⟨cf, hcf⟩
      try simp only at hcf
      subst hcf
      simp only [bind_ok]
      have hv16 := u16_of_lt sym hsym
      simp only [U8.Insts.CoreConvertTryFromU16TryFromIntError.try_from, core.num.tryFromUScalar]
      by_cases h256 : sym < 256
      · rw [if_pos (by rw [hv16, u8_max]; omega)]
        simp only [bind_ok, WP.spec_ok]
        rw [if_pos h256] at hT
        unfold After
        refine ⟨{ s with bits := s.bits + len }, ⟨by om, hfits, rd_shift I _ _ _ _ _ _ _ (by om) hrd1,
          by om, hout, hfix, ?_, by lo_tac, by ck_tac⟩, ?_⟩
        · unfold ModeInv
          refine ⟨n, lit, dist, m', by om, by om, hlits, ?_⟩
          rw [hT]
          have hc : (UScalar.cast .U8 (⟨BitVec.ofNat _ sym⟩ : Std.U16)).val = sym := by
            rw [UScalar.cast_val_eq, hv16]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
          rw [hc]
        · unfold μ; simp only [hm, rank]; om
      · rw [if_neg (by rw [hv16, u8_max]; omega)]
        simp only [bind_ok]
        rw [if_neg h256] at hT
        have hsv : ∀ y : Std.U16, (⟨BitVec.ofNat _ sym⟩ : Std.U16) = y → sym = y.val := by
          intro y hy; rw [← hy, hv16]
        split
        · rename_i heq
          have h256' : sym = 256 := by rw [hsv _ heq]; rfl
          rw [if_pos h256'] at hT
          simp only [WP.spec_ok]
          unfold After
          refine ⟨{ s with bits := s.bits + len }, ⟨by om, hfits, rd_shift I _ _ _ _ _ _ _ (by om) hrd1,
            by om, hout, hfix, ?_, by lo_tac, by ck_tac⟩, ?_⟩
          · unfold ModeInv
            exact ⟨n, by om, hT⟩
          · unfold μ; simp only [hm, rank]; om
        · rename_i hne
          have h256' : sym ≠ 256 := fun h => hne (by apply UScalar.eq_of_val_eq; rw [hv16, h]; rfl)
          rw [if_neg h256'] at hT
          split
          · rename_i hge
            have hge' : 257 ≤ sym := by
              have := hge; rw [UScalar.le_equiv, hv16] at this; exact this
            split
            · rename_i hlt
              have hlt' : sym < 286 := by
                have := hlt; rw [UScalar.lt_equiv, hv16] at this; exact this
              rw [if_neg (show ¬ (sym ≥ 286) by omega)] at hT
              step as ⟨i, i_post, i_post1⟩
              step as ⟨«at», at_post⟩
              simp only [lift, bind_ok]
              have hatv : «at».val = sym - 257 := by rw [at_post, i_post, hv16]
              have hsl29 : (huffman.LENGTH_BASE.to_slice).length = 29 := by
                simp [Array.to_slice, Slice.length]
              have hsle29 : (huffman.LENGTH_EXTRA.to_slice).length = 29 := by
                simp [Array.to_slice, Slice.length]
              rw [slice_get_lt _ _ (by rw [hsl29, hatv]; omega)]
              simp only [bind_ok, core.option.OptionShared0T.copied, lift, core.option.Option.unwrap_or_some]
              rw [slice_get_lt _ _ (by rw [hsle29, hatv]; omega)]
              simp only [bind_ok, core.option.OptionShared0T.copied, lift, core.option.Option.unwrap_or_some,
                WP.spec_ok]
              have hb : (huffman.LENGTH_BASE.to_slice.val[«at».val]!).val = lengthBase[sym - 257]! := by
                rw [hatv]; simp only [Array.to_slice, Slice.from_val]; exact lbase _ (by omega)
              have he : (huffman.LENGTH_EXTRA.to_slice.val[«at».val]!).val = lengthExtra[sym - 257]! := by
                rw [hatv]; simp only [Array.to_slice, Slice.from_val]; exact lext _ (by omega)
              have hi1 : (core.convert.num.FromU32U16.from (huffman.LENGTH_BASE.to_slice.val[«at».val]!)).val =
                  lengthBase[sym - 257]! := by rw [core.convert.num.FromU32U16.from_val_eq, hb]
              have hlb := lbase_ge (sym - 257) (by omega)
              have hle := lbase_ext (sym - 257) (by omega)
              have hlx := lext_lt (sym - 257) (by omega)
              unfold After
              refine ⟨{ s with bits := s.bits + len }, ⟨by om, hfits, rd_shift I _ _ _ _ _ _ _ (by om) hrd1,
                by om, hout, hfix, ?_, by lo_tac, by ck_tac⟩, ?_⟩
              · unfold ModeInv
                refine ⟨n, lit, dist, m', by om, by om, hlits, by rw [he]; exact hlx, by rw [hi1]; exact hlb,
                  by rw [hi1, he]; exact hle, ?_⟩
                rw [hT]; dsimp only; rw [hi1, he]
              · unfold μ; simp only [hm, rank]; om
            · rename_i hlt
              have hlt' : 286 ≤ sym := by
                apply Nat.le_of_not_lt; intro h; apply hlt; rw [UScalar.lt_equiv, hv16]; simpa using h
              rw [if_pos hlt'] at hT
              simp only [WP.spec_ok]
              unfold After
              rw [hT]; exact ⟨_, rfl⟩
          · rename_i hge
            have hge' : sym < 257 := by
              apply Nat.lt_of_not_le; intro h; apply hge; rw [UScalar.le_equiv, hv16]; simpa using h
            omega
    · rw [if_neg hfit] at hmatch
      obtain ⟨rfl, hz, hrd1⟩ := hmatch
      step as ⟨cf, hcf⟩
      try simp only at hcf
      subst hcf
      simp only [bind_ok, WP.spec_ok]
      unfold After
      refine ⟨s, ⟨by om, hfits, rd_shift I _ _ _ _ _ _ _ (by om) hrd1, by om, hout, hfix,
        modeInv_congr I T σ _ s rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun h => by
          rw [hm] at h; rcases h with h | h <;> cases h) hmode, ?_, by ck_tac⟩, rfl, Or.inl ⟨hz, fun hC => ?_⟩⟩
      · unfold Lo; right; dsimp only; rw [hm]
        refine (tab_more_iff _ lit .Literals hbl (by intro h; cases h) I s.bits _ _ _ _ hrd1).mpr ?_
        have := hrd1.at_
        unfold Pend; rw [hf]; dsimp only at this ⊢; omega
      rw [hT, if_neg (show ¬ (s.bits + len ≤ 8 * (envOf I ocap).input.size) by
        show ¬ (_ ≤ 8 * I.size); omega)]
      exact ⟨_, rfl⟩

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

theorem cmDist_bind (len : Nat) (d : Code) (f : Unit → M Unit) (env : Env) (s : St) :
    (cmDist len d >>= f) env s = match d.decode env s with
      | .ok (some code) s1 =>
        if code ≥ 30 then .error .distanceCode s1
        else (field distanceExtra[code]! >>= fun e => cmCopy len (distanceBase[code]! + e) >>= f) env s1
      | .ok none s1 => .error .distanceCode s1
      | .error e s1 => .error e s1 := by
  unfold cmDist
  rw [bind_run, bind_run]
  cases h : d.decode env s with
  | error e s1 => rfl
  | ok x s1 =>
    cases x with
    | none => rfl
    | some code =>
      dsimp only
      by_cases h1 : code ≥ 30
      · simp only [if_pos h1]; try rfl
      · simp only [if_neg h1, bind_run]
        cases field distanceExtra[code]! env s1 with
        | error e s2 => rfl
        | ok e s2 => dsimp only

/-- A distance symbol: its base and extra bits. -/
theorem distance_sim (I : ByteArray) (T : EStateM.Result Fault St Unit) (C : Nat)
    (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output) (s : St)
    (h : InvS I ocap B E Kd T C σ inp out s) (hm : σ.mode = .Distance) :
    inflate.Inflate.impl.distance σ inp ⦃ r => After I ocap B E Kd T C σ out s r.1 r.2.1 r.2.2 out ⦄ := by
  obtain ⟨hlen, hfits, hrd, hbits, hout, hfix, hmode, hlo, hck⟩ := h
  have hmode' := hmode
  unfold ModeInv at hmode'; rw [hm] at hmode'
  obtain ⟨n, lit, dist, m, hn, hmm, hlits, hl3, hl258, hT⟩ := hmode'
  have hlits' := hlits
  obtain ⟨hbl, hbd, hll, hld, ⟨hsl, hcov⟩, hsd, -⟩ := hlits'
  have hpos := hrd.at_
  have hsI : s.bits ≤ 8 * I.size := by have := hrd.fits; omega
  have hloS : σ.bits.val < 8 ∨ Pend I s.bits dist σ.bits.val := by
    rcases hlo with h | h
    · exact Or.inl h
    · simp only [hm] at h
      exact Or.inr ((tab_more_iff _ dist .Distances hbd (by intro h; cases h) I s.bits _ _ _ inp hrd).mp h)
  rw [cmDist_bind, decode_run dist (envOf I ocap) s hsI] at hT
  unfold inflate.Inflate.impl.distance inflate.Inflate.decode
  obtain ⟨⟨r, σ1, inp1⟩, hdeq, k, hk, hinp1, hσ1, hb1, hmatch⟩ :=
    ok_of_spec (decode_loop_spec I s.bits (C - inp.length) dist .Distances σ inp hbits hld hbd hrd)
  rw [hdeq, bind_ok]
  dsimp only at hk hinp1 hσ1 hb1 hmatch
  obtain ⟨h1, b1, rfl⟩ : ∃ h1 b1, σ1 = { σ with hold := h1, bits := b1 } := ⟨_, _, hσ1⟩
  have hil1 := inp_len_drop inp inp1 k hinp1
  have hC8 : 8 * (C - inp.length + inp.length) = 8 * C := by omega
  rw [hC8] at hmatch
  cases hf : find dist (bitsAt I s.bits (max dist.longest 1)) with
  | none =>
    rw [hf] at hmatch hT
    dsimp only at hmatch hT
    by_cases hfit : s.bits + max dist.longest 1 ≤ 8 * C
    · rw [if_pos hfit] at hmatch
      rw [if_pos (show s.bits + max dist.longest 1 ≤ 8 * (envOf I ocap).input.size by
        show _ ≤ 8 * I.size; omega)] at hT
      subst hmatch
      step as ⟨cf, hcf⟩
      try simp only at hcf
      subst hcf
      simp only [from_res, bind_ok, WP.spec_ok, errOf]
      unfold After
      rw [hT]
      exact ⟨_, rfl⟩
    · rw [if_neg hfit] at hmatch
      obtain ⟨rfl, hz, hrd1⟩ := hmatch
      step as ⟨cf, hcf⟩
      try simp only at hcf
      subst hcf
      simp only [bind_ok, WP.spec_ok]
      unfold After
      refine ⟨s, ⟨by om, hfits, rd_shift I _ _ _ _ _ _ _ (by om) hrd1, by om, hout, hfix,
        modeInv_congr I T σ _ s rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun h => by
          rw [hm] at h; rcases h with h | h <;> cases h) hmode, ?_, by ck_tac⟩, rfl, Or.inl ⟨hz, fun hC => ?_⟩⟩
      · unfold Lo; right; dsimp only; rw [hm]
        refine (tab_more_iff _ dist .Distances hbd (by intro h; cases h) I s.bits _ _ _ _ hrd1).mpr ?_
        have := hrd1.at_
        unfold Pend; rw [hf]; dsimp only at this ⊢; omega
      rw [hT, if_neg (show ¬ (s.bits + max dist.longest 1 ≤ 8 * (envOf I ocap).input.size) by
        show ¬ (_ ≤ 8 * I.size); omega)]
      exact ⟨_, rfl⟩
  | some p =>
    obtain ⟨sym, len⟩ := p
    rw [hf] at hmatch hT
    dsimp only at hmatch hT
    have hsym : sym < 288 := by have := hsd _ _ _ hf; omega
    have hlen1 := find_pos dist _ sym len hf
    by_cases hfit : s.bits + len ≤ 8 * C
    · rw [if_pos hfit] at hmatch
      rw [if_pos (show s.bits + len ≤ 8 * (envOf I ocap).input.size by show _ ≤ 8 * I.size; omega)] at hT
      dsimp only at hT
      obtain ⟨rfl, hrd1, hk0⟩ := hmatch
      have hb18 : b1.val < 8 := by
        have := hrd1.at_
        try dsimp only at this
        rcases hk0 with rfl | h
        · rcases hloS with h | h
          · omega
          · unfold Pend at h; rw [hf] at h; dsimp only at h; omega
        · exact h
      step as ⟨cf, hcf⟩
      try simp only at hcf
      subst hcf
      simp only [bind_ok]
      have hv16 := u16_of_lt sym hsym
      step as ⟨«at», at_post⟩
      simp only [lift, bind_ok]
      have hatv : «at».val = sym := by rw [at_post, hv16]
      have hsl30 : (huffman.DISTANCE_BASE.to_slice).length = 30 := by
        simp [Array.to_slice, Slice.length]
      have hsle30 : (huffman.DISTANCE_EXTRA.to_slice).length = 30 := by
        simp [Array.to_slice, Slice.length]
      by_cases h30 : sym < 30
      · rw [if_neg (show ¬ (sym ≥ 30) by omega)] at hT
        rw [slice_get_lt _ _ (by rw [hsl30, hatv]; omega), slice_get_lt _ _ (by rw [hsle30, hatv]; omega)]
        simp only [bind_ok, lift, WP.spec_ok]
        have hb : (huffman.DISTANCE_BASE.to_slice.val[«at».val]!).val = distanceBase[sym]! := by
          rw [hatv]; simp only [Array.to_slice, Slice.from_val]; exact dbase _ h30
        have he : (huffman.DISTANCE_EXTRA.to_slice.val[«at».val]!).val = distanceExtra[sym]! := by
          rw [hatv]; simp only [Array.to_slice, Slice.from_val]; exact dext _ h30
        have hi1 : (core.convert.num.FromU32U16.from (huffman.DISTANCE_BASE.to_slice.val[«at».val]!)).val =
            distanceBase[sym]! := by rw [core.convert.num.FromU32U16.from_val_eq, hb]
        have hdb := dbase_ge sym h30
        have hde := dbase_ext sym h30
        have hdx := dext_lt sym h30
        unfold After
        refine ⟨{ s with bits := s.bits + len }, ⟨by om, hfits, rd_shift I _ _ _ _ _ _ _ (by om) hrd1,
          by om, hout, hfix, ?_, by lo_tac, by ck_tac⟩, ?_⟩
        · unfold ModeInv
          refine ⟨n, lit, dist, m, by om, by om, hlits, hl3, hl258, by rw [he]; exact hdx,
            by rw [hi1]; exact hdb, by rw [hi1, he]; exact hde, ?_⟩
          rw [hT]; dsimp only; rw [hi1, he]
        · unfold μ; simp only [hm, rank]; om
      · rw [if_pos (show sym ≥ 30 by omega)] at hT
        rw [slice_get_ge _ _ (by rw [hsl30, hatv]; omega), slice_get_ge _ _ (by rw [hsle30, hatv]; omega)]
        simp only [bind_ok, lift, WP.spec_ok]
        unfold After
        rw [hT]; exact ⟨_, rfl⟩
    · rw [if_neg hfit] at hmatch
      obtain ⟨rfl, hz, hrd1⟩ := hmatch
      step as ⟨cf, hcf⟩
      try simp only at hcf
      subst hcf
      simp only [bind_ok, WP.spec_ok]
      unfold After
      refine ⟨s, ⟨by om, hfits, rd_shift I _ _ _ _ _ _ _ (by om) hrd1, by om, hout, hfix,
        modeInv_congr I T σ _ s rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun h => by
          rw [hm] at h; rcases h with h | h <;> cases h) hmode, ?_, by ck_tac⟩, rfl, Or.inl ⟨hz, fun hC => ?_⟩⟩
      · unfold Lo; right; dsimp only; rw [hm]
        refine (tab_more_iff _ dist .Distances hbd (by intro h; cases h) I s.bits _ _ _ _ hrd1).mpr ?_
        have := hrd1.at_
        unfold Pend; rw [hf]; dsimp only at this ⊢; omega
      rw [hT, if_neg (show ¬ (s.bits + len ≤ 8 * (envOf I ocap).input.size) by
        show ¬ (_ ≤ 8 * I.size); omega)]
      exact ⟨_, rfl⟩

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

theorem dyn_short {α : Type} (I : ByteArray) (f : Code × Code → M α) (s : St)
    (hs : s.bits ≤ 8 * I.size) (h : 8 * I.size < s.bits + 14) :
    ∃ s', (dynamicCodes >>= f) (envOf I ocap) s = .error (starveF (envOf I ocap) s.out) s' := by
  rw [bind_run, dynamicCodes_run, bind_run, field_run (envOf I ocap) 5 s hs]
  by_cases h1 : s.bits + 5 ≤ 8 * I.size
  · rw [if_pos (show s.bits + 5 ≤ 8 * (envOf I ocap).input.size from h1)]
    simp only []
    rw [bind_run, field_run (envOf I ocap) 5 _ (by show s.bits + 5 ≤ 8 * I.size; omega)]
    by_cases h2 : s.bits + 5 + 5 ≤ 8 * I.size
    · rw [if_pos (show s.bits + 5 + 5 ≤ 8 * (envOf I ocap).input.size from h2)]
      simp only []
      rw [bind_run, field_run (envOf I ocap) 4 _ (by show s.bits + 5 + 5 ≤ 8 * I.size; omega),
        if_neg (show ¬ (s.bits + 5 + 5 + 4 ≤ 8 * (envOf I ocap).input.size) by
          show ¬ (_ ≤ 8 * I.size); omega)]
      exact ⟨_, rfl⟩
    · rw [if_neg (show ¬ (s.bits + 5 + 5 ≤ 8 * (envOf I ocap).input.size) from h2)]
      exact ⟨_, rfl⟩
  · rw [if_neg (show ¬ (s.bits + 5 ≤ 8 * (envOf I ocap).input.size) from h1)]
    exact ⟨_, rfl⟩

theorem dyn_head {α : Type} (I : ByteArray) (f : Code × Code → M α) (s : St)
    (h : s.bits + 14 ≤ 8 * I.size) :
    (dynamicCodes >>= f) (envOf I ocap) s =
      (if 257 + bitsAt I s.bits 5 > 286 ∨ 1 + bitsAt I (s.bits + 5) 5 > 30 then
        (throw Fault.symbolCounts : M α)
      else dynFrom (257 + bitsAt I s.bits 5) (1 + bitsAt I (s.bits + 5) 5)
        (4 + bitsAt I (s.bits + 10) 4) 0 (_root_.Array.replicate 19 0) >>= f)
        (envOf I ocap) { s with bits := s.bits + 14 } := by
  rw [bind_run, dynamicCodes_run, bind_run, field_run (envOf I ocap) 5 s (by show _ ≤ 8 * I.size; omega),
    if_pos (show s.bits + 5 ≤ 8 * (envOf I ocap).input.size by show _ ≤ 8 * I.size; omega)]
  simp only []
  rw [bind_run, field_run (envOf I ocap) 5 _ (by show s.bits + 5 ≤ 8 * I.size; omega),
    if_pos (show s.bits + 5 + 5 ≤ 8 * (envOf I ocap).input.size by show _ ≤ 8 * I.size; omega)]
  simp only []
  rw [bind_run, field_run (envOf I ocap) 4 _ (by show s.bits + 5 + 5 ≤ 8 * I.size; omega),
    if_pos (show s.bits + 5 + 5 + 4 ≤ 8 * (envOf I ocap).input.size by show _ ≤ 8 * I.size; omega)]
  simp only []
  have e1 : s.bits + 5 + 5 = s.bits + 10 := by omega
  have e2 : s.bits + 10 + 4 = s.bits + 14 := by omega
  rw [e1, e2]
  by_cases hc : 257 + bitsAt I s.bits 5 > 286 ∨ 1 + bitsAt I (s.bits + 5) 5 > 30
  · rw [if_pos hc, if_pos hc]; rfl
  · rw [if_neg hc, if_neg hc, bind_run]

theorem bits14 (I : ByteArray) (p : Nat) :
    bitsAt I p 14 = bitsAt I p 5 + 32 * (bitsAt I (p + 5) 5 + 32 * bitsAt I (p + 10) 4) := by
  have h1 := bitsAt_add I p 5 9
  have h2 := bitsAt_add I (p + 5) 5 4
  rw [show p + 5 + 5 = p + 10 by omega] at h2
  rw [show (14 : Nat) = 5 + 9 by rfl, h1, h2]; norm_num

theorem u16_try_u32 (x : Std.U32) (h : x.val ≤ 65535) :
    ∃ y : Std.U16, y.val = x.val ∧
      U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from x = ok (.Ok y) := by
  simp only [U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from, core.num.tryFromUScalar]
  rw [if_pos (by simp [U16.max, U16.numBits]; omega)]
  refine ⟨_, ?_, rfl⟩
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)


theorem table_hdr_sim (I : ByteArray) (T : EStateM.Result Fault St Unit) (C : Nat)
    (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output) (s : St)
    (h : InvS I ocap B E Kd T C σ inp out s) (hm : σ.mode = .Table) :
    inflate.Inflate.table σ inp ⦃ r => After I ocap B E Kd T C σ out s r.1 r.2.1 r.2.2 out ⦄ := by
  obtain ⟨hlen, hfits, hrd, hbits, hout, hfix, hmode, hlo, hck⟩ := h
  have hlo' : σ.bits.val < 8 ∨ σ.bits.val < 14 := by simpa [Lo, hm] using hlo
  have hmode' := hmode
  simp only [ModeInv, hm] at hmode'
  obtain ⟨n, hn, hnf, hT⟩ := hmode'
  have hpos := hrd.at_
  have hsI : s.bits ≤ 8 * I.size := by omega
  unfold inflate.Inflate.table
  rw [hm]; dsimp only
  obtain ⟨⟨o, σ1, inp1⟩, hteq, k, hk, hinp1, hσ1, hlt, hge, hmatch⟩ :=
    ok_of_spec (take_spec I s.bits (C - inp.length) σ inp 14#u32 (by decide) hrd)
  rw [hteq, bind_ok]
  dsimp only at hk hinp1 hσ1 hlt hge hmatch
  obtain ⟨h1, b1, rfl⟩ : ∃ h1 b1, σ1 = { σ with hold := h1, bits := b1 } := ⟨_, _, hσ1⟩
  have hil1 := inp_len_drop inp inp1 k hinp1
  have h14 : (14#u32 : Std.U32).val = 14 := rfl
  rw [h14] at hlt hge hmatch
  cases o with
  | none =>
    obtain ⟨hz, hb1, hb3, hrd1⟩ := hmatch
    dsimp only at hb1 hb3 hrd1
    refine (WP.spec_ok _).mpr ?_
    unfold After
    refine ⟨s, ⟨by om, hfits, rd_shift I _ _ _ _ _ _ _ (by om) hrd1,
      by om, hout, hfix,
      modeInv_congr I T σ _ s rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun h => by
        rw [hm] at h; rcases h with h | h <;> cases h) hmode, by lo_tac, by ck_tac⟩, rfl, Or.inl ⟨hz, fun hC => ?_⟩⟩
    rw [hT]; exact dyn_short I _ s hsI (by omega)
  | some v =>
    obtain ⟨hv, hb1, hrd1⟩ := hmatch
    dsimp only at hv hb1 hrd1
    have h14I : s.bits + 14 ≤ 8 * I.size := by have := hrd1.at_; have := hrd1.fits; omega
    rw [dyn_head I _ s h14I] at hT
    have hvs := bits14 I s.bits
    rw [← hv] at hvs
    have ha := bitsAt_lt I s.bits 5
    have hb := bitsAt_lt I (s.bits + 5) 5
    have hc := bitsAt_lt I (s.bits + 10) 4
    have hv31 : (v &&& 31#u32).val = bitsAt I s.bits 5 := by
      rw [UScalar.val_and, show (31#u32 : Std.U32).val = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        hvs]; omega
    step as ⟨i, hi⟩
    rw [← hv31] at ha; rw [← hi] at hv31 ha
    obtain ⟨y1, hy1, hy1e⟩ := u16_try_u32 i (by omega)
    rw [hy1e]
    simp only [bind_ok, lift, core.result.Result.unwrap_or]
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have hv4 : (i3 &&& 31#u32).val = bitsAt I (s.bits + 5) 5 := by
      rw [UScalar.val_and, show (31#u32 : Std.U32).val = 2 ^ 5 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, hi3, Nat.shiftRight_eq_div_pow, hvs]; omega
    obtain ⟨y2, hy2, hy2e⟩ := u16_try_u32 (i3 &&& 31#u32) (by omega)
    rw [hy2e]
    simp only [bind_ok, lift, core.result.Result.unwrap_or]
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    have hv7 : i7.val = bitsAt I (s.bits + 10) 4 := by
      rw [hi7, Nat.shiftRight_eq_div_pow, hvs]; omega
    obtain ⟨y3, hy3, hy3e⟩ := u16_try_u32 i7 (by omega)
    rw [hy3e]
    simp only [bind_ok, lift, core.result.Result.unwrap_or]
    step as ⟨i9, hi9⟩
    have hLM : inflate.LITERALS_MAX.val = 286 := by unfold inflate.LITERALS_MAX; rfl
    have hDM : inflate.DISTANCES_MAX.val = 30 := by unfold inflate.DISTANCES_MAX; rfl
    have hi2v : i2.val = 257 + bitsAt I s.bits 5 := by rw [hi2, hy1, hv31]; omega
    have hi6v : i6.val = 1 + bitsAt I (s.bits + 5) 5 := by rw [hi6, hy2, hv4]; omega
    have hi9v : i9.val = 4 + bitsAt I (s.bits + 10) 4 := by rw [hi9, hy3, hv7]; omega
    have hk' : C - inp1.length = C - inp.length + k := by omega
    by_cases hc1 : 257 + bitsAt I s.bits 5 > 286
    · rw [if_pos (by rw [gt_iff_lt, UScalar.lt_equiv, hLM, hi2v]; omega)]
      rw [if_pos (Or.inl hc1)] at hT
      simp only [WP.spec_ok]; unfold After
      rw [hT]; exact ⟨_, rfl⟩
    rw [if_neg (by rw [gt_iff_lt, UScalar.lt_equiv, hLM, hi2v]; omega)]
    by_cases hc2 : 1 + bitsAt I (s.bits + 5) 5 > 30
    · rw [if_pos (by rw [gt_iff_lt, UScalar.lt_equiv, hDM, hi6v]; omega)]
      rw [if_pos (Or.inr hc2)] at hT
      simp only [WP.spec_ok]; unfold After
      rw [hT]; exact ⟨_, rfl⟩
    rw [if_neg (by rw [gt_iff_lt, UScalar.lt_equiv, hDM, hi6v]; omega)]
    rw [if_neg (by omega)] at hT
    have hCL : inflate.CODE_LENGTH_CODES.val = 19 := by unfold inflate.CODE_LENGTH_CODES; rfl
    step as ⟨sl, back, hsl, hsl1, hback⟩
    step as ⟨s1, hs1, hs1v⟩
    have hz : ∀ j < 19, ((back s1).val[j]!).val = 0 := by
      intro j hj
      rw [hback, List.getElem!_setSlice!_middle _ _ 0 j ⟨by omega, by rw [hs1v]; simp [hsl1, hCL]; omega,
        by simp; omega⟩, hs1v, Nat.sub_zero, getElem!_pos _ j (by simp [hsl1, hCL]; omega)]
      simp
    unfold After
    refine ⟨{ s with bits := s.bits + 14 }, ⟨by om, hfits, rd_shift I _ _ _ _ _ _ _ (by om) hrd1,
      by om, hout, fun h => absurd h hnf, ?_, by lo_tac, by ck_tac⟩, ?_⟩
    · unfold ModeInv
      refine ⟨n, _root_.Array.replicate 19 0, by om, hnf, by rw [hi2v]; omega, by rw [hi2v]; omega,
        by rw [hi6v]; omega, by rw [hi6v]; omega, by rw [hi9v]; omega, by rw [hi9v]; omega,
        Nat.zero_le _, by simp, fun j hj => ?_, ?_⟩
      · have hr : (_root_.Array.replicate 19 0 : _root_.Array Nat)[j]! = 0 := by
          rw [getElem!_pos _ j (by simp; omega)]; simp
        rw [hr]; exact ⟨hz j hj, by omega⟩
      · dsimp only
        rw [hT, hi2v, hi6v, hi9v]; rfl
    · unfold μ; simp only [hm, rank]; om

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

theorem order_all : ∀ h < 19,
    (inflate.ORDER.val[h]!).val = codeLengthOrder[h]! ∧ codeLengthOrder[h]! < 19 := by
  decide +kernel

theorem order_val (h : Nat) (hh : h < 19) :
    (inflate.ORDER.val[h]!).val = codeLengthOrder[h]! ∧ codeLengthOrder[h]! < 19 := order_all h hh

theorem dynFrom_short {α : Type} (I : ByteArray) (lc dc cc h : Nat) (cl : _root_.Array Nat)
    (f : Code × Code → M α) (s : St) (hh : h < cc)
    (hs : s.bits ≤ 8 * I.size) (h3 : 8 * I.size < s.bits + 3) :
    ∃ s', (dynFrom lc dc cc h cl >>= f) (envOf I ocap) s = .error (starveF (envOf I ocap) s.out) s' := by
  obtain ⟨m, hm⟩ : ∃ m, cc - h = m + 1 := ⟨cc - h - 1, by omega⟩
  unfold dynFrom
  rw [bind_run, bind_run, hm, clcFrom_succ, bind_run, field_run (envOf I ocap) 3 s hs,
    if_neg (show ¬ (s.bits + 3 ≤ 8 * (envOf I ocap).input.size) by show ¬ (_ ≤ 8 * I.size); omega)]
  exact ⟨_, rfl⟩

theorem dynFrom_step {α : Type} (I : ByteArray) (lc dc cc h : Nat) (cl : _root_.Array Nat)
    (f : Code × Code → M α) (s : St) (hh : h < cc) (h3 : s.bits + 3 ≤ 8 * I.size) :
    (dynFrom lc dc cc h cl >>= f) (envOf I ocap) s =
      (dynFrom lc dc cc (h + 1) (cl.set! codeLengthOrder[h]! (bitsAt I s.bits 3)) >>= f) (envOf I ocap)
        { s with bits := s.bits + 3 } := by
  obtain ⟨m, hm⟩ : ∃ m, cc - h = m + 1 := ⟨cc - h - 1, by omega⟩
  have hm' : cc - (h + 1) = m := by omega
  unfold dynFrom
  rw [bind_run, bind_run, hm, clcFrom_succ, bind_run, field_run (envOf I ocap) 3 s (by show _ ≤ 8 * I.size; omega),
    if_pos (show s.bits + 3 ≤ 8 * (envOf I ocap).input.size by show _ ≤ 8 * I.size; omega), bind_run, bind_run,
    hm']

theorem dynFrom_done {α : Type} (lc dc cc : Nat) (cl : _root_.Array Nat)
    (f : Code × Code → M α) (env : Env) (s : St) :
    (dynFrom lc dc cc cc cl >>= f) env s =
      (match Code.build cl false with
        | some code => lensK code lc (lc + dc) (lc + dc) #[] >>= f
        | none => (throw Fault.codeLengthsSet : M α)) env s := by
  unfold dynFrom
  rw [bind_run, bind_run, Nat.sub_self, clcFrom_zero]
  simp only []
  cases Code.build cl false with
  | some code => dsimp only; rw [bind_run]
  | none => rfl

theorem longestOf_le (L : _root_.Array Nat) (b : Nat) (hb : b ≤ 15) (h : ∀ x ∈ L.toList, x ≤ b) :
    longestOf L ≤ b := by
  have h15 : ∀ x ∈ L.toList, x ≤ 15 := fun x hx => (h x hx).trans hb
  by_contra hc
  have hpos := (longestOf_spec L h15).2.2 (by omega)
  unfold cnt at hpos
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hpos
  rw [List.mem_filter] at hx
  have := h x hx.1
  have := of_decide_eq_true hx.2
  omega

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

abbrev Tup := Wrapper × inflate.Mode × Std.U64 × Std.U32 × Std.U16 × Bool × Std.U32 × Std.U32 ×
  Std.U32 × Std.U64 × Std.U32 × Bool × inflate.Counts × Std.U16 × Std.Array Std.U8 320#usize × Bool ×
  huffman.Huffman × huffman.Huffman × huffman.Pairs × Slice Std.U8

def unT : Tup → inflate.Inflate × Slice Std.U8
  | (w, m, i, i1, i2, b, i3, i4, i5, i6, i7, b1, c, i8, a, b2, h, h1, p, input) => ({ wrapper := w, mode := m, hold := i, bits := i1, flags := i2, last := b, length := i3, distance := i4, check := i5, produced := i6, block_start := i7, after_long := b1, counts := c, «have» := i8, lengths := a, fixed := b2, literals := h, distances := h1, pairs := p }, input)

def toT (σ : inflate.Inflate) (inp : Slice Std.U8) : Tup := (σ.wrapper, σ.mode, σ.hold, σ.bits, σ.flags, σ.last, σ.length, σ.distance, σ.check, σ.produced, σ.block_start, σ.after_long, σ.counts, σ.«have», σ.lengths, σ.fixed, σ.literals, σ.distances, σ.pairs, inp)

theorem unT_toT (σ : inflate.Inflate) (inp : Slice Std.U8) : unT (toT σ inp) = (σ, inp) := rfl

/-- The state the code length code loop keeps: the relation, and only the bit reader, the count
read and the lengths changed. -/
def ClcInv (I : ByteArray) (ocap : Option Nat) (B : Nat) (E : Nat × Nat) (Kd : inflate.Inflate) (T : EStateM.Result Fault St Unit) (C : Nat) (σ : inflate.Inflate)
    (out : output.Output) (s : St) (σ' : inflate.Inflate) (inp' : Slice Std.U8) : Prop :=
  ∃ s', InvS I ocap B E Kd T C σ' inp' out s' ∧ σ'.mode = .CodeLengthCodes ∧
    σ' = { σ with hold := σ'.hold, bits := σ'.bits, «have» := σ'.have, lengths := σ'.lengths } ∧
    s.bits ≤ s'.bits

def ClcPost (I : ByteArray) (ocap : Option Nat) (B : Nat) (E : Nat × Nat) (Kd : inflate.Inflate) (T : EStateM.Result Fault St Unit) (C : Nat) (σ : inflate.Inflate)
    (out : output.Output) (s : St) (σ' : inflate.Inflate) (inp' : Slice Std.U8) : Prop :=
  ∃ s', InvS I ocap B E Kd T C σ' inp' out s' ∧ σ'.mode = .CodeLengthCodes ∧
    σ' = { σ with hold := σ'.hold, bits := σ'.bits, «have» := σ'.have, lengths := σ'.lengths } ∧
    s.bits ≤ s'.bits ∧
    (σ'.have.val < σ'.counts.codes.val → inp'.length = 0 ∧ (C = I.size → ∃ s'', T = .error (starveF (envOf I ocap) s'.out) s''))

@[step]
theorem u8_try_u32_spec (x : Std.U32) (h : x.val < 256) :
    U8.Insts.CoreConvertTryFromU32TryFromIntError.try_from x ⦃ r => ∃ y : Std.U8, r = .Ok y ∧ y.val = x.val ⦄ := by
  simp only [U8.Insts.CoreConvertTryFromU32TryFromIntError.try_from, core.num.tryFromUScalar]
  rw [if_pos (by simp [U8.max, U8.numBits]; omega)]
  simp only [WP.spec_ok]
  refine ⟨_, rfl, ?_⟩
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)

theorem list_set_get (l : List Std.U8) (i j : Nat) (v : Std.U8) (hi : i < l.length) :
    (l.set i v)[j]! = if j = i then v else l[j]! := by
  by_cases h : j = i
  · subst h; rw [if_pos rfl, getElem!_pos _ j (by simp; omega)]; simp
  · rw [if_neg h]
    rcases Nat.lt_or_ge j l.length with hj | hj
    · rw [getElem!_pos _ j (by simp; omega), getElem!_pos _ j hj]
      rw [List.getElem_set_ne (by omega)]
    · rw [getElem!_neg _ j (by simp; omega), getElem!_neg _ j (by omega)]

theorem arr_set_get' (a : _root_.Array Nat) (i j v : Nat) (hi : i < a.size) :
    (a.set! i v)[j]! = if j = i then v else a[j]! := by
  by_cases h : j = i
  · subst h; rw [if_pos rfl, getElem!_pos _ j (by simp; omega)]; simp
  · rw [if_neg h]
    rcases Nat.lt_or_ge j a.size with hj | hj
    · rw [getElem!_pos _ j (by simp; omega), getElem!_pos _ j hj]
      simp only [Array.set!]; rw [Array.getElem_setIfInBounds (by simpa using hj)]; simp [Ne.symm h]
    · rw [getElem!_neg _ j (by simp; omega), getElem!_neg _ j (by omega)]

theorem clc_body (I : ByteArray) (T : EStateM.Result Fault St Unit) (C : Nat) (σ : inflate.Inflate)
    (out : output.Output) (s : St) (σ' : inflate.Inflate) (inp' : Slice Std.U8)
    (hP : ClcInv I ocap B E Kd T C σ out s σ' inp') :
    inflate.Inflate.table_loop13.body σ'.wrapper σ'.mode σ'.hold σ'.bits σ'.flags σ'.last σ'.length
      σ'.distance σ'.check σ'.produced σ'.block_start σ'.after_long σ'.counts σ'.have σ'.lengths
      σ'.fixed σ'.literals σ'.distances σ'.pairs inp' ⦃ c =>
        Steps (fun x => ClcInv I ocap B E Kd T C σ out s (unT x).1 (unT x).2)
          (fun x => 19 - (unT x).1.have.val)
          (fun _ y => ClcPost I ocap B E Kd T C σ out s y.1 y.2) (toT σ' inp') c ⦄ := by
  obtain ⟨s', hI, hm, hσ, hle⟩ := hP
  obtain ⟨hlen, hfits, hrd, hbits, hout, hfix, hmode, hlo, hck⟩ := hI
  have hlo' : σ'.bits.val < 8 := by simpa [Lo, hm] using hlo
  have hmode' := hmode
  simp only [ModeInv, hm] at hmode'
  obtain ⟨n, cl, hn, hnf, hl1, hl2, hd1, hd2, hc1, hc2, hhv, hcls, hcl, hT⟩ := hmode'
  have hpos := hrd.at_
  have hsI : s'.bits ≤ 8 * I.size := by omega
  unfold inflate.Inflate.table_loop13.body
  split
  · rename_i hlt
    have hlt' : σ'.have.val < σ'.counts.codes.val := hlt
    apply WP.spec_bind (take_spec I s'.bits (C - inp'.length) σ' inp' 3#u32 (by decide) hrd)
    rintro ⟨o, σ1, inp1⟩ ⟨k, hk, hinp1, hσ1, hlt3, hge3, hmatch⟩
    dsimp only at hk hinp1 hσ1 hlt3 hge3 hmatch
    obtain ⟨h1, b1, rfl⟩ : ∃ h1 b1, σ1 = { σ' with hold := h1, bits := b1 } := ⟨_, _, hσ1⟩
    have hil1 := inp_len_drop inp' inp1 k hinp1
    have h3 : (3#u32 : Std.U32).val = 3 := rfl
    rw [h3] at hlt3 hge3 hmatch
    cases o with
    | none =>
      obtain ⟨hz, hb1, hb3, hrd1⟩ := hmatch
      dsimp only at hb1 hb3 hrd1
      refine (WP.spec_ok _).mpr ?_
      simp only [Steps, ClcPost]
      refine ⟨s', ⟨by om, hfits, rd_shift I _ _ _ _ _ _ _ (by om) hrd1, by om, hout, hfix,
        modeInv_congr I T σ' _ s' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun h => by
          rw [hm] at h; rcases h with h | h <;> cases h) hmode, by lo_tac, by ck_tac⟩, hm, ?_, hle, fun _ => ⟨hz, fun hC => ?_⟩⟩
      · rw [hσ]
      · rw [hT]; exact dynFrom_short I _ _ _ _ _ _ s' hlt' hsI (by omega)
    | some v =>
      obtain ⟨hv, hb1, hrd1⟩ := hmatch
      dsimp only at hv hb1 hrd1
      have hv8 := bitsAt_lt I s'.bits 3
      have hhv19 : σ'.have.val < 19 := by omega
      obtain ⟨hord, hord19⟩ := order_val _ hhv19
      have h3I : s'.bits + 3 ≤ 8 * I.size := by have := hrd1.at_; have := hrd1.fits; omega
      step as ⟨r, y, hr, hy⟩
      subst hr
      simp only [lift, core.result.Result.unwrap_or, bind_ok]
      step as ⟨i11, hi11⟩
      step as ⟨a1, ha1⟩
      step as ⟨i13, hi13⟩
      simp only [WP.spec_ok, Steps, unT, toT]
      refine ⟨⟨{ s' with bits := s'.bits + 3 }, ⟨by om, hfits, rd_shift I _ _ _ _ _ _ _ (by om) hrd1, by om,
        hout, hfix, ?_, by lo_tac, by ck_tac⟩, hm, ?_, by om⟩, ?_, fun _ h => h⟩
      · simp only [ModeInv, hm]
        refine ⟨n, cl.set! codeLengthOrder[σ'.have.val]! (bitsAt I s'.bits 3), by om, hnf, hl1, hl2, hd1, hd2,
          hc1, hc2, by om, by simp [hcls], fun j hj => ?_, ?_⟩
        · have hov : i11.val = codeLengthOrder[σ'.have.val]! := by
            rw [hi11, ← getElem!_pos]; simp only [core.convert.num.FromUsizeU16.from_val_eq]; exact hord
          have hiv : (core.convert.num.FromUsizeU8.from i11).val = codeLengthOrder[σ'.have.val]! := by
            rw [core.convert.num.FromUsizeU8.from_val_eq, hov]
          have hl320 : codeLengthOrder[σ'.have.val]! < σ'.lengths.val.length := by simp; omega
          have hcl19 : codeLengthOrder[σ'.have.val]! < cl.size := by omega
          rw [ha1, arr_set_get _ _ _ _ (by rw [hiv]; exact hl320), arr_set_get' _ _ _ _ hcl19, hiv]
          by_cases hjo : j = codeLengthOrder[σ'.have.val]!
          · rw [if_pos hjo, if_pos hjo, hy, hv]; exact ⟨rfl, hv8⟩
          · rw [if_neg hjo, if_neg hjo]; exact hcl j hj
        · rw [hT, dynFrom_step I _ _ _ _ _ _ s' hlt' h3I]
          rw [hi13]
      · rw [hσ]
      · omega
  · rename_i hlt
    refine (WP.spec_ok _).mpr ?_
    simp only [Steps, ClcPost]
    refine ⟨s', ⟨hlen, hfits, hrd, hbits, hout, hfix, hmode, hlo, by ck_tac⟩, hm, hσ, hle, fun h => absurd h hlt⟩

theorem clc_loop_spec (I : ByteArray) (T : EStateM.Result Fault St Unit) (C : Nat)
    (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output) (s : St)
    (h : InvS I ocap B E Kd T C σ inp out s) (hm : σ.mode = .CodeLengthCodes) :
    inflate.Inflate.table_loop13 σ.wrapper .CodeLengthCodes σ.hold σ.bits σ.flags σ.last σ.length
      σ.distance σ.check σ.produced σ.block_start σ.after_long σ.counts σ.have σ.lengths
      σ.fixed σ.literals σ.distances σ.pairs inp ⦃ y => ClcPost I ocap B E Kd T C σ out s y.1 y.2 ⦄ := by
  unfold inflate.Inflate.table_loop13
  have key := loop_run (α := Tup) (β := inflate.Inflate × Slice Std.U8)
    (fun x => inflate.Inflate.table_loop13.body (x.1) (x.2.1) (x.2.2.1) (x.2.2.2.1) (x.2.2.2.2.1) (x.2.2.2.2.2.1) (x.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2))
    (fun x => 19 - (unT x).1.have.val)
    (fun x => ClcInv I ocap B E Kd T C σ out s (unT x).1 (unT x).2)
    (fun _ y => ClcPost I ocap B E Kd T C σ out s y.1 y.2) ?_ (toT σ inp) ?_
  · have hf : (fun (x : Tup) => inflate.Inflate.table_loop13.body (x.1) (x.2.1) (x.2.2.1) (x.2.2.2.1) (x.2.2.2.2.1) (x.2.2.2.2.2.1) (x.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)) =
        (fun x => match x with
          | (w, m, i, i1, i2, b, i3, i4, i5, i6, i7, b1, c, i8, a, b2, h, h1, p, input1) => inflate.Inflate.table_loop13.body w m i i1 i2 b i3 i4 i5 i6 i7 b1 c i8 a b2 h h1 p input1) := by
      funext ⟨w, m, i, i1, i2, b, i3, i4, i5, i6, i7, b1, c, i8, a, b2, h, h1, p, input⟩; rfl
    rw [hf] at key
    rw [← hm]; exact key
  · intro x hx
    obtain ⟨w, m, i, i1, i2, b, i3, i4, i5, i6, i7, b1, c, i8, a, b2, h, h1, p, input⟩ := x
    exact clc_body I T C σ out s (unT (w, m, i, i1, i2, b, i3, i4, i5, i6, i7, b1, c, i8, a, b2, h, h1, p,
      input)).1 input hx
  · refine ⟨s, ?_, hm, ?_, le_refl _⟩
    · exact h
    · rfl

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

theorem take_get (l : List Std.U8) (t n : Nat) (ht : t < n) (hl : n ≤ l.length) :
    (l.take n)[t]! = l[t]! := by
  rw [getElem!_pos _ t (by simp; omega), getElem!_pos _ t (by omega), List.getElem_take]

theorem take_mem (l : List Std.U8) (n : Nat) (hl : n ≤ l.length) (x : Std.U8) (hx : x ∈ l.take n) :
    ∃ t < n, x = l[t]! := by
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
  have ht' : t < n := by simp at ht; omega
  exact ⟨t, ht', by rw [← take_get l t n ht' hl, getElem!_pos]⟩

theorem find_empty (L : _root_.Array Nat) (h15 : ∀ x ∈ L.toList, x ≤ 15) (h0 : longestOf L = 0)
    (x : Nat) : find (codeOf L) x = none := by
  rw [find_fm, longest_codeOf, h0]
  show fm (codeOf L) x 1 = none
  rw [fm_none]
  intro m hm
  rw [hit_codeOf L h15]
  have : m = 0 := by omega
  subst this
  rw [K_of_longest_zero L h15 h0]; omega

theorem clComplete_of_build (L : _root_.Array Nat) (h15 : ∀ x ∈ L.toList, x ≤ 15) (code : Code)
    (hsz : L.size ≤ 288) (hb : Code.build L false = some code) : ClComplete code := by
  have := build_codeOf L h15 false
  rw [hb] at this
  split at this
  · rename_i hc
    cases this
    refine ⟨symLt_codeOf L hsz, ?_⟩
    rcases hc with h0 | ⟨_, h2 | ⟨hf, _⟩⟩
    · exact Or.inl ⟨by rw [longest_codeOf, h0], find_empty L h15 h0⟩
    · refine Or.inr ⟨fun h0 => ?_, find_complete L h15 h2⟩
      rw [longest_codeOf] at h0
      rw [K_of_longest_zero L h15 h0] at h2; omega
    · cases hf
  · cases this

/-- A code `Code.build` accepts covers every string of bits, or is at most one bit long. -/
theorem cov_of_build (L : _root_.Array Nat) (h15 : ∀ x ∈ L.toList, x ≤ 15) (ob : Bool) (code : Code)
    (hb : Code.build L ob = some code) : Cov code := by
  have := build_codeOf L h15 ob
  rw [hb] at this
  split at this
  · rename_i hc
    cases this
    rcases hc with h0 | ⟨_, h2 | ⟨_, h1⟩⟩
    · exact Or.inl (by rw [longest_codeOf, h0]; omega)
    · exact Or.inr (find_complete L h15 h2)
    · exact Or.inl (by rw [longest_codeOf, h1])
  · cases this

/-- The code length code lengths, then the code length code. -/
theorem clc_sim (I : ByteArray) (T : EStateM.Result Fault St Unit) (C : Nat)
    (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output) (s : St)
    (h : InvS I ocap B E Kd T C σ inp out s) (hm : σ.mode = .CodeLengthCodes) :
    inflate.Inflate.table σ inp ⦃ r => After I ocap B E Kd T C σ out s r.1 r.2.1 r.2.2 out ⦄ := by
  have hmode' := h.mode
  simp only [ModeInv, hm] at hmode'
  obtain ⟨n, cl, hn, hnf, hl1, hl2, hd1, hd2, hc1, hc2, hhv, hcls, hcl, hT⟩ := hmode'
  have hCL : inflate.CODE_LENGTH_CODES.val = 19 := by unfold inflate.CODE_LENGTH_CODES; rfl
  unfold inflate.Inflate.table
  rw [hm]; dsimp only
  step*
  apply WP.spec_bind (clc_loop_spec I T C σ inp out s h hm)
  rintro ⟨σ1, inp1⟩ ⟨s1, hI, hm1, hσ1, hle, hwait⟩
  dsimp only at hI hm1 hσ1 hle hwait
  have hmode1 := hI.mode
  simp only [ModeInv, hm1] at hmode1
  obtain ⟨n1, cl1, hn1, hnf1, -, -, -, -, -, hc21, hhv1, hcls1, hcl1, hT1⟩ := hmode1
  have hcnt : σ1.counts = σ.counts := by rw [hσ1]
  have hfx : σ1.fixed = σ.fixed := by rw [hσ1]
  show (if σ1.have < σ1.counts.codes then ok (core.result.Result.Ok inflate.Step.Wait, σ1, inp1) else _) ⦃ _ ⦄
  split
  · rename_i hlt
    simp only [WP.spec_ok, After]
    exact ⟨s1, hI, by rw [hm1, hm], Or.inl (hwait hlt)⟩
  · rename_i hlt
    have hhc : σ1.have.val = σ1.counts.codes.val := by
      have : ¬ σ1.have.val < σ1.counts.codes.val := hlt
      omega
    rw [hhc, dynFrom_done] at hT1
    have h19 : 19 ≤ σ1.lengths.to_slice.length := by simp [Array.to_slice, Slice.length]
    step as ⟨sl, hsl, hsl1⟩
    have hslv : sl.val = σ1.lengths.val.take 19 := by
      rw [hsl, hCL]; simp [Array.to_slice]
    have hll : σ1.lengths.val.length = 320 := by simp
    have hsle : ∀ x ∈ sl.val, x.val ≤ 7 := by
      intro x hx
      rw [hslv] at hx
      obtain ⟨t, ht, rfl⟩ := take_mem _ 19 (by omega) x hx
      have := hcl1 t ht; omega
    have hLeq : lengthsOf sl.val = cl1 := by
      apply lengthsOf_eq
      · rw [hcls1, hslv]; simp
      · intro t ht
        rw [hcls1] at ht
        rw [hslv, take_get _ t 19 ht (by omega)]
        exact (hcl1 t ht).1
    obtain ⟨⟨b, hh⟩, hbeq, hpost⟩ := ok_of_spec (build_spec σ1.distances sl .CodeLengths
      (by rw [hsl1, hCL]; decide) (fun x hx => (hsle x hx).trans (by decide)) (fun _ => hsle))
    rw [hbeq, bind_ok]
    show (if b = true then _ else _) ⦃ _ ⦄
    dsimp only at hpost
    rw [hLeq] at hpost
    simp only [oneBitAllowed] at hpost
    cases hb : Code.build cl1 false with
    | none =>
      rw [hb] at hpost hT1
      dsimp only at hpost hT1
      subst hpost
      rw [if_neg (by decide)]
      simp only [WP.spec_ok, After]
      rw [hT1]; exact ⟨_, rfl⟩
    | some code =>
      rw [hb] at hpost hT1
      dsimp only at hpost hT1
      obtain ⟨rfl, hbuilt⟩ := hpost
      have h15 : ∀ x ∈ cl1.toList, x ≤ 15 := by
        intro x hx
        obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
        have ht' : t < 19 := by simp at ht; omega
        have := (hcl1 t ht').2
        rw [getElem!_pos cl1 t (by simpa using ht)] at this
        simp; omega
      obtain ⟨hcode, -⟩ := build_K cl1 h15 false code hb
      have h7 : code.longest ≤ 7 := by
        rw [hcode, longest_codeOf]
        apply longestOf_le _ 7 (by decide)
        intro x hx
        obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
        have ht' : t < 19 := by simp at ht; omega
        have := (hcl1 t ht').2
        rw [getElem!_pos cl1 t (by simpa using ht)] at this
        simp; omega
      rw [if_pos rfl]
      simp only [WP.spec_ok, After]
      have hlo1 : σ1.bits.val < 8 := by have := hI.lo; simpa [Lo, hm1] using this
      obtain ⟨hlen, hfits, hrd, hbits, hout, hfix, -⟩ := hI
      have hrs := h.rd.at_
      have hrs1 := hrd.fits
      refine ⟨s1, ⟨hlen, hfits, hrd, hbits, hout, fun h => absurd h hnf1, ?_, by lo_tac, by ck_tac⟩, ?_⟩
      · simp only [ModeInv]
        refine ⟨n1, code, σ1.counts.literals.val + σ1.counts.distances.val, #[], hn1, hnf1,
          by rw [hcnt]; exact hl1, by rw [hcnt]; exact hl2, by rw [hcnt]; exact hd1, by rw [hcnt]; exact hd2,
          hbuilt, h7, clComplete_of_build cl1 h15 code (by omega) hb, rfl, by simp, fun j hj => absurd hj (by simp), by simp, Or.inl hlo1, ?_⟩
        rw [hT1]
      · unfold μ; simp only [hm, rank]; om

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

theorem find_mod_eq (code : Code) (H m : Nat) (hm : max code.longest 1 ≤ m) :
    find code (H % 2 ^ m) = find code H := by
  cases hf : find code H with
  | some p =>
    obtain ⟨s, len⟩ := p
    exact (find_mod code H m s len ((find_len_le code H s len hf).trans hm)).mpr hf
  | none =>
    cases h2 : find code (H % 2 ^ m) with
    | none => rfl
    | some q =>
      obtain ⟨s, len⟩ := q
      have := find_len_le code _ s len h2
      rw [(find_mod code H m s len (by omega)).mp h2] at hf; cases hf

theorem decodedOf_cl (code : Code) (hl : code.longest ≤ 7) (H b : Nat) :
    decodedOf code (H % 2 ^ b % 128) b = decodedOf code (H % 2 ^ b) b := by
  by_cases hb : b ≤ 7
  · have : H % 2 ^ b < 128 := by
      have := Nat.mod_lt H (Nat.two_pow_pos b)
      have : 2 ^ b ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hb
      omega
    rw [Nat.mod_eq_of_lt this]
  · have e : H % 2 ^ b % 128 = H % 2 ^ 7 := by
      rw [show (128 : Nat) = 2 ^ 7 by rfl, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]
    rw [e]
    unfold decodedOf
    rw [find_mod_eq code H 7 (by omega), find_mod_eq code H b (by omega)]

/-- What `code_length_symbol` gives: the next symbol and its length, `0` for a string no code
starts, or `None` with the input used up. The bits stay held. -/
def ClsPost (I : ByteArray) (pos c : Nat) (code : Code) (self : inflate.Inflate) (input : Slice Std.U8)
    (o : Option (Std.U16 × Std.U32)) (self' : inflate.Inflate) (input' : Slice Std.U8) : Prop :=
  ∃ k, k ≤ input.length ∧ input'.val = input.val.drop k ∧
    self' = { self with hold := self'.hold, bits := self'.bits } ∧ self'.bits.val < 32 ∧
    Rd I pos (c + k) self'.hold self'.bits input' ∧
    (k = 0 ∨ self'.bits.val < needOf code (bitsAt I pos (max code.longest 1)) + 8) ∧
    match o with
    | some (sym, used) =>
      match find code (bitsAt I pos (max code.longest 1)) with
      | some (s, len) => sym.val = s ∧ used.val = len ∧ len ≤ self'.bits.val
      | none => sym.val = 0 ∧ used.val = max code.longest 1 ∧ max code.longest 1 ≤ self'.bits.val
    | none => input'.length = 0 ∧
      match find code (bitsAt I pos (max code.longest 1)) with
      | some (_, len) => self'.bits.val < len
      | none => self'.bits.val < max code.longest 1

abbrev ClsState := inflate.Inflate × Slice Std.U8

def ClsInv (I : ByteArray) (pos c : Nat) (code : Code) (self : inflate.Inflate) (input : Slice Std.U8)
    (x : ClsState) : Prop :=
  ∃ k, k ≤ input.length ∧ x.2.val = input.val.drop k ∧
    x.1 = { self with hold := x.1.hold, bits := x.1.bits } ∧ x.1.bits.val < 32 ∧
    Rd I pos (c + k) x.1.hold x.1.bits x.2 ∧
    (k = 0 ∨ x.1.bits.val < needOf code (bitsAt I pos (max code.longest 1)) + 8)

theorem cls_spec (I : ByteArray) (pos c : Nat) (code : Code) (self : inflate.Inflate)
    (input : Slice Std.U8) (hb : self.bits.val < 32) (hlong : code.longest ≤ 7) (hsl : SymLt code)
    (hbuilt : Built self.distances code .CodeLengths) (hrd : Rd I pos c self.hold self.bits input) :
    inflate.Inflate.code_length_symbol self input ⦃ r =>
      ClsPost I pos c code self input r.1 r.2.1 r.2.2 ⦄ := by
  unfold inflate.Inflate.code_length_symbol inflate.Inflate.code_length_symbol_loop
  have key := loop_run (α := ClsState)
    (β := Option (Std.U16 × Std.U32) × inflate.Inflate × Slice Std.U8)
    (fun x => inflate.Inflate.code_length_symbol_loop.body x.1 x.2)
    (fun x => x.2.length)
    (ClsInv I pos c code self input)
    (fun _ r => ClsPost I pos c code self input r.1 r.2.1 r.2.2) ?_ (self, input)
    ⟨0, by omega, by simp, by simp, hb, by simpa using hrd, Or.inl rfl⟩
  · have hf : (fun (x : ClsState) => inflate.Inflate.code_length_symbol_loop.body x.1 x.2) =
        (fun x => match x with
          | (self1, input1) => inflate.Inflate.code_length_symbol_loop.body self1 input1) := by
      funext ⟨a, b⟩; rfl
    rw [hf] at key; exact key
  rintro ⟨σ, inp⟩ ⟨k, hk, hinp, hσ, hbσ, hrdσ, hkz⟩
  dsimp only at hk hinp hσ hbσ hrdσ hkz ⊢
  have hil : inp.length = input.length - k := by
    have : inp.val.length = input.val.length - k := by rw [hinp, List.length_drop]
    exact this
  have hpos := hrdσ.at_
  have hdist : σ.distances = self.distances := by rw [hσ]
  have hD : decodedOf code (σ.hold.val % 128) σ.bits.val =
      match find code (bitsAt I pos (max code.longest 1)) with
      | some (s, len) => if len ≤ σ.bits.val then
          .Symbol ⟨BitVec.ofNat _ s⟩ ⟨BitVec.ofNat _ len⟩ else .More
      | none => if max code.longest 1 ≤ σ.bits.val then
          .Invalid ⟨BitVec.ofNat _ (max code.longest 1)⟩ else .More := by
    rw [hrdσ.held, ← bitsAt_mod I pos σ.bits.val (σ.bits.val + max code.longest 1) (by omega),
      decodedOf_cl code hlong, decodedOf_mod, bitsAt_mod I pos _ _ (by omega)]
    try rfl
  unfold inflate.Inflate.code_length_symbol_loop.body
  have hi : (1#u64 <<< huffman.CODE_LENGTH_BITS_MAX : Result Std.U64) = ok 128#u64 := by
    unfold huffman.CODE_LENGTH_BITS_MAX; rfl
  rw [hi, bind_ok]
  step as ⟨hold, hhold⟩
  have hh : hold.val = σ.hold.val % 128 := by rw [hhold]
  have hdec := hbuilt.2.1 hold σ.bits (fun _ => by rw [hh]; omega)
  rw [hdist, hdec, bind_ok, hh, hD]
  -- the `More` case
  have hmore : ∀ (need : Nat), σ.bits.val < need → need ≤ max code.longest 1 →
      (∀ s len, find code (bitsAt I pos (max code.longest 1)) = some (s, len) → need = len) →
      (find code (bitsAt I pos (max code.longest 1)) = none → need = max code.longest 1) →
      (do
        let i1 ← σ.bits + 1#u32
        let (b, self1, input1) ← σ.need inp i1
        if b then ok (ControlFlow.cont (self1, input1))
        else ok (ControlFlow.done (none, self1, input1)))
        ⦃ cf => Steps (ClsInv I pos c code self input) (fun x => x.2.length)
          (fun _ r => ClsPost I pos c code self input r.1 r.2.1 r.2.2) (σ, inp) cf ⦄ := by
    intro need hlt hle hs hn
    have hneed : need = needOf code (bitsAt I pos (max code.longest 1)) := by
      unfold needOf
      cases hf : find code (bitsAt I pos (max code.longest 1)) with
      | some p => obtain ⟨s, len⟩ := p; exact hs s len hf
      | none => exact hn hf
    step*
    apply WP.spec_bind (need_spec I pos (c + k) σ inp i1 (by omega) hrdσ)
    rintro ⟨b, σ1, inp1⟩ ⟨k1, hk1, hinp1, hσ1, hb1, hrd1, hbt, hbf, hlt1, hge1⟩
    dsimp only at hk1 hinp1 hσ1 hb1 hrd1 hbt hbf hlt1 hge1
    have hil1 : inp1.length = inp.length - k1 := by
      have : inp1.val.length = inp.val.length - k1 := by rw [hinp1, List.length_drop]
      exact this
    cases b with
    | true =>
      have hc1 : i1.val ≤ σ1.bits.val := hbt.mp rfl
      show (ok (ControlFlow.cont (σ1, inp1))) ⦃ _ ⦄
      simp only [WP.spec_ok, Steps]
      have hb1' : σ1.bits.val < 32 := by have := hlt1 (by omega); omega
      refine ⟨⟨k + k1, by omega, ?_, ?_, hb1', ?_,
        Or.inr (by show σ1.bits.val < _ + 8; rw [← hneed]; have := hlt1 (by omega); omega)⟩, by
        show inp1.length < inp.length; omega, fun y hy => hy⟩
      · rw [hinp1, hinp, List.drop_drop]
      · rw [hσ1]; conv_lhs => rw [hσ]
      · rw [← Nat.add_assoc]; exact hrd1
    | false =>
      have hz := hbf rfl
      have hk0 : k1 = 0 := by
        have h1 : ¬ i1.val ≤ σ1.bits.val := fun h => by cases hbt.mpr h
        omega
      subst hk0
      show (ok (ControlFlow.done (none, σ1, inp1))) ⦃ _ ⦄
      simp only [WP.spec_ok, Steps]
      refine ⟨k, by omega, by rw [hinp1, hinp, List.drop_zero], ?_, ?_, by simpa using hrd1,
        hkz.imp id (fun h => by omega), hz, ?_⟩
      · rw [hσ1]; conv_lhs => rw [hσ]
      · have := hlt1 (by omega); omega
      · cases hf : find code (bitsAt I pos (max code.longest 1)) with
        | some p =>
          obtain ⟨s, len⟩ := p
          have := hs s len hf
          simp only []
          omega
        | none =>
          have := hn hf
          simp only []
          omega
  cases hf : find code (bitsAt I pos (max code.longest 1)) with
  | some p =>
    obtain ⟨s, len⟩ := p
    have hlenL := find_len_le code _ s len hf
    simp only []
    by_cases hlb : len ≤ σ.bits.val
    · rw [if_pos hlb]
      simp only [WP.spec_ok, Steps]
      refine ⟨k, hk, hinp, hσ, hbσ, hrdσ, hkz, ?_⟩
      rw [hf]
      have hsym : s < 2 ^ 16 := by have := hsl _ _ _ hf; omega
      refine ⟨?_, ?_, hlb⟩
      · simp only [UScalar.val, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
      · simp only [UScalar.val, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    · rw [if_neg hlb]
      exact hmore len (by omega) hlenL (fun s' len' h => by rw [hf] at h; cases h; rfl)
        (fun h => by rw [hf] at h; cases h)
  | none =>
    simp only []
    by_cases hlb : max code.longest 1 ≤ σ.bits.val
    · rw [if_pos hlb]
      simp only [WP.spec_ok, Steps]
      refine ⟨k, hk, hinp, hσ, hbσ, hrdσ, hkz, ?_⟩
      rw [hf]
      refine ⟨rfl, ?_, hlb⟩
      simp only [UScalar.val, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    · rw [if_neg hlb]
      exact hmore (max code.longest 1) (by omega) (le_refl _)
        (fun s' len' h => by rw [hf] at h; cases h) (fun _ => rfl)

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-- `codeLengthRun` after its symbol. -/
def clRest (symbol : Nat) (lengths : _root_.Array Nat) (total : Nat) : M (_root_.Array Nat) := do
  if symbol < 16 then return lengths.push symbol
  let (length, count) ← match symbol with
    | 16 => do
      let count := 3 + (← field 2)
      if lengths.size == 0 then throw .bitLengthRepeat
      pure (lengths.back!, count)
    | 17 => do pure (0, 3 + (← field 3))
    | _ => do pure (0, 11 + (← field 7))
  if lengths.size + count > total then throw .bitLengthRepeat
  return lengths ++ _root_.Array.replicate count length

theorem clr_zero (I : ByteArray) (code : Code) (h0 : code.longest = 0) (L : _root_.Array Nat)
    (total : Nat) (s : St) :
    codeLengthRun code L total (envOf I ocap) s =
      if s.bits < 8 * I.size then .ok (L.push 0) { s with bits := s.bits + 1 }
      else starve (envOf I ocap) s := by
  unfold codeLengthRun
  rw [if_pos (by simp [h0]), bind_run, bit_run]
  by_cases h : s.bits < 8 * I.size
  · rw [if_pos (show s.bits < 8 * (envOf I ocap).input.size from h), if_pos h]; rfl
  · rw [if_neg (show ¬ (s.bits < 8 * (envOf I ocap).input.size) from h), if_neg h]; rfl

theorem clr_code (I : ByteArray) (code : Code) (h0 : code.longest ≠ 0) (L : _root_.Array Nat)
    (total : Nat) (s : St) (hs : s.bits ≤ 8 * I.size) :
    codeLengthRun code L total (envOf I ocap) s =
      match find code (bitsAt I s.bits (max code.longest 1)) with
      | some (sym, len) =>
        if s.bits + len ≤ 8 * I.size then clRest sym L total (envOf I ocap) { s with bits := s.bits + len }
        else starve (envOf I ocap) s
      | none =>
        if s.bits + max code.longest 1 ≤ 8 * I.size then
          .error .codeLengthsSet { s with bits := s.bits + max code.longest 1 }
        else starve (envOf I ocap) s := by
  unfold codeLengthRun
  rw [if_neg (by simp [h0]), bind_run, decode_run code (envOf I ocap) s hs]
  show _ = match find code (bitsAt (envOf I ocap).input s.bits (max code.longest 1)) with
      | some (sym, len) =>
        if s.bits + len ≤ 8 * (envOf I ocap).input.size then clRest sym L total (envOf I ocap) { s with bits := s.bits + len }
        else starve (envOf I ocap) s
      | none =>
        if s.bits + max code.longest 1 ≤ 8 * (envOf I ocap).input.size then
          .error .codeLengthsSet { s with bits := s.bits + max code.longest 1 }
        else starve (envOf I ocap) s
  cases find code (bitsAt (envOf I ocap).input s.bits (max code.longest 1)) with
  | some p =>
    obtain ⟨sym, len⟩ := p
    dsimp only
    by_cases hc : s.bits + len ≤ 8 * (envOf I ocap).input.size
    · rw [if_pos hc, if_pos hc]; rfl
    · rw [if_neg hc, if_neg hc]; rfl
  | none =>
    dsimp only
    by_cases hc : s.bits + max code.longest 1 ≤ 8 * (envOf I ocap).input.size
    · rw [if_pos hc, if_pos hc]; rfl
    · rw [if_neg hc, if_neg hc]; rfl

def extraOf (sym : Nat) : Nat := if sym = 16 then 2 else if sym = 17 then 3 else 7
def baseOf (sym : Nat) : Nat := if sym = 16 then 3 else if sym = 17 then 3 else 11

theorem clRest_lit (sym : Nat) (h : sym < 16) (L : _root_.Array Nat) (total : Nat) (env : Env) (s : St) :
    clRest sym L total env s = .ok (L.push sym) s := by
  unfold clRest; rw [if_pos h]; rfl

theorem clRest_rep (I : ByteArray) (sym : Nat) (h : 16 ≤ sym) (L : _root_.Array Nat) (total : Nat) (s : St)
    (hf : s.bits + extraOf sym ≤ 8 * I.size) :
    clRest sym L total (envOf I ocap) s =
      if sym = 16 ∧ L.size = 0 then .error .bitLengthRepeat { s with bits := s.bits + extraOf sym }
      else if L.size + (baseOf sym + bitsAt I s.bits (extraOf sym)) > total then
        .error .bitLengthRepeat { s with bits := s.bits + extraOf sym }
      else .ok (L ++ _root_.Array.replicate (baseOf sym + bitsAt I s.bits (extraOf sym))
        (if sym = 16 then L.back! else 0)) { s with bits := s.bits + extraOf sym } := by
  unfold clRest
  rw [if_neg (by omega)]
  have hsI : s.bits ≤ 8 * (envOf I ocap).input.size := by show _ ≤ 8 * I.size; unfold extraOf at hf; split at hf <;> (try split at hf) <;> omega
  by_cases h16 : sym = 16
  · subst h16
    simp only [extraOf, baseOf, if_true, true_and] at hf ⊢
    rw [bind_run, field_run (envOf I ocap) 2 s hsI, if_pos (show s.bits + 2 ≤ 8 * (envOf I ocap).input.size from hf)]
    dsimp only
    by_cases hz : L.size = 0
    · simp only [hz, beq_self_eq_true, if_true]; rfl
    · have hz' : (L.size == 0) = false := by simpa using hz
      simp only [hz, hz', if_false, Bool.false_eq_true, ↓reduceIte]
      rw [bind_run, pure_run]; dsimp only
      by_cases hc : L.size + (3 + bitsAt I s.bits 2) > total
      · rw [if_pos hc, if_pos hc]; rfl
      · rw [if_neg hc, if_neg hc]; rfl
  · by_cases h17 : sym = 17
    · subst h17
      simp only [extraOf, baseOf, show ¬ (17 = 16) by decide, if_false, if_true, false_and] at hf ⊢
      rw [bind_run, field_run (envOf I ocap) 3 s hsI, if_pos (show s.bits + 3 ≤ 8 * (envOf I ocap).input.size from hf)]
      dsimp only
      rw [bind_run, pure_run]; dsimp only
      by_cases hc : L.size + (3 + bitsAt I s.bits 3) > total
      · rw [if_pos hc, if_pos hc]; rfl
      · rw [if_neg hc, if_neg hc]; rfl
    · simp only [extraOf, baseOf, h16, h17, if_false, false_and] at hf ⊢
      rw [bind_run, field_run (envOf I ocap) 7 s hsI, if_pos (show s.bits + 7 ≤ 8 * (envOf I ocap).input.size from hf)]
      dsimp only
      rw [bind_run, pure_run]; dsimp only
      by_cases hc : L.size + (11 + bitsAt I s.bits 7) > total
      · rw [if_pos hc, if_pos hc]; rfl
      · rw [if_neg hc, if_neg hc]; rfl

theorem clRest_short (I : ByteArray) (sym : Nat) (h : 16 ≤ sym) (L : _root_.Array Nat) (total : Nat) (s : St)
    (hs : s.bits ≤ 8 * I.size) (hf : 8 * I.size < s.bits + extraOf sym) :
    ∃ s', clRest sym L total (envOf I ocap) s = .error (starveF (envOf I ocap) s.out) s' := by
  unfold clRest
  rw [if_neg (by omega)]
  have hsI : s.bits ≤ 8 * (envOf I ocap).input.size := hs
  by_cases h16 : sym = 16
  · subst h16
    simp only [extraOf, if_true] at hf ⊢
    rw [bind_run, field_run (envOf I ocap) 2 s hsI,
      if_neg (show ¬ (s.bits + 2 ≤ 8 * (envOf I ocap).input.size) by show ¬ (_ ≤ 8 * I.size); omega)]
    exact ⟨_, rfl⟩
  · by_cases h17 : sym = 17
    · subst h17
      simp only [extraOf, show ¬ (17 = 16) by decide, if_false, if_true] at hf ⊢
      rw [bind_run, field_run (envOf I ocap) 3 s hsI,
        if_neg (show ¬ (s.bits + 3 ≤ 8 * (envOf I ocap).input.size) by show ¬ (_ ≤ 8 * I.size); omega)]
      exact ⟨_, rfl⟩
    · simp only [extraOf, h16, h17, if_false] at hf ⊢
      rw [bind_run, field_run (envOf I ocap) 7 s hsI,
        if_neg (show ¬ (s.bits + 7 ≤ 8 * (envOf I ocap).input.size) by show ¬ (_ ≤ 8 * I.size); omega)]
      exact ⟨_, rfl⟩

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-- The lengths read so far, in the Rust array. -/
def LensRel (σ : inflate.Inflate) (L : _root_.Array Nat) : Prop :=
  L.size = σ.have.val ∧ ∀ j < L.size, (σ.lengths.val[j]!).val = L[j]! ∧ L[j]! ≤ 15

/-- `repeat` against `clRest` from the spec state `s` just past the symbol. -/
def RepPost (I : ByteArray) (ocap : Option Nat) (pos c : Nat) (σ : inflate.Inflate) (inp : Slice Std.U8)
    (L : _root_.Array Nat) (total : Nat) (sym : Nat) (s : St)
    (r : core.result.Result (Option Std.U16) Error) (σ' : inflate.Inflate) (inp' : Slice Std.U8) : Prop :=
  match r with
  | .Ok (some st) => ∃ L' s' k, clRest sym L total (envOf I ocap) s = .ok L' s' ∧ s'.out = s.out ∧
      s.bits ≤ s'.bits ∧ k ≤ inp.length ∧ inp'.val = inp.val.drop k ∧
      Rd I s'.bits (c + k) σ'.hold σ'.bits inp' ∧ σ'.bits.val < 32 ∧
      σ' = { σ with hold := σ'.hold, bits := σ'.bits, lengths := σ'.lengths } ∧
      L'.size = L.size + st.val ∧ 1 ≤ st.val ∧ L'.size ≤ total ∧
      (∀ j < L'.size, (σ'.lengths.val[j]!).val = L'[j]! ∧ L'[j]! ≤ 15) ∧ (k = 0 ∨ σ'.bits.val < 8)
  | .Ok none => ∃ k, k ≤ inp.length ∧ inp'.val = inp.val.drop k ∧ inp'.length = 0 ∧
      σ' = { σ with hold := σ'.hold, bits := σ'.bits } ∧ σ'.bits.val < 32 ∧
      Rd I pos (c + k) σ'.hold σ'.bits inp' ∧
      (c + k = I.size → ∃ s'', clRest sym L total (envOf I ocap) s = .error (starveF (envOf I ocap) s.out) s'') ∧
      σ'.bits.val + pos < s.bits + 8
  | .Err e => ∃ s'', clRest sym L total (envOf I ocap) s = .error (errF e) s''

@[step]
theorem get_mut_usize_spec {α : Type} [Inhabited α] (s : Slice α) (i : Std.Usize) (h : i.val < s.length) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α) s i ⦃ o back =>
      o = some s.val[i.val]! ∧ back = s.set_opt i ⦄ := by
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get_mut,
    WP.spec_ok]
  refine ⟨?_, rfl⟩
  rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (by simpa [Slice.length] using h), getElem!_pos]

@[step]
theorem u8_try_u16_spec (x : Std.U16) (h : x.val < 256) :
    U8.Insts.CoreConvertTryFromU16TryFromIntError.try_from x ⦃ r => ∃ y : Std.U8, r = .Ok y ∧ y.val = x.val ⦄ := by
  simp only [U8.Insts.CoreConvertTryFromU16TryFromIntError.try_from, core.num.tryFromUScalar]
  rw [if_pos (by simp [U8.max, U8.numBits]; omega)]
  simp only [WP.spec_ok]
  refine ⟨_, rfl, ?_⟩
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)

theorem push_get (L : _root_.Array Nat) (v j : Nat) :
    (L.push v)[j]! = if j = L.size then v else L[j]! := by
  by_cases h : j = L.size
  · subst h; rw [if_pos rfl, getElem!_pos (L.push v) L.size (by simp)]; simp
  · rw [if_neg h]
    rcases Nat.lt_or_ge j L.size with hj | hj
    · rw [getElem!_pos (L.push v) j (by simp; omega), getElem!_pos L j hj, Array.getElem_push_lt hj]
    · rw [getElem!_neg (L.push v) j (by simp; omega), getElem!_neg L j (by omega)]

theorem repeat_lit_spec (I : ByteArray) (pos c : Nat) (σ : inflate.Inflate) (inp : Slice Std.U8)
    (L : _root_.Array Nat) (total : Std.Usize) (sym : Std.U16) (used : Std.U32) (s : St)
    (hrd : Rd I pos c σ.hold σ.bits inp) (hb : σ.bits.val < 32) (hu : used.val ≤ σ.bits.val)
    (hs : s.bits = pos + used.val) (hL : LensRel σ L) (hLt : L.size < total.val) (htot : total.val ≤ 316)
    (h16 : sym.val < 16) :
    inflate.Inflate.repeat σ inp sym used total ⦃ r =>
      RepPost I ocap pos c σ inp L total.val sym.val s r.1 r.2.1 r.2.2 ⦄ := by
  obtain ⟨hLs, hLj⟩ := hL
  unfold inflate.Inflate.repeat
  step as ⟨«at», hat⟩
  rw [if_pos (by rw [UScalar.lt_equiv]; exact h16)]
  apply WP.spec_bind (drop_spec I pos c σ inp used hu (by omega) hrd)
  rintro σ1 ⟨hσ1, hb1, hrd1⟩
  have hat320 : «at».val < 320 := by rw [hat]; omega
  step as ⟨sl, back, hsl, hback⟩
  step as ⟨o, gback, ho, hgback⟩
  subst ho
  simp only []
  step as ⟨r, y, hr, hy⟩
  subst hr
  simp only [lift, core.result.Result.unwrap_or, bind_ok, WP.spec_ok, RepPost]
  have hlv : (back (gback (some y))).val = σ.lengths.val.set «at».val y := by
    rw [hback, hgback, Array.from_slice_val _ _ (by simp [Slice.set_opt_val_eq, List.length_set_opt, hsl]),
      Slice.set_opt_val_eq, set_opt_some, hsl, hσ1]
  refine ⟨L.push sym.val, s, 0, clRest_lit _ h16 _ _ _ _, rfl, le_refl _, by omega, by simp,
    by rw [hs]; simpa using hrd1, by om, ?_, by simp, le_refl _, by simp; omega, ?_, Or.inl rfl⟩
  · rw [hσ1]
  · intro j hj
    simp only [Array.size_push] at hj
    rw [hlv, push_get, list_set_get _ _ _ _ (by simp; omega), hat, ← hLs]
    by_cases hjL : j = L.size
    · rw [if_pos hjL, if_pos hjL, hy]; exact ⟨rfl, by omega⟩
    · rw [if_neg hjL, if_neg hjL]; exact hLj j (by omega)

theorem rep_eb (sym : Std.U16) : ∃ ex ba : Std.U32, ex.val = extraOf sym.val ∧ ba.val = baseOf sym.val ∧
      (match sym with
        | 16#uscalar => ok (2#u32, 3#u32)
        | 17#uscalar => ok (3#u32, 3#u32)
        | _ => ok (7#u32, 11#u32) : Result (Std.U32 × Std.U32)) = ok (ex, ba) := by
  split
  · exact ⟨_, _, by first | rfl | decide, by first | rfl | decide, rfl⟩
  · exact ⟨_, _, by first | rfl | decide, by first | rfl | decide, rfl⟩
  · rename_i h1 h2
    have e1 : sym.val ≠ 16 := fun h => h1 (by apply UScalar.eq_of_val_eq; rw [h]; rfl)
    have e2 : sym.val ≠ 17 := fun h => h2 (by apply UScalar.eq_of_val_eq; rw [h]; rfl)
    refine ⟨_, _, ?_, ?_, rfl⟩ <;> simp [extraOf, baseOf, e1, e2] <;> rfl

@[step]
theorem get_mut_range_spec {α : Type} (s : Slice α) (a b : Std.Usize) (h : a.val ≤ b.val ∧ b.val ≤ s.length) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice α) s { start := a, «end» := b }
      ⦃ o back => ∃ sl : Slice α, o = some sl ∧ sl.length = b.val - a.val ∧
        ∀ t : Slice α, t.length = b.val - a.val → (back (some t)).val = s.val.setSlice! a.val t.val ⦄ := by
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.get_mut]
  rw [if_pos (by simp only [UScalar.le_equiv]; exact h)]
  simp only [WP.spec_ok]
  refine ⟨_, rfl, ?_, fun t ht => ?_⟩
  · simp only [Slice.length, Slice.from_val]; rw [List.slice_length]; simp [Slice.length] at h; omega
  · dsimp only; rw [dif_pos ht]; simp

theorem ite_ite_same {α : Type} (p q : Prop) [Decidable p] [Decidable q] (e x : α) :
    (if p then (if q then e else x) else x) = if p ∧ q then e else x := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem app_rep_get (L : _root_.Array Nat) (n v j : Nat) :
    (L ++ _root_.Array.replicate n v)[j]! = if j < L.size then L[j]! else if j < L.size + n then v else 0 := by
  rcases Nat.lt_or_ge j L.size with h | h
  · rw [if_pos h, getElem!_pos (L ++ _root_.Array.replicate n v) j (by simp; omega), getElem!_pos L j h,
      Array.getElem_append_left h]
  · rw [if_neg (by omega)]
    rcases Nat.lt_or_ge j (L.size + n) with h2 | h2
    · rw [if_pos h2, getElem!_pos (L ++ _root_.Array.replicate n v) j (by simp; omega),
        Array.getElem_append_right h]
      simp
    · rw [if_neg (by omega), getElem!_neg (L ++ _root_.Array.replicate n v) j (by simp; omega)]; rfl

theorem repeat_rep_spec (I : ByteArray) (pos c : Nat) (σ : inflate.Inflate) (inp : Slice Std.U8)
    (L : _root_.Array Nat) (total : Std.Usize) (sym : Std.U16) (used : Std.U32) (s : St)
    (hrd : Rd I pos c σ.hold σ.bits inp) (hb : σ.bits.val < 32) (hu : used.val ≤ σ.bits.val)
    (hu7 : used.val ≤ 7)
    (hs : s.bits = pos + used.val) (hL : LensRel σ L) (hLt : L.size < total.val) (htot : total.val ≤ 316)
    (h16 : 16 ≤ sym.val) :
    inflate.Inflate.repeat σ inp sym used total ⦃ r =>
      RepPost I ocap pos c σ inp L total.val sym.val s r.1 r.2.1 r.2.2 ⦄ := by
  obtain ⟨hLs, hLj⟩ := hL
  have hpos := hrd.at_
  have hfit := hrd.fits
  unfold inflate.Inflate.repeat
  step as ⟨«at», hat⟩
  have h16' : ¬ (sym < 16#u16) := by intro h; have : sym.val < 16 := h; omega
  rw [if_neg h16']
  refine WP.spec_bind (Pₘ := fun p : Std.U32 × Std.U32 => p.1.val = extraOf sym.val ∧ p.2.val = baseOf sym.val)
    ?_ ?_
  · obtain ⟨ex, ba, hexv, hbav, hexe⟩ := rep_eb sym
    split
    · simp only [WP.spec_ok]; exact ⟨by first | rfl | decide, by first | rfl | decide⟩
    · simp only [WP.spec_ok]; exact ⟨by first | rfl | decide, by first | rfl | decide⟩
    · rename_i h1 h2
      have e1 : sym.val ≠ 16 := fun h => h1 (by apply UScalar.eq_of_val_eq; rw [h]; rfl)
      have e2 : sym.val ≠ 17 := fun h => h2 (by apply UScalar.eq_of_val_eq; rw [h]; rfl)
      simp only [WP.spec_ok, extraOf, baseOf, e1, e2, if_false]; exact ⟨rfl, rfl⟩
  rintro ⟨ex, ba⟩ ⟨hexv, hbav⟩
  dsimp only at hexv hbav
  have hex7 : ex.val ≤ 7 := by rw [hexv]; unfold extraOf; split <;> (try split) <;> omega
  step as ⟨i, hi⟩
  apply WP.spec_bind (need_spec I pos c σ inp i (by omega) hrd)
  rintro ⟨b, σ1, inp1⟩ ⟨k, hk, hinp1, hσ1, hb1, hrd1, hbt, hbf, hlt1, hge1⟩
  dsimp only at hk hinp1 hσ1 hb1 hrd1 hbt hbf hlt1 hge1
  have hil1 := inp_len_drop inp inp1 k hinp1
  cases b with
  | false =>
    have hz := hbf rfl
    have hnot : ¬ i.val ≤ σ1.bits.val := fun h => by cases hbt.mpr h
    refine (WP.spec_ok _).mpr ?_
    unfold RepPost
    have hb1' : σ1.bits.val < 32 := by
      rcases Nat.lt_or_ge σ.bits.val i.val with h | h
      · have := hlt1 h; omega
      · have := hge1 h; omega
    refine ⟨k, hk, hinp1, hz, ?_, hb1', hrd1, fun hC => ?_, by show σ1.bits.val + pos < s.bits + 8; rw [hs]; omega⟩
    · rw [hσ1]
    · apply clRest_short I _ (by omega) _ _ _ (by omega)
      have := hrd1.at_; omega
  | true =>
    have hc1 : i.val ≤ σ1.bits.val := hbt.mp rfl
    apply WP.spec_bind (drop_spec I pos (c + k) σ1 inp1 used (by omega) (by omega) hrd1)
    rintro σ2 ⟨hσ2, hb2, hrd2⟩
    have hs8 : s.bits + extraOf sym.val ≤ 8 * I.size := by
      have := hrd2.at_; have := hrd2.fits; omega
    have hR := clRest_rep (ocap := ocap) I sym.val h16 L total.val s hs8
    have hat0 : («at» = 0#usize) ↔ L.size = 0 := by
      rw [hLs, ← hat]; constructor
      · intro h; rw [h]; rfl
      · intro h; apply UScalar.eq_of_val_eq; rw [h]; rfl
    have h16e : (sym = 16#u16) ↔ sym.val = 16 := by
      constructor
      · intro h; rw [h]; rfl
      · intro h; apply UScalar.eq_of_val_eq; rw [h]; rfl
    rw [ite_ite_same]
    by_cases hz : sym = 16#u16 ∧ «at» = 0#usize
    · rw [if_pos hz]
      simp only [WP.spec_ok, RepPost]
      rw [hR, if_pos ⟨h16e.mp hz.1, hat0.mp hz.2⟩]
      exact ⟨_, rfl⟩
    rw [if_neg hz]
    have hz' : ¬ (sym.val = 16 ∧ L.size = 0) := fun h => hz ⟨h16e.mpr h.1, hat0.mpr h.2⟩
    rw [if_neg hz'] at hR
    have hpk := peek_spec σ2 ex (by omega)
    obtain ⟨i1, hi1e, hi1⟩ := ok_of_spec hpk
    rw [hi1e, bind_ok]
    have hpv : i1.val = bitsAt I s.bits (extraOf sym.val) := by
      rw [hi1, hrd2.held, bitsAt_mod I _ _ _ (by omega), hexv, hs]
    have hi1b : i1.val < 128 := by
      rw [hpv]; have := bitsAt_lt I s.bits (extraOf sym.val)
      have : 2 ^ extraOf sym.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by rw [← hexv]; exact hex7)
      omega
    have hbab : ba.val ≤ 11 := by rw [hbav]; unfold baseOf; split <;> (try split) <;> omega
    step as ⟨count, hcount⟩
    apply WP.spec_bind (drop_spec I (pos + used.val) (c + k) σ2 inp1 ex (by omega) (by omega) hrd2)
    rintro σ3 ⟨hσ3, hb3, hrd3⟩
    apply WP.spec_bind (index_spec count)
    intro i2 hi2
    step as ⟨i3, hi3⟩
    have hcv : count.val = baseOf sym.val + bitsAt I s.bits (extraOf sym.val) := by rw [hcount, hbav, hpv]
    have hcl : count.val ≤ 138 := by omega
    by_cases hgt : L.size + (baseOf sym.val + bitsAt I s.bits (extraOf sym.val)) > total.val
    · rw [if_pos (by show total.val < i3.val; rw [hi3, hi2, hat, ← hLs, hcv]; omega)]
      simp only [WP.spec_ok, RepPost]
      rw [hR, if_pos hgt]; exact ⟨_, rfl⟩
    rw [if_neg (by show ¬ (total.val < i3.val); rw [hi3, hi2, hat, ← hLs, hcv]; omega)]
    rw [if_neg hgt] at hR
    refine WP.spec_bind (Pₘ := fun p : inflate.Inflate × Std.U8 => p.1 = σ3 ∧
      p.2.val = if sym.val = 16 then L.back! else 0) ?_ ?_
    · split
      · rename_i h16'
        have hLp : 0 < L.size := by
          rcases Nat.eq_zero_or_pos L.size with h | h
          · exact absurd ⟨h16e.mp h16', h⟩ hz'
          · exact h
        step as ⟨sl, hsl⟩
        step as ⟨i4, hi4⟩
        have hi4l : i4.val < sl.length := by
          rw [hi4, hsl]; simp [Array.to_slice, Slice.length]; rw [hat]; omega
        rw [slice_get_lt _ _ hi4l]
        simp only [bind_ok, core.option.OptionShared0T.copied, lift, core.option.Option.unwrap_or_some,
          WP.spec_ok]
        refine ⟨by first | rfl | trivial, ?_⟩
        rw [if_pos (h16e.mp h16'), hsl, hi4, hat, ← hLs]
        simp only [Array.to_slice, Slice.from_val]
        have hσ3l : σ3.lengths = σ.lengths := by rw [hσ3, hσ2, hσ1]
        rw [hσ3l, (hLj (L.size - 1) (by omega)).1]
        first | rfl | simp [Array.back!] | simp [Array.back!, getElem!_def]
      · rename_i h16'
        simp only [WP.spec_ok]
        exact ⟨by first | rfl | trivial, by rw [if_neg (fun h => h16' (h16e.mpr h))]; rfl⟩
    rintro ⟨σ4, len⟩ ⟨rfl, hlenv⟩
    dsimp only at hlenv
    step as ⟨sl, back, hsl, hback⟩
    step as ⟨i4, hi4⟩
    step as ⟨o, gback, sl2, ho, hsl2, hgback⟩
    subst ho
    simp only []
    step as ⟨l1, hl1, hl1v⟩
    dsimp only at hσ3 hb3 hrd3
    obtain ⟨y5, hy5, hy5e⟩ := u16_try_u32 count (by omega)
    rw [hy5e]
    simp only [bind_ok, lift, core.result.Result.unwrap_or, WP.spec_ok, RepPost]
    have hb1' : σ1.bits.val < 32 := by
      rcases Nat.lt_or_ge σ.bits.val i.val with h | h
      · have := hlt1 h; omega
      · have := hge1 h; omega
    have hcnt : sl2.length = count.val := by rw [hsl2, hi4, hi2]; omega
    have hlen320 : σ4.lengths.val.length = 320 := by simp
    have hlv : (back (gback (some l1))).val = σ.lengths.val.setSlice! «at».val (List.replicate count.val len) := by
      rw [hback, Array.from_slice_val _ _ (by rw [hgback l1 (by omega), List.length_setSlice!, hsl]; simp),
        hgback l1 (by omega), hl1v, hsl, hcnt, hσ3, hσ2, hσ1]
    have hLb : (if sym.val = 16 then L.back! else 0) ≤ 15 := by
      split
      · rename_i h16'
        have hLp : 0 < L.size := by
          rcases Nat.eq_zero_or_pos L.size with h | h
          · exact absurd ⟨h16', h⟩ hz'
          · exact h
        have := (hLj (L.size - 1) (by omega)).2
        have e : L.back! = L[L.size - 1]! := by first | rfl | simp [Array.back!] | simp [Array.back!, getElem!_def]
        rw [e]; exact this
      · omega
    refine ⟨_, _, k, hR, rfl, by dsimp only; omega, hk, hinp1, ?_, by om, ?_, ?_, ?_, by simp; omega, ?_, ?_⟩
    · rw [show s.bits + extraOf sym.val = pos + used.val + ex.val by rw [hs, hexv]]; exact hrd3
    · rw [hσ3, hσ2, hσ1]
    · simp only [Array.size_append, Array.size_replicate]; rw [hy5, hcv]
    · rw [hy5, hcv]; unfold baseOf; split <;> (try split) <;> omega
    · intro j hj
      simp only [Array.size_append, Array.size_replicate] at hj
      rw [hlv, app_rep_get]
      rcases Nat.lt_or_ge j L.size with hjL | hjL
      · rw [if_pos hjL, List.getElem!_setSlice!_prefix _ _ _ _ (by rw [hat, ← hLs]; exact hjL)]
        exact hLj j hjL
      · rw [if_neg (by omega), if_pos (by omega), List.getElem!_setSlice!_middle _ _ _ _
          ⟨by rw [hat, ← hLs]; exact hjL, by simp; rw [hat, ← hLs, hcv]; omega, by simp; rw [hcv] at hcl; omega⟩,
          getElem!_pos _ _ (by simp; rw [hat, ← hLs, hcv]; omega), List.getElem_replicate, hlenv]
        exact ⟨rfl, hLb⟩
    · rcases Nat.eq_zero_or_pos k with h | h
      · exact Or.inl h
      · right
        have := hlt1 (by omega)
        rw [hb3, hb2]; omega

theorem repeat_spec (I : ByteArray) (pos c : Nat) (σ : inflate.Inflate) (inp : Slice Std.U8)
    (L : _root_.Array Nat) (total : Std.Usize) (sym : Std.U16) (used : Std.U32) (s : St)
    (hrd : Rd I pos c σ.hold σ.bits inp) (hb : σ.bits.val < 32) (hu : used.val ≤ σ.bits.val)
    (hu7 : used.val ≤ 7)
    (hs : s.bits = pos + used.val) (hL : LensRel σ L) (hLt : L.size < total.val) (htot : total.val ≤ 316) :
    inflate.Inflate.repeat σ inp sym used total ⦃ r =>
      RepPost I ocap pos c σ inp L total.val sym.val s r.1 r.2.1 r.2.2 ⦄ := by
  by_cases h16 : sym.val < 16
  · exact repeat_lit_spec I pos c σ inp L total sym used s hrd hb hu hs hL hLt htot h16
  · exact repeat_rep_spec I pos c σ inp L total sym used s hrd hb hu hu7 hs hL hLt htot (by omega)

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

theorem lensK_step {α : Type} (code : Code) (lc total m : Nat) (L : _root_.Array Nat)
    (f : Code × Code → M α) (env : Env) (s s1 : St) (sym : Nat) (hlt : L.size < total)
    (hcr : codeLengthRun code L total env s = clRest sym L total env s1) :
    (lensK code lc total (m + 1) L >>= f) env s =
      (clRest sym L total >>= fun L' => lensK code lc total m L' >>= f) env s1 := by
  rw [bind_run, lensK_succ, if_pos hlt, bind_run, hcr, bind_run]
  cases clRest sym L total env s1 with
  | ok L' s2 => dsimp only; rw [bind_run]
  | error e s2 => rfl

theorem lensK_full (code : Code) (lc total : Nat) (L : _root_.Array Nat) (hge : total ≤ L.size) :
    ∀ m env s, lensK code lc total m L env s = lensFinish lc total L env s := by
  intro m
  induction m with
  | zero => intro env s; unfold lensK; rw [rep_zero, bind_run]; rfl
  | succ m ih => intro env s; rw [lensK_succ, if_neg (by omega), ih]

/-- The code lengths' loop state: the relation, and only the bit reader, the count and the
lengths changed. -/
def ClInv (I : ByteArray) (ocap : Option Nat) (B : Nat) (E : Nat × Nat) (Kd : inflate.Inflate) (T : EStateM.Result Fault St Unit) (C : Nat) (σ : inflate.Inflate)
    (out : output.Output) (s : St) (σ' : inflate.Inflate) (inp' : Slice Std.U8) : Prop :=
  ∃ s', InvS I ocap B E Kd T C σ' inp' out s' ∧ σ'.mode = .CodeLengths ∧
    σ' = { σ with hold := σ'.hold, bits := σ'.bits, «have» := σ'.have, lengths := σ'.lengths } ∧
    s.bits ≤ s'.bits ∧ s'.out = s.out

def ClPost (I : ByteArray) (ocap : Option Nat) (B : Nat) (E : Nat × Nat) (Kd : inflate.Inflate) (T : EStateM.Result Fault St Unit) (C : Nat) (σ : inflate.Inflate)
    (out : output.Output) (s : St) (total : Nat)
    (y : inflate.Inflate × Slice Std.U8 × core.result.Result Bool Error) : Prop :=
  match y.2.2 with
  | .Ok true => ClInv I ocap B E Kd T C σ out s y.1 y.2.1 ∧ total ≤ y.1.have.val
  | .Ok false => ClInv I ocap B E Kd T C σ out s y.1 y.2.1 ∧ y.2.1.length = 0 ∧
      (C = I.size → ∃ s'', T = .error (starveF (envOf I ocap) s.out) s'')
  | .Err e => ∃ s', T = .error (errF e) s'

theorem cl_body (I : ByteArray) (T : EStateM.Result Fault St Unit) (C : Nat) (σ : inflate.Inflate)
    (out : output.Output) (s : St) (total : Std.Usize)
    (htot : total.val = σ.counts.literals.val + σ.counts.distances.val)
    (σ' : inflate.Inflate) (inp' : Slice Std.U8)
    (hP : ClInv I ocap B E Kd T C σ out s σ' inp') :
    inflate.Inflate.code_lengths_loop.body total σ'.wrapper σ'.mode σ'.hold σ'.bits σ'.flags σ'.last
      σ'.length σ'.distance σ'.check σ'.produced σ'.block_start σ'.after_long σ'.counts σ'.have
      σ'.lengths σ'.fixed σ'.literals σ'.distances σ'.pairs inp' ⦃ c =>
        Steps (fun x => ClInv I ocap B E Kd T C σ out s (unT x).1 (unT x).2)
          (fun x => 320 - (unT x).1.have.val)
          (fun _ y => ClPost I ocap B E Kd T C σ out s total.val y) (toT σ' inp') c ⦄ := by
  obtain ⟨s', hI, hm, hσ, hle, hso0⟩ := hP
  have hI' := hI
  obtain ⟨hlen, hfits, hrd, hbits, hout, hfix, hmode⟩ := hI'
  have hmode' := hmode
  simp only [ModeInv, hm] at hmode'
  obtain ⟨n, code, m, L, hn, hnf, hl1, hl2, hd1, hd2, hbuilt, h7, hcomp, hLs, hLle, hLj, hfuel, hclo, hT⟩ := hmode'
  have hcnt : σ'.counts = σ.counts := by rw [hσ]
  rw [← hcnt] at htot
  have hpos := hrd.at_
  have hsI : s'.bits ≤ 8 * I.size := by have := hrd.fits; omega
  unfold inflate.Inflate.code_lengths_loop.body
  step as ⟨i9, hi9⟩
  split
  · rename_i hge
    have hge' : total.val ≤ σ'.have.val := by have : total.val ≤ i9.val := hge; omega
    refine (WP.spec_ok _).mpr ?_
    simp only [Steps, ClPost]
    exact ⟨⟨s', hI, hm, hσ, hle, hso0⟩, hge'⟩
  rename_i hlt
  have hlt' : σ'.have.val < total.val := by
    have : ¬ (total.val ≤ i9.val) := hlt; omega
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [← htot] at hT hfuel hLle
  obtain ⟨hsl, hcases⟩ := hcomp
  apply WP.spec_bind (cls_spec I s'.bits (C - inp'.length) code σ' inp' hbits h7 hsl hbuilt hrd)
  rintro ⟨o, σ1, inp1⟩ ⟨k, hk, hinp1, hσ1, hb1, hrd1, hkc, hmatch⟩
  dsimp only at hk hinp1 hσ1 hb1 hrd1 hkc hmatch
  obtain ⟨h1, b1, rfl⟩ : ∃ h1 b1, σ1 = { σ' with hold := h1, bits := b1 } := ⟨_, _, hσ1⟩
  have hil1 := inp_len_drop inp' inp1 k hinp1
  have hpos1 := hrd1.at_
  have hf1 := hrd1.fits
  dsimp only at hpos1 hf1 hb1
  cases o with
  | none =>
    obtain ⟨hz, hlb⟩ := hmatch
    refine (WP.spec_ok _).mpr ?_
    simp only [Steps, ClPost]
    refine ⟨⟨s', ⟨by om, hfits, rd_shift I _ _ _ _ _ _ _ (by om) hrd1, by om, hout, hfix,
      ?_, by lo_tac, by ck_tac⟩, hm, ?_, hle, hso0⟩, hz, fun hC => ?_⟩
    · simp only [ModeInv, hm]
      refine ⟨n, code, m' + 1, L, hn, hnf, hl1, hl2, hd1, hd2, hbuilt, h7, ⟨hsl, hcases⟩, hLs,
        by rw [← htot]; exact hLle, hLj, by rw [← htot]; exact hfuel, Or.inr ⟨by rw [← htot]; omega, ?_⟩,
        by rw [← htot]; exact hT⟩
      unfold needOf
      cases hf : find code (bitsAt I s'.bits (max code.longest 1)) with
      | some p => obtain ⟨_, len⟩ := p; rw [hf] at hlb; dsimp only at hlb ⊢; omega
      | none => rw [hf] at hlb; dsimp only at hlb ⊢; omega
    · rw [hσ]
    · have hend : s'.bits + b1.val = 8 * I.size := by omega
      rw [hT, bind_run, lensK_succ, if_pos (by omega), bind_run]
      rcases hcases with ⟨h0, hnone⟩ | ⟨h0, hall⟩
      · rw [hnone] at hlb
        dsimp only at hlb
        rw [h0] at hlb
        rw [clr_zero I code h0, if_neg (by omega)]
        rw [← hso0]; exact ⟨_, rfl⟩
      · obtain ⟨s0, l0, hf0⟩ := hall (bitsAt I s'.bits (max code.longest 1))
        rw [hf0] at hlb
        dsimp only at hlb
        rw [clr_code I code h0 L _ s' hsI, hf0]
        dsimp only
        rw [if_neg (by omega)]
        rw [← hso0]; exact ⟨_, rfl⟩
  | some p =>
    obtain ⟨sym, used⟩ := p
    have hcr : codeLengthRun code L total.val (envOf I ocap) s' =
        clRest sym.val L total.val (envOf I ocap) { s' with bits := s'.bits + used.val } ∧
        used.val ≤ b1.val ∧ used.val ≤ 7 := by
      rcases hcases with ⟨h0, hnone⟩ | ⟨h0, hall⟩
      · rw [hnone] at hmatch
        obtain ⟨hs0, hu, hle1⟩ := hmatch
        dsimp only at hs0 hu hle1
        rw [h0] at hu hle1
        simp only [Nat.zero_max] at hu hle1
        rw [clr_zero I code h0, if_pos (by omega), hs0, hu, clRest_lit 0 (by decide)]
        exact ⟨rfl, by omega, by omega⟩
      · obtain ⟨s0, l0, hf0⟩ := hall (bitsAt I s'.bits (max code.longest 1))
        rw [hf0] at hmatch
        obtain ⟨hs0, hu, hle1⟩ := hmatch
        dsimp only at hs0 hu hle1
        have := find_len_le code _ s0 l0 hf0
        rw [clr_code I code h0 L _ s' hsI, hf0]
        dsimp only
        rw [if_pos (by omega), hs0, hu]
        exact ⟨rfl, by omega, by omega⟩
    obtain ⟨hcr, hub, hu7⟩ := hcr
    have hused : used.val = needOf code (bitsAt I s'.bits (max code.longest 1)) := by
      unfold needOf
      cases hf : find code (bitsAt I s'.bits (max code.longest 1)) with
      | some p => obtain ⟨_, len⟩ := p; rw [hf] at hmatch; exact hmatch.2.1
      | none => rw [hf] at hmatch; exact hmatch.2.1
    have hb1u : b1.val < used.val + 8 := by
      rcases hkc with rfl | h
      · have e1 := hrd1.at_; have e2 := hrd.at_
        have hbe : b1.val = σ'.bits.val := by dsimp only at e1; omega
        rw [hbe, hused]
        rcases hclo with h | ⟨-, h⟩ <;> omega
      · have h' : b1.val < needOf code (bitsAt I s'.bits (max code.longest 1)) + 8 := h
        omega
    have hT0 := hT
    rw [lensK_step code σ'.counts.literals.val total.val m' L _ (envOf I ocap) s' _ sym.val (by omega) hcr] at hT
    have hLR : LensRel { σ' with hold := h1, bits := b1 } L := ⟨hLs, hLj⟩
    apply WP.spec_bind (repeat_spec I s'.bits (C - inp'.length + k) _ inp1 L total sym used
      { s' with bits := s'.bits + used.val } hrd1 (by om) hub hu7 rfl hLR (by omega) (by omega))
    rintro ⟨r, σ2, inp2⟩ hR
    dsimp only at hR
    cases r with
    | Err e =>
      obtain ⟨s'', hclr⟩ := hR
      refine (WP.spec_ok _).mpr ?_
      simp only [Steps, ClPost]
      rw [hT, bind_run, hclr]; first | exact ⟨_, rfl⟩ | (rw [← hso0]; exact ⟨_, rfl⟩)
    | Ok o1 =>
      cases o1 with
      | none =>
        obtain ⟨k2, hk2, hinp2, hz, hσ2, hb2, hrd2, htr, hwb⟩ := hR
        obtain ⟨h2, b2, rfl⟩ : ∃ h2 b2, σ2 = { σ' with hold := h2, bits := b2 } := ⟨_, _, hσ2⟩
        have hil2 := inp_len_drop inp1 inp2 k2 hinp2
        refine (WP.spec_ok _).mpr ?_
        simp only [Steps, ClPost]
        refine ⟨⟨s', ⟨by om, hfits, rd_shift I _ _ _ _ _ _ _ (by om) hrd2, by om, hout, hfix,
          ?_, by lo_tac, by ck_tac⟩, hm, ?_, hle, hso0⟩, hz, fun hC => ?_⟩
        · simp only [ModeInv, hm]
          refine ⟨n, code, m' + 1, L, hn, hnf, hl1, hl2, hd1, hd2, hbuilt, h7, ⟨hsl, hcases⟩, hLs,
            by rw [← htot]; exact hLle, hLj, by rw [← htot]; exact hfuel, Or.inr ⟨by rw [← htot]; omega, ?_⟩,
            by rw [← htot]; exact hT0⟩
          dsimp only at hwb ⊢; rw [← hused]; omega
        · rw [hσ]
        · obtain ⟨s'', hclr⟩ := htr (by omega)
          rw [hT, bind_run, hclr]; first | exact ⟨_, rfl⟩ | (rw [← hso0]; exact ⟨_, rfl⟩)
      | some st =>
        obtain ⟨L', s'', k2, hclr, hso, hsb, hk2, hinp2, hrd2, hb2, hσ2, hL's, hst, hL'le, hL'j, hk20⟩ := hR
        obtain ⟨h2, b2, ls2, rfl⟩ : ∃ h2 b2 ls2, σ2 = { σ' with hold := h2, bits := b2, lengths := ls2 } :=
          ⟨_, _, _, hσ2⟩
        have hil2 := inp_len_drop inp1 inp2 k2 hinp2
        dsimp only at hsb hso
        step as ⟨i10, hi10⟩
        simp only [WP.spec_ok, Steps, unT, toT]
        refine ⟨⟨s'', ⟨by om, hfits, rd_shift I _ _ _ _ _ _ _ (by om) hrd2, by om,
          by rw [hso]; exact hout, hfix, ?_, by lo_tac, by ck_tac⟩, hm, ?_, by om,
          by first | exact hso.trans hso0 | exact hso.symm.trans hso0⟩, by om, fun _ h => h⟩
        · simp only [ModeInv, hm]
          refine ⟨n, code, m', L', by unfold Fuel at hn ⊢; omega, hnf, hl1, hl2, hd1, hd2, hbuilt, h7,
            ⟨hsl, hcases⟩, by om, by omega, hL'j, by omega, Or.inl ?_, ?_⟩
          · rcases hk20 with rfl | h
            · have := hrd2.at_; have := hrd1.at_
              dsimp only at *
              omega
            · exact h
          rw [hT, bind_run, hclr, htot]
        · rw [hσ]

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

theorem cl_loop_spec (I : ByteArray) (T : EStateM.Result Fault St Unit) (C : Nat)
    (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output) (s : St) (total : Std.Usize)
    (htot : total.val = σ.counts.literals.val + σ.counts.distances.val)
    (h : InvS I ocap B E Kd T C σ inp out s) (hm : σ.mode = .CodeLengths) :
    inflate.Inflate.code_lengths_loop σ.wrapper σ.mode σ.hold σ.bits σ.flags σ.last σ.length
      σ.distance σ.check σ.produced σ.block_start σ.after_long σ.counts σ.have σ.lengths
      σ.fixed σ.literals σ.distances σ.pairs inp total ⦃ y => ClPost I ocap B E Kd T C σ out s total.val y ⦄ := by
  unfold inflate.Inflate.code_lengths_loop
  have key := loop_run (α := Tup) (β := inflate.Inflate × Slice Std.U8 × core.result.Result Bool Error)
    (fun x => inflate.Inflate.code_lengths_loop.body total (x.1) (x.2.1) (x.2.2.1) (x.2.2.2.1) (x.2.2.2.2.1) (x.2.2.2.2.2.1) (x.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2))
    (fun x => 320 - (unT x).1.have.val)
    (fun x => ClInv I ocap B E Kd T C σ out s (unT x).1 (unT x).2)
    (fun _ y => ClPost I ocap B E Kd T C σ out s total.val y) ?_ (toT σ inp) ?_
  · have hf : (fun (x : Tup) => inflate.Inflate.code_lengths_loop.body total (x.1) (x.2.1) (x.2.2.1) (x.2.2.2.1) (x.2.2.2.2.1) (x.2.2.2.2.2.1) (x.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)) =
        (fun x => match x with
          | (w, m, i, i1, i2, b, i3, i4, i5, i6, i7, b1, c, i8, a, b2, h, h1, p, input1) => inflate.Inflate.code_lengths_loop.body total w m i i1 i2 b i3 i4 i5 i6 i7 b1 c i8 a b2 h h1 p input1) := by
      funext ⟨w, m, i, i1, i2, b, i3, i4, i5, i6, i7, b1, c, i8, a, b2, h, h1, p, input⟩; rfl
    rw [hf] at key
    exact key
  · intro x hx
    obtain ⟨w, m, i, i1, i2, b, i3, i4, i5, i6, i7, b1, c, i8, a, b2, h, h1, p, input⟩ := x
    exact cl_body I T C σ out s total htot (unT (w, m, i, i1, i2, b, i3, i4, i5, i6, i7, b1, c, i8, a, b2, h, h1, p,
      input)).1 input hx
  · exact ⟨s, h, hm, rfl, le_refl _, rfl⟩

theorem pairs_after_table_eq (σ : inflate.Inflate) :
    inflate.Inflate.pairs_after_table σ = ok { σ with pairs := { σ.pairs with useful := false, due := true } } := by
  unfold inflate.Inflate.pairs_after_table huffman.Pairs.impl.useful canary.planted huffman.Pairs.stale
  simp only [bind_ok]; cases σ.pairs.useful <;> rfl

theorem get_rangeTo_spec {T : Type} (s : Slice T) (e : Std.Usize) (h : e.val ≤ s.length) :
    ∃ sl : Slice T, core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice T) s { «end» := e } =
      ok (some sl) ∧ sl.val = s.val.slice 0 e.val := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.get]
  rw [if_pos (by exact h)]
  exact ⟨_, rfl, Slice.from_val _ _⟩

theorem get_range_spec {T : Type} (s : Slice T) (a e : Std.Usize) (h : a.val ≤ e.val ∧ e.val ≤ s.length) :
    ∃ sl : Slice T, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice T) s
      { start := a, «end» := e } = ok (some sl) ∧ sl.val = s.val.slice a.val e.val := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.get]
  rw [if_pos (by exact h)]
  exact ⟨_, rfl, Slice.from_val _ _⟩

theorem unwrap_default_some {T : Type} (x : Slice T) :
    core.option.Option.unwrap_or_default (Shared0Slice.Insts.CoreDefaultDefault T) (some x) = ok x := rfl

/-- The lengths read so far, as a slice of the decoder's array. -/
theorem lengthsOf_slice (l : List Std.U8) (L : _root_.Array Nat) (a e : Nat) (hae : a ≤ e)
    (he : e ≤ L.size) (hl : L.size ≤ l.length) (hL : ∀ j < L.size, (l[j]!).val = L[j]!) :
    lengthsOf (l.slice a e) = L.extract a e := by
  apply lengthsOf_eq
  · rw [List.slice_length]; simp; omega
  · intro t ht
    simp at ht
    rw [List.getElem!_slice a e t l ⟨by omega, by omega⟩, hL (a + t) (by omega),
      getElem!_pos (L.extract a e) t (by simp; omega), Array.getElem_extract, getElem!_pos L (a + t) (by omega)]

theorem slice_le15 (l : List Std.U8) (L : _root_.Array Nat) (a e : Nat) (hae : a ≤ e)
    (he : e ≤ L.size) (hl : L.size ≤ l.length) (hL : ∀ j < L.size, (l[j]!).val = L[j]! ∧ L[j]! ≤ 15) :
    ∀ x ∈ l.slice a e, x.val ≤ 15 := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
  have ht' : t < e - a := by rw [List.slice_length] at ht; omega
  have := List.getElem!_slice a e t l ⟨by omega, by omega⟩
  rw [getElem!_pos _ t ht] at this
  rw [this, (hL (a + t) (by omega)).1]; exact (hL (a + t) (by omega)).2

theorem extract_le15 (L : _root_.Array Nat) (a e : Nat) (hL : ∀ j < L.size, L[j]! ≤ 15) :
    ∀ x ∈ (L.extract a e).toList, x ≤ 15 := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
  simp at ht
  have := hL (a + t) (by omega)
  rw [getElem!_pos L (a + t) (by omega)] at this
  simp; omega

theorem cl_sim (I : ByteArray) (T : EStateM.Result Fault St Unit) (C : Nat)
    (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output) (s : St)
    (h : InvS I ocap B E Kd T C σ inp out s) (hm : σ.mode = .CodeLengths) :
    inflate.Inflate.code_lengths σ inp ⦃ r => After I ocap B E Kd T C σ out s r.1 r.2.1 r.2.2 out ⦄ := by
  have hmode' := h.mode
  simp only [ModeInv, hm] at hmode'
  obtain ⟨n, code, m, L, hn, hnf, hl1, hl2, hd1, hd2, hbuilt, h7, hcomp, hLs, hLle, hLj, hfuel, -, hT⟩ := hmode'
  unfold inflate.Inflate.code_lengths
  step as ⟨literals, hlit⟩
  step as ⟨i, hi⟩
  step as ⟨total, htotv⟩
  have hLM : inflate.LENGTHS_MAX.val = 320 := by unfold inflate.LENGTHS_MAX; rfl
  rw [show massert (total ≤ inflate.LENGTHS_MAX) = ok () from
    (massert_ok _).mpr (by rw [UScalar.le_equiv, hLM]; omega), bind_ok]
  have htot : total.val = σ.counts.literals.val + σ.counts.distances.val := by omega
  apply WP.spec_bind (cl_loop_spec I T C σ inp out s total htot h hm)
  rintro ⟨σ1, inp1, rd⟩ hP
  cases rd with
  | Err e =>
    obtain ⟨s', hT'⟩ := hP
    show (do let cf ← core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e); _) ⦃ _ ⦄
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    show (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual inflate.Step
      (core.convert.FromSame Error) (core.result.Result.Err e) >>= fun r => ok (r, σ1, inp1)) ⦃ _ ⦄
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
      core.convert.FromSame.from, bind_ok, Std.bind_tc_ok]
    refine (WP.spec_ok _).mpr ?_
    exact ⟨s', hT'⟩
  | Ok v =>
  cases v with
  | false =>
    obtain ⟨⟨s', hI, hm1, hσ1, hle, hso0⟩, hz, htr⟩ := hP
    show (do let cf ← core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok false); _) ⦃ _ ⦄
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    simp only [Bool.false_eq_true, if_false, WP.spec_ok, After]
    exact ⟨s', hI, by rw [hm1, hm], Or.inl ⟨hz, by rw [hso0]; exact htr⟩⟩
  | true =>
  obtain ⟨⟨s1, hI, hm1, hσ1, hle, hso1⟩, hge⟩ := hP
  show (do let cf ← core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok true); _) ⦃ _ ⦄
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, if_true]
  dsimp only at hI hm1 hσ1 hle hge hso1
  have hI' := hI
  obtain ⟨hlen1, hfits1, hrd1, hbits1, hout1, hfix1, hmode1⟩ := hI'
  simp only [ModeInv, hm1] at hmode1
  obtain ⟨n1, code1, m1, L1, hn1, hnf1, -, -, -, -, -, -, -, hLs1, hLle1, hLj1, -, hclo1, hT1⟩ := hmode1
  have hcnt : σ1.counts = σ.counts := by rw [hσ1]
  have hb8 : σ1.bits.val < 8 := by
    rcases hclo1 with h | ⟨h, -⟩
    · exact h
    · exfalso; rw [hcnt] at h; omega
  rw [hcnt] at hLle1 hT1
  have hL1 : L1.size = total.val := by omega
  have hk : lensK code1 σ.counts.literals.val (σ.counts.literals.val + σ.counts.distances.val) m1 L1 =
      lensFinish σ.counts.literals.val (σ.counts.literals.val + σ.counts.distances.val) L1 := by
    funext env s; exact lensK_full code1 _ _ L1 (by omega) m1 env s
  rw [hk] at hT1
  have hll : σ1.lengths.val.length = 320 := by simp
  have hE : huffman.END_OF_BLOCK.val = 256 := by unfold huffman.END_OF_BLOCK; rfl
  simp only [lift, bind_ok]
  generalize hi1d : core.convert.num.FromUsizeU16.from huffman.END_OF_BLOCK = i1
  have hi1 : i1.val = 256 := by rw [← hi1d, ← hE, core.convert.num.FromUsizeU16.from_val_eq]
  rw [slice_get_lt _ _ (by simp [Array.to_slice, Slice.length]; omega), bind_ok]
  have h256 : (σ1.lengths.to_slice.val[i1.val]!).val = L1[256]! := by
    simp only [Array.to_slice, Slice.from_val]; rw [hi1]; exact (hLj1 256 (by omega)).1
  simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.PartialEqShared,
    core.cmp.impls.PartialEqShared.eq]
  simp only [liftFun2, core.cmp.impls.PartialEqU8.eq, bind_ok]
  have hLf : lensFinish σ.counts.literals.val (σ.counts.literals.val + σ.counts.distances.val) L1 =
      if L1[256]! = 0 then throw Fault.missingEndOfBlock
      else lensBuild σ.counts.literals.val (σ.counts.literals.val + σ.counts.distances.val) L1 := by
    unfold lensFinish
    by_cases h0 : L1[256]! = 0
    · rw [if_pos (by simp [h0]), if_pos h0]; rfl
    · rw [if_neg (by simp [h0]), if_neg h0]
  rw [hLf] at hT1
  by_cases h0 : L1[256]! = 0
  · rw [if_pos (by rw [decide_eq_true_eq]; apply UScalar.eq_of_val_eq; rw [h256, h0]; rfl)]
    rw [if_pos h0] at hT1
    simp only [WP.spec_ok, After]
    rw [hT1]; exact ⟨_, rfl⟩
  rw [if_neg h0] at hT1
  rw [if_neg (by rw [decide_eq_true_eq]; intro he; apply h0; rw [← h256, he]; rfl)]
  have hlit288 : σ.counts.literals.val ≤ 288 := by omega
  obtain ⟨sl1, hsl1e, hsl1⟩ := get_rangeTo_spec σ1.lengths.to_slice literals
    (by simp [Array.to_slice, Slice.length]; omega)
  rw [hsl1e, bind_ok, unwrap_default_some, bind_ok]
  have hLj1' : ∀ j < L1.size, (σ1.lengths.val[j]!).val = L1[j]! := fun j hj => (hLj1 j hj).1
  have hsl1v : sl1.val = σ1.lengths.val.slice 0 σ.counts.literals.val := by
    rw [hsl1, hlit]; simp [Array.to_slice]
  have hLeq1 := lengthsOf_slice σ1.lengths.val L1 0 σ.counts.literals.val (by omega) (by omega) (by omega) hLj1'
  rw [← hsl1v] at hLeq1
  have h15a := slice_le15 σ1.lengths.val L1 0 σ.counts.literals.val (by omega) (by omega) (by omega) hLj1
  rw [← hsl1v] at h15a
  obtain ⟨⟨b1, hh⟩, hbeq, hpost⟩ := ok_of_spec (build_spec σ1.literals sl1 .Literals
    (by simp only [Slice.length]; rw [hsl1v, List.slice_length]; omega) h15a (fun h => by cases h))
  rw [hbeq, bind_ok]
  show (if b1 = true then _ else _) ⦃ _ ⦄
  dsimp only at hpost
  rw [hLeq1] at hpost
  simp only [oneBitAllowed] at hpost
  have hLE : ∀ j < L1.size, L1[j]! ≤ 15 := fun j hj => (hLj1 j hj).2
  unfold lensBuild at hT1
  cases hbl : Code.build (L1.extract 0 σ.counts.literals.val) true with
  | none =>
    rw [hbl] at hpost hT1
    dsimp only at hpost hT1
    subst hpost
    rw [if_neg (by decide)]
    simp only [WP.spec_ok, After]
    rw [hT1]; exact ⟨_, rfl⟩
  | some lit =>
  rw [hbl] at hpost hT1
  dsimp only at hpost hT1
  obtain ⟨rfl, hbuiltL⟩ := hpost
  rw [if_pos rfl, pairs_after_table_eq, bind_ok]
  simp only [lift, bind_ok]
  obtain ⟨sl2, hsl2e, hsl2⟩ := get_range_spec σ1.lengths.to_slice literals total
    (by simp [Array.to_slice, Slice.length]; omega)
  rw [hsl2e, bind_ok, unwrap_default_some, bind_ok]
  have hsl2v : sl2.val = σ1.lengths.val.slice σ.counts.literals.val total.val := by
    rw [hsl2, hlit]; simp [Array.to_slice]
  have hLeq2 := lengthsOf_slice σ1.lengths.val L1 σ.counts.literals.val total.val (by omega) (by omega) (by omega) hLj1'
  rw [← hsl2v] at hLeq2
  have h15b := slice_le15 σ1.lengths.val L1 σ.counts.literals.val total.val (by omega) (by omega) (by omega) hLj1
  rw [← hsl2v] at h15b
  obtain ⟨⟨b2, hh2⟩, hbeq2, hpost2⟩ := ok_of_spec (build_spec σ1.distances sl2 .Distances
    (by simp only [Slice.length]; rw [hsl2v, List.slice_length]; omega) h15b (fun h => by cases h))
  rw [hbeq2, bind_ok]
  show (if b2 = true then _ else _) ⦃ _ ⦄
  dsimp only at hpost2
  rw [hLeq2] at hpost2
  simp only [oneBitAllowed] at hpost2
  cases hbd : Code.build (L1.extract σ.counts.literals.val total.val) true with
  | none =>
    rw [hbd] at hpost2
    rw [← htot, hbd] at hT1
    dsimp only at hpost2 hT1
    subst hpost2
    rw [if_neg (by decide)]
    simp only [WP.spec_ok, After]
    rw [hT1]; exact ⟨_, rfl⟩
  | some dist =>
  rw [hbd] at hpost2
  rw [← htot, hbd] at hT1
  dsimp only at hpost2 hT1
  obtain ⟨rfl, hbuiltD⟩ := hpost2
  rw [if_pos rfl]
  simp only [WP.spec_ok, After]
  have h15L := extract_le15 L1 0 σ.counts.literals.val hLE
  have h15D := extract_le15 L1 σ.counts.literals.val total.val hLE
  obtain ⟨hcL, -⟩ := build_K _ h15L true lit hbl
  obtain ⟨hcD, -⟩ := build_K _ h15D true dist hbd
  have hlits : ∀ σ' : inflate.Inflate, σ'.literals = hh → σ'.distances = hh2 →
      σ'.pairs.useful = false → Lits σ' lit dist := by
    intro σ' e1 e2 ep
    unfold Lits; rw [e1, e2]
    refine ⟨hbuiltL, hbuiltD, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcL, longest_codeOf]; exact longestOf_le _ 15 (le_refl _) h15L
    · rw [hcD, longest_codeOf]; exact longestOf_le _ 15 (le_refl _) h15D
    · exact ⟨by rw [hcL]; exact symLt_codeOf _ (by simp; omega), cov_of_build _ h15L true lit hbl⟩
    · rw [hcD]; exact symLt_codeOf_le _ 32 (by omega) (by simp; omega)
    · intro hu; rw [ep] at hu; simp at hu
  have hrs := hrd1.fits
  refine ⟨s1, ⟨hlen1, hfits1, hrd1, hbits1, hout1, fun hf => absurd hf hnf1, ?_, by lo_tac, by ck_tac⟩, ?_⟩
  · simp only [ModeInv]
    refine ⟨n1, lit, dist, 8 * I.size + 1, hn1, by unfold Fuel; omega, hlits _ rfl rfl rfl, ?_⟩
    rw [hT1]
    simp only [pure_run, bind_run, codes_eq, read_run]
  · have := hrd1.at_
    unfold μ; simp only [hm, rank]; om

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-- One step of the decoder on the slow path: a symbol is decoded one code at a time when the
chunk is shorter than `FAST_INPUT_BYTES` or the output has no room. -/
theorem step_sim (I : ByteArray) (T : EStateM.Result Fault St Unit) (C : Nat)
    (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output) (s : St)
    (h : InvS I ocap B E Kd T C σ inp out s)
    (hslow : σ.mode = .Symbol → inp.length < 16 ∨ out.end.val = out.at.val) :
    inflate.Inflate.step σ inp out ⦃ r => After I ocap B E Kd T C σ out s r.1 r.2.1 r.2.2.1 r.2.2.2.1 ⦄ := by
  have hmode := h.mode
  unfold inflate.Inflate.step
  cases hm : σ.mode <;> simp only [ModeInv, hm] at hmode <;> simp only []
  all_goals first
    | exact hmode.elim
    | skip
  case Block =>
    apply WP.spec_bind (block_sim I T C σ inp out s h hm); rintro ⟨r, σ', inp'⟩ hA
    exact (WP.spec_ok _).mpr hA
  case Stored =>
    apply WP.spec_bind (stored_sim I T C σ inp out s h hm); rintro ⟨r, σ', inp'⟩ hA
    exact (WP.spec_ok _).mpr hA
  case Copy =>
    apply WP.spec_bind (copy_sim I T C σ inp out s h hm); rintro ⟨r, σ', inp', out', bk⟩ hA
    exact (WP.spec_ok _).mpr hA
  case Table =>
    apply WP.spec_bind (table_hdr_sim I T C σ inp out s h hm); rintro ⟨r, σ', inp'⟩ hA
    exact (WP.spec_ok _).mpr hA
  case CodeLengthCodes =>
    apply WP.spec_bind (clc_sim I T C σ inp out s h hm); rintro ⟨r, σ', inp'⟩ hA
    exact (WP.spec_ok _).mpr hA
  case CodeLengths =>
    apply WP.spec_bind (cl_sim I T C σ inp out s h hm); rintro ⟨r, σ', inp'⟩ hA
    exact (WP.spec_ok _).mpr hA
  case Symbol =>
    have hsym : inflate.Inflate.symbol σ inp ⦃ r => After I ocap B E Kd T C σ out s r.1 r.2.1 r.2.2 out ⦄ :=
      symbol_sim I T C σ inp out s h hm
    have hF : inflate.FAST_INPUT_BYTES.val = 16 := by unfold inflate.FAST_INPUT_BYTES; rfl
    split
    · rename_i hge
      have hge' : 16 ≤ inp.length := by
        have : inflate.FAST_INPUT_BYTES.val ≤ inp.len.val := hge
        rw [hF] at this; simpa [Slice.len] using this
      rcases hslow hm with hl | he
      · omega
      have hae := h.out.ae
      apply WP.spec_bind (room_spec out hae)
      intro i1 hi1
      rw [if_neg (by simp only [bne_iff_ne, ne_eq, not_not]; apply UScalar.eq_of_val_eq; rw [hi1]; simp; omega)]
      apply WP.spec_bind hsym; rintro ⟨r, σ', inp'⟩ hA
      exact (WP.spec_ok _).mpr hA
    · apply WP.spec_bind hsym; rintro ⟨r, σ', inp'⟩ hA
      exact (WP.spec_ok _).mpr hA
  case Literal b =>
    apply WP.spec_bind (literal_sim I T C σ inp out s b h hm); rintro ⟨r, σ', out', bk⟩ hA
    exact (WP.spec_ok _).mpr hA
  case LengthExtra e =>
    apply WP.spec_bind (lengthExtra_sim I T C σ inp out s e h hm); rintro ⟨r, σ', inp'⟩ hA
    exact (WP.spec_ok _).mpr hA
  case Distance =>
    apply WP.spec_bind (distance_sim I T C σ inp out s h hm); rintro ⟨r, σ', inp'⟩ hA
    exact (WP.spec_ok _).mpr hA
  case DistanceExtra e =>
    apply WP.spec_bind (distanceExtra_sim I T C σ inp out s e h hm); rintro ⟨r, σ', inp'⟩ hA
    exact (WP.spec_ok _).mpr hA
  case Match =>
    apply WP.spec_bind (match_sim I T C σ inp out s h hm); rintro ⟨r, σ', out', bk⟩ hA
    exact (WP.spec_ok _).mpr hA

end inflate_decoder
