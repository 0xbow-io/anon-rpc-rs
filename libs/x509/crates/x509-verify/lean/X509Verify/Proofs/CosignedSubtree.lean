import X509Verify.Proofs.CaName

/-!
# Cosigned subtrees (draft-ietf-plants-merkle-tree-certs-09 §5.3.1)

A name is at most 167 octets, so its length fits the `u8` before it, and a message at most 381 of
the buffer's 580.
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der X509.Spec.Mtc

namespace X509Verify

theorem originName_eq (l : List Nat) : originName l = ascii "oid/1.3.6.1.4.1." ++ dotted l := rfl

theorem origin_prefix : bytes mtc.ORIGIN_PREFIX.val = ascii "oid/1.3.6.1.4.1." := by
  have : mtc.ORIGIN_PREFIX.val = [111#u8, 105#u8, 100#u8, 47#u8, 49#u8, 46#u8, 51#u8, 46#u8, 54#u8,
      46#u8, 49#u8, 46#u8, 52#u8, 46#u8, 49#u8, 46#u8] := by
    simp [mtc.ORIGIN_PREFIX, Array.make, Array.val_to_slice]
  rw [this]; rfl

theorem dotted_length {id : Bytes} {arcs : List Nat} (h : subs none id = .ok arcs)
    (hl : id.length ≤ 32) : (dotted arcs).length ≤ 128 := by
  have h1 := dotted_le_spaced arcs
  have h2 := spaced_subs id none 0 arcs (by simp) (by simp) h
  omega

theorem decimal_u64_length (n : Std.U64) : (decimal n.val).length ≤ 20 := by
  refine decimal_length (by decide) ?_
  have : n.val < 2 ^ 64 := n.hBounds
  have : (2 : Nat) ^ 64 < 10 ^ 20 := by norm_num
  omega

/-- The arcs of a log's ID after the CA's. -/
def logSuffix (log : Option Std.U64) : List Nat :=
  match log with
  | none => []
  | some n => [0, n.val]

theorem dotted_log {arcs : List Nat} (h : arcs ≠ []) (n : Nat) :
    dotted (arcs ++ [0, n]) = dotted arcs ++ [0x2e, 0x30, 0x2e] ++ decimal n := by
  rw [show arcs ++ [0, n] = (arcs ++ [0]) ++ [n] by simp, dotted_snoc _ _ (by simp),
    dotted_snoc _ _ h, show decimal 0 = [0x30] from rfl]
  simp

/-- Writes a name's length into the octet before it. -/
theorem length_octet {m m' : mtc.Message} {l nm : Bytes} (hm : Holds m l)
    (hm' : Holds m' (l ++ [0] ++ nm)) (hn : nm.length ≤ 255) :
    (do
      let i ← m'.len - m.len
      let len ← i - 1#usize
      massert (len <= 255#usize)
      let len1 ← lift (UScalar.cast .U8 len)
      let a ← Array.update m'.octets m.len len1
      ok { m' with octets := a }) ⦃ r =>
        Holds r (l ++ (UInt8.ofNat nm.length :: nm)) ⦄ := by
  obtain ⟨h1, h2, h3⟩ := hm
  obtain ⟨h4, h5, h6⟩ := hm'
  simp only [List.length_append, List.length_cons, List.length_nil] at h4 h5
  have hlen : m'.octets.val.length = 580 := by simp
  step as ⟨i, hi⟩
  step as ⟨n, hnv⟩
  have hnn : n.val = nm.length := by
    have : (1#usize : Std.Usize).val = 1 := rfl
    omega
  have ha : (n ≤ 255#usize) := by
    rw [UScalar.le_equiv, hnn]; exact hn
  rw [massert, ite_eq_left ha, bind_ok]
  simp only [lift, bind_ok]
  step as ⟨a, hav⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons]; omega
  · simp only [List.length_append, List.length_cons]; omega
  · show bytes (a.val.take m'.len.val) = _
    rw [hav, Array.set_val_eq, List.take_set]
    have hb : byte (UScalar.cast .U8 n) = UInt8.ofNat nm.length := by
      rw [← UInt8.toNat_inj, byte_toNat, UScalar.cast_val_eq, hnn, UInt8.toNat_ofNat']
      rfl
    unfold bytes at h6 ⊢
    rw [List.map_set, h6, hb, h1]
    simp [List.set_append]

theorem origin_name_spec {m : mtc.Message} {l : Bytes} (hm : Holds m l) (id : Slice Std.U8)
    {arcs : List Nat} (ha : trustAnchorArcs (bytes id.val) = some arcs) (log : Option Std.U64)
    (hl : l.length ≤ 400) :
    mtc.Message.origin_name m id log ⦃ m' => Holds m' (l ++
      (UInt8.ofNat (originName (arcs ++ logSuffix log)).length :: originName (arcs ++ logSuffix log))) ∧
      (originName (arcs ++ logSuffix log)).length ≤ 167 ⦄ := by
  obtain ⟨h32, hne, hs⟩ := trustAnchorArcs_inv ha
  have hd := dotted_length hs h32
  have harcs := subs_none_ne hne hs
  have hp : (ascii "oid/1.3.6.1.4.1.").length = 16 := rfl
  have hpl : mtc.ORIGIN_PREFIX.length = 16 := by
    have := congrArg List.length origin_prefix
    rw [bytes_length, hp] at this; exact this
  unfold mtc.Message.origin_name
  refine WP.spec_bind (push_spec hm 0#u8 (by omega)) ?_
  intro m1 hm1
  rw [show byte 0#u8 = 0 from rfl] at hm1
  refine WP.spec_bind (extend_spec hm1 mtc.ORIGIN_PREFIX (by simp [hpl]; omega)) ?_
  intro m2 hm2
  rw [origin_prefix] at hm2
  refine WP.spec_bind (arcs_spec hm2 id arcs hs (by simp [hp]; omega)) ?_
  intro m3 hm3
  cases log with
  | none =>
    simp only [logSuffix, List.append_nil]
    have hlen : (originName arcs).length ≤ 167 := by
      rw [originName_eq, List.length_append, hp]; omega
    refine WP.spec_mono (length_octet hm (nm := originName arcs)
      (by rw [originName_eq, ← List.append_assoc]; exact hm3) (by omega)) ?_
    intro r hr; exact ⟨hr, hlen⟩
  | some n =>
    simp only [logSuffix]
    have hdec := decimal_u64_length n
    have hz : bytes (Array.to_slice (Array.make 3#usize [46#u8, 48#u8, 46#u8])).val =
        [0x2e, 0x30, 0x2e] := by
      simp [Array.make, Array.val_to_slice]; decide
    have hzl : (Array.to_slice (Array.make 3#usize [46#u8, 48#u8, 46#u8])).length = 3 := by
      have := congrArg List.length hz
      rw [bytes_length] at this; exact this
    simp only [lift, bind_ok]
    refine WP.spec_bind (extend_spec hm3 _ (by simp [hp, hzl]; omega)) ?_
    intro m4 hm4
    rw [hz] at hm4
    have hc : (core.convert.num.FromU128U64.from n).val = n.val := by simp
    refine WP.spec_bind (decimal_spec hm4 (core.convert.num.FromU128U64.from n) (by
      rw [hc]; simp [hp]; omega)) ?_
    intro m5 hm5
    rw [hc] at hm5
    have he : originName (arcs ++ [0, n.val]) =
        ascii "oid/1.3.6.1.4.1." ++ dotted arcs ++ [0x2e, 0x30, 0x2e] ++ decimal n.val := by
      rw [originName_eq, dotted_log harcs]; simp
    have hlen : (originName (arcs ++ [0, n.val])).length ≤ 167 := by
      rw [he]; simp [hp]; omega
    have := length_octet hm (nm := originName (arcs ++ [0, n.val]))
      (by rw [he]; simpa using hm5) (by omega)
    simp only [lift, bind_ok] at this
    refine WP.spec_mono this ?_
    intro r hr; exact ⟨hr, hlen⟩

theorem to_be_bytes_spec (x : Std.U64) :
    bytes (Array.to_slice (core.num.U64.to_be_bytes x)).val = natToOctets x.val 8 := by
  have e : ∀ l : List Std.U8, bytes l = l.map Sha2Hmac.w8 := fun l =>
    List.map_congr_left fun b _ => by rw [← UInt8.toNat_inj, Sha2Hmac.w8_toNat, byte_toNat]
  have h := core.num.U64.to_be_bytes.step_spec x
  simp only [lift, WP.spec_ok] at h
  rw [Array.val_to_slice, h, e, Sha2Hmac.be_bytes_w8 x 8 rfl]
  unfold Sha2Hmac.Model.beBytes natToOctets
  apply List.map_congr_left
  intro i _
  rw [← UInt8.toNat_inj, UInt8.toNat_ofNat', UInt8.toNat_ofNat', Nat.mod_mod]

theorem cosigned_subtree_spec (co ca : Slice Std.U8) {coArcs caArcs : List Nat}
    (hco : trustAnchorArcs (bytes co.val) = some coArcs)
    (hca : trustAnchorArcs (bytes ca.val) = some caArcs) (log start stop : Std.U64)
    (hash : Array Std.U8 32#usize) :
    mtc.cosigned_subtree co ca log start stop hash ⦃ m =>
      Holds m (cosignedSubtree (originName coArcs) (originName (caArcs ++ [0, log.val]))
        start.val stop.val (bytes hash.val)) ⦄ := by
  unfold mtc.cosigned_subtree
  refine WP.spec_bind holds_new ?_
  intro m hm
  simp only [lift, bind_ok]
  have h1 : bytes (Array.to_slice (Array.make 12#usize [115#u8, 117#u8, 98#u8, 116#u8, 114#u8,
      101#u8, 101#u8, 47#u8, 118#u8, 49#u8, 10#u8, 0#u8])).val = ascii "subtree/v1\n" ++ [0] := by
    simp only [Array.make, Array.val_to_slice]; rfl
  have l1 : (ascii "subtree/v1\n" ++ [0]).length = 12 := rfl
  have h2 : bytes (Array.to_slice (Array.repeat 8#usize 0#u8)).val = natToOctets 0 8 := by
    simp only [Array.repeat, Array.val_to_slice]; rfl
  have hslice : ∀ {s : Slice Std.U8} {b : Bytes}, bytes s.val = b → s.length = b.length := by
    intro s b h; rw [← h, bytes_length]
  have l2 : ∀ x, (natToOctets x 8).length = 8 := by intro x; simp [natToOctets]
  refine WP.spec_bind (extend_spec hm _ (by rw [hslice h1, l1]; simp)) ?_
  intro m1 hm1
  rw [h1, List.nil_append] at hm1
  refine WP.spec_bind (origin_name_spec hm1 co hco none (by rw [l1]; omega)) ?_
  rintro m2 ⟨hm2, n2⟩
  simp only [logSuffix, List.append_nil] at hm2 n2
  refine WP.spec_bind (extend_spec hm2 _ (by rw [hslice h2, l2]; simp only [List.length_append, l1, List.length_cons]; omega)) ?_
  intro m3 hm3
  rw [h2] at hm3
  refine WP.spec_bind (origin_name_spec hm3 ca hca (some log) (by
    simp only [List.length_append, l1, l2, List.length_cons]; omega)) ?_
  rintro m4 ⟨hm4, n4⟩
  simp only [logSuffix] at hm4 n4
  refine WP.spec_bind (extend_spec hm4 _ (by
    rw [hslice (to_be_bytes_spec start), l2]
    simp only [List.length_append, l1, l2, List.length_cons]; omega)) ?_
  intro m5 hm5
  rw [to_be_bytes_spec] at hm5
  refine WP.spec_bind (extend_spec hm5 _ (by
    rw [hslice (to_be_bytes_spec stop), l2]
    simp only [List.length_append, l1, l2, List.length_cons]; omega)) ?_
  intro m6 hm6
  rw [to_be_bytes_spec] at hm6
  have lh : (Array.to_slice hash).length = 32 := by simp
  refine WP.spec_mono (extend_spec hm6 _ (by
    rw [lh]
    simp only [List.length_append, l1, l2, List.length_cons]; omega)) ?_
  intro m7 hm7
  rw [Array.val_to_slice] at hm7
  unfold cosignedSubtree
  simpa using hm7

end X509Verify
