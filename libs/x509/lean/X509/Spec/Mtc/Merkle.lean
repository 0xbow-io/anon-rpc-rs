import X509.Spec.Der

/-!
# Merkle Trees and subtrees (draft-ietf-plants-merkle-tree-certs-09 §4, RFC 9162 §2.1)

draft-ietf-plants-merkle-tree-certs-09 (2 December 2026) extends RFC 9162's Merkle Tree with
subtrees: a subtree `[start, end)` is `MTH(D[start:end])` for an interval aligned so it can be
proved consistent with the whole tree (§4.1). A relying party evaluates subtree inclusion proofs
(§4.3.2) and checks subtree consistency proofs (§4.4.3); a CA generates them (RFC 9162 §2.1.3.1,
§4.4.1) and covers an interval with two subtrees (§4.5.1).

The hash is a parameter, `HASH` with output `hashSize` octets (§5): SHA-256 for
`id-pe-mtcCertificationAuthority-SHA256`. A tree's entries are the function `leaf`, entry `i`
being `d[i]`. The generators take `node a b`, the hash `MTH(D[a:b])`, so the caller can share
node hashes between proofs; `mth` computes it from the entries.
-/

namespace X509.Spec.Mtc

open Der

/-- `BIT_CEIL(n)` (§2): the smallest power of 2 at least `n`; `BIT_CEIL(0) = 1`. -/
def bitCeil (n : Nat) : Nat := if n ≤ 1 then 1 else 2 ^ (Nat.log2 (n - 1) + 1)

/-- `BIT_WIDTH(n)` (§2): bits needed for `n`; `BIT_WIDTH(0) = 0`. -/
def bitWidth (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1

/-- §4.1: `[start, end)` is a subtree when `start ≤ end` and `start` is a multiple of
`BIT_CEIL(end - start)`. -/
def validSubtree (start stop : Nat) : Bool := start ≤ stop ∧ start % bitCeil (stop - start) = 0

/-- RFC 9162 §2.1.1's split: the largest power of two smaller than `n`, for `n > 1`. -/
def splitPoint (n : Nat) : Nat := 2 ^ Nat.log2 (n - 1)

/-- RFC 9162 §2.1.1 Merkle Tree Hash of `D[a:b]`: `HASH()` for no entries,
`HASH(0x00 ‖ d[a])` for one, and `HASH(0x01 ‖ MTH(D[a:a+k]) ‖ MTH(D[a+k:b]))` with `k` the
largest power of two below `b - a`. `fuel` bounds the recursion; each call shrinks the interval,
so `b - a + 1` suffices. -/
def mthFuel (hash : Bytes → Bytes) (leaf : Nat → Bytes) : Nat → Nat → Nat → Bytes
  | 0, _, _ => []
  | fuel + 1, a, b =>
    if b ≤ a then hash []
    else if b = a + 1 then hash (0x00 :: leaf a)
    else
      let k := splitPoint (b - a)
      hash (0x01 :: (mthFuel hash leaf fuel a (a + k) ++ mthFuel hash leaf fuel (a + k) b))

def mth (hash : Bytes → Bytes) (leaf : Nat → Bytes) (a b : Nat) : Bytes :=
  mthFuel hash leaf (b - a + 1) a b

/-- RFC 9162 §2.1.3.1 `PATH(m, D[a:b])`, the inclusion proof for entry `m` of `D[a:b]`; §4.3 uses
it for subtree `[start, end)` with the inputs `D[start:end]`. -/
def inclusionPath (node : Nat → Nat → Bytes) : Nat → Nat → Nat → Nat → List Bytes
  | 0, _, _, _ => []
  | fuel + 1, m, a, b =>
    if b ≤ a + 1 then []
    else
      let k := splitPoint (b - a)
      if m < a + k then inclusionPath node fuel m a (a + k) ++ [node (a + k) b]
      else inclusionPath node fuel m (a + k) b ++ [node a (a + k)]

/-- §4.3: the subtree inclusion proof for entry `index` of subtree `[start, end)`. -/
def subtreeInclusionProof (node : Nat → Nat → Bytes) (start stop index : Nat) : List Bytes :=
  inclusionPath node (stop - start + 1) index start stop

/-- Right-shifts `fn` and `sn` together until `fn`'s low bit is set (§4.3.2 step 4.2.2). `fuel`
bounds the shifts by `fn`'s width; `fn` is nonzero where the step runs. -/
def shiftUntilOdd : Nat → Nat → Nat → Nat × Nat
  | 0, fn, sn => (fn, sn)
  | fuel + 1, fn, sn => if fn % 2 = 1 then (fn, sn) else shiftUntilOdd fuel (fn / 2) (sn / 2)

/-- §4.3.2 steps 4 to 6: fold the proof into `r`. -/
def foldInclusion (hash : Bytes → Bytes) : Nat → Nat → Bytes → List Bytes → Option Bytes
  | _, sn, r, [] => if sn = 0 then some r else none
  | fn, sn, r, p :: rest =>
    if sn = 0 then none
    else if fn % 2 = 1 ∨ fn = sn then
      let r := hash (0x01 :: (p ++ r))
      let (fn, sn) := shiftUntilOdd (bitWidth fn + 1) fn sn
      foldInclusion hash (fn / 2) (sn / 2) r rest
    else foldInclusion hash (fn / 2) (sn / 2) (hash (0x01 :: (r ++ p))) rest

/-- §4.3.2 Evaluating a Subtree Inclusion Proof: the expected subtree hash, or `none` where
evaluation fails.
1. `[start, end)` is a valid subtree and `start ≤ index < end`;
2. `fn = index - start`, `sn = end - start - 1`;
3. `r = entry_hash`;
4. for each `p`: fail if `sn = 0`; if `LSB(fn)` or `fn = sn`, `r = HASH(0x01 ‖ p ‖ r)` and shift
   until `LSB(fn)`; otherwise `r = HASH(0x01 ‖ r ‖ p)`; then shift once;
5. fail unless `sn = 0`;
6. return `r`. -/
def evaluateInclusionProof (hash : Bytes → Bytes) (start stop index : Nat) (entryHash : Bytes)
    (proof : List Bytes) : Option Bytes :=
  if !validSubtree start stop ∨ index < start ∨ stop ≤ index then none
  else foldInclusion hash (index - start) (stop - start - 1) entryHash proof

/-- §4.3.3 Verifying a Subtree Inclusion Proof. -/
def verifyInclusionProof (hash : Bytes → Bytes) (start stop index : Nat) (entryHash : Bytes)
    (proof : List Bytes) (subtreeHash : Bytes) : Bool :=
  evaluateInclusionProof hash start stop index entryHash proof == some subtreeHash

/-- §4.4.1 `SUBTREE_SUBPROOF(start, end, D[lo:hi], b)` over the tree `D[lo:hi]`, with `start` and
`end` relative to `lo`. -/
def subtreeSubproof (node : Nat → Nat → Bytes) :
    Nat → Nat → Nat → Nat → Nat → Bool → List Bytes
  | 0, _, _, _, _, _ => []
  | fuel + 1, start, stop, lo, hi, b =>
    let n := hi - lo
    if start = 0 ∧ stop = n then (if b then [] else [node lo hi])
    else
      let k := splitPoint n
      if stop ≤ k then subtreeSubproof node fuel start stop lo (lo + k) b ++ [node (lo + k) hi]
      else if k ≤ start then
        subtreeSubproof node fuel (start - k) (stop - k) (lo + k) hi b ++ [node lo (lo + k)]
      else subtreeSubproof node fuel 0 (stop - k) (lo + k) hi false ++ [node lo (lo + k)]

/-- §4.4.1 `SUBTREE_PROOF(start, end, D_n)`: empty for an empty subtree. -/
def subtreeConsistencyProof (node : Nat → Nat → Bytes) (n start stop : Nat) : List Bytes :=
  if start = stop then [] else subtreeSubproof node (n + 1) start stop 0 n true

/-- §4.4.3 steps 4 and 5: right-shift `fn`, `sn` and `tn` together until `fn = sn`, or (when
`sn ≠ tn`) until `fn = sn` or `LSB(sn)` is clear. `fuel` bounds the shifts by `tn`'s width. -/
def alignConsistency (untilEqualOnly : Bool) : Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, fn, sn, tn => (fn, sn, tn)
  | fuel + 1, fn, sn, tn =>
    if fn = sn ∨ (!untilEqualOnly ∧ sn % 2 = 0) then (fn, sn, tn)
    else alignConsistency untilEqualOnly fuel (fn / 2) (sn / 2) (tn / 2)

/-- §4.4.3 step 8.2.3: right-shift `fn`, `sn` and `tn` until `LSB(sn)` is set. -/
def shiftUntilSnOdd : Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, fn, sn, tn => (fn, sn, tn)
  | fuel + 1, fn, sn, tn =>
    if sn % 2 = 1 then (fn, sn, tn) else shiftUntilSnOdd fuel (fn / 2) (sn / 2) (tn / 2)

/-- §4.4.3 step 8: fold the remaining proof into `fr` and `sr`, then step 9's comparisons. -/
def foldConsistency (hash : Bytes → Bytes) (nodeHash rootHash : Bytes) :
    Nat → Nat → Nat → Bytes → Bytes → List Bytes → Bool
  | _, _, tn, fr, sr, [] => tn = 0 ∧ fr == nodeHash ∧ sr == rootHash
  | fn, sn, tn, fr, sr, c :: rest =>
    if tn = 0 then false
    else if sn % 2 = 1 ∨ sn = tn then
      let fr := if fn < sn then hash (0x01 :: (c ++ fr)) else fr
      let sr := hash (0x01 :: (c ++ sr))
      let (fn, sn, tn) := shiftUntilSnOdd (bitWidth tn + 1) fn sn tn
      foldConsistency hash nodeHash rootHash (fn / 2) (sn / 2) (tn / 2) fr sr rest
    else
      foldConsistency hash nodeHash rootHash (fn / 2) (sn / 2) (tn / 2) fr
        (hash (0x01 :: (sr ++ c))) rest

/-- §4.4.3 Verifying a Subtree Consistency Proof, for subtree `[start, end)` with hash
`nodeHash` of a tree of `n` entries with hash `rootHash`:
1. a valid subtree with `end ≤ n`;
2. an empty subtree has an empty proof and `nodeHash = HASH()`;
3. `fn = start`, `sn = end - 1`, `tn = n - 1`;
4, 5. align (`alignConsistency`);
6, 7. `fr = sr = nodeHash` if `fn = sn`, otherwise the proof's first hash;
8, 9. `foldConsistency`. -/
def verifyConsistencyProof (hash : Bytes → Bytes) (n start stop : Nat) (proof : List Bytes)
    (nodeHash rootHash : Bytes) : Bool :=
  if !validSubtree start stop ∨ n < stop then false
  else if start = stop then proof.isEmpty ∧ nodeHash == hash []
  else
    let (fn, sn, tn) := alignConsistency (stop - 1 = n - 1) (bitWidth n + 1) start (stop - 1) (n - 1)
    if fn = sn then foldConsistency hash nodeHash rootHash fn sn tn nodeHash nodeHash proof
    else
      match proof with
      | [] => false
      | first :: rest => foldConsistency hash nodeHash rootHash fn sn tn first first rest

/-- §4.5.1 Selecting Two Subtrees that efficiently cover `[start, end)`, as the section's Python
`find_subtrees`:
1. an interval of at most one entry is `[start, end)` and `[end, end)`;
2. otherwise `last = end - 1`; `split` is the highest bit where `start` and `last` differ;
   `mid` is `last` with its low `split` bits cleared; `left_split` is one more than the highest
   zero bit of `start` below `split` (0 if none); `left_start` is `start` with its low
   `left_split` bits cleared; the subtrees are `[left_start, mid)` and `[mid, end)`. -/
def coveringSubtrees (start stop : Nat) : (Nat × Nat) × (Nat × Nat) :=
  if stop - start ≤ 1 then ((start, stop), (stop, stop))
  else
    let last := stop - 1
    let split := bitWidth (start ^^^ last) - 1
    let mask := 2 ^ split - 1
    let mid := last - last % 2 ^ split
    let leftSplit := bitWidth (mask - (start &&& mask))
    let leftStart := start - start % 2 ^ leftSplit
    ((leftStart, mid), (mid, stop))

end X509.Spec.Mtc
