/-
The parity runner: the Lean model of the path-selection code that Aeneas can't extract, run on
`parity/vectors.txt` against `parity/expected.txt`. `tests/lean_parity.rs` runs the crate on the
same files.

`Parity <file>` prints one line per vector of the file, in order. A vector's first word is its
kind:

- `weight SCALE PAIRS ROLE RELAYS`: the weight `Weights::new(relays, pairs, SCALE)` gives each
  relay for the role, space-separated. `PAIRS` is `-` or comma-separated `NAME=VALUE`; `ROLE` is
  one of `guard middle exit begindir hsintro hsrend unweighted`; `RELAYS` is comma-separated
  `FLAGS:BW:M` with the flag bits in decimal and `M` 1 for a measured bandwidth. The model is
  `Weights::new` and `Weights::weight` in whole numbers: what `Proofs.weight_spec` and the
  `Arranged` table state the code computes.
- `cbt SEED COUNT LOW SPREAD MODES MINCIRCS QUANTILE CLOSE MINMS DISABLED ACTION`: the close and
  abandon timeouts, in milliseconds, of `Cbt::from_times` on `COUNT` build times drawn as the
  `history` of `tests/path_kat.rs` draws them, after `update_params` with the given `cbtnummodes`,
  `cbtmincircs`, `cbtquantile`, `cbtclosequantile`, `cbtmintimeout` and `cbtdisabled`. `ACTION` is
  `bN`, `eI.L`, `rN` or `oN` for `BuildCircuit`, `ExtendCircuit`, `RoundTrip` and `OneWay`. The
  model keeps the histogram, picks the modes, forms `Xm` and the base-2 log-likelihood sum in
  whole numbers, and calls the extracted `fixed::log2`, `cbt::quantile`, `cbt::quantile_ln_ratio`,
  `cbt::scaled_ms` and `Action::timeout_scale` for the rest.
-/
import AnonRpcTor.Funs

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace Parity

/-! ## Weights -/

/-- `lookup`: the last pair named `name`, 1 when none is, 0 for a negative value or `---`. -/
def lookup (pairs : List (String × Int)) (key : String) : Nat :=
  if key = "---" then 0 else
  match (pairs.reverse.find? fun p => p.1 = key) with
  | some (_, v) => v.toNat
  | none => 1

/-- A kind's weights for the guard, middle, exit and directory positions. -/
abbrev Kind := Nat × Nat × Nat × Nat

def kindOf (pairs : List (String × Int)) (names : List String) : Kind :=
  match names.map (lookup pairs) with
  | [g, m, e, d] => (g, m, e, d)
  | _ => (0, 0, 0, 0)

/-- `KindWeights::scaled`: each weight times `factor`, wrapped to 32 bits, over `scale`. -/
def scaled (k : Kind) (factor scale : Nat) : Kind :=
  let s := max scale 1
  let f := fun w => w * factor % 2 ^ 32 / s
  (f k.1, f k.2.1, f k.2.2.1, f k.2.2.2)

def kindMax (k : Kind) : Nat := max (max (max k.1 k.2.1) k.2.2.1) k.2.2.2

/-- `bits_upper`: the bit length. -/
def bitsUpper (v : Nat) : Nat := if v = 0 then 0 else Nat.log 2 v + 1

structure Relay where
  flags : Nat
  bw : Nat
  measured : Bool

def has (flags bit : Nat) : Bool := flags.testBit bit

/-- `pick_bandwidth_fn` and `apply`: the bandwidth of every relay under the function the relay
list selects. -/
def bandwidths (relays : List Relay) : List Nat :=
  let anyMeasured := relays.any (·.measured)
  let anyNonzero := relays.any (·.bw != 0)
  let anyNonzeroMeasured := relays.any fun r => r.measured && r.bw != 0
  relays.map fun r =>
    if !anyNonzero then 1
    else if !anyMeasured then r.bw
    else if anyNonzeroMeasured then (if r.measured then r.bw else 0)
    else 1

def forRole (k : Kind) : String → Nat
  | "guard" => k.1
  | "middle" | "hsintro" | "hsrend" => k.2.1
  | "exit" => k.2.2.1
  | "begindir" => k.2.2.2
  | _ => 1

/-- `Weights::new` then `Weights::weight` for every relay. -/
def weights (scale : Nat) (pairs : List (String × Int)) (role : String) (relays : List Relay) :
    List Nat :=
  let bws := bandwidths relays
  let total := bws.sum
  let none := kindOf pairs ["Wgm", "Wmm", "Wem", "Wbm"]
  let guard := kindOf pairs ["Wgg", "Wmg", "Weg", "Wbg"]
  let exit := kindOf pairs ["---", "Wme", "Wee", "Wbe"]
  let both := kindOf pairs ["Wgd", "Wmd", "Wed", "Wbd"]
  let kinds := [none, guard, exit, both,
    scaled none (lookup pairs "Wmb") scale, scaled guard (lookup pairs "Wgb") scale,
    scaled exit (lookup pairs "Web") scale, scaled both (lookup pairs "Wdb") scale]
  let weightMax := (kinds.map kindMax).foldl max 0
  let shift := bitsUpper total + bitsUpper weightMax - 64
  (relays.zip bws).map fun (r, bw) =>
    let index := (if has r.flags 2 then 1 else 0) + (if has r.flags 3 then 2 else 0)
      + (if has r.flags 4 then 4 else 0)
    let k := kinds.getD index (0, 0, 0, 0)
    bw * forRole k role / 2 ^ shift

/-! ## Circuit build timeouts -/

/-- The `history` generator of `tests/path_kat.rs`. -/
def history (seed count low spread : Nat) : List Nat := Id.run do
  let mut x := seed
  let mut out := #[]
  for _ in [0:count] do
    x := (x * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
    let tail := x / 2 ^ 54
    out := out.push ((low + tail * tail * spread / 1048576 + (x / 2 ^ 20) % 256) % 2 ^ 64)
  return out.toList

def bucketCenter (t : Nat) : Nat := t / 10 * 10 + 5

/-- The histogram in increasing bin order, as `BTreeMap` iterates it. -/
def histogram (times : List Nat) : List (Nat × Nat) :=
  let centers := (times.map bucketCenter).mergeSort
  centers.foldr (fun c acc => match acc with
    | (c', n) :: rest => if c = c' then (c, n + 1) :: rest else (c, 1) :: acc
    | [] => [(c, 1)]) []

/-- `estimate_xm`: the count-weighted mean of the `modes` fullest bins, ties to the lower bin. -/
def estimateXm (modesParam : Nat) (hist : List (Nat × Nat)) : Option Nat :=
  let modes := min modesParam 20
  let top := hist.foldl (fun (top : List (Nat × Nat)) (center, count) =>
    let position := (top.findIdx? fun e => e.1 < count).getD top.length
    if position ≥ modes then top
    else ((top.take position) ++ [(count, center)] ++ (top.drop position)).take modes) []
  let observations := (top.map (·.1)).sum
  if observations = 0 then none else some ((top.map fun e => e.1 * e.2).sum / observations)

def u64 (n : Nat) : Std.U64 := ⟨BitVec.ofNat 64 n⟩
def u128 (n : Nat) : Std.U128 := ⟨BitVec.ofNat 128 n⟩

def log2 (x : Nat) : Except String Nat :=
  match (path.fixed.log2 (u64 x)).match with
  | .ok v => .ok v.val
  | _ => .error "log2 failed"

/-- `fixed::log2_product`. -/
def log2Product (factors : List Nat) : Except String Nat := do
  let (mantissa, exponent) := factors.foldl (fun (m, e) f =>
    let product := m * f
    let shift := bitsUpper product - 64
    ((product / 2 ^ shift) % 2 ^ 64, e + shift)) (2 ^ 63, 0)
  return (← log2 mantissa) + exponent * 2 ^ 64 - 63 * 2 ^ 64

/-- `chunks(2)` of the times, each the product of its times raised to `floor`. -/
def flooredPairs (times : List Nat) (floor : Nat) : List Nat :=
  match times with
  | a :: b :: rest => max a floor * max b floor :: flooredPairs rest floor
  | [a] => [max a floor]
  | [] => []

/-- `pareto_estimate`: `Xm` and `1 / alpha / ln 2` in 64-bit fixed point. -/
def paretoEstimate (modes : Nat) (times : List Nat) : Except String (Option (Nat × Nat)) := do
  match estimateXm modes (histogram times) with
  | none => return none
  | some xm =>
    let n := times.length
    if n = 0 then return none
    let logProduct ← log2Product (flooredPairs times xm)
    let sum := logProduct - n * (← log2 xm)
    return some (xm, sum / n)

def run {α} (r : Result α) (what : String) : Except String α :=
  match r.match with
  | .ok v => .ok v
  | _ => .error s!"{what} failed"

def u32 (n : Nat) : Std.U32 := ⟨BitVec.ofNat 32 n⟩
def u8 (n : Nat) : Std.U8 := ⟨BitVec.ofNat 8 n⟩

def parseAction (s : String) : Except String path.cbt.Action := do
  let rest := (s.drop 1).toString
  let num := fun (t : String) => match t.toNat? with
    | some n => if n < 256 then Except.ok (u8 n) else .error s!"bad action {s}"
    | none => .error s!"bad action {s}"
  match s.front with
  | 'b' => return .BuildCircuit (← num rest)
  | 'r' => return .RoundTrip (← num rest)
  | 'o' => return .OneWay (← num rest)
  | 'e' => match rest.splitOn "." with
    | [i, l] => return .ExtendCircuit (← num i) (← num l)
    | _ => throw s!"bad action {s}"
  | _ => throw s!"bad action {s}"

/-- `Cbt::timeouts` after `from_times` and `update_params`. -/
def timeouts (times : List Nat) (modes minCircs quantile close minMs : Nat) (disabled : Bool)
    (action : path.cbt.Action) : Except String (Nat × Nat) := do
  if disabled then return (60000, 60000)
  let fallback := 60000 * 2 ^ 32
  let base ← if times.length < minCircs then pure (fallback, fallback) else
    match ← paretoEstimate modes times with
    | none => pure (fallback, fallback)
    | some (xm, inv) =>
      let lnClose ← run (path.cbt.quantile_ln_ratio (u32 quantile)) "quantile_ln_ratio"
      let lnAbandon ← run (path.cbt.quantile_ln_ratio (u32 close)) "quantile_ln_ratio"
      let c ← run (path.cbt.quantile (u64 xm) (u128 inv) lnClose) "quantile"
      let a ← run (path.cbt.quantile (u64 xm) (u128 inv) lnAbandon) "quantile"
      let floor := minMs * 2 ^ 32
      pure (max c.val floor, max (max a.val c.val) floor)
  let reference ← run (path.cbt.Action.timeout_scale (.BuildCircuit (u8 3))) "timeout_scale"
  let scale ← run (path.cbt.Action.timeout_scale action) "timeout_scale"
  let closeMs ← run (path.cbt.scaled_ms (u128 base.1) scale reference) "scaled_ms"
  let abandonMs ← run (path.cbt.scaled_ms (u128 base.2) scale reference) "scaled_ms"
  return (closeMs.val, abandonMs.val)

/-! ## The runner -/

def nat (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error s!"bad number {s}"

def int (s : String) : Except String Int :=
  match s.toInt? with
  | some n => .ok n
  | none => .error s!"bad number {s}"

def parsePairs (s : String) : Except String (List (String × Int)) :=
  if s = "-" then .ok [] else
  (s.splitOn ",").mapM fun p => match p.splitOn "=" with
    | [k, v] => return (k, ← int v)
    | _ => throw s!"bad pair {p}"

def parseRelays (s : String) : Except String (List Relay) :=
  if s = "-" then .ok [] else
  (s.splitOn ",").mapM fun r => match r.splitOn ":" with
    | [f, b, m] => return { flags := ← nat f, bw := ← nat b, measured := m = "1" }
    | _ => throw s!"bad relay {r}"

def judge (line : String) : Except String String := do
  match line.splitOn " " with
  | ["weight", scale, pairs, role, relays] =>
    let ws := weights (← nat scale) (← parsePairs pairs) role (← parseRelays relays)
    return " ".intercalate (ws.map toString)
  | ["cbt", seed, count, low, spread, modes, minCircs, quantile, close, minMs, disabled, action] =>
    let times := (history (← nat seed) (← nat count) (← nat low) (← nat spread)).map
      fun t => min t (2 ^ 32 - 1)
    let (c, a) ← timeouts times (← nat modes) (← nat minCircs) (← nat quantile) (← nat close)
      (← nat minMs) (disabled = "1") (← parseAction action)
    return s!"{c} {a}"
  | _ => throw "unknown vector"

end Parity

def main (args : List String) : IO UInt32 := do
  let path := args.headD "parity/vectors.txt"
  for line in ← IO.FS.lines path do
    match Parity.judge line with
    | .ok out => IO.println out
    | .error e =>
      IO.eprintln s!"{path}: {e}: {line.take 80}"
      return 1
  return 0
