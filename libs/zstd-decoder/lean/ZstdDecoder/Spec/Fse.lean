/-
RFC 8878 section 4.1.1's spread of symbols over an FSE decoding table, written from the RFC rather
than from the Rust. A table of 2^log cells takes each symbol's normalized count from the counts
list, the symbol being its index there. A symbol whose count is -1, a "less than 1" probability,
takes one cell at the top of the table: the first such symbol the last cell, the next one the cell
below, and so on. The other symbols are written in symbol order, each as many times as its count,
to the cells below those: the walk starts at cell 0 and moves by `fseStep` modulo the table size,
skipping the cells the low-probability symbols hold.
-/
module
@[expose] public section

namespace zstd_decoder.spec

/-- The walk's step for a table of `size` cells: `(size >> 1) + (size >> 3) + 3`. -/
def fseStep (size : Nat) : Nat := size / 2 + size / 8 + 3

/-- The cell the walk stands on after `k` steps from cell 0. -/
def fsePlace (size k : Nat) : Nat := k * fseStep size % size

/-- The symbols with a "less than 1" probability, a count of -1, in symbol order. -/
def lows (counts : List Int) : List Nat :=
  (List.range counts.length).filter fun s => counts.getD s 0 = -1

/-- The other symbols in symbol order, each as many times as its count. -/
def spreadOrder (counts : List Int) : List Nat :=
  (List.range counts.length).flatMap fun s => List.replicate (counts.getD s 0).toNat s

/-- The counts fill a table of 2^log cells: the counts, each -1 taken as 1, add up to 2^log. -/
def Fills (log : Nat) (counts : List Int) : Prop :=
  (spreadOrder counts).length + (lows counts).length = 2 ^ log

/-- The cells below `high` in the order a walk over `size` cells first stands on them. The walk
comes back to cell 0 after `size` steps, as the step is odd and `size` a power of two. -/
def visits (size high : Nat) : List Nat :=
  ((List.range size).map (fsePlace size)).filter (· < high)

/-- The symbol each cell of a table of 2^log cells holds after the spread. The cells from
`high` up hold the low-probability symbols, the first at the top; the walk's `k`-th cell below
`high` holds the `k`-th symbol of `spreadOrder`. -/
def spreadTable (log : Nat) (counts : List Int) : List Nat :=
  let size := 2 ^ log
  let high := size - (lows counts).length
  (List.range size).map fun i =>
    if i < high then (spreadOrder counts).getD ((visits size high).idxOf i) 0
    else (lows counts).getD (size - 1 - i) 0

/-- How many cells of the table the symbol `s` takes: 1 for a count of -1, else its count. -/
def weight (counts : List Int) (s : Nat) : Nat :=
  if counts.getD s 0 = -1 then 1 else (counts.getD s 0).toNat

end zstd_decoder.spec
