/-
RFC 8878 sections 3.1.1.3.2.1.1 and 3.1.1.3.2.2, written from the RFC rather than from the Rust:
the Baseline and Number_of_Bits of each literals length, match length and offset code, and the
predefined distributions of the three code tables.
-/
module
@[expose] public section

namespace zstd_decoder.spec

/-- RFC 8878 section 3.1.1.3.2.1.1: offset code `c` stands for `2^c` plus `c` extra bits. -/
def offsetCodes : List (Nat × Nat) := (List.range 32).map fun c => (2 ^ c, c)

/-- RFC 8878 section 3.1.1.3.2.2: the predefined offset distribution, Accuracy_Log 5. -/
def offsetDefault : List Int :=
  [1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1]

/-- RFC 8878 section 3.1.1.3.2.1.1: the Baseline and Number_of_Bits of each literals length code. -/
def literalLengthCodes : List (Nat × Nat) :=
  (List.range 16).map (fun c => (c, 0)) ++
  [(16, 1), (18, 1), (20, 1), (22, 1), (24, 2), (28, 2), (32, 3), (40, 3), (48, 4), (64, 6),
    (128, 7), (256, 8), (512, 9), (1024, 10), (2048, 11), (4096, 12), (8192, 13), (16384, 14),
    (32768, 15), (65536, 16)]

/-- RFC 8878 section 3.1.1.3.2.1.1: the Baseline and Number_of_Bits of each match length code. -/
def matchLengthCodes : List (Nat × Nat) :=
  (List.range 32).map (fun c => (c + 3, 0)) ++
  [(35, 1), (37, 1), (39, 1), (41, 1), (43, 2), (47, 2), (51, 3), (59, 3), (67, 4), (83, 4),
    (99, 5), (131, 7), (259, 8), (515, 9), (1027, 10), (2051, 11), (4099, 12), (8195, 13),
    (16387, 14), (32771, 15), (65539, 16)]

/-- RFC 8878 section 3.1.1.3.2.2: the predefined literals length distribution, Accuracy_Log 6. -/
def literalLengthDefault : List Int :=
  [4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 1, 1, 1, 1, 1,
    -1, -1, -1, -1]

/-- RFC 8878 section 3.1.1.3.2.2: the predefined match length distribution, Accuracy_Log 6. -/
def matchLengthDefault : List Int :=
  [1, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1]

end zstd_decoder.spec
