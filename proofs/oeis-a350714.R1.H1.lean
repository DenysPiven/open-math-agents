import OMAReductions.R_oeis_a350714_R1
import Mathlib

open  OMA.R_oeis_a350714_R1 in
theorem OMA.k (n m x y z : ℕ) (h : 0 < m ∧ m ^ 12 * n = x ^ 4 + y ^ 3 + z ^ 2 := by refine ⟨?_, ?_⟩ <;> norm_num) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 12 * n = x ^ 4 + y ^ 3 + z ^ 2 := ⟨m, x, y, z, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a350714_R1.H1 := by
  intro n h
  interval_cases n
  exacts [OMA.k _ 1 0 0 0, OMA.k _ 1 0 0 1, OMA.k _ 1 0 1 1, OMA.k _ 1 1 1 1, OMA.k _ 1 0 0 2,
    OMA.k _ 1 0 1 2, OMA.k _ 1 1 1 2, OMA.k _ 2 2 15 159, OMA.k _ 1 0 2 0, OMA.k _ 1 0 0 3,
    OMA.k _ 1 0 1 3, OMA.k _ 1 1 1 3, OMA.k _ 1 0 2 2, OMA.k _ 1 1 2 2, OMA.k _ 2 4 24 208,
    OMA.k _ 3 0 99 2646, OMA.k _ 1 0 0 4, OMA.k _ 1 0 1 4, OMA.k _ 1 1 1 4, OMA.k _ 2 12 24 208,
    OMA.k _ 1 2 0 2, OMA.k _ 1 2 1 2, OMA.k _ 3 58 61 385, OMA.k _ 2 12 31 209, OMA.k _ 1 0 2 4,
    OMA.k _ 1 0 0 5, OMA.k _ 1 0 1 5, OMA.k _ 1 0 3 0, OMA.k _ 1 0 3 1, OMA.k _ 1 1 3 1,
    OMA.k _ 3 4 205 2707, OMA.k _ 1 0 3 2, OMA.k _ 1 1 3 2, OMA.k _ 1 0 2 5, OMA.k _ 1 1 2 5,
    OMA.k _ 2 0 31 337, OMA.k _ 1 0 0 6, OMA.k _ 1 0 1 6, OMA.k _ 1 1 1 6, OMA.k _ 2 12 44 232,
    OMA.k _ 1 2 2 4, OMA.k _ 1 2 0 5, OMA.k _ 1 2 1 5, OMA.k _ 1 0 3 4, OMA.k _ 1 0 2 6,
    OMA.k _ 1 1 2 6, OMA.k _ 2 0 28 408, OMA.k _ 1 2 3 2, OMA.k _ 2 2 7 443, OMA.k _ 1 0 0 7,
    OMA.k _ 1 0 1 7, OMA.k _ 1 1 1 7, OMA.k _ 1 0 3 5, OMA.k _ 1 1 3 5, OMA.k _ 2 0 60 72,
    OMA.k _ 2 8 60 72, OMA.k _ 2 0 55 251, OMA.k _ 1 0 2 7, OMA.k _ 1 1 2 7, OMA.k _ 1 2 3 4,
    OMA.k _ 1 2 2 6, OMA.k _ 2 0 60 184, OMA.k _ 2 8 60 184, OMA.k _ 1 0 3 6, OMA.k _ 1 0 0 8,
    OMA.k _ 1 0 1 8, OMA.k _ 1 1 1 8, OMA.k _ 2 20 47 103, OMA.k _ 1 0 4 2, OMA.k _ 1 1 4 2,
    OMA.k _ 2 16 60 72, OMA.k _ 3 13 229 5069, OMA.k _ 1 0 2 8, OMA.k _ 1 0 4 3, OMA.k _ 1 1 4 3,
    OMA.k _ 4 122 1007 3951, OMA.k _ 1 0 3 7, OMA.k _ 1 1 3 7, OMA.k _ 2 6 47 463, OMA.k _ 1 2 3 6,
    OMA.k _ 1 0 4 4, OMA.k _ 1 0 0 9, OMA.k _ 1 0 1 9, OMA.k _ 1 1 1 9, OMA.k _ 1 2 4 2,
    OMA.k _ 1 3 0 2, OMA.k _ 1 3 1 2, OMA.k _ 2 9 35 554, OMA.k _ 1 2 2 8, OMA.k _ 1 0 2 9,
    OMA.k _ 1 1 2 9, OMA.k _ 1 0 3 8, OMA.k _ 1 1 3 8, OMA.k _ 1 3 2 2, OMA.k _ 2 12 24 592,
    OMA.k _ 2 9 67 286, OMA.k _ 1 2 4 4, OMA.k _ 1 2 0 9, OMA.k _ 1 2 1 9, OMA.k _ 2 8 28 616,
    OMA.k _ 1 0 0 10, OMA.k _ 1 0 1 10, OMA.k _ 1 1 1 10, OMA.k _ 2 4 12 648, OMA.k _ 2 17 63 304,
    OMA.k _ 1 2 2 9, OMA.k _ 1 3 0 5, OMA.k _ 1 2 3 8, OMA.k _ 1 0 2 10, OMA.k _ 1 1 2 10,
    OMA.k _ 3 44 29 7395, OMA.k _ 2 4 56 528, OMA.k _ 1 3 3 2, OMA.k _ 1 0 4 7, OMA.k _ 1 1 4 7,
    OMA.k _ 2 7 47 604, OMA.k _ 1 2 0 10, OMA.k _ 1 2 1 10, OMA.k _ 1 3 1 6, OMA.k _ 2 4 24 688,
    OMA.k _ 2 7 67 434, OMA.k _ 1 0 0 11, OMA.k _ 1 0 1 11, OMA.k _ 1 1 1 11, OMA.k _ 1 2 2 10,
    OMA.k _ 1 0 5 0, OMA.k _ 1 0 5 1, OMA.k _ 1 0 3 10, OMA.k _ 1 0 4 8, OMA.k _ 1 0 2 11,
    OMA.k _ 1 1 2 11, OMA.k _ 1 3 1 7, OMA.k _ 3 10 67 8357, OMA.k _ 1 3 3 5, OMA.k _ 1 0 5 3,
    OMA.k _ 1 1 5 3, OMA.k _ 2 0 60 584, OMA.k _ 1 2 0 11, OMA.k _ 1 2 1 11, OMA.k _ 3 6 23 8594,
    OMA.k _ 2 6 55 637, OMA.k _ 1 0 5 4, OMA.k _ 1 1 5 4, OMA.k _ 1 2 3 10, OMA.k _ 1 0 0 12,
    OMA.k _ 1 0 1 12, OMA.k _ 1 1 1 12, OMA.k _ 2 13 83 42, OMA.k _ 1 0 3 11, OMA.k _ 1 1 3 11,
    OMA.k _ 1 0 5 5, OMA.k _ 1 1 5 5, OMA.k _ 1 0 2 12, OMA.k _ 1 1 2 12, OMA.k _ 1 3 4 3,
    OMA.k _ 2 28 7 141, OMA.k _ 2 4 44 744, OMA.k _ 1 2 5 4, OMA.k _ 2 4 76 456,
    OMA.k _ 2 7 67 590, OMA.k _ 1 2 0 12, OMA.k _ 1 0 5 6, OMA.k _ 1 1 5 6, OMA.k _ 1 3 1 9,
    OMA.k _ 1 0 4 10, OMA.k _ 1 1 4 10, OMA.k _ 1 2 5 5, OMA.k _ 2 4 88 48, OMA.k _ 1 2 2 12,
    OMA.k _ 1 0 0 13, OMA.k _ 1 0 1 13, OMA.k _ 1 0 3 12, OMA.k _ 1 1 3 12, OMA.k _ 2 12 88 80,
    OMA.k _ 1 0 5 7, OMA.k _ 1 1 5 7, OMA.k _ 2 28 24 304, OMA.k _ 1 0 2 13, OMA.k _ 1 1 2 13,
    OMA.k _ 2 4 24 848, OMA.k _ 1 2 4 10, OMA.k _ 1 3 0 10, OMA.k _ 1 3 1 10, OMA.k _ 3 0 423 4644,
    OMA.k _ 2 12 24 848, OMA.k _ 1 0 4 11, OMA.k _ 1 1 4 11, OMA.k _ 1 2 3 12, OMA.k _ 2 28 12 392,
    OMA.k _ 1 0 5 8, OMA.k _ 1 1 5 8, OMA.k _ 2 0 28 872, OMA.k _ 2 0 92 88, OMA.k _ 1 2 2 13,
    OMA.k _ 1 3 4 7, OMA.k _ 2 20 44 744, OMA.k _ 1 0 0 14, OMA.k _ 1 0 1 14, OMA.k _ 1 1 1 14,
    OMA.k _ 2 8 39 867, OMA.k _ 2 4 12 904]
