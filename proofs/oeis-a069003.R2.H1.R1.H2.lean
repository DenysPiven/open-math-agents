import OMAReductions.R_oeis_a069003_R2_H1_R1

open  OMA.R_oeis_a069003_R2_H1_R1 in
theorem OMA.k (n d : ℕ) (h : Nat.Prime (n ^ 2 + d ^ 2) := by norm_num) :
    ∃ d : ℕ, Nat.Prime (n ^ 2 + d ^ 2) := ⟨d, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a069003_R2_H1_R1.H2 := by
  intro n h0 h1
  interval_cases n
  exacts [OMA.k _ 4, OMA.k _ 7, OMA.k _ 12, OMA.k _ 1, OMA.k _ 22, OMA.k _ 15, OMA.k _ 8,
    OMA.k _ 5, OMA.k _ 4, OMA.k _ 1, OMA.k _ 4, OMA.k _ 13, OMA.k _ 12, OMA.k _ 5, OMA.k _ 4,
    OMA.k _ 11, OMA.k _ 8, OMA.k _ 5, OMA.k _ 16, OMA.k _ 7, OMA.k _ 26, OMA.k _ 5, OMA.k _ 28,
    OMA.k _ 5, OMA.k _ 12, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 26, OMA.k _ 7, OMA.k _ 4,
    OMA.k _ 7, OMA.k _ 20, OMA.k _ 19, OMA.k _ 2, OMA.k _ 1, OMA.k _ 8, OMA.k _ 5, OMA.k _ 10,
    OMA.k _ 9, OMA.k _ 26, OMA.k _ 7, OMA.k _ 30, OMA.k _ 5, OMA.k _ 4, OMA.k _ 11, OMA.k _ 20,
    OMA.k _ 3, OMA.k _ 24, OMA.k _ 13, OMA.k _ 14, OMA.k _ 17, OMA.k _ 10, OMA.k _ 1, OMA.k _ 2,
    OMA.k _ 19, OMA.k _ 2, OMA.k _ 5, OMA.k _ 16, OMA.k _ 1, OMA.k _ 26, OMA.k _ 23, OMA.k _ 18,
    OMA.k _ 9, OMA.k _ 4, OMA.k _ 1, OMA.k _ 10, OMA.k _ 17, OMA.k _ 4, OMA.k _ 1, OMA.k _ 10,
    OMA.k _ 3, OMA.k _ 2, OMA.k _ 11, OMA.k _ 2, OMA.k _ 21, OMA.k _ 8, OMA.k _ 3, OMA.k _ 16,
    OMA.k _ 1, OMA.k _ 14, OMA.k _ 23, OMA.k _ 2, OMA.k _ 19, OMA.k _ 16, OMA.k _ 5, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 14, OMA.k _ 7, OMA.k _ 10, OMA.k _ 17, OMA.k _ 30, OMA.k _ 1, OMA.k _ 8,
    OMA.k _ 1, OMA.k _ 10, OMA.k _ 5, OMA.k _ 16, OMA.k _ 7, OMA.k _ 10, OMA.k _ 3, OMA.k _ 20,
    OMA.k _ 19, OMA.k _ 2, OMA.k _ 1, OMA.k _ 20, OMA.k _ 7, OMA.k _ 4, OMA.k _ 11, OMA.k _ 14,
    OMA.k _ 3, OMA.k _ 8, OMA.k _ 9, OMA.k _ 12, OMA.k _ 19, OMA.k _ 2, OMA.k _ 15, OMA.k _ 4,
    OMA.k _ 17, OMA.k _ 14, OMA.k _ 13, OMA.k _ 2, OMA.k _ 1, OMA.k _ 26, OMA.k _ 9, OMA.k _ 8,
    OMA.k _ 5, OMA.k _ 20, OMA.k _ 7, OMA.k _ 4, OMA.k _ 3, OMA.k _ 8, OMA.k _ 5, OMA.k _ 14,
    OMA.k _ 19, OMA.k _ 20, OMA.k _ 5, OMA.k _ 4, OMA.k _ 1, OMA.k _ 16, OMA.k _ 15, OMA.k _ 20,
    OMA.k _ 1, OMA.k _ 2, OMA.k _ 1, OMA.k _ 8, OMA.k _ 5, OMA.k _ 10, OMA.k _ 1, OMA.k _ 6,
    OMA.k _ 37, OMA.k _ 10, OMA.k _ 19, OMA.k _ 46, OMA.k _ 1, OMA.k _ 2, OMA.k _ 23, OMA.k _ 6,
    OMA.k _ 7, OMA.k _ 4, OMA.k _ 15, OMA.k _ 10, OMA.k _ 31, OMA.k _ 18, OMA.k _ 5, OMA.k _ 8,
    OMA.k _ 27, OMA.k _ 4, OMA.k _ 11, OMA.k _ 20, OMA.k _ 17, OMA.k _ 100, OMA.k _ 1, OMA.k _ 2,
    OMA.k _ 1, OMA.k _ 2, OMA.k _ 7, OMA.k _ 16, OMA.k _ 7, OMA.k _ 4, OMA.k _ 35, OMA.k _ 2,
    OMA.k _ 1, OMA.k _ 2, OMA.k _ 9, OMA.k _ 8, OMA.k _ 5, OMA.k _ 24, OMA.k _ 3, OMA.k _ 10,
    OMA.k _ 17, OMA.k _ 30, OMA.k _ 5, OMA.k _ 2, OMA.k _ 5, OMA.k _ 2, OMA.k _ 5, OMA.k _ 14,
    OMA.k _ 31, OMA.k _ 6, OMA.k _ 13, OMA.k _ 2, OMA.k _ 15, OMA.k _ 12, OMA.k _ 5, OMA.k _ 22,
    OMA.k _ 23, OMA.k _ 4, OMA.k _ 1, OMA.k _ 6, OMA.k _ 5, OMA.k _ 8, OMA.k _ 15, OMA.k _ 34,
    OMA.k _ 11, OMA.k _ 8, OMA.k _ 5, OMA.k _ 26, OMA.k _ 9, OMA.k _ 10, OMA.k _ 3, OMA.k _ 10,
    OMA.k _ 25, OMA.k _ 12, OMA.k _ 21, OMA.k _ 20, OMA.k _ 3, OMA.k _ 6, OMA.k _ 11, OMA.k _ 4,
    OMA.k _ 5, OMA.k _ 20, OMA.k _ 9, OMA.k _ 2, OMA.k _ 25, OMA.k _ 2, OMA.k _ 7, OMA.k _ 4,
    OMA.k _ 9, OMA.k _ 16, OMA.k _ 5, OMA.k _ 20, OMA.k _ 1, OMA.k _ 14, OMA.k _ 1, OMA.k _ 2,
    OMA.k _ 25, OMA.k _ 6, OMA.k _ 27, OMA.k _ 4, OMA.k _ 3, OMA.k _ 8, OMA.k _ 25, OMA.k _ 2,
    OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 20, OMA.k _ 19, OMA.k _ 4, OMA.k _ 3, OMA.k _ 2,
    OMA.k _ 5, OMA.k _ 4, OMA.k _ 29, OMA.k _ 10, OMA.k _ 3, OMA.k _ 4, OMA.k _ 13, OMA.k _ 6,
    OMA.k _ 7, OMA.k _ 10, OMA.k _ 1, OMA.k _ 2, OMA.k _ 1, OMA.k _ 10, OMA.k _ 17, OMA.k _ 30,
    OMA.k _ 13, OMA.k _ 16, OMA.k _ 13, OMA.k _ 8, OMA.k _ 55, OMA.k _ 2, OMA.k _ 11, OMA.k _ 28,
    OMA.k _ 15, OMA.k _ 6, OMA.k _ 1, OMA.k _ 10, OMA.k _ 5, OMA.k _ 32, OMA.k _ 1, OMA.k _ 8,
    OMA.k _ 5, OMA.k _ 22, OMA.k _ 5, OMA.k _ 16, OMA.k _ 3]
