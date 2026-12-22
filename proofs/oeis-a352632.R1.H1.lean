import OMAReductions.R_oeis_a352632_R1

/-! Explicit witnesses for every positive n at most 200.
Each tuple has positive a and natural b,c,d; ordinary arithmetic
normalization proves the required polynomial identity. -/

open OMA.S_oeis_a352632 OMA.R_oeis_a352632_R1 in
theorem kk_ (n a b c d : ℕ) (h : 0 < a ∧ (a + b) * (a + 2 * b) + c ^ 4 + 2 * d ^ 4 = n := by norm_num) :
    ∃ a b c d : ℕ, 0 < a ∧ (a + b) * (a + 2 * b) + c ^ 4 + 2 * d ^ 4 = n := ⟨a, b, c, d, h⟩
theorem OMA.solution : OMA.R_oeis_a352632_R1.H1 := by
  intro n hmax hpos
  have hmin : 1 ≤ n := by omega
  interval_cases n
  exacts [kk_ _ 1 0 0 0, kk_ _ 1 0 1 0, kk_ _ 1 0 0 1, kk_ _ 1 0 1 1, kk_ _ 2 0 1 0, kk_ _ 1 1 0 0,
    kk_ _ 1 1 1 0, kk_ _ 1 1 0 1, kk_ _ 1 1 1 1, kk_ _ 3 0 1 0, kk_ _ 3 0 0 1, kk_ _ 2 1 0 0,
    kk_ _ 2 1 1 0, kk_ _ 2 1 0 1, kk_ _ 1 2 0 0, kk_ _ 1 2 1 0, kk_ _ 1 0 2 0, kk_ _ 1 2 1 1,
    kk_ _ 1 0 2 1, kk_ _ 2 0 2 0, kk_ _ 3 1 1 0, kk_ _ 1 1 2 0, kk_ _ 3 1 1 1, kk_ _ 1 1 2 1,
    kk_ _ 2 2 1 0, kk_ _ 2 2 0 1, kk_ _ 2 2 1 1, kk_ _ 1 3 0 0, kk_ _ 1 3 1 0, kk_ _ 1 3 0 1,
    kk_ _ 1 2 2 0, kk_ _ 4 0 2 0, kk_ _ 1 0 0 2, kk_ _ 1 0 1 2, kk_ _ 3 2 0 0, kk_ _ 2 0 0 2,
    kk_ _ 2 0 1 2, kk_ _ 1 1 0 2, kk_ _ 1 1 1 2, kk_ _ 2 2 2 0, kk_ _ 2 3 1 0, kk_ _ 2 2 2 1,
    kk_ _ 2 3 1 1, kk_ _ 1 3 2 0, kk_ _ 1 4 0 0, kk_ _ 1 3 2 1, kk_ _ 1 2 0 2, kk_ _ 1 2 1 2,
    kk_ _ 1 0 2 2, kk_ _ 4 2 0 1, kk_ _ 3 2 2 0, kk_ _ 2 0 2 2, kk_ _ 3 1 1 2, kk_ _ 1 1 2 2,
    kk_ _ 3 3 1 0, kk_ _ 2 2 0 2, kk_ _ 2 2 1 2, kk_ _ 2 3 2 1, kk_ _ 6 1 1 1, kk_ _ 1 3 0 2,
    kk_ _ 1 3 1 2, kk_ _ 2 4 0 1, kk_ _ 1 2 2 2, kk_ _ 4 0 2 2, kk_ _ 5 2 0 1, kk_ _ 1 5 0 0,
    kk_ _ 1 5 1 0, kk_ _ 1 5 0 1, kk_ _ 1 5 1 1, kk_ _ 3 3 2 0, kk_ _ 4 3 1 0, kk_ _ 2 2 2 2,
    kk_ _ 2 3 1 2, kk_ _ 5 1 0 2, kk_ _ 5 1 1 2, kk_ _ 1 3 2 2, kk_ _ 1 4 0 2, kk_ _ 1 4 1 2,
    kk_ _ 3 4 0 1, kk_ _ 3 4 1 1, kk_ _ 4 2 1 2, kk_ _ 1 0 3 0, kk_ _ 3 2 2 2, kk_ _ 1 0 3 1,
    kk_ _ 2 0 3 0, kk_ _ 2 5 0 1, kk_ _ 1 1 3 0, kk_ _ 2 3 2 2, kk_ _ 1 1 3 1, kk_ _ 3 0 3 0,
    kk_ _ 1 6 0 0, kk_ _ 1 6 1 0, kk_ _ 1 4 2 2, kk_ _ 1 6 1 1, kk_ _ 2 1 3 1, kk_ _ 1 2 3 0,
    kk_ _ 4 0 3 0, kk_ _ 1 2 3 1, kk_ _ 1 5 1 2, kk_ _ 2 5 2 0, kk_ _ 3 1 3 0, kk_ _ 2 5 2 1,
    kk_ _ 3 1 3 1, kk_ _ 3 5 0 0, kk_ _ 2 2 3 0, kk_ _ 3 5 0 1, kk_ _ 1 6 2 0, kk_ _ 2 4 2 2,
    kk_ _ 1 3 3 0, kk_ _ 3 4 1 2, kk_ _ 1 3 3 1, kk_ _ 2 6 0 0, kk_ _ 2 6 1 0, kk_ _ 1 0 3 2,
    kk_ _ 2 6 1 1, kk_ _ 2 5 0 2, kk_ _ 2 0 3 2, kk_ _ 3 2 3 1, kk_ _ 1 1 3 2, kk_ _ 1 7 0 0,
    kk_ _ 1 7 1 0, kk_ _ 1 7 0 1, kk_ _ 1 6 0 2, kk_ _ 1 6 1 2, kk_ _ 2 1 3 2, kk_ _ 1 4 3 0,
    kk_ _ 4 5 1 0, kk_ _ 1 2 3 2, kk_ _ 4 0 3 2, kk_ _ 2 6 2 1, kk_ _ 4 2 3 1, kk_ _ 2 5 2 2,
    kk_ _ 3 1 3 2, kk_ _ 10 1 0 1, kk_ _ 3 3 3 0, kk_ _ 1 7 2 0, kk_ _ 2 2 3 2, kk_ _ 1 7 2 1,
    kk_ _ 1 6 2 2, kk_ _ 6 3 0 2, kk_ _ 1 3 3 2, kk_ _ 4 5 2 0, kk_ _ 2 4 3 1, kk_ _ 2 6 0 2,
    kk_ _ 2 6 1 2, kk_ _ 2 7 0 1, kk_ _ 1 5 3 0, kk_ _ 3 2 3 2, kk_ _ 1 5 3 1, kk_ _ 5 4 1 2,
    kk_ _ 3 6 2 0, kk_ _ 1 7 0 2, kk_ _ 1 7 1 2, kk_ _ 1 8 1 0, kk_ _ 1 8 0 1, kk_ _ 1 8 1 1,
    kk_ _ 8 3 1 1, kk_ _ 1 4 3 2, kk_ _ 4 5 1 2, kk_ _ 2 6 2 2, kk_ _ 4 2 3 2, kk_ _ 2 7 2 1,
    kk_ _ 1 0 0 3, kk_ _ 1 0 1 3, kk_ _ 2 5 3 0, kk_ _ 2 0 0 3, kk_ _ 2 0 1 3, kk_ _ 1 1 0 3,
    kk_ _ 1 1 1 3, kk_ _ 3 7 0 0, kk_ _ 1 8 2 1, kk_ _ 1 6 3 0, kk_ _ 2 4 3 2, kk_ _ 1 6 3 1,
    kk_ _ 2 1 1 3, kk_ _ 2 7 0 2, kk_ _ 1 2 0 3, kk_ _ 1 2 1 3, kk_ _ 1 0 2 3, kk_ _ 2 8 0 0,
    kk_ _ 2 8 1 0, kk_ _ 2 0 2 3, kk_ _ 2 8 1 1, kk_ _ 1 1 2 3, kk_ _ 1 8 0 2, kk_ _ 1 8 1 2,
    kk_ _ 2 2 1 3, kk_ _ 3 7 2 1, kk_ _ 5 6 0 1, kk_ _ 1 3 0 3, kk_ _ 1 3 1 3, kk_ _ 1 9 0 1,
    kk_ _ 1 2 2 3, kk_ _ 4 0 2 3, kk_ _ 2 6 3 1, kk_ _ 2 8 2 0, kk_ _ 2 5 3 2, kk_ _ 2 8 2 1,
    kk_ _ 4 7 1 0, kk_ _ 4 7 0 1]
