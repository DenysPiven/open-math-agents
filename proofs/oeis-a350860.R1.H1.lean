import OMAReductions.R_oeis_a350860_R1


theorem OMA.k (n w x y z : ℕ) (h : 81 * n = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by norm_num) :
    ∃ w x y z : ℕ, 81 * n = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := ⟨w, x, y, z, h⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a350860_R1.H1 := by
  intro n hn
  interval_cases n
  exacts [OMA.k _ 0 0 0 0, OMA.k _ 1 0 0 0, OMA.k _ 1 3 0 0, OMA.k _ 1 3 0 9, OMA.k _ 1 3 9 9,
    OMA.k _ 1 0 0 18, OMA.k _ 1 3 0 18, OMA.k _ 1 3 9 18, OMA.k _ 0 0 18 18, OMA.k _ 1 0 18 18,
    OMA.k _ 1 3 18 18, OMA.k _ 1 3 0 27, OMA.k _ 1 3 9 27, OMA.k _ 0 0 18 27, OMA.k _ 1 0 18 27,
    OMA.k _ 1 3 18 27, OMA.k _ 2 0 0 0, OMA.k _ 2 3 0 0, OMA.k _ 2 3 0 9, OMA.k _ 2 3 9 9,
    OMA.k _ 2 0 0 18, OMA.k _ 2 3 0 18, OMA.k _ 2 3 9 18, OMA.k _ 1 5 14 31, OMA.k _ 2 0 18 18,
    OMA.k _ 2 3 18 18, OMA.k _ 2 3 0 27, OMA.k _ 2 3 9 27, OMA.k _ 1 3 9 45, OMA.k _ 2 0 18 27,
    OMA.k _ 2 3 18 27, OMA.k _ 1 3 18 45, OMA.k _ 2 6 0 0, OMA.k _ 2 6 0 9, OMA.k _ 2 6 9 9,
    OMA.k _ 2 3 27 27, OMA.k _ 2 6 0 18, OMA.k _ 2 6 9 18, OMA.k _ 1 3 0 54, OMA.k _ 1 3 9 54,
    OMA.k _ 2 6 18 18, OMA.k _ 2 6 0 27, OMA.k _ 2 6 9 27, OMA.k _ 2 3 9 45, OMA.k _ 1 7 11 31,
    OMA.k _ 2 6 18 27, OMA.k _ 2 3 18 45, OMA.k _ 1 3 27 54, OMA.k _ 2 6 0 36, OMA.k _ 2 6 9 36,
    OMA.k _ 2 6 27 27, OMA.k _ 2 3 27 45, OMA.k _ 2 6 18 36, OMA.k _ 2 3 0 54, OMA.k _ 2 3 9 54,
    OMA.k _ 1 3 18 63, OMA.k _ 2 0 18 54, OMA.k _ 2 6 27 36, OMA.k _ 2 6 9 45, OMA.k _ 1 0 27 63,
    OMA.k _ 1 3 27 63, OMA.k _ 2 6 18 45, OMA.k _ 2 3 27 54, OMA.k _ 1 3 45 54,
    OMA.k _ 2 6 36 36, OMA.k _ 2 0 0 63, OMA.k _ 2 6 27 45, OMA.k _ 2 3 45 45, OMA.k _ 2 6 0 54,
    OMA.k _ 2 6 9 54, OMA.k _ 2 3 18 63, OMA.k _ 1 5 41 58, OMA.k _ 2 6 18 54, OMA.k _ 2 6 36 45,
    OMA.k _ 1 3 54 54, OMA.k _ 2 3 27 63, OMA.k _ 1 3 45 63, OMA.k _ 2 6 27 54,
    OMA.k _ 2 3 45 54, OMA.k _ 1 7 14 61, OMA.k _ 2 0 0 72, OMA.k _ 3 0 0 0, OMA.k _ 3 3 0 0,
    OMA.k _ 3 3 0 9, OMA.k _ 3 3 9 9, OMA.k _ 3 0 0 18, OMA.k _ 3 3 0 18, OMA.k _ 3 3 9 18,
    OMA.k _ 2 0 54 54, OMA.k _ 3 0 18 18, OMA.k _ 3 3 18 18, OMA.k _ 3 3 0 27, OMA.k _ 3 3 9 27,
    OMA.k _ 2 6 45 54, OMA.k _ 3 0 18 27, OMA.k _ 3 3 18 27, OMA.k _ 2 6 0 72, OMA.k _ 3 6 0 0,
    OMA.k _ 3 6 0 9, OMA.k _ 3 6 9 9, OMA.k _ 3 3 27 27, OMA.k _ 3 6 0 18, OMA.k _ 3 6 9 18,
    OMA.k _ 1 3 9 90, OMA.k _ 2 6 54 54, OMA.k _ 3 6 18 18, OMA.k _ 3 6 0 27, OMA.k _ 3 6 9 27,
    OMA.k _ 3 3 9 45, OMA.k _ 0 0 27 90, OMA.k _ 3 6 18 27, OMA.k _ 3 3 18 45, OMA.k _ 2 6 36 72,
    OMA.k _ 3 6 0 36, OMA.k _ 3 6 9 36, OMA.k _ 3 6 27 27, OMA.k _ 3 3 27 45, OMA.k _ 3 6 18 36,
    OMA.k _ 3 3 0 54, OMA.k _ 3 3 9 54, OMA.k _ 2 0 18 90, OMA.k _ 3 0 18 54, OMA.k _ 3 6 27 36,
    OMA.k _ 3 6 9 45, OMA.k _ 1 3 9 99, OMA.k _ 2 0 27 90, OMA.k _ 3 6 18 45, OMA.k _ 3 3 27 54,
    OMA.k _ 0 0 72 72, OMA.k _ 3 6 36 36, OMA.k _ 3 0 0 63, OMA.k _ 3 6 27 45, OMA.k _ 3 3 45 45,
    OMA.k _ 3 6 0 54, OMA.k _ 3 6 9 54, OMA.k _ 3 3 18 63, OMA.k _ 2 6 18 90, OMA.k _ 3 6 18 54,
    OMA.k _ 3 6 36 45, OMA.k _ 3 0 27 63, OMA.k _ 3 3 27 63, OMA.k _ 2 6 27 90,
    OMA.k _ 3 6 27 54, OMA.k _ 3 3 45 54, OMA.k _ 2 0 72 72, OMA.k _ 3 0 0 72, OMA.k _ 3 6 0 63,
    OMA.k _ 3 6 45 45, OMA.k _ 2 6 36 90, OMA.k _ 3 6 36 54, OMA.k _ 3 6 18 63,
    OMA.k _ 1 3 63 90, OMA.k _ 2 0 54 90, OMA.k _ 3 0 54 54, OMA.k _ 3 3 54 54,
    OMA.k _ 3 6 27 63, OMA.k _ 3 3 45 63, OMA.k _ 2 6 45 90, OMA.k _ 3 6 45 54,
    OMA.k _ 1 3 54 99, OMA.k _ 2 6 72 72, OMA.k _ 3 6 0 72, OMA.k _ 3 9 0 0, OMA.k _ 3 9 0 9,
    OMA.k _ 3 9 9 9, OMA.k _ 3 6 18 72, OMA.k _ 3 9 0 18, OMA.k _ 3 9 9 18, OMA.k _ 2 6 54 90,
    OMA.k _ 3 6 54 54, OMA.k _ 3 9 18 18, OMA.k _ 3 9 0 27, OMA.k _ 3 9 9 27, OMA.k _ 2 0 54 99,
    OMA.k _ 2 3 54 99, OMA.k _ 3 9 18 27, OMA.k _ 2 6 0 108, OMA.k _ 3 6 36 72, OMA.k _ 3 9 0 36,
    OMA.k _ 3 9 9 36, OMA.k _ 3 9 27 27, OMA.k _ 3 0 54 72, OMA.k _ 3 9 18 36, OMA.k _ 3 3 9 90,
    OMA.k _ 0 10 2 70, OMA.k _ 3 0 18 90, OMA.k _ 3 6 45 72, OMA.k _ 3 9 27 36, OMA.k _ 3 9 9 45,
    OMA.k _ 2 6 54 99, OMA.k _ 3 0 27 90, OMA.k _ 3 9 18 45, OMA.k _ 2 6 36 108,
    OMA.k _ 0 0 63 108, OMA.k _ 3 9 36 36, OMA.k _ 3 6 63 63, OMA.k _ 3 9 27 45,
    OMA.k _ 3 6 54 72, OMA.k _ 3 9 0 54, OMA.k _ 3 9 9 54, OMA.k _ 0 0 90 90]
