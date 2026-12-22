import OMAReductions.R_oeis_a290935_R1
-- Step oeis-a290935.R1.H1: hypothesis H1 of reduction oeis-a290935.R1
-- Credit: @muhuuh

/-!
A finite check: explicit `x, y, z, w` for each `n ≤ 300` with `2n + 1` their square sum and
`x^2 + 3y^2 + 5z^2 + 7w^2` and that value minus 2 both prime (by `norm_num`).
-/

open  OMA.R_oeis_a290935_R1 in
theorem OMA.k (n x y z w : ℕ) (h : 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by refine ⟨?_, ?_, ?_⟩ <;> norm_num) :
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := ⟨x, y, z, w, h⟩

theorem OMA.solution : OMA.R_oeis_a290935_R1.H1 := by
  intro n hn
  interval_cases n
  exacts [OMA.k _ 0 0 0 1, OMA.k _ 1 0 1 1, OMA.k _ 0 1 0 2, OMA.k _ 1 1 2 1, OMA.k _ 2 0 2 1,
    OMA.k _ 3 1 0 1, OMA.k _ 0 0 3 2, OMA.k _ 1 3 1 2, OMA.k _ 2 2 3 0, OMA.k _ 1 0 3 3,
    OMA.k _ 1 0 4 2, OMA.k _ 3 2 3 1, OMA.k _ 0 3 0 4, OMA.k _ 1 0 1 5, OMA.k _ 0 5 0 2,
    OMA.k _ 1 1 2 5, OMA.k _ 1 0 4 4, OMA.k _ 1 5 0 3, OMA.k _ 1 0 6 0, OMA.k _ 1 3 5 2,
    OMA.k _ 0 2 6 1, OMA.k _ 1 1 5 4, OMA.k _ 2 0 5 4, OMA.k _ 3 1 6 1, OMA.k _ 0 6 3 2,
    OMA.k _ 1 0 1 7, OMA.k _ 1 4 6 0, OMA.k _ 1 2 5 5, OMA.k _ 1 6 2 4, OMA.k _ 0 7 3 1,
    OMA.k _ 0 6 0 5, OMA.k _ 1 6 5 1, OMA.k _ 0 5 6 2, OMA.k _ 1 4 5 5, OMA.k _ 1 0 8 2,
    OMA.k _ 3 5 6 1, OMA.k _ 1 0 6 6, OMA.k _ 1 0 7 5, OMA.k _ 2 8 3 0, OMA.k _ 1 2 7 5,
    OMA.k _ 1 0 8 4, OMA.k _ 0 5 3 7, OMA.k _ 0 0 6 7, OMA.k _ 1 9 2 1, OMA.k _ 0 5 0 8,
    OMA.k _ 1 3 9 0, OMA.k _ 2 3 8 4, OMA.k _ 2 1 3 9, OMA.k _ 0 6 6 5, OMA.k _ 1 3 5 8,
    OMA.k _ 0 4 6 7, OMA.k _ 1 2 7 7, OMA.k _ 4 3 4 8, OMA.k _ 1 4 3 9, OMA.k _ 0 6 3 8,
    OMA.k _ 2 3 7 7, OMA.k _ 2 10 3 0, OMA.k _ 0 9 3 5, OMA.k _ 4 0 10 1, OMA.k _ 1 1 9 6,
    OMA.k _ 1 10 2 4, OMA.k _ 7 3 7 4, OMA.k _ 0 2 0 11, OMA.k _ 1 1 5 10, OMA.k _ 2 0 5 10,
    OMA.k _ 3 1 0 11, OMA.k _ 1 4 4 10, OMA.k _ 1 3 11 2, OMA.k _ 0 1 6 10, OMA.k _ 1 4 11 1,
    OMA.k _ 1 6 2 10, OMA.k _ 1 5 6 9, OMA.k _ 1 12 0 0, OMA.k _ 1 9 7 4, OMA.k _ 0 10 0 7,
    OMA.k _ 1 10 5 5, OMA.k _ 2 12 2 1, OMA.k _ 0 5 9 7, OMA.k _ 2 2 10 7, OMA.k _ 2 3 11 5,
    OMA.k _ 0 11 6 2, OMA.k _ 1 3 12 3, OMA.k _ 1 0 8 10, OMA.k _ 1 11 3 6, OMA.k _ 0 3 12 4,
    OMA.k _ 1 0 7 11, OMA.k _ 0 5 12 2, OMA.k _ 1 5 7 10, OMA.k _ 2 3 8 10, OMA.k _ 0 1 3 13,
    OMA.k _ 0 12 6 1, OMA.k _ 1 3 2 13, OMA.k _ 0 4 0 13, OMA.k _ 0 9 9 5, OMA.k _ 4 3 8 10,
    OMA.k _ 2 5 9 9, OMA.k _ 0 0 12 7, OMA.k _ 1 0 13 5, OMA.k _ 0 4 9 10, OMA.k _ 1 2 5 13,
    OMA.k _ 2 9 10 4, OMA.k _ 0 5 3 13, OMA.k _ 0 6 0 13, OMA.k _ 2 3 13 5, OMA.k _ 0 2 3 14,
    OMA.k _ 0 3 9 11, OMA.k _ 1 0 4 14, OMA.k _ 3 1 3 14, OMA.k _ 2 4 1 14, OMA.k _ 1 0 7 13,
    OMA.k _ 0 11 0 10, OMA.k _ 1 5 1 14, OMA.k _ 2 3 4 14, OMA.k _ 1 1 12 9, OMA.k _ 0 0 15 2,
    OMA.k _ 5 3 1 14, OMA.k _ 2 2 9 12, OMA.k _ 1 0 3 15, OMA.k _ 2 6 1 14, OMA.k _ 1 11 9 6,
    OMA.k _ 2 10 4 11, OMA.k _ 1 0 11 11, OMA.k _ 0 10 9 8, OMA.k _ 1 1 7 14, OMA.k _ 1 12 2 10,
    OMA.k _ 0 1 15 5, OMA.k _ 2 8 13 4, OMA.k _ 1 15 5 2, OMA.k _ 3 4 6 14, OMA.k _ 1 1 16 1,
    OMA.k _ 1 0 14 8, OMA.k _ 2 5 3 15, OMA.k _ 0 12 0 11, OMA.k _ 4 15 5 1, OMA.k _ 0 8 3 14,
    OMA.k _ 1 7 11 10, OMA.k _ 1 0 4 16, OMA.k _ 0 7 15 1, OMA.k _ 1 14 8 4, OMA.k _ 1 9 1 14,
    OMA.k _ 0 2 9 14, OMA.k _ 0 15 3 7, OMA.k _ 2 12 11 4, OMA.k _ 1 5 15 6, OMA.k _ 1 12 12 0,
    OMA.k _ 1 0 1 17, OMA.k _ 1 16 0 6, OMA.k _ 1 5 13 10, OMA.k _ 1 0 10 14, OMA.k _ 3 17 0 1,
    OMA.k _ 0 3 6 16, OMA.k _ 2 3 13 11, OMA.k _ 0 4 15 8, OMA.k _ 1 11 13 4, OMA.k _ 1 12 8 10,
    OMA.k _ 2 1 15 9, OMA.k _ 4 1 14 10, OMA.k _ 1 0 17 5, OMA.k _ 2 13 12 0, OMA.k _ 1 10 13 7,
    OMA.k _ 1 0 8 16, OMA.k _ 0 5 3 17, OMA.k _ 0 6 0 17, OMA.k _ 2 9 11 11, OMA.k _ 0 4 12 13,
    OMA.k _ 1 4 17 5, OMA.k _ 1 6 14 10, OMA.k _ 1 10 15 3, OMA.k _ 2 4 11 14, OMA.k _ 1 0 7 17,
    OMA.k _ 0 4 15 10, OMA.k _ 1 3 3 18, OMA.k _ 2 6 17 4, OMA.k _ 1 11 15 0, OMA.k _ 2 8 5 16,
    OMA.k _ 1 9 13 10, OMA.k _ 0 5 18 2, OMA.k _ 0 3 15 11, OMA.k _ 2 6 11 14, OMA.k _ 2 7 9 15,
    OMA.k _ 0 6 6 17, OMA.k _ 1 9 16 5, OMA.k _ 0 13 0 14, OMA.k _ 1 1 2 19, OMA.k _ 2 0 2 19,
    OMA.k _ 0 11 9 13, OMA.k _ 1 4 10 16, OMA.k _ 1 15 7 10, OMA.k _ 2 2 12 15, OMA.k _ 0 9 3 17,
    OMA.k _ 2 0 16 11, OMA.k _ 2 17 3 9, OMA.k _ 0 12 15 4, OMA.k _ 4 9 13 11, OMA.k _ 0 7 12 14,
    OMA.k _ 1 5 14 13, OMA.k _ 1 6 16 10, OMA.k _ 0 1 15 13, OMA.k _ 1 14 10 10, OMA.k _ 1 3 10 17,
    OMA.k _ 0 1 0 20, OMA.k _ 1 4 19 5, OMA.k _ 1 0 20 2, OMA.k _ 2 13 3 15, OMA.k _ 0 12 3 16,
    OMA.k _ 4 9 17 5, OMA.k _ 0 5 18 8, OMA.k _ 1 7 14 13, OMA.k _ 1 0 20 4, OMA.k _ 0 5 15 13,
    OMA.k _ 0 18 9 4, OMA.k _ 1 6 19 5, OMA.k _ 0 16 0 13, OMA.k _ 1 4 17 11, OMA.k _ 2 3 20 4,
    OMA.k _ 3 5 6 19, OMA.k _ 2 2 19 8, OMA.k _ 4 15 5 13, OMA.k _ 0 16 9 10, OMA.k _ 1 10 17 7,
    OMA.k _ 1 12 14 10, OMA.k _ 1 19 9 0, OMA.k _ 2 4 13 16, OMA.k _ 1 9 2 19, OMA.k _ 0 4 12 17,
    OMA.k _ 0 3 21 1, OMA.k _ 2 18 11 2, OMA.k _ 1 2 15 15, OMA.k _ 1 10 10 16, OMA.k _ 4 9 1 19,
    OMA.k _ 0 16 6 13, OMA.k _ 1 10 19 1, OMA.k _ 1 0 8 20, OMA.k _ 0 1 21 5, OMA.k _ 0 9 18 8,
    OMA.k _ 1 15 14 7, OMA.k _ 1 2 12 18, OMA.k _ 0 9 15 13, OMA.k _ 4 6 8 19, OMA.k _ 3 5 18 11,
    OMA.k _ 0 6 21 2, OMA.k _ 4 9 19 5, OMA.k _ 0 1 0 22, OMA.k _ 1 19 2 11, OMA.k _ 4 18 7 10,
    OMA.k _ 0 1 21 7, OMA.k _ 0 0 18 13, OMA.k _ 5 9 10 17, OMA.k _ 0 4 9 20, OMA.k _ 0 15 15 7,
    OMA.k _ 1 0 4 22, OMA.k _ 3 13 15 10, OMA.k _ 1 2 20 10, OMA.k _ 1 9 5 20, OMA.k _ 0 2 12 19,
    OMA.k _ 1 5 1 22, OMA.k _ 2 3 10 20, OMA.k _ 0 17 15 1, OMA.k _ 2 2 5 22, OMA.k _ 1 3 5 22,
    OMA.k _ 0 14 6 17, OMA.k _ 1 9 0 21, OMA.k _ 2 15 10 14, OMA.k _ 1 11 18 9, OMA.k _ 0 6 3 22,
    OMA.k _ 1 0 13 19, OMA.k _ 2 13 18 6, OMA.k _ 1 2 19 13, OMA.k _ 4 6 22 1, OMA.k _ 0 19 3 13,
    OMA.k _ 0 21 6 8, OMA.k _ 1 3 22 7, OMA.k _ 0 14 18 5, OMA.k _ 1 11 13 16, OMA.k _ 1 12 2 20,
    OMA.k _ 1 10 15 15, OMA.k _ 2 2 17 16, OMA.k _ 1 3 16 17, OMA.k _ 3 2 12 20,
    OMA.k _ 1 10 13 17, OMA.k _ 2 18 13 8, OMA.k _ 0 5 3 23, OMA.k _ 2 10 10 19, OMA.k _ 1 21 10 5,
    OMA.k _ 0 14 18 7, OMA.k _ 0 9 21 7, OMA.k _ 2 12 5 20, OMA.k _ 1 5 15 18, OMA.k _ 2 4 14 19,
    OMA.k _ 1 0 17 17, OMA.k _ 0 4 6 23, OMA.k _ 1 2 23 7, OMA.k _ 1 0 22 10, OMA.k _ 1 19 0 15,
    OMA.k _ 2 10 17 14, OMA.k _ 1 21 7 10, OMA.k _ 2 2 3 24, OMA.k _ 0 9 15 17, OMA.k _ 1 0 20 14,
    OMA.k _ 1 7 15 18, OMA.k _ 1 4 22 10]
