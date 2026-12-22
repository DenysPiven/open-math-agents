import OMAReductions.R_oeis_a323016_R1
-- Step oeis-a323016.R1.H1: hypothesis H1 of reduction oeis-a323016.R1
-- Credit: @muhuuh

/-!
A finite check: for each `4 ≤ n ≤ 200` explicit primes `p, q, r, s ≥ 5` with
`24n + 4 = p^2 + q^2 + r^2 + s^2` (by `norm_num`).
-/

open  OMA.R_oeis_a323016_R1 in
theorem OMA.k (n p q r s : ℕ) (h : p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := ⟨p, q, r, s, h⟩

theorem OMA.solution : OMA.R_oeis_a323016_R1.H1 := by
  intro n hn h4
  interval_cases n
  exacts [OMA.k _ 5 5 5 5, OMA.k _ 5 5 5 7, OMA.k _ 5 5 7 7, OMA.k _ 5 7 7 7, OMA.k _ 5 5 5 11,
    OMA.k _ 5 5 7 11, OMA.k _ 5 5 5 13, OMA.k _ 5 5 7 13, OMA.k _ 5 5 11 11, OMA.k _ 5 7 11 11,
    OMA.k _ 5 5 11 13, OMA.k _ 5 5 5 17, OMA.k _ 5 5 7 17, OMA.k _ 5 7 7 17, OMA.k _ 5 5 5 19,
    OMA.k _ 5 5 7 19, OMA.k _ 5 7 7 19, OMA.k _ 5 5 13 17, OMA.k _ 5 5 11 19, OMA.k _ 5 7 11 19,
    OMA.k _ 5 5 13 19, OMA.k _ 5 5 5 23, OMA.k _ 5 5 7 23, OMA.k _ 5 7 7 23, OMA.k _ 5 11 13 19,
    OMA.k _ 5 5 11 23, OMA.k _ 5 7 11 23, OMA.k _ 5 5 13 23, OMA.k _ 5 5 19 19, OMA.k _ 5 7 19 19,
    OMA.k _ 7 7 19 19, OMA.k _ 5 11 13 23, OMA.k _ 5 5 17 23, OMA.k _ 5 7 17 23, OMA.k _ 5 5 5 29,
    OMA.k _ 5 5 7 29, OMA.k _ 5 7 7 29, OMA.k _ 7 7 7 29, OMA.k _ 5 5 11 29, OMA.k _ 5 5 5 31,
    OMA.k _ 5 5 7 31, OMA.k _ 5 7 7 31, OMA.k _ 5 5 23 23, OMA.k _ 5 5 11 31, OMA.k _ 5 7 11 31,
    OMA.k _ 5 5 13 31, OMA.k _ 5 7 13 31, OMA.k _ 5 11 11 31, OMA.k _ 5 5 19 29, OMA.k _ 5 7 19 29,
    OMA.k _ 5 5 17 31, OMA.k _ 5 7 17 31, OMA.k _ 5 11 19 29, OMA.k _ 5 5 19 31, OMA.k _ 5 7 19 31,
    OMA.k _ 5 5 23 29, OMA.k _ 5 5 5 37, OMA.k _ 5 5 7 37, OMA.k _ 5 7 7 37, OMA.k _ 5 11 23 29,
    OMA.k _ 5 5 11 37, OMA.k _ 5 7 11 37, OMA.k _ 5 5 13 37, OMA.k _ 5 7 13 37, OMA.k _ 5 11 11 37,
    OMA.k _ 7 11 11 37, OMA.k _ 5 11 13 37, OMA.k _ 5 5 17 37, OMA.k _ 5 5 29 29, OMA.k _ 5 5 5 41,
    OMA.k _ 5 5 7 41, OMA.k _ 5 7 7 41, OMA.k _ 5 11 29 29, OMA.k _ 5 5 11 41, OMA.k _ 5 7 11 41,
    OMA.k _ 5 5 13 41, OMA.k _ 5 5 5 43, OMA.k _ 5 5 7 43, OMA.k _ 5 5 31 31, OMA.k _ 5 7 31 31,
    OMA.k _ 5 5 11 43, OMA.k _ 5 7 11 43, OMA.k _ 5 5 13 43, OMA.k _ 5 5 19 41, OMA.k _ 5 7 19 41,
    OMA.k _ 7 7 19 41, OMA.k _ 5 11 13 43, OMA.k _ 5 5 17 43, OMA.k _ 5 7 17 43,
    OMA.k _ 5 13 19 41, OMA.k _ 5 5 19 43, OMA.k _ 5 5 5 47, OMA.k _ 5 5 7 47, OMA.k _ 5 7 7 47,
    OMA.k _ 5 11 19 43, OMA.k _ 5 5 11 47, OMA.k _ 5 7 11 47, OMA.k _ 5 5 13 47, OMA.k _ 5 7 13 47,
    OMA.k _ 5 11 11 47, OMA.k _ 7 11 11 47, OMA.k _ 5 11 13 47, OMA.k _ 5 5 17 47,
    OMA.k _ 5 5 29 41, OMA.k _ 5 7 29 41, OMA.k _ 5 5 19 47, OMA.k _ 5 7 19 47, OMA.k _ 5 11 29 41,
    OMA.k _ 5 5 31 41, OMA.k _ 5 7 31 41, OMA.k _ 5 5 29 43, OMA.k _ 5 7 29 43, OMA.k _ 5 5 23 47,
    OMA.k _ 5 7 23 47, OMA.k _ 5 11 29 43, OMA.k _ 5 5 31 43, OMA.k _ 5 5 5 53, OMA.k _ 5 5 7 53,
    OMA.k _ 5 7 7 53, OMA.k _ 5 11 31 43, OMA.k _ 5 5 11 53, OMA.k _ 5 7 11 53, OMA.k _ 5 5 13 53,
    OMA.k _ 5 7 13 53, OMA.k _ 5 11 11 53, OMA.k _ 5 5 29 47, OMA.k _ 5 7 29 47, OMA.k _ 5 5 17 53,
    OMA.k _ 5 7 17 53, OMA.k _ 5 11 29 47, OMA.k _ 5 5 19 53, OMA.k _ 5 7 19 53, OMA.k _ 5 5 37 43,
    OMA.k _ 5 7 37 43, OMA.k _ 5 11 19 53, OMA.k _ 7 11 19 53, OMA.k _ 5 11 37 43,
    OMA.k _ 5 5 23 53, OMA.k _ 5 5 41 41, OMA.k _ 5 7 41 41, OMA.k _ 7 7 41 41, OMA.k _ 5 11 23 53,
    OMA.k _ 5 11 41 41, OMA.k _ 5 13 23 53, OMA.k _ 5 5 5 59, OMA.k _ 5 5 7 59, OMA.k _ 5 7 7 59,
    OMA.k _ 5 5 37 47, OMA.k _ 5 5 11 59, OMA.k _ 5 7 11 59, OMA.k _ 5 5 13 59, OMA.k _ 5 7 13 59,
    OMA.k _ 5 5 43 43, OMA.k _ 5 7 43 43, OMA.k _ 5 5 5 61, OMA.k _ 5 5 7 61, OMA.k _ 5 7 7 61,
    OMA.k _ 7 7 7 61, OMA.k _ 5 5 11 61, OMA.k _ 5 7 11 61, OMA.k _ 5 5 13 61, OMA.k _ 5 7 13 61,
    OMA.k _ 5 11 11 61, OMA.k _ 5 17 43 43, OMA.k _ 5 11 13 61, OMA.k _ 5 5 17 61,
    OMA.k _ 5 7 17 61, OMA.k _ 5 5 43 47, OMA.k _ 5 5 19 61, OMA.k _ 5 7 19 61, OMA.k _ 7 7 19 61,
    OMA.k _ 5 11 43 47, OMA.k _ 5 5 37 53, OMA.k _ 5 7 37 53, OMA.k _ 5 13 19 61,
    OMA.k _ 5 5 23 61, OMA.k _ 5 7 23 61, OMA.k _ 5 31 41 41, OMA.k _ 5 5 29 59, OMA.k _ 5 7 29 59,
    OMA.k _ 7 7 29 59, OMA.k _ 5 13 23 61, OMA.k _ 5 5 47 47, OMA.k _ 5 5 31 59, OMA.k _ 5 7 31 59,
    OMA.k _ 5 5 41 53, OMA.k _ 5 5 5 67, OMA.k _ 5 5 7 67, OMA.k _ 5 5 29 61, OMA.k _ 5 7 29 61,
    OMA.k _ 5 5 11 67, OMA.k _ 5 7 11 67, OMA.k _ 5 5 13 67, OMA.k _ 5 5 31 61, OMA.k _ 5 7 31 61,
    OMA.k _ 7 7 31 61, OMA.k _ 5 11 13 67]
