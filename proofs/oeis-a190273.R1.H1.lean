import OMAReductions.R_oeis_a190273_R1
import Mathlib

open  OMA.R_oeis_a190273_R1 in
theorem OMA.k (p p1 p2 : ℕ) (h : p1.Prime ∧ p2.Prime ∧ p1 < p2 ∧ p * p1 = p1 + p2 + 1 := by refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) :
    ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ p1 < p2 ∧ p * p1 = p1 + p2 + 1 := ⟨p1, p2, h⟩


/-!
Finite check for odd primes `p ≤ 300`: after `interval_cases p`, composite values contradict
`p.Prime`, and each prime gets explicit primes `p1 < p2 = p * p1 - p1 - 1` (found by a short search);
all primality facts and equations are checked by `norm_num`.
-/

theorem OMA.solution : OMA.R_oeis_a190273_R1.H1 := by
  intro p hp hpr h2
  interval_cases p <;> first | (absurd hpr; norm_num; done) | skip
  exacts [OMA.k _ 2 3, OMA.k _ 2 7, OMA.k _ 2 11, OMA.k _ 2 19, OMA.k _ 2 23, OMA.k _ 2 31,
    OMA.k _ 3 53, OMA.k _ 2 43, OMA.k _ 3 83, OMA.k _ 2 59, OMA.k _ 2 71, OMA.k _ 2 79,
    OMA.k _ 2 83, OMA.k _ 3 137, OMA.k _ 2 103, OMA.k _ 3 173, OMA.k _ 3 179, OMA.k _ 2 131,
    OMA.k _ 2 139, OMA.k _ 5 359, OMA.k _ 3 233, OMA.k _ 2 163, OMA.k _ 3 263, OMA.k _ 2 191,
    OMA.k _ 2 199, OMA.k _ 5 509, OMA.k _ 2 211, OMA.k _ 11 1187, OMA.k _ 2 223, OMA.k _ 2 251,
    OMA.k _ 3 389, OMA.k _ 2 271, OMA.k _ 19 2621, OMA.k _ 3 443, OMA.k _ 3 449, OMA.k _ 2 311,
    OMA.k _ 5 809, OMA.k _ 2 331, OMA.k _ 5 859, OMA.k _ 23 4093, OMA.k _ 2 359, OMA.k _ 2 379,
    OMA.k _ 2 383, OMA.k _ 3 587, OMA.k _ 3 593, OMA.k _ 2 419, OMA.k _ 2 443, OMA.k _ 3 677,
    OMA.k _ 3 683, OMA.k _ 2 463, OMA.k _ 11 2617, OMA.k _ 2 479, OMA.k _ 2 499, OMA.k _ 5 1279,
    OMA.k _ 2 523, OMA.k _ 23 6163, OMA.k _ 3 809, OMA.k _ 3 827, OMA.k _ 3 839, OMA.k _ 2 563,
    OMA.k _ 5 1459]
