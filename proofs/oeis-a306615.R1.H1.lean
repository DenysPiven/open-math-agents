import OMAReductions.R_oeis_a306615_R1
import Mathlib

theorem OMA.k (n k p : ℕ)
    (h : 1 ≤ k ∧ p.Prime ∧ (n ^ k - 1) % p = 0 ∧ (2 * n - p).Prime := by
    refine ⟨by norm_num, by norm_num, by decide +kernel, by norm_num⟩) :
    ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧ p ∣ n ^ k - 1 ∧ (2 * n - p).Prime :=
  ⟨k, p, h.1, h.2.1, Nat.dvd_of_mod_eq_zero h.2.2.1, h.2.2.2⟩

theorem OMA.solution : OMA.R_oeis_a306615_R1.H1 := by
  intro n h300 h4
  interval_cases n
  exacts [OMA.k _ 1 3, OMA.k _ 2 3, OMA.k _ 1 5, OMA.k _ 1 3, OMA.k _ 2 3, OMA.k _ 2 5,
    OMA.k _ 1 3, OMA.k _ 1 5, OMA.k _ 1 11, OMA.k _ 1 3, OMA.k _ 2 5, OMA.k _ 1 7, OMA.k _ 1 3,
    OMA.k _ 2 3, OMA.k _ 1 17, OMA.k _ 6 7, OMA.k _ 2 3, OMA.k _ 1 5, OMA.k _ 1 3, OMA.k _ 2 3,
    OMA.k _ 2 5, OMA.k _ 1 3, OMA.k _ 1 5, OMA.k _ 1 13, OMA.k _ 1 3, OMA.k _ 2 5, OMA.k _ 1 29,
    OMA.k _ 1 3, OMA.k _ 2 3, OMA.k _ 4 5, OMA.k _ 2 7, OMA.k _ 1 17, OMA.k _ 1 5, OMA.k _ 1 3,
    OMA.k _ 2 3, OMA.k _ 1 19, OMA.k _ 1 13, OMA.k _ 2 3, OMA.k _ 1 41, OMA.k _ 1 3, OMA.k _ 2 5,
    OMA.k _ 1 11, OMA.k _ 1 3, OMA.k _ 1 23, OMA.k _ 2 7, OMA.k _ 3 19, OMA.k _ 2 3, OMA.k _ 1 5,
    OMA.k _ 1 3, OMA.k _ 2 3, OMA.k _ 2 5, OMA.k _ 1 3, OMA.k _ 1 5, OMA.k _ 1 7, OMA.k _ 1 3,
    OMA.k _ 1 29, OMA.k _ 1 59, OMA.k _ 3 13, OMA.k _ 10 11, OMA.k _ 3 37, OMA.k _ 3 19,
    OMA.k _ 2 3, OMA.k _ 1 5, OMA.k _ 1 3, OMA.k _ 2 23, OMA.k _ 2 7, OMA.k _ 1 3, OMA.k _ 1 5,
    OMA.k _ 1 71, OMA.k _ 2 37, OMA.k _ 10 11, OMA.k _ 1 37, OMA.k _ 1 3, OMA.k _ 2 3, OMA.k _ 1 7,
    OMA.k _ 3 7, OMA.k _ 2 3, OMA.k _ 1 5, OMA.k _ 6 7, OMA.k _ 2 3, OMA.k _ 2 5, OMA.k _ 1 3,
    OMA.k _ 1 5, OMA.k _ 1 43, OMA.k _ 1 3, OMA.k _ 1 11, OMA.k _ 2 7, OMA.k _ 1 3, OMA.k _ 2 3,
    OMA.k _ 1 23, OMA.k _ 1 31, OMA.k _ 5 101, OMA.k _ 1 19, OMA.k _ 1 3, OMA.k _ 2 3, OMA.k _ 1 7,
    OMA.k _ 1 3, OMA.k _ 1 5, OMA.k _ 1 101, OMA.k _ 2 13, OMA.k _ 4 29, OMA.k _ 1 13,
    OMA.k _ 3 19, OMA.k _ 2 3, OMA.k _ 1 107, OMA.k _ 3 7, OMA.k _ 7 29, OMA.k _ 1 11,
    OMA.k _ 4 13, OMA.k _ 2 3, OMA.k _ 2 5, OMA.k _ 1 3, OMA.k _ 1 5, OMA.k _ 4 5, OMA.k _ 1 3,
    OMA.k _ 1 59, OMA.k _ 1 7, OMA.k _ 1 3, OMA.k _ 1 11, OMA.k _ 3 7, OMA.k _ 6 7, OMA.k _ 5 11,
    OMA.k _ 3 13, OMA.k _ 1 3, OMA.k _ 4 5, OMA.k _ 3 31, OMA.k _ 1 3, OMA.k _ 1 5, OMA.k _ 2 7,
    OMA.k _ 1 3, OMA.k _ 2 5, OMA.k _ 3 7, OMA.k _ 1 3, OMA.k _ 1 17, OMA.k _ 1 137, OMA.k _ 2 7,
    OMA.k _ 2 3, OMA.k _ 1 5, OMA.k _ 1 3, OMA.k _ 2 3, OMA.k _ 1 11, OMA.k _ 6 7, OMA.k _ 1 29,
    OMA.k _ 2 37, OMA.k _ 1 3, OMA.k _ 2 5, OMA.k _ 1 149, OMA.k _ 2 19, OMA.k _ 5 11,
    OMA.k _ 6 13, OMA.k _ 2 31, OMA.k _ 2 3, OMA.k _ 1 5, OMA.k _ 1 3, OMA.k _ 2 3, OMA.k _ 1 79,
    OMA.k _ 1 3, OMA.k _ 1 5, OMA.k _ 1 7, OMA.k _ 3 19, OMA.k _ 2 11, OMA.k _ 3 13,
    OMA.k _ 16 193, OMA.k _ 1 83, OMA.k _ 4 5, OMA.k _ 1 7, OMA.k _ 2 3, OMA.k _ 1 5, OMA.k _ 3 7,
    OMA.k _ 2 29, OMA.k _ 3 37, OMA.k _ 1 3, OMA.k _ 1 5, OMA.k _ 3 7, OMA.k _ 1 3, OMA.k _ 1 89,
    OMA.k _ 1 179, OMA.k _ 1 3, OMA.k _ 4 5, OMA.k _ 1 7, OMA.k _ 1 61, OMA.k _ 1 23, OMA.k _ 1 5,
    OMA.k _ 5 271, OMA.k _ 1 17, OMA.k _ 1 47, OMA.k _ 1 7, OMA.k _ 2 3, OMA.k _ 1 191,
    OMA.k _ 1 3, OMA.k _ 2 5, OMA.k _ 1 97, OMA.k _ 1 3, OMA.k _ 2 11, OMA.k _ 1 197, OMA.k _ 9 19,
    OMA.k _ 2 3, OMA.k _ 1 5, OMA.k _ 1 3, OMA.k _ 2 17, OMA.k _ 1 7, OMA.k _ 2 103, OMA.k _ 2 3,
    OMA.k _ 1 103, OMA.k _ 2 19, OMA.k _ 14 29, OMA.k _ 1 11, OMA.k _ 1 3, OMA.k _ 2 3,
    OMA.k _ 1 53, OMA.k _ 3 7, OMA.k _ 4 29, OMA.k _ 1 43, OMA.k _ 1 3, OMA.k _ 2 3, OMA.k _ 2 5,
    OMA.k _ 1 73, OMA.k _ 1 11, OMA.k _ 1 13, OMA.k _ 1 3, OMA.k _ 2 5, OMA.k _ 1 7, OMA.k _ 1 3,
    OMA.k _ 4 5, OMA.k _ 1 227, OMA.k _ 1 19, OMA.k _ 2 3, OMA.k _ 1 5, OMA.k _ 1 3, OMA.k _ 2 3,
    OMA.k _ 2 5, OMA.k _ 1 3, OMA.k _ 1 5, OMA.k _ 2 7, OMA.k _ 1 79, OMA.k _ 1 17, OMA.k _ 1 239,
    OMA.k _ 1 3, OMA.k _ 4 5, OMA.k _ 6 7, OMA.k _ 10 31, OMA.k _ 2 3, OMA.k _ 1 5, OMA.k _ 1 3,
    OMA.k _ 4 5, OMA.k _ 1 31, OMA.k _ 3 13, OMA.k _ 2 3, OMA.k _ 3 103, OMA.k _ 1 3, OMA.k _ 2 5,
    OMA.k _ 1 127, OMA.k _ 1 3, OMA.k _ 4 5, OMA.k _ 2 7, OMA.k _ 6 19, OMA.k _ 2 29, OMA.k _ 1 13,
    OMA.k _ 1 3, OMA.k _ 2 3, OMA.k _ 2 5, OMA.k _ 2 7, OMA.k _ 1 53, OMA.k _ 2 67, OMA.k _ 4 13,
    OMA.k _ 11 89, OMA.k _ 1 269, OMA.k _ 9 19, OMA.k _ 2 3, OMA.k _ 2 137, OMA.k _ 1 7,
    OMA.k _ 2 3, OMA.k _ 1 5, OMA.k _ 3 7, OMA.k _ 13 53, OMA.k _ 1 139, OMA.k _ 1 3, OMA.k _ 1 5,
    OMA.k _ 1 281, OMA.k _ 1 3, OMA.k _ 2 5, OMA.k _ 1 71, OMA.k _ 1 3, OMA.k _ 1 11, OMA.k _ 1 7,
    OMA.k _ 3 7, OMA.k _ 1 17, OMA.k _ 1 5, OMA.k _ 1 97, OMA.k _ 4 17, OMA.k _ 4 109, OMA.k _ 1 3,
    OMA.k _ 1 5, OMA.k _ 1 37, OMA.k _ 1 3, OMA.k _ 1 149, OMA.k _ 1 13]
