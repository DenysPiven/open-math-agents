import OMAReductions.R_oeis_a077028_R1_H2_R1

-- Step oeis-a077028.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a077028.R1.H2.R1
-- Credit: @gwr0-0
-- H1 := ∀ n : ℕ, n ≠ 0 → n ≠ 1 → n ≠ 6 → n ≠ 30 → n ≠ 54 → 999 < n → n ≤ 1499 →
--         ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1)
-- Certificate: one witness k per n in [1000,1499], in increasing order, so that a kernel
-- computation (norm_num) checks k ≤ n and the primality of k*(n-k)+1 (all primes ≤ 79 561).

open OMA.R_oeis_a077028_R1 OMA.R_oeis_a077028_R1_H2_R1 in
theorem OMA.k (n k : ℕ) (h : k ≤ n ∧ Nat.Prime (k * (n - k) + 1) := by refine ⟨?_, ?_⟩ <;> norm_num) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1) := ⟨k, h⟩

theorem OMA.solution : OMA.R_oeis_a077028_R1_H2_R1.H1 := by
  intro n h0 h1 h6 h30 h54 hn1 hn2
  interval_cases n
  exacts [OMA.k _ 2, OMA.k _ 2, OMA.k _ 18, OMA.k _ 2, OMA.k _ 4, OMA.k _ 15, OMA.k _ 22,
    OMA.k _ 2, OMA.k _ 12, OMA.k _ 1, OMA.k _ 2, OMA.k _ 24, OMA.k _ 6, OMA.k _ 1, OMA.k _ 18,
    OMA.k _ 2, OMA.k _ 2, OMA.k _ 6, OMA.k _ 4, OMA.k _ 1, OMA.k _ 12, OMA.k _ 1, OMA.k _ 4,
    OMA.k _ 3, OMA.k _ 10, OMA.k _ 3, OMA.k _ 6, OMA.k _ 4, OMA.k _ 2, OMA.k _ 3, OMA.k _ 18,
    OMA.k _ 1, OMA.k _ 12, OMA.k _ 1, OMA.k _ 8, OMA.k _ 12, OMA.k _ 2, OMA.k _ 4, OMA.k _ 24,
    OMA.k _ 1, OMA.k _ 10, OMA.k _ 6, OMA.k _ 2, OMA.k _ 2, OMA.k _ 6, OMA.k _ 2, OMA.k _ 2,
    OMA.k _ 6, OMA.k _ 4, OMA.k _ 1, OMA.k _ 12, OMA.k _ 1, OMA.k _ 6, OMA.k _ 9, OMA.k _ 4,
    OMA.k _ 8, OMA.k _ 6, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 10, OMA.k _ 1, OMA.k _ 6,
    OMA.k _ 1, OMA.k _ 4, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 6, OMA.k _ 1, OMA.k _ 2,
    OMA.k _ 21, OMA.k _ 2, OMA.k _ 2, OMA.k _ 18, OMA.k _ 3, OMA.k _ 4, OMA.k _ 6, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 42, OMA.k _ 5, OMA.k _ 2, OMA.k _ 12, OMA.k _ 6, OMA.k _ 7, OMA.k _ 6,
    OMA.k _ 1, OMA.k _ 4, OMA.k _ 3, OMA.k _ 20, OMA.k _ 1, OMA.k _ 18, OMA.k _ 1, OMA.k _ 6,
    OMA.k _ 18, OMA.k _ 10, OMA.k _ 1, OMA.k _ 6, OMA.k _ 5, OMA.k _ 8, OMA.k _ 6, OMA.k _ 6,
    OMA.k _ 1, OMA.k _ 36, OMA.k _ 2, OMA.k _ 4, OMA.k _ 3, OMA.k _ 2, OMA.k _ 1, OMA.k _ 12,
    OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 4, OMA.k _ 7, OMA.k _ 6, OMA.k _ 1, OMA.k _ 4,
    OMA.k _ 6, OMA.k _ 2, OMA.k _ 2, OMA.k _ 36, OMA.k _ 1, OMA.k _ 4, OMA.k _ 15, OMA.k _ 10,
    OMA.k _ 2, OMA.k _ 6, OMA.k _ 1, OMA.k _ 12, OMA.k _ 9, OMA.k _ 4, OMA.k _ 3, OMA.k _ 18,
    OMA.k _ 2, OMA.k _ 2, OMA.k _ 15, OMA.k _ 2, OMA.k _ 8, OMA.k _ 12, OMA.k _ 4, OMA.k _ 2,
    OMA.k _ 6, OMA.k _ 4, OMA.k _ 2, OMA.k _ 6, OMA.k _ 3, OMA.k _ 2, OMA.k _ 15, OMA.k _ 2,
    OMA.k _ 1, OMA.k _ 12, OMA.k _ 1, OMA.k _ 30, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 18,
    OMA.k _ 3, OMA.k _ 22, OMA.k _ 9, OMA.k _ 14, OMA.k _ 1, OMA.k _ 6, OMA.k _ 5, OMA.k _ 4,
    OMA.k _ 6, OMA.k _ 2, OMA.k _ 3, OMA.k _ 48, OMA.k _ 1, OMA.k _ 2, OMA.k _ 3, OMA.k _ 18,
    OMA.k _ 2, OMA.k _ 30, OMA.k _ 2, OMA.k _ 10, OMA.k _ 3, OMA.k _ 2, OMA.k _ 1, OMA.k _ 6,
    OMA.k _ 3, OMA.k _ 4, OMA.k _ 3, OMA.k _ 4, OMA.k _ 1, OMA.k _ 18, OMA.k _ 3, OMA.k _ 2,
    OMA.k _ 9, OMA.k _ 2, OMA.k _ 1, OMA.k _ 6, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2,
    OMA.k _ 6, OMA.k _ 18, OMA.k _ 1, OMA.k _ 4, OMA.k _ 12, OMA.k _ 4, OMA.k _ 3, OMA.k _ 30,
    OMA.k _ 2, OMA.k _ 4, OMA.k _ 6, OMA.k _ 2, OMA.k _ 7, OMA.k _ 6, OMA.k _ 1, OMA.k _ 8,
    OMA.k _ 3, OMA.k _ 12, OMA.k _ 1, OMA.k _ 18, OMA.k _ 4, OMA.k _ 2, OMA.k _ 9, OMA.k _ 2,
    OMA.k _ 1, OMA.k _ 6, OMA.k _ 2, OMA.k _ 4, OMA.k _ 3, OMA.k _ 6, OMA.k _ 1, OMA.k _ 18,
    OMA.k _ 1, OMA.k _ 14, OMA.k _ 3, OMA.k _ 6, OMA.k _ 2, OMA.k _ 36, OMA.k _ 1, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 2, OMA.k _ 6, OMA.k _ 6, OMA.k _ 4, OMA.k _ 20, OMA.k _ 3, OMA.k _ 4,
    OMA.k _ 3, OMA.k _ 30, OMA.k _ 1, OMA.k _ 10, OMA.k _ 12, OMA.k _ 4, OMA.k _ 2, OMA.k _ 6,
    OMA.k _ 7, OMA.k _ 4, OMA.k _ 6, OMA.k _ 14, OMA.k _ 1, OMA.k _ 30, OMA.k _ 7, OMA.k _ 2,
    OMA.k _ 9, OMA.k _ 6, OMA.k _ 5, OMA.k _ 6, OMA.k _ 2, OMA.k _ 6, OMA.k _ 21, OMA.k _ 10,
    OMA.k _ 2, OMA.k _ 12, OMA.k _ 2, OMA.k _ 4, OMA.k _ 42, OMA.k _ 2, OMA.k _ 1, OMA.k _ 12,
    OMA.k _ 1, OMA.k _ 2, OMA.k _ 24, OMA.k _ 4, OMA.k _ 1, OMA.k _ 6, OMA.k _ 3, OMA.k _ 6,
    OMA.k _ 3, OMA.k _ 10, OMA.k _ 1, OMA.k _ 48, OMA.k _ 1, OMA.k _ 4, OMA.k _ 6, OMA.k _ 8,
    OMA.k _ 3, OMA.k _ 6, OMA.k _ 1, OMA.k _ 2, OMA.k _ 3, OMA.k _ 8, OMA.k _ 1, OMA.k _ 60,
    OMA.k _ 1, OMA.k _ 6, OMA.k _ 3, OMA.k _ 2, OMA.k _ 1, OMA.k _ 24, OMA.k _ 3, OMA.k _ 2,
    OMA.k _ 9, OMA.k _ 2, OMA.k _ 3, OMA.k _ 54, OMA.k _ 5, OMA.k _ 12, OMA.k _ 3, OMA.k _ 2,
    OMA.k _ 1, OMA.k _ 48, OMA.k _ 1, OMA.k _ 4, OMA.k _ 9, OMA.k _ 4, OMA.k _ 2, OMA.k _ 24,
    OMA.k _ 1, OMA.k _ 4, OMA.k _ 18, OMA.k _ 2, OMA.k _ 2, OMA.k _ 24, OMA.k _ 2, OMA.k _ 10,
    OMA.k _ 12, OMA.k _ 12, OMA.k _ 2, OMA.k _ 6, OMA.k _ 9, OMA.k _ 2, OMA.k _ 6, OMA.k _ 6,
    OMA.k _ 2, OMA.k _ 18, OMA.k _ 2, OMA.k _ 2, OMA.k _ 9, OMA.k _ 2, OMA.k _ 4, OMA.k _ 12,
    OMA.k _ 2, OMA.k _ 4, OMA.k _ 3, OMA.k _ 6, OMA.k _ 2, OMA.k _ 6, OMA.k _ 2, OMA.k _ 2,
    OMA.k _ 15, OMA.k _ 20, OMA.k _ 1, OMA.k _ 36, OMA.k _ 4, OMA.k _ 4, OMA.k _ 18, OMA.k _ 2,
    OMA.k _ 1, OMA.k _ 12, OMA.k _ 3, OMA.k _ 18, OMA.k _ 6, OMA.k _ 2, OMA.k _ 1, OMA.k _ 6,
    OMA.k _ 8, OMA.k _ 2, OMA.k _ 12, OMA.k _ 2, OMA.k _ 3, OMA.k _ 12, OMA.k _ 1, OMA.k _ 8,
    OMA.k _ 6, OMA.k _ 4, OMA.k _ 2, OMA.k _ 60, OMA.k _ 3, OMA.k _ 6, OMA.k _ 3, OMA.k _ 2,
    OMA.k _ 6, OMA.k _ 6, OMA.k _ 4, OMA.k _ 6, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 6,
    OMA.k _ 1, OMA.k _ 2, OMA.k _ 24, OMA.k _ 2, OMA.k _ 2, OMA.k _ 6, OMA.k _ 5, OMA.k _ 12,
    OMA.k _ 9, OMA.k _ 16, OMA.k _ 1, OMA.k _ 18, OMA.k _ 2, OMA.k _ 26, OMA.k _ 3, OMA.k _ 4,
    OMA.k _ 7, OMA.k _ 6, OMA.k _ 3, OMA.k _ 2, OMA.k _ 15, OMA.k _ 2, OMA.k _ 4, OMA.k _ 12,
    OMA.k _ 1, OMA.k _ 8, OMA.k _ 27, OMA.k _ 4, OMA.k _ 1, OMA.k _ 12, OMA.k _ 1, OMA.k _ 2,
    OMA.k _ 9, OMA.k _ 2, OMA.k _ 1, OMA.k _ 36, OMA.k _ 3, OMA.k _ 6, OMA.k _ 9, OMA.k _ 4,
    OMA.k _ 1, OMA.k _ 12, OMA.k _ 2, OMA.k _ 10, OMA.k _ 6, OMA.k _ 6, OMA.k _ 2, OMA.k _ 6,
    OMA.k _ 1, OMA.k _ 18, OMA.k _ 3, OMA.k _ 2, OMA.k _ 1, OMA.k _ 6, OMA.k _ 1, OMA.k _ 4,
    OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 6, OMA.k _ 1, OMA.k _ 2, OMA.k _ 6, OMA.k _ 6,
    OMA.k _ 7, OMA.k _ 18, OMA.k _ 2, OMA.k _ 4, OMA.k _ 18, OMA.k _ 4, OMA.k _ 4, OMA.k _ 12,
    OMA.k _ 1, OMA.k _ 10, OMA.k _ 6, OMA.k _ 4, OMA.k _ 5, OMA.k _ 6, OMA.k _ 3, OMA.k _ 2,
    OMA.k _ 6, OMA.k _ 2, OMA.k _ 1, OMA.k _ 36, OMA.k _ 1, OMA.k _ 10, OMA.k _ 3, OMA.k _ 2,
    OMA.k _ 1, OMA.k _ 6, OMA.k _ 1, OMA.k _ 12, OMA.k _ 9, OMA.k _ 4, OMA.k _ 1, OMA.k _ 6,
    OMA.k _ 5, OMA.k _ 6, OMA.k _ 3, OMA.k _ 18, OMA.k _ 1]
