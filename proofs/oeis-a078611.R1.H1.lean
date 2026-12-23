import OMAReductions.R_oeis_a078611_R1

-- Step oeis-a078611.R1.H1: hypothesis H1 of reduction oeis-a078611.R1
-- Credit: @mkahugu
-- H1 := ∀ p : ℕ, p.Prime → 3 < p → p ≤ 500 → ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime
-- Proof: case split on p; non-primes are refuted by norm_num, each prime gets an explicit witness k.

open  OMA.R_oeis_a078611_R1 in
theorem kk_ (p k : ℕ) (h : 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by norm_num) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := ⟨k, h⟩
theorem OMA.solution : OMA.R_oeis_a078611_R1.H1 := by
  intro p hp h3 h500
  interval_cases p <;> first | (norm_num at hp; done) | skip
  exacts [kk_ _ 2, kk_ _ 4, kk_ _ 6, kk_ _ 6, kk_ _ 6, kk_ _ 12, kk_ _ 6, kk_ _ 12, kk_ _ 12,
    kk_ _ 6, kk_ _ 12, kk_ _ 24, kk_ _ 6, kk_ _ 6, kk_ _ 12, kk_ _ 18, kk_ _ 6, kk_ _ 12, kk_ _ 6,
    kk_ _ 18, kk_ _ 24, kk_ _ 18, kk_ _ 30, kk_ _ 12, kk_ _ 6, kk_ _ 6, kk_ _ 30, kk_ _ 24,
    kk_ _ 24, kk_ _ 18, kk_ _ 30, kk_ _ 12, kk_ _ 18, kk_ _ 12, kk_ _ 6, kk_ _ 36, kk_ _ 30,
    kk_ _ 6, kk_ _ 12, kk_ _ 18, kk_ _ 42, kk_ _ 30, kk_ _ 30, kk_ _ 42, kk_ _ 12, kk_ _ 60,
    kk_ _ 30, kk_ _ 48, kk_ _ 6, kk_ _ 12, kk_ _ 30, kk_ _ 12, kk_ _ 6, kk_ _ 6, kk_ _ 12,
    kk_ _ 42, kk_ _ 6, kk_ _ 12, kk_ _ 54, kk_ _ 24, kk_ _ 24, kk_ _ 42, kk_ _ 36, kk_ _ 36,
    kk_ _ 18, kk_ _ 30, kk_ _ 36, kk_ _ 18, kk_ _ 6, kk_ _ 42, kk_ _ 30, kk_ _ 6, kk_ _ 30,
    kk_ _ 36, kk_ _ 30, kk_ _ 24, kk_ _ 18, kk_ _ 12, kk_ _ 30, kk_ _ 12, kk_ _ 12, kk_ _ 24,
    kk_ _ 18, kk_ _ 24, kk_ _ 18, kk_ _ 84, kk_ _ 18, kk_ _ 24, kk_ _ 24, kk_ _ 12, kk_ _ 54,
    kk_ _ 12, kk_ _ 42]
