import OMAReductions.R_oeis_a287877_R1

-- Credit: @manolosake

open OMA.S_oeis_a287877

theorem OMA.k (n k : ℕ) (h : f^[k + 1] n ≤ 9 := by decide +kernel) : ∃ k : ℕ, f^[k + 1] n ≤ 9 :=
  ⟨k, h⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a287877_R1.H1 := by
  intro n hn
  interval_cases n
  exacts [OMA.k _ 0, OMA.k _ 0, OMA.k _ 0, OMA.k _ 0, OMA.k _ 0, OMA.k _ 0, OMA.k _ 0, OMA.k _ 0,
    OMA.k _ 0, OMA.k _ 0, OMA.k _ 0, OMA.k _ 0, OMA.k _ 0, OMA.k _ 0, OMA.k _ 0, OMA.k _ 0,
    OMA.k _ 0, OMA.k _ 0, OMA.k _ 0, OMA.k _ 0, OMA.k _ 0, OMA.k _ 0, OMA.k _ 0, OMA.k _ 0,
    OMA.k _ 1, OMA.k _ 1, OMA.k _ 4, OMA.k _ 1, OMA.k _ 2, OMA.k _ 2, OMA.k _ 0, OMA.k _ 0,
    OMA.k _ 0, OMA.k _ 2, OMA.k _ 1, OMA.k _ 4, OMA.k _ 4, OMA.k _ 4, OMA.k _ 3, OMA.k _ 8,
    OMA.k _ 0, OMA.k _ 0, OMA.k _ 1, OMA.k _ 4, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 2, OMA.k _ 4, OMA.k _ 0, OMA.k _ 0, OMA.k _ 2, OMA.k _ 1, OMA.k _ 2, OMA.k _ 4,
    OMA.k _ 2, OMA.k _ 2, OMA.k _ 1, OMA.k _ 3, OMA.k _ 0, OMA.k _ 0, OMA.k _ 5, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 7, OMA.k _ 1, OMA.k _ 0, OMA.k _ 0,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 1, OMA.k _ 1, OMA.k _ 2, OMA.k _ 4, OMA.k _ 2, OMA.k _ 1,
    OMA.k _ 0, OMA.k _ 0, OMA.k _ 4, OMA.k _ 2, OMA.k _ 3, OMA.k _ 3, OMA.k _ 4, OMA.k _ 3,
    OMA.k _ 2, OMA.k _ 6, OMA.k _ 0, OMA.k _ 0, OMA.k _ 1, OMA.k _ 4, OMA.k _ 3, OMA.k _ 1,
    OMA.k _ 2, OMA.k _ 2, OMA.k _ 1, OMA.k _ 3]
