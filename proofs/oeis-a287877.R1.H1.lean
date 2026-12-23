import OMAReductions.R_oeis_a287877_R1

-- Credit: @manolosake
-- Each witness gives the number of additional applications after the first.
-- The kernel evaluates the actual decimal powertrain on every orbit.

open OMA.S_oeis_a287877

open OMA.S_oeis_a287877 OMA.R_oeis_a287877_R1 in
theorem kk_ (n k : ℕ) (h : f^[k + 1] n ≤ 9 := by decide +kernel) :
    ∃ k : ℕ, f^[k + 1] n ≤ 9 := ⟨k, h⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a287877_R1.H1 := by
  intro n hn
  interval_cases n
  exacts [kk_ _ 0, kk_ _ 0, kk_ _ 0, kk_ _ 0, kk_ _ 0, kk_ _ 0, kk_ _ 0, kk_ _ 0, kk_ _ 0, kk_ _ 0,
    kk_ _ 0, kk_ _ 0, kk_ _ 0, kk_ _ 0, kk_ _ 0, kk_ _ 0, kk_ _ 0, kk_ _ 0, kk_ _ 0, kk_ _ 0,
    kk_ _ 0, kk_ _ 0, kk_ _ 0, kk_ _ 0, kk_ _ 1, kk_ _ 1, kk_ _ 4, kk_ _ 1, kk_ _ 2, kk_ _ 2,
    kk_ _ 0, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 1, kk_ _ 4, kk_ _ 4, kk_ _ 4, kk_ _ 3, kk_ _ 8,
    kk_ _ 0, kk_ _ 0, kk_ _ 1, kk_ _ 4, kk_ _ 2, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 2, kk_ _ 4,
    kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 4, kk_ _ 2, kk_ _ 2, kk_ _ 1, kk_ _ 3,
    kk_ _ 0, kk_ _ 0, kk_ _ 5, kk_ _ 2, kk_ _ 3, kk_ _ 3, kk_ _ 2, kk_ _ 2, kk_ _ 7, kk_ _ 1,
    kk_ _ 0, kk_ _ 0, kk_ _ 5, kk_ _ 5, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 4, kk_ _ 2, kk_ _ 1,
    kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 2, kk_ _ 3, kk_ _ 3, kk_ _ 4, kk_ _ 3, kk_ _ 2, kk_ _ 6,
    kk_ _ 0, kk_ _ 0, kk_ _ 1, kk_ _ 4, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 2, kk_ _ 1, kk_ _ 3]
