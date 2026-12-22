import OMAReductions.R_oeis_a240130_R1_H2_R1
import Mathlib

open  OMA.R_oeis_a240130_R1_H2_R1 in
theorem OMA.k (p k : ℕ) (h : (p ^ 2 + k ^ 2).Prime := by norm_num) :
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := ⟨k, h⟩


namespace OMA.Sol_oeis_a240130_R1_H2_R1_H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3501 : ∀ p : ℕ, 3501 ≤ p → p ≤ 4000 → p.Prime → 
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 6, OMA.k _ 18, OMA.k _ 10, OMA.k _ 26, OMA.k _ 30, OMA.k _ 10, OMA.k _ 24,
    OMA.k _ 22, OMA.k _ 2, OMA.k _ 6, OMA.k _ 50, OMA.k _ 14, OMA.k _ 2, OMA.k _ 2, OMA.k _ 20,
    OMA.k _ 20, OMA.k _ 8, OMA.k _ 48, OMA.k _ 4, OMA.k _ 20, OMA.k _ 10, OMA.k _ 10, OMA.k _ 6,
    OMA.k _ 8, OMA.k _ 2, OMA.k _ 10, OMA.k _ 58, OMA.k _ 36, OMA.k _ 4, OMA.k _ 6, OMA.k _ 10,
    OMA.k _ 2, OMA.k _ 16, OMA.k _ 26, OMA.k _ 8, OMA.k _ 4, OMA.k _ 24, OMA.k _ 18, OMA.k _ 2,
    OMA.k _ 2, OMA.k _ 6, OMA.k _ 10, OMA.k _ 40, OMA.k _ 12, OMA.k _ 16, OMA.k _ 2, OMA.k _ 2,
    OMA.k _ 22, OMA.k _ 6, OMA.k _ 20, OMA.k _ 8, OMA.k _ 6, OMA.k _ 2, OMA.k _ 14, OMA.k _ 8,
    OMA.k _ 20, OMA.k _ 6, OMA.k _ 18, OMA.k _ 10, OMA.k _ 12, OMA.k _ 30]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4001 : ∀ p : ℕ, 4001 ≤ p → p ≤ 4500 → p.Prime → 
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 6, OMA.k _ 22, OMA.k _ 10, OMA.k _ 10, OMA.k _ 20, OMA.k _ 24, OMA.k _ 12,
    OMA.k _ 10, OMA.k _ 16, OMA.k _ 20, OMA.k _ 8, OMA.k _ 6, OMA.k _ 4, OMA.k _ 2, OMA.k _ 24,
    OMA.k _ 4, OMA.k _ 10, OMA.k _ 10, OMA.k _ 2, OMA.k _ 4, OMA.k _ 2, OMA.k _ 8, OMA.k _ 4,
    OMA.k _ 22, OMA.k _ 14, OMA.k _ 6, OMA.k _ 18, OMA.k _ 10, OMA.k _ 4, OMA.k _ 20, OMA.k _ 6,
    OMA.k _ 18, OMA.k _ 20, OMA.k _ 6, OMA.k _ 4, OMA.k _ 10, OMA.k _ 22, OMA.k _ 2, OMA.k _ 4,
    OMA.k _ 32, OMA.k _ 18, OMA.k _ 10, OMA.k _ 4, OMA.k _ 20, OMA.k _ 8, OMA.k _ 8, OMA.k _ 2,
    OMA.k _ 6, OMA.k _ 12, OMA.k _ 6, OMA.k _ 6, OMA.k _ 20, OMA.k _ 20, OMA.k _ 10, OMA.k _ 4,
    OMA.k _ 18, OMA.k _ 30, OMA.k _ 4, OMA.k _ 2, OMA.k _ 8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4501 : ∀ p : ℕ, 4501 ≤ p → p ≤ 5000 → p.Prime → 
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 50, OMA.k _ 12, OMA.k _ 2, OMA.k _ 24, OMA.k _ 2, OMA.k _ 8, OMA.k _ 14,
    OMA.k _ 6, OMA.k _ 8, OMA.k _ 2, OMA.k _ 6, OMA.k _ 10, OMA.k _ 12, OMA.k _ 16, OMA.k _ 10,
    OMA.k _ 20, OMA.k _ 2, OMA.k _ 6, OMA.k _ 4, OMA.k _ 10, OMA.k _ 18, OMA.k _ 12, OMA.k _ 6,
    OMA.k _ 24, OMA.k _ 8, OMA.k _ 4, OMA.k _ 28, OMA.k _ 10, OMA.k _ 12, OMA.k _ 6, OMA.k _ 16,
    OMA.k _ 2, OMA.k _ 18, OMA.k _ 6, OMA.k _ 2, OMA.k _ 30, OMA.k _ 4, OMA.k _ 10, OMA.k _ 2,
    OMA.k _ 6, OMA.k _ 6, OMA.k _ 14, OMA.k _ 22, OMA.k _ 16, OMA.k _ 8, OMA.k _ 6, OMA.k _ 6,
    OMA.k _ 10, OMA.k _ 8, OMA.k _ 8, OMA.k _ 8, OMA.k _ 26, OMA.k _ 2, OMA.k _ 2, OMA.k _ 26,
    OMA.k _ 8, OMA.k _ 8, OMA.k _ 22, OMA.k _ 6]

end OMA.Sol_oeis_a240130_R1_H2_R1_H3

open OMA.Sol_oeis_a240130_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a240130_R1_H2_R1.H3 := by
  intro p h1 h2 x0
  by_cases c3501 : p ≤ 4000
  · exact C3501 p (by omega) c3501 x0
  by_cases c4001 : p ≤ 4500
  · exact C4001 p (by omega) c4001 x0
  exact C4501 p (by omega) h2 x0
