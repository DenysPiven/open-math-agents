import OMAReductions.R_oeis_a240130_R1_H2_R1
import Mathlib

open  OMA.R_oeis_a240130_R1_H2_R1 in
theorem OMA.k (p k : ℕ) (h : (p ^ 2 + k ^ 2).Prime := by norm_num) :
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := ⟨k, h⟩


namespace OMA.Sol_oeis_a240130_R1_H2_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C501 : ∀ p : ℕ, 501 ≤ p → p ≤ 1000 → p.Prime → 
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 2, OMA.k _ 14, OMA.k _ 14, OMA.k _ 10, OMA.k _ 6, OMA.k _ 2, OMA.k _ 8,
    OMA.k _ 22, OMA.k _ 6, OMA.k _ 4, OMA.k _ 2, OMA.k _ 18, OMA.k _ 2, OMA.k _ 10, OMA.k _ 4,
    OMA.k _ 2, OMA.k _ 2, OMA.k _ 8, OMA.k _ 10, OMA.k _ 10, OMA.k _ 26, OMA.k _ 20, OMA.k _ 10,
    OMA.k _ 12, OMA.k _ 4, OMA.k _ 6, OMA.k _ 10, OMA.k _ 2, OMA.k _ 8, OMA.k _ 4, OMA.k _ 4,
    OMA.k _ 6, OMA.k _ 4, OMA.k _ 10, OMA.k _ 22, OMA.k _ 4, OMA.k _ 2, OMA.k _ 4, OMA.k _ 38,
    OMA.k _ 20, OMA.k _ 4, OMA.k _ 8, OMA.k _ 2, OMA.k _ 10, OMA.k _ 26, OMA.k _ 44, OMA.k _ 4,
    OMA.k _ 2, OMA.k _ 2, OMA.k _ 6, OMA.k _ 6, OMA.k _ 2, OMA.k _ 10, OMA.k _ 4, OMA.k _ 8,
    OMA.k _ 12, OMA.k _ 4, OMA.k _ 2, OMA.k _ 8, OMA.k _ 8, OMA.k _ 14, OMA.k _ 14, OMA.k _ 40,
    OMA.k _ 12, OMA.k _ 4, OMA.k _ 12, OMA.k _ 2, OMA.k _ 2, OMA.k _ 4, OMA.k _ 18, OMA.k _ 2,
    OMA.k _ 4, OMA.k _ 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1001 : ∀ p : ℕ, 1001 ≤ p → p ≤ 1500 → p.Prime → 
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 4, OMA.k _ 12, OMA.k _ 16, OMA.k _ 26, OMA.k _ 4, OMA.k _ 20, OMA.k _ 10,
    OMA.k _ 24, OMA.k _ 14, OMA.k _ 26, OMA.k _ 18, OMA.k _ 4, OMA.k _ 2, OMA.k _ 10, OMA.k _ 30,
    OMA.k _ 10, OMA.k _ 20, OMA.k _ 4, OMA.k _ 2, OMA.k _ 2, OMA.k _ 20, OMA.k _ 6, OMA.k _ 10,
    OMA.k _ 10, OMA.k _ 20, OMA.k _ 4, OMA.k _ 8, OMA.k _ 30, OMA.k _ 6, OMA.k _ 8, OMA.k _ 8,
    OMA.k _ 10, OMA.k _ 6, OMA.k _ 4, OMA.k _ 2, OMA.k _ 6, OMA.k _ 20, OMA.k _ 10, OMA.k _ 30,
    OMA.k _ 8, OMA.k _ 6, OMA.k _ 10, OMA.k _ 22, OMA.k _ 6, OMA.k _ 8, OMA.k _ 18, OMA.k _ 14,
    OMA.k _ 4, OMA.k _ 10, OMA.k _ 36, OMA.k _ 2, OMA.k _ 20, OMA.k _ 14, OMA.k _ 10, OMA.k _ 6,
    OMA.k _ 2, OMA.k _ 8, OMA.k _ 6, OMA.k _ 8, OMA.k _ 4, OMA.k _ 2, OMA.k _ 4, OMA.k _ 10,
    OMA.k _ 4, OMA.k _ 14, OMA.k _ 14, OMA.k _ 12, OMA.k _ 8, OMA.k _ 14, OMA.k _ 8, OMA.k _ 10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1501 : ∀ p : ℕ, 1501 ≤ p → p ≤ 2000 → p.Prime → 
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 4, OMA.k _ 2, OMA.k _ 6, OMA.k _ 2, OMA.k _ 14, OMA.k _ 20, OMA.k _ 10,
    OMA.k _ 8, OMA.k _ 26, OMA.k _ 10, OMA.k _ 10, OMA.k _ 32, OMA.k _ 4, OMA.k _ 18, OMA.k _ 4,
    OMA.k _ 2, OMA.k _ 6, OMA.k _ 4, OMA.k _ 2, OMA.k _ 2, OMA.k _ 28, OMA.k _ 20, OMA.k _ 10,
    OMA.k _ 4, OMA.k _ 58, OMA.k _ 8, OMA.k _ 40, OMA.k _ 14, OMA.k _ 6, OMA.k _ 2, OMA.k _ 8,
    OMA.k _ 16, OMA.k _ 8, OMA.k _ 2, OMA.k _ 10, OMA.k _ 10, OMA.k _ 18, OMA.k _ 10, OMA.k _ 6,
    OMA.k _ 6, OMA.k _ 4, OMA.k _ 12, OMA.k _ 26, OMA.k _ 22, OMA.k _ 6, OMA.k _ 8, OMA.k _ 16,
    OMA.k _ 20, OMA.k _ 22, OMA.k _ 6, OMA.k _ 4, OMA.k _ 6, OMA.k _ 18, OMA.k _ 22, OMA.k _ 10,
    OMA.k _ 10, OMA.k _ 6, OMA.k _ 6, OMA.k _ 10, OMA.k _ 14, OMA.k _ 2, OMA.k _ 8, OMA.k _ 8,
    OMA.k _ 4]

end OMA.Sol_oeis_a240130_R1_H2_R1_H1

open OMA.Sol_oeis_a240130_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a240130_R1_H2_R1.H1 := by
  intro p h1 h2 x0
  by_cases c501 : p ≤ 1000
  · exact C501 p (by omega) c501 x0
  by_cases c1001 : p ≤ 1500
  · exact C1001 p (by omega) c1001 x0
  exact C1501 p (by omega) h2 x0
