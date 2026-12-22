import OMAReductions.R_oeis_a240130_R1_H2_R1
import Mathlib

open  OMA.R_oeis_a240130_R1_H2_R1 in
theorem OMA.k (p k : ℕ) (h : (p ^ 2 + k ^ 2).Prime := by norm_num) :
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := ⟨k, h⟩


namespace OMA.Sol_oeis_a240130_R1_H2_R1_H2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2001 : ∀ p : ℕ, 2001 ≤ p → p ≤ 2500 → p.Prime → 
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 2, OMA.k _ 24, OMA.k _ 8, OMA.k _ 12, OMA.k _ 4, OMA.k _ 14, OMA.k _ 10,
    OMA.k _ 18, OMA.k _ 24, OMA.k _ 10, OMA.k _ 20, OMA.k _ 2, OMA.k _ 10, OMA.k _ 20, OMA.k _ 6,
    OMA.k _ 18, OMA.k _ 4, OMA.k _ 20, OMA.k _ 10, OMA.k _ 14, OMA.k _ 2, OMA.k _ 8, OMA.k _ 34,
    OMA.k _ 6, OMA.k _ 8, OMA.k _ 10, OMA.k _ 10, OMA.k _ 40, OMA.k _ 20, OMA.k _ 4, OMA.k _ 12,
    OMA.k _ 14, OMA.k _ 18, OMA.k _ 14, OMA.k _ 12, OMA.k _ 10, OMA.k _ 12, OMA.k _ 10, OMA.k _ 30,
    OMA.k _ 10, OMA.k _ 20, OMA.k _ 2, OMA.k _ 14, OMA.k _ 4, OMA.k _ 12, OMA.k _ 6, OMA.k _ 28,
    OMA.k _ 44, OMA.k _ 2, OMA.k _ 20, OMA.k _ 10, OMA.k _ 6, OMA.k _ 10, OMA.k _ 6, OMA.k _ 6,
    OMA.k _ 10, OMA.k _ 8, OMA.k _ 8, OMA.k _ 20, OMA.k _ 8, OMA.k _ 4, OMA.k _ 10, OMA.k _ 12,
    OMA.k _ 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2501 : ∀ p : ℕ, 2501 ≤ p → p ≤ 3000 → p.Prime → 
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 10, OMA.k _ 4, OMA.k _ 30, OMA.k _ 16, OMA.k _ 2, OMA.k _ 26, OMA.k _ 10,
    OMA.k _ 8, OMA.k _ 6, OMA.k _ 24, OMA.k _ 38, OMA.k _ 4, OMA.k _ 10, OMA.k _ 6, OMA.k _ 2,
    OMA.k _ 10, OMA.k _ 30, OMA.k _ 10, OMA.k _ 8, OMA.k _ 10, OMA.k _ 20, OMA.k _ 8, OMA.k _ 2,
    OMA.k _ 26, OMA.k _ 2, OMA.k _ 4, OMA.k _ 10, OMA.k _ 10, OMA.k _ 10, OMA.k _ 24, OMA.k _ 10,
    OMA.k _ 26, OMA.k _ 14, OMA.k _ 34, OMA.k _ 8, OMA.k _ 20, OMA.k _ 2, OMA.k _ 6, OMA.k _ 30,
    OMA.k _ 20, OMA.k _ 10, OMA.k _ 10, OMA.k _ 4, OMA.k _ 2, OMA.k _ 12, OMA.k _ 2, OMA.k _ 4,
    OMA.k _ 8, OMA.k _ 10, OMA.k _ 16, OMA.k _ 2, OMA.k _ 12, OMA.k _ 2, OMA.k _ 14, OMA.k _ 2,
    OMA.k _ 18, OMA.k _ 10, OMA.k _ 18, OMA.k _ 2, OMA.k _ 10, OMA.k _ 26, OMA.k _ 6, OMA.k _ 4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3001 : ∀ p : ℕ, 3001 ≤ p → p ≤ 3500 → p.Prime → 
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 14, OMA.k _ 30, OMA.k _ 4, OMA.k _ 2, OMA.k _ 2, OMA.k _ 14, OMA.k _ 6,
    OMA.k _ 6, OMA.k _ 20, OMA.k _ 4, OMA.k _ 12, OMA.k _ 4, OMA.k _ 24, OMA.k _ 4, OMA.k _ 10,
    OMA.k _ 8, OMA.k _ 2, OMA.k _ 10, OMA.k _ 14, OMA.k _ 24, OMA.k _ 8, OMA.k _ 10, OMA.k _ 8,
    OMA.k _ 30, OMA.k _ 8, OMA.k _ 6, OMA.k _ 10, OMA.k _ 20, OMA.k _ 22, OMA.k _ 12, OMA.k _ 4,
    OMA.k _ 20, OMA.k _ 10, OMA.k _ 4, OMA.k _ 20, OMA.k _ 12, OMA.k _ 4, OMA.k _ 8, OMA.k _ 4,
    OMA.k _ 16, OMA.k _ 2, OMA.k _ 10, OMA.k _ 20, OMA.k _ 10, OMA.k _ 16, OMA.k _ 10, OMA.k _ 14,
    OMA.k _ 44, OMA.k _ 2, OMA.k _ 12, OMA.k _ 2, OMA.k _ 50, OMA.k _ 2, OMA.k _ 10, OMA.k _ 2,
    OMA.k _ 22, OMA.k _ 6, OMA.k _ 6, OMA.k _ 14]

end OMA.Sol_oeis_a240130_R1_H2_R1_H2

open OMA.Sol_oeis_a240130_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a240130_R1_H2_R1.H2 := by
  intro p h1 h2 x0
  by_cases c2001 : p ≤ 2500
  · exact C2001 p (by omega) c2001 x0
  by_cases c2501 : p ≤ 3000
  · exact C2501 p (by omega) c2501 x0
  exact C3001 p (by omega) h2 x0
