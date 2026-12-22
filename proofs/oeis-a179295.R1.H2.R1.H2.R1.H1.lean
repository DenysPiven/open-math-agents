import OMAReductions.R_oeis_a179295_R1_H2_R1_H2_R1
import Mathlib

open  OMA.R_oeis_a179295_R1_H2_R1_H2_R1 in
theorem OMA.k (p q : ℕ) (h : q.Prime ∧ (p + q + 1).Prime := by refine ⟨by norm_num, by norm_num⟩) :
    ∃ q : ℕ, q.Prime ∧ (p + q + 1).Prime := ⟨q, h⟩


namespace OMA.Sol_oeis_a179295_R1_H2_R1_H2_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C551 : ∀ p : ℕ, 551 ≤ p → p ≤ 1050 → p.Prime → 
    ∃ q : ℕ, q.Prime ∧ (p + q + 1).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 5, OMA.k _ 23, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 3, OMA.k _ 13, OMA.k _ 11, OMA.k _ 11, OMA.k _ 5, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 13, OMA.k _ 11, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 17,
    OMA.k _ 7, OMA.k _ 17, OMA.k _ 7, OMA.k _ 5, OMA.k _ 5, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 3, OMA.k _ 13, OMA.k _ 23, OMA.k _ 11, OMA.k _ 11, OMA.k _ 11,
    OMA.k _ 5, OMA.k _ 3, OMA.k _ 11, OMA.k _ 23, OMA.k _ 13, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3,
    OMA.k _ 13, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 19, OMA.k _ 3, OMA.k _ 7, OMA.k _ 17,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 13, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 11, OMA.k _ 3, OMA.k _ 5, OMA.k _ 11, OMA.k _ 11, OMA.k _ 7,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1051 : ∀ p : ℕ, 1051 ≤ p → p ≤ 1550 → p.Prime → 
    ∃ q : ℕ, q.Prime ∧ (p + q + 1).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 11, OMA.k _ 7, OMA.k _ 5, OMA.k _ 17, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 5, OMA.k _ 5, OMA.k _ 23, OMA.k _ 11, OMA.k _ 17, OMA.k _ 7,
    OMA.k _ 29, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 11, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 11, OMA.k _ 29, OMA.k _ 17, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 11, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 53, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 17, OMA.k _ 23, OMA.k _ 13, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 11,
    OMA.k _ 11, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 11, OMA.k _ 11,
    OMA.k _ 7, OMA.k _ 11, OMA.k _ 5, OMA.k _ 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1551 : ∀ p : ℕ, 1551 ≤ p → p ≤ 2050 → p.Prime → 
    ∃ q : ℕ, q.Prime ∧ (p + q + 1).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 7, OMA.k _ 3, OMA.k _ 13, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 5, OMA.k _ 29, OMA.k _ 19, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 29, OMA.k _ 23, OMA.k _ 3, OMA.k _ 11, OMA.k _ 23, OMA.k _ 11, OMA.k _ 11,
    OMA.k _ 17, OMA.k _ 7, OMA.k _ 5, OMA.k _ 5, OMA.k _ 5, OMA.k _ 17, OMA.k _ 5, OMA.k _ 3,
    OMA.k _ 13, OMA.k _ 11, OMA.k _ 29, OMA.k _ 11, OMA.k _ 7, OMA.k _ 29, OMA.k _ 13, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 11, OMA.k _ 53, OMA.k _ 11, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 17, OMA.k _ 17, OMA.k _ 17, OMA.k _ 23, OMA.k _ 41, OMA.k _ 5, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 11, OMA.k _ 11, OMA.k _ 23,
    OMA.k _ 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2051 : ∀ p : ℕ, 2051 ≤ p → p ≤ 2550 → p.Prime → 
    ∃ q : ℕ, q.Prime ∧ (p + q + 1).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 29, OMA.k _ 5, OMA.k _ 11, OMA.k _ 5, OMA.k _ 3, OMA.k _ 11, OMA.k _ 23,
    OMA.k _ 11, OMA.k _ 17, OMA.k _ 17, OMA.k _ 7, OMA.k _ 5, OMA.k _ 3, OMA.k _ 11, OMA.k _ 17,
    OMA.k _ 7, OMA.k _ 17, OMA.k _ 23, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 17, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 17, OMA.k _ 5, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 11, OMA.k _ 23, OMA.k _ 29, OMA.k _ 5, OMA.k _ 7, OMA.k _ 5, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 13, OMA.k _ 5, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 5, OMA.k _ 5, OMA.k _ 13, OMA.k _ 3, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7,
    OMA.k _ 5, OMA.k _ 3, OMA.k _ 43, OMA.k _ 17, OMA.k _ 17, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2551 : ∀ p : ℕ, 2551 ≤ p → p ≤ 3000 → p.Prime → 
    ∃ q : ℕ, q.Prime ∧ (p + q + 1).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 5, OMA.k _ 59, OMA.k _ 11, OMA.k _ 17, OMA.k _ 23, OMA.k _ 7, OMA.k _ 3,
    OMA.k _ 11, OMA.k _ 13, OMA.k _ 11, OMA.k _ 5, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 11, OMA.k _ 17, OMA.k _ 7, OMA.k _ 3, OMA.k _ 13, OMA.k _ 23, OMA.k _ 11,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 3, OMA.k _ 17, OMA.k _ 29, OMA.k _ 13, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 3, OMA.k _ 17, OMA.k _ 7, OMA.k _ 29, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 53, OMA.k _ 11, OMA.k _ 13, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 29,
    OMA.k _ 29, OMA.k _ 11]

end OMA.Sol_oeis_a179295_R1_H2_R1_H2_R1_H1

open OMA.Sol_oeis_a179295_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a179295_R1_H2_R1_H2_R1.H1 := by
  intro p h1 h2 x0
  by_cases c551 : p ≤ 1050
  · exact C551 p (by omega) c551 x0
  by_cases c1051 : p ≤ 1550
  · exact C1051 p (by omega) c1051 x0
  by_cases c1551 : p ≤ 2050
  · exact C1551 p (by omega) c1551 x0
  by_cases c2051 : p ≤ 2550
  · exact C2051 p (by omega) c2051 x0
  exact C2551 p (by omega) h2 x0
