import OMAReductions.R_oeis_a179295_R1_H2_R1_H2_R1
import Mathlib

open  OMA.R_oeis_a179295_R1_H2_R1_H2_R1 in
theorem OMA.k (p q : ℕ) (h : q.Prime ∧ (p + q + 1).Prime := by refine ⟨by norm_num, by norm_num⟩) :
    ∃ q : ℕ, q.Prime ∧ (p + q + 1).Prime := ⟨q, h⟩


namespace OMA.Sol_oeis_a179295_R1_H2_R1_H2_R1_H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6001 : ∀ p : ℕ, 6001 ≤ p → p ≤ 6500 → p.Prime → 
    ∃ q : ℕ, q.Prime ∧ (p + q + 1).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 3, OMA.k _ 17, OMA.k _ 7, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 13, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 11, OMA.k _ 29, OMA.k _ 11, OMA.k _ 7, OMA.k _ 11, OMA.k _ 11,
    OMA.k _ 17, OMA.k _ 7, OMA.k _ 11, OMA.k _ 47, OMA.k _ 23, OMA.k _ 5, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 5, OMA.k _ 3, OMA.k _ 7, OMA.k _ 17, OMA.k _ 23, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 5, OMA.k _ 23, OMA.k _ 11, OMA.k _ 11, OMA.k _ 41, OMA.k _ 5, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 17, OMA.k _ 5, OMA.k _ 7, OMA.k _ 5, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 17, OMA.k _ 7, OMA.k _ 23, OMA.k _ 5, OMA.k _ 23, OMA.k _ 19, OMA.k _ 17, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 47, OMA.k _ 29]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6501 : ∀ p : ℕ, 6501 ≤ p → p ≤ 7000 → p.Prime → 
    ∃ q : ℕ, q.Prime ∧ (p + q + 1).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 7, OMA.k _ 17, OMA.k _ 3, OMA.k _ 11, OMA.k _ 17, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 5, OMA.k _ 3, OMA.k _ 17, OMA.k _ 7, OMA.k _ 11, OMA.k _ 17, OMA.k _ 23, OMA.k _ 5,
    OMA.k _ 13, OMA.k _ 11, OMA.k _ 5, OMA.k _ 11, OMA.k _ 11, OMA.k _ 11, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 23, OMA.k _ 13, OMA.k _ 3, OMA.k _ 23, OMA.k _ 17, OMA.k _ 17, OMA.k _ 11, OMA.k _ 11,
    OMA.k _ 11, OMA.k _ 29, OMA.k _ 19, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 7, OMA.k _ 29,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 13, OMA.k _ 11, OMA.k _ 23, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 29, OMA.k _ 11, OMA.k _ 11, OMA.k _ 7, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7001 : ∀ p : ℕ, 7001 ≤ p → p ≤ 7500 → p.Prime → 
    ∃ q : ℕ, q.Prime ∧ (p + q + 1).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 11, OMA.k _ 5, OMA.k _ 7, OMA.k _ 11, OMA.k _ 3, OMA.k _ 13, OMA.k _ 11,
    OMA.k _ 59, OMA.k _ 23, OMA.k _ 5, OMA.k _ 11, OMA.k _ 5, OMA.k _ 23, OMA.k _ 29, OMA.k _ 7,
    OMA.k _ 17, OMA.k _ 29, OMA.k _ 5, OMA.k _ 13, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 17,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 29, OMA.k _ 13, OMA.k _ 11, OMA.k _ 13,
    OMA.k _ 11, OMA.k _ 11, OMA.k _ 17, OMA.k _ 17, OMA.k _ 19, OMA.k _ 17, OMA.k _ 23, OMA.k _ 17,
    OMA.k _ 5, OMA.k _ 41, OMA.k _ 17, OMA.k _ 5, OMA.k _ 19, OMA.k _ 17, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 17, OMA.k _ 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7501 : ∀ p : ℕ, 7501 ≤ p → p ≤ 8000 → p.Prime → 
    ∃ q : ℕ, q.Prime ∧ (p + q + 1).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 29, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 11,
    OMA.k _ 11, OMA.k _ 13, OMA.k _ 11, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 13, OMA.k _ 11,
    OMA.k _ 3, OMA.k _ 13, OMA.k _ 17, OMA.k _ 3, OMA.k _ 5, OMA.k _ 19, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 5, OMA.k _ 3, OMA.k _ 7, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 3, OMA.k _ 13,
    OMA.k _ 11, OMA.k _ 3, OMA.k _ 31, OMA.k _ 29, OMA.k _ 3, OMA.k _ 23, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 11, OMA.k _ 13, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 17,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 5, OMA.k _ 3, OMA.k _ 11, OMA.k _ 13, OMA.k _ 11,
    OMA.k _ 29, OMA.k _ 17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8001 : ∀ p : ℕ, 8001 ≤ p → p ≤ 8500 → p.Prime → 
    ∃ q : ℕ, q.Prime ∧ (p + q + 1).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 7, OMA.k _ 5, OMA.k _ 41, OMA.k _ 13, OMA.k _ 5, OMA.k _ 29, OMA.k _ 11,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 3, OMA.k _ 7, OMA.k _ 59, OMA.k _ 5, OMA.k _ 5, OMA.k _ 23,
    OMA.k _ 13, OMA.k _ 5, OMA.k _ 3, OMA.k _ 7, OMA.k _ 11, OMA.k _ 17, OMA.k _ 11, OMA.k _ 11,
    OMA.k _ 11, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 19, OMA.k _ 5, OMA.k _ 3, OMA.k _ 13,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 11, OMA.k _ 23, OMA.k _ 23,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 11, OMA.k _ 31, OMA.k _ 29, OMA.k _ 3, OMA.k _ 5, OMA.k _ 13,
    OMA.k _ 11, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 53]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8501 : ∀ p : ℕ, 8501 ≤ p → p ≤ 9000 → p.Prime → 
    ∃ q : ℕ, q.Prime ∧ (p + q + 1).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 11, OMA.k _ 7, OMA.k _ 5, OMA.k _ 11, OMA.k _ 5, OMA.k _ 3, OMA.k _ 19,
    OMA.k _ 17, OMA.k _ 7, OMA.k _ 17, OMA.k _ 11, OMA.k _ 23, OMA.k _ 13, OMA.k _ 3, OMA.k _ 13,
    OMA.k _ 11, OMA.k _ 5, OMA.k _ 29, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 7, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 5, OMA.k _ 5, OMA.k _ 11, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 17, OMA.k _ 3, OMA.k _ 19, OMA.k _ 3, OMA.k _ 11, OMA.k _ 11,
    OMA.k _ 17, OMA.k _ 5, OMA.k _ 11, OMA.k _ 23, OMA.k _ 11, OMA.k _ 5, OMA.k _ 3, OMA.k _ 19,
    OMA.k _ 5, OMA.k _ 29, OMA.k _ 5, OMA.k _ 3, OMA.k _ 7, OMA.k _ 29, OMA.k _ 11, OMA.k _ 5,
    OMA.k _ 29, OMA.k _ 29, OMA.k _ 7]

end OMA.Sol_oeis_a179295_R1_H2_R1_H2_R1_H3

open OMA.Sol_oeis_a179295_R1_H2_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a179295_R1_H2_R1_H2_R1.H3 := by
  intro p h1 h2 x0
  by_cases c6001 : p ≤ 6500
  · exact C6001 p (by omega) c6001 x0
  by_cases c6501 : p ≤ 7000
  · exact C6501 p (by omega) c6501 x0
  by_cases c7001 : p ≤ 7500
  · exact C7001 p (by omega) c7001 x0
  by_cases c7501 : p ≤ 8000
  · exact C7501 p (by omega) c7501 x0
  by_cases c8001 : p ≤ 8500
  · exact C8001 p (by omega) c8001 x0
  exact C8501 p (by omega) h2 x0
