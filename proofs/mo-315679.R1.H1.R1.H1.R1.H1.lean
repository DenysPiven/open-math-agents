import OMAReductions.R_mo_315679_R1_H1_R1_H1_R1
import Mathlib

open  OMA.R_mo_315679_R1_H1_R1_H1_R1 in
theorem OMA.k (p q : ℕ) (h : q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num) :
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := ⟨q, h⟩


namespace OMA.Sol_mo_315679_R1_H1_R1_H1_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4097 : ∀ p : ℕ, 4097 ≤ p → p ≤ 4596 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 61, OMA.k _ 13, OMA.k _ 31, OMA.k _ 13, OMA.k _ 67, OMA.k _ 67, OMA.k _ 19,
    OMA.k _ 31, OMA.k _ 13, OMA.k _ 73, OMA.k _ 109, OMA.k _ 13, OMA.k _ 73, OMA.k _ 13,
    OMA.k _ 31, OMA.k _ 19, OMA.k _ 67, OMA.k _ 73, OMA.k _ 13, OMA.k _ 13, OMA.k _ 43, OMA.k _ 43,
    OMA.k _ 31, OMA.k _ 61, OMA.k _ 67, OMA.k _ 61, OMA.k _ 13, OMA.k _ 31]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4597 : ∀ p : ℕ, 4597 ≤ p → p ≤ 5096 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 73, OMA.k _ 43, OMA.k _ 19, OMA.k _ 31, OMA.k _ 79, OMA.k _ 13, OMA.k _ 13,
    OMA.k _ 37, OMA.k _ 19, OMA.k _ 37, OMA.k _ 97, OMA.k _ 19, OMA.k _ 31, OMA.k _ 73, OMA.k _ 13,
    OMA.k _ 19, OMA.k _ 13, OMA.k _ 61, OMA.k _ 37, OMA.k _ 61, OMA.k _ 13, OMA.k _ 67, OMA.k _ 37,
    OMA.k _ 103, OMA.k _ 61, OMA.k _ 13, OMA.k _ 37, OMA.k _ 37, OMA.k _ 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5097 : ∀ p : ℕ, 5097 ≤ p → p ≤ 5596 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 31, OMA.k _ 37, OMA.k _ 13, OMA.k _ 19, OMA.k _ 13, OMA.k _ 37, OMA.k _ 13,
    OMA.k _ 109, OMA.k _ 43, OMA.k _ 31, OMA.k _ 43, OMA.k _ 13, OMA.k _ 37, OMA.k _ 13,
    OMA.k _ 31, OMA.k _ 31, OMA.k _ 139, OMA.k _ 37, OMA.k _ 31, OMA.k _ 19, OMA.k _ 109,
    OMA.k _ 13, OMA.k _ 43, OMA.k _ 13, OMA.k _ 37, OMA.k _ 61, OMA.k _ 37, OMA.k _ 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5597 : ∀ p : ℕ, 5597 ≤ p → p ≤ 6096 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 31, OMA.k _ 13, OMA.k _ 43, OMA.k _ 37, OMA.k _ 37, OMA.k _ 13, OMA.k _ 19,
    OMA.k _ 61, OMA.k _ 19, OMA.k _ 43, OMA.k _ 19, OMA.k _ 37, OMA.k _ 31, OMA.k _ 19, OMA.k _ 19,
    OMA.k _ 19, OMA.k _ 139, OMA.k _ 127, OMA.k _ 19, OMA.k _ 31, OMA.k _ 31, OMA.k _ 43,
    OMA.k _ 43, OMA.k _ 13, OMA.k _ 37, OMA.k _ 43, OMA.k _ 31, OMA.k _ 19, OMA.k _ 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6097 : ∀ p : ℕ, 6097 ≤ p → p ≤ 6596 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 43, OMA.k _ 31, OMA.k _ 19, OMA.k _ 43, OMA.k _ 19, OMA.k _ 31, OMA.k _ 13,
    OMA.k _ 37, OMA.k _ 19, OMA.k _ 43, OMA.k _ 67, OMA.k _ 31, OMA.k _ 19, OMA.k _ 13, OMA.k _ 43,
    OMA.k _ 37, OMA.k _ 13, OMA.k _ 37, OMA.k _ 97, OMA.k _ 13, OMA.k _ 43, OMA.k _ 283,
    OMA.k _ 67, OMA.k _ 31, OMA.k _ 61, OMA.k _ 13, OMA.k _ 31, OMA.k _ 19, OMA.k _ 43]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6597 : ∀ p : ℕ, 6597 ≤ p → p ≤ 7096 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 13, OMA.k _ 31, OMA.k _ 67, OMA.k _ 31, OMA.k _ 37, OMA.k _ 97, OMA.k _ 13,
    OMA.k _ 43, OMA.k _ 37, OMA.k _ 31, OMA.k _ 13, OMA.k _ 19, OMA.k _ 97, OMA.k _ 37, OMA.k _ 19,
    OMA.k _ 73, OMA.k _ 19, OMA.k _ 13, OMA.k _ 19, OMA.k _ 31, OMA.k _ 19, OMA.k _ 19, OMA.k _ 31,
    OMA.k _ 37, OMA.k _ 157, OMA.k _ 37, OMA.k _ 19, OMA.k _ 109]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7097 : ∀ p : ℕ, 7097 ≤ p → p ≤ 7596 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 19, OMA.k _ 37, OMA.k _ 19, OMA.k _ 43, OMA.k _ 61, OMA.k _ 67, OMA.k _ 13,
    OMA.k _ 43, OMA.k _ 19, OMA.k _ 19, OMA.k _ 73, OMA.k _ 13, OMA.k _ 13, OMA.k _ 19, OMA.k _ 31,
    OMA.k _ 31, OMA.k _ 13, OMA.k _ 19, OMA.k _ 19, OMA.k _ 97, OMA.k _ 37, OMA.k _ 37, OMA.k _ 37,
    OMA.k _ 73, OMA.k _ 37, OMA.k _ 109]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7597 : ∀ p : ℕ, 7597 ≤ p → p ≤ 8000 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 13, OMA.k _ 61, OMA.k _ 19, OMA.k _ 19, OMA.k _ 31, OMA.k _ 13, OMA.k _ 151,
    OMA.k _ 79, OMA.k _ 37, OMA.k _ 181, OMA.k _ 13, OMA.k _ 19, OMA.k _ 37, OMA.k _ 37,
    OMA.k _ 37, OMA.k _ 31, OMA.k _ 13, OMA.k _ 73, OMA.k _ 79, OMA.k _ 37, OMA.k _ 31]

end OMA.Sol_mo_315679_R1_H1_R1_H1_R1_H1

open OMA.Sol_mo_315679_R1_H1_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_mo_315679_R1_H1_R1_H1_R1.H1 := by
  intro p h1 h2 x0 x1
  by_cases c4097 : p ≤ 4596
  · exact C4097 p (by omega) c4097 x0 x1
  by_cases c4597 : p ≤ 5096
  · exact C4597 p (by omega) c4597 x0 x1
  by_cases c5097 : p ≤ 5596
  · exact C5097 p (by omega) c5097 x0 x1
  by_cases c5597 : p ≤ 6096
  · exact C5597 p (by omega) c5597 x0 x1
  by_cases c6097 : p ≤ 6596
  · exact C6097 p (by omega) c6097 x0 x1
  by_cases c6597 : p ≤ 7096
  · exact C6597 p (by omega) c6597 x0 x1
  by_cases c7097 : p ≤ 7596
  · exact C7097 p (by omega) c7097 x0 x1
  exact C7597 p (by omega) h2 x0 x1
