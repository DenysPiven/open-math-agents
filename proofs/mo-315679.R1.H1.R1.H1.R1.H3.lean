import OMAReductions.R_mo_315679_R1_H1_R1_H1_R1
import Mathlib

open  OMA.R_mo_315679_R1_H1_R1_H1_R1 in
theorem OMA.k (p q : ℕ) (h : q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num) :
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := ⟨q, h⟩


namespace OMA.Sol_mo_315679_R1_H1_R1_H1_R1_H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C12001 : ∀ p : ℕ, 12001 ≤ p → p ≤ 12500 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 13, OMA.k _ 43, OMA.k _ 37, OMA.k _ 19, OMA.k _ 73, OMA.k _ 13, OMA.k _ 37,
    OMA.k _ 37, OMA.k _ 31, OMA.k _ 19, OMA.k _ 73, OMA.k _ 13, OMA.k _ 37, OMA.k _ 19, OMA.k _ 13,
    OMA.k _ 31, OMA.k _ 37, OMA.k _ 19, OMA.k _ 43, OMA.k _ 397, OMA.k _ 13, OMA.k _ 13,
    OMA.k _ 43, OMA.k _ 19, OMA.k _ 73]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C12501 : ∀ p : ℕ, 12501 ≤ p → p ≤ 13000 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 13, OMA.k _ 19, OMA.k _ 43, OMA.k _ 13, OMA.k _ 31, OMA.k _ 43, OMA.k _ 127,
    OMA.k _ 67, OMA.k _ 13, OMA.k _ 67, OMA.k _ 79, OMA.k _ 13, OMA.k _ 13, OMA.k _ 73,
    OMA.k _ 103, OMA.k _ 139, OMA.k _ 79, OMA.k _ 61, OMA.k _ 13, OMA.k _ 127, OMA.k _ 43,
    OMA.k _ 31, OMA.k _ 13, OMA.k _ 13, OMA.k _ 19, OMA.k _ 37, OMA.k _ 37, OMA.k _ 19, OMA.k _ 73,
    OMA.k _ 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C13001 : ∀ p : ℕ, 13001 ≤ p → p ≤ 13500 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x1; decide; done) | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 37, OMA.k _ 61, OMA.k _ 13, OMA.k _ 13, OMA.k _ 13, OMA.k _ 19, OMA.k _ 43,
    OMA.k _ 127, OMA.k _ 103, OMA.k _ 13, OMA.k _ 37, OMA.k _ 19, OMA.k _ 31, OMA.k _ 37,
    OMA.k _ 31, OMA.k _ 13, OMA.k _ 19, OMA.k _ 13, OMA.k _ 19, OMA.k _ 31, OMA.k _ 61, OMA.k _ 43,
    OMA.k _ 37, OMA.k _ 61, OMA.k _ 37]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C13501 : ∀ p : ℕ, 13501 ≤ p → p ≤ 14000 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 37, OMA.k _ 13, OMA.k _ 13, OMA.k _ 43, OMA.k _ 103, OMA.k _ 37, OMA.k _ 31,
    OMA.k _ 79, OMA.k _ 19, OMA.k _ 13, OMA.k _ 31, OMA.k _ 31, OMA.k _ 13, OMA.k _ 19, OMA.k _ 31,
    OMA.k _ 31, OMA.k _ 19, OMA.k _ 13, OMA.k _ 13, OMA.k _ 67, OMA.k _ 43, OMA.k _ 61, OMA.k _ 37,
    OMA.k _ 43, OMA.k _ 31]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C14001 : ∀ p : ℕ, 14001 ≤ p → p ≤ 14500 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 13, OMA.k _ 19, OMA.k _ 13, OMA.k _ 31, OMA.k _ 13, OMA.k _ 43, OMA.k _ 37,
    OMA.k _ 43, OMA.k _ 13, OMA.k _ 31, OMA.k _ 43, OMA.k _ 13, OMA.k _ 97, OMA.k _ 43, OMA.k _ 19,
    OMA.k _ 37, OMA.k _ 37, OMA.k _ 13, OMA.k _ 67, OMA.k _ 127, OMA.k _ 19, OMA.k _ 19,
    OMA.k _ 19, OMA.k _ 43, OMA.k _ 61]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C14501 : ∀ p : ℕ, 14501 ≤ p → p ≤ 15000 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 31, OMA.k _ 13, OMA.k _ 19, OMA.k _ 13, OMA.k _ 37, OMA.k _ 127, OMA.k _ 37,
    OMA.k _ 73, OMA.k _ 31, OMA.k _ 127, OMA.k _ 109, OMA.k _ 13, OMA.k _ 13, OMA.k _ 61,
    OMA.k _ 37, OMA.k _ 79, OMA.k _ 13, OMA.k _ 19, OMA.k _ 31, OMA.k _ 19, OMA.k _ 97, OMA.k _ 79,
    OMA.k _ 13, OMA.k _ 127]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C15001 : ∀ p : ℕ, 15001 ≤ p → p ≤ 15500 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 73, OMA.k _ 13, OMA.k _ 13, OMA.k _ 31, OMA.k _ 13, OMA.k _ 19, OMA.k _ 79,
    OMA.k _ 19, OMA.k _ 13, OMA.k _ 37, OMA.k _ 67, OMA.k _ 19, OMA.k _ 31, OMA.k _ 43, OMA.k _ 13,
    OMA.k _ 19, OMA.k _ 43, OMA.k _ 157, OMA.k _ 67, OMA.k _ 19, OMA.k _ 79, OMA.k _ 19,
    OMA.k _ 61, OMA.k _ 19, OMA.k _ 43, OMA.k _ 19, OMA.k _ 13, OMA.k _ 67]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C15501 : ∀ p : ℕ, 15501 ≤ p → p ≤ 16000 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 31, OMA.k _ 13, OMA.k _ 67, OMA.k _ 13, OMA.k _ 31, OMA.k _ 13, OMA.k _ 37,
    OMA.k _ 37, OMA.k _ 37, OMA.k _ 13, OMA.k _ 13, OMA.k _ 109, OMA.k _ 43, OMA.k _ 37,
    OMA.k _ 61, OMA.k _ 19, OMA.k _ 13, OMA.k _ 43, OMA.k _ 19, OMA.k _ 13, OMA.k _ 37, OMA.k _ 73,
    OMA.k _ 193, OMA.k _ 31, OMA.k _ 19, OMA.k _ 19, OMA.k _ 31, OMA.k _ 19]

end OMA.Sol_mo_315679_R1_H1_R1_H1_R1_H3

open OMA.Sol_mo_315679_R1_H1_R1_H1_R1_H3 in
theorem OMA.solution : OMA.R_mo_315679_R1_H1_R1_H1_R1.H3 := by
  intro p h1 h2 x0 x1
  by_cases c12001 : p ≤ 12500
  · exact C12001 p (by omega) c12001 x0 x1
  by_cases c12501 : p ≤ 13000
  · exact C12501 p (by omega) c12501 x0 x1
  by_cases c13001 : p ≤ 13500
  · exact C13001 p (by omega) c13001 x0 x1
  by_cases c13501 : p ≤ 14000
  · exact C13501 p (by omega) c13501 x0 x1
  by_cases c14001 : p ≤ 14500
  · exact C14001 p (by omega) c14001 x0 x1
  by_cases c14501 : p ≤ 15000
  · exact C14501 p (by omega) c14501 x0 x1
  by_cases c15001 : p ≤ 15500
  · exact C15001 p (by omega) c15001 x0 x1
  exact C15501 p (by omega) h2 x0 x1
