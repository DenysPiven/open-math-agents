import OMAReductions.R_oeis_a269329_R1_H2_R1_H2_R1
import Mathlib

open  OMA.R_oeis_a269329_R1_H2_R1_H2_R1 in
theorem OMA.k (n p : ℕ) (h : 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) :
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := ⟨p, h⟩


namespace OMA.Sol_oeis_a269329_R1_H2_R1_H2_R1_H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6001 : ∀ n : ℕ, 6001 ≤ n → n ≤ 6500 → Odd n → 
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 7, OMA.k _ 11, OMA.k _ 41, OMA.k _ 13, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 71, OMA.k _ 7, OMA.k _ 23, OMA.k _ 11,
    OMA.k _ 67, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 17,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 19, OMA.k _ 2,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 31,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 37, OMA.k _ 5, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 43, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 13, OMA.k _ 5, OMA.k _ 31, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5,
    OMA.k _ 31, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 13,
    OMA.k _ 29, OMA.k _ 31, OMA.k _ 11, OMA.k _ 17, OMA.k _ 13, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13,
    OMA.k _ 5, OMA.k _ 19, OMA.k _ 7, OMA.k _ 17, OMA.k _ 13, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 13, OMA.k _ 5, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 31, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 5, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 31, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 2, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19,
    OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 43, OMA.k _ 7, OMA.k _ 17,
    OMA.k _ 13, OMA.k _ 19, OMA.k _ 11, OMA.k _ 31, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 31,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 43, OMA.k _ 7, OMA.k _ 11, OMA.k _ 43,
    OMA.k _ 13, OMA.k _ 11, OMA.k _ 31, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 7, OMA.k _ 23, OMA.k _ 73, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 61, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 67,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6501 : ∀ n : ℕ, 6501 ≤ n → n ≤ 7000 → Odd n → 
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 13, OMA.k _ 29, OMA.k _ 19, OMA.k _ 11,
    OMA.k _ 17, OMA.k _ 13, OMA.k _ 19, OMA.k _ 47, OMA.k _ 37, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19,
    OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 23, OMA.k _ 5, OMA.k _ 109, OMA.k _ 7, OMA.k _ 47,
    OMA.k _ 13, OMA.k _ 29, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 61, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 11,
    OMA.k _ 7, OMA.k _ 13, OMA.k _ 11, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 17, OMA.k _ 5, OMA.k _ 19, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 23, OMA.k _ 5, OMA.k _ 31, OMA.k _ 7, OMA.k _ 29, OMA.k _ 19, OMA.k _ 29, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 43, OMA.k _ 7, OMA.k _ 17, OMA.k _ 37, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 31, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 19, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 2,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 31,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 13, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 23, OMA.k _ 7, OMA.k _ 17,
    OMA.k _ 11, OMA.k _ 19, OMA.k _ 11, OMA.k _ 29, OMA.k _ 13, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 23, OMA.k _ 31, OMA.k _ 2, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 37, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7,
    OMA.k _ 13, OMA.k _ 29, OMA.k _ 31, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11,
    OMA.k _ 5, OMA.k _ 13, OMA.k _ 7, OMA.k _ 17, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 5, OMA.k _ 13, OMA.k _ 7,
    OMA.k _ 29, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 31, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 11,
    OMA.k _ 7, OMA.k _ 11, OMA.k _ 47, OMA.k _ 13, OMA.k _ 11, OMA.k _ 17, OMA.k _ 13, OMA.k _ 17,
    OMA.k _ 53, OMA.k _ 19, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 31, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7001 : ∀ n : ℕ, 7001 ≤ n → n ≤ 7500 → Odd n → 
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 11, OMA.k _ 5, OMA.k _ 13, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 29, OMA.k _ 7, OMA.k _ 23, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 11, OMA.k _ 5, OMA.k _ 13, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 17, OMA.k _ 5,
    OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 37, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 13,
    OMA.k _ 29, OMA.k _ 43, OMA.k _ 11, OMA.k _ 17, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 67,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 41, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 13, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7,
    OMA.k _ 53, OMA.k _ 13, OMA.k _ 11, OMA.k _ 11, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19,
    OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 31, OMA.k _ 7, OMA.k _ 23,
    OMA.k _ 13, OMA.k _ 29, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 19, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 37, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 23, OMA.k _ 7,
    OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 11, OMA.k _ 17,
    OMA.k _ 13, OMA.k _ 11, OMA.k _ 17, OMA.k _ 13, OMA.k _ 17, OMA.k _ 23, OMA.k _ 19, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 29, OMA.k _ 7, OMA.k _ 23, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 11, OMA.k _ 5, OMA.k _ 13, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 5, OMA.k _ 13, OMA.k _ 2,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 53, OMA.k _ 61,
    OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 17,
    OMA.k _ 19, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 37, OMA.k _ 7,
    OMA.k _ 17, OMA.k _ 19, OMA.k _ 19, OMA.k _ 11, OMA.k _ 31, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 47, OMA.k _ 5, OMA.k _ 37, OMA.k _ 7, OMA.k _ 29, OMA.k _ 31, OMA.k _ 31, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 61, OMA.k _ 7,
    OMA.k _ 11, OMA.k _ 43, OMA.k _ 2, OMA.k _ 3, OMA.k _ 67, OMA.k _ 5, OMA.k _ 17, OMA.k _ 7,
    OMA.k _ 19, OMA.k _ 17, OMA.k _ 61, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 2, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 29, OMA.k _ 13, OMA.k _ 11,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7501 : ∀ n : ℕ, 7501 ≤ n → n ≤ 8000 → Odd n → 
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13,
    OMA.k _ 5, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 13, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 2,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 23, OMA.k _ 7, OMA.k _ 17, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 11, OMA.k _ 5, OMA.k _ 13, OMA.k _ 7, OMA.k _ 17, OMA.k _ 31, OMA.k _ 17, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 31, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 7, OMA.k _ 11, OMA.k _ 23, OMA.k _ 13, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 23, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 17, OMA.k _ 7, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 31, OMA.k _ 5, OMA.k _ 11,
    OMA.k _ 7, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 5, OMA.k _ 13, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 7, OMA.k _ 11, OMA.k _ 37, OMA.k _ 11, OMA.k _ 11, OMA.k _ 13, OMA.k _ 13, OMA.k _ 17,
    OMA.k _ 31, OMA.k _ 17, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 37, OMA.k _ 5,
    OMA.k _ 23, OMA.k _ 7, OMA.k _ 41, OMA.k _ 11, OMA.k _ 43, OMA.k _ 11, OMA.k _ 29, OMA.k _ 13,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 61, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 41, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5,
    OMA.k _ 47, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 53, OMA.k _ 7,
    OMA.k _ 23, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 11,
    OMA.k _ 11, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 5, OMA.k _ 23, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 17, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 7, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 5, OMA.k _ 13, OMA.k _ 7, OMA.k _ 23,
    OMA.k _ 31, OMA.k _ 17, OMA.k _ 11, OMA.k _ 19, OMA.k _ 13, OMA.k _ 29, OMA.k _ 37, OMA.k _ 23,
    OMA.k _ 2, OMA.k _ 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8001 : ∀ n : ℕ, 8001 ≤ n → n ≤ 8500 → Odd n → 
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 19, OMA.k _ 5, OMA.k _ 43, OMA.k _ 7, OMA.k _ 23, OMA.k _ 31, OMA.k _ 2,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 61,
    OMA.k _ 7, OMA.k _ 11, OMA.k _ 13, OMA.k _ 13, OMA.k _ 11, OMA.k _ 61, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 19, OMA.k _ 5, OMA.k _ 17, OMA.k _ 7, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 31, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 103, OMA.k _ 2, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11,
    OMA.k _ 5, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 17, OMA.k _ 7, OMA.k _ 11, OMA.k _ 41,
    OMA.k _ 13, OMA.k _ 11, OMA.k _ 23, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5,
    OMA.k _ 29, OMA.k _ 7, OMA.k _ 23, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 31, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5,
    OMA.k _ 37, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 43, OMA.k _ 7,
    OMA.k _ 23, OMA.k _ 19, OMA.k _ 47, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 37,
    OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 2, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 7, OMA.k _ 11, OMA.k _ 41, OMA.k _ 13, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 17, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 11,
    OMA.k _ 7, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 19, OMA.k _ 7, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 61, OMA.k _ 7, OMA.k _ 17, OMA.k _ 37, OMA.k _ 19,
    OMA.k _ 11, OMA.k _ 31, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 37, OMA.k _ 5, OMA.k _ 37,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 37, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 11, OMA.k _ 5, OMA.k _ 13, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 47, OMA.k _ 19, OMA.k _ 11, OMA.k _ 11, OMA.k _ 13,
    OMA.k _ 13, OMA.k _ 53, OMA.k _ 61, OMA.k _ 17, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 31, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 41, OMA.k _ 7,
    OMA.k _ 17, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 103, OMA.k _ 7, OMA.k _ 11, OMA.k _ 19, OMA.k _ 13, OMA.k _ 11, OMA.k _ 31, OMA.k _ 13,
    OMA.k _ 17, OMA.k _ 37, OMA.k _ 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8501 : ∀ n : ℕ, 8501 ≤ n → n ≤ 9000 → Odd n → 
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 17, OMA.k _ 37, OMA.k _ 2, OMA.k _ 3, OMA.k _ 31, OMA.k _ 5, OMA.k _ 23,
    OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 37, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 31,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 13, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 17, OMA.k _ 7, OMA.k _ 11, OMA.k _ 11,
    OMA.k _ 13, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 17, OMA.k _ 5, OMA.k _ 19, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 73,
    OMA.k _ 7, OMA.k _ 17, OMA.k _ 13, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 37, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 13,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 31, OMA.k _ 7, OMA.k _ 11, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 31, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13,
    OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 19, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 43, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11,
    OMA.k _ 5, OMA.k _ 13, OMA.k _ 7, OMA.k _ 23, OMA.k _ 13, OMA.k _ 17, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 17, OMA.k _ 7, OMA.k _ 19, OMA.k _ 11,
    OMA.k _ 31, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 31, OMA.k _ 5,
    OMA.k _ 29, OMA.k _ 7, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 43, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 2,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 29, OMA.k _ 7,
    OMA.k _ 11, OMA.k _ 11, OMA.k _ 13, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 17, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 19, OMA.k _ 7, OMA.k _ 11, OMA.k _ 31, OMA.k _ 13,
    OMA.k _ 11, OMA.k _ 43, OMA.k _ 13, OMA.k _ 17, OMA.k _ 31, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 37, OMA.k _ 5, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 43, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 23, OMA.k _ 13, OMA.k _ 11, OMA.k _ 11,
    OMA.k _ 13, OMA.k _ 13, OMA.k _ 29]

end OMA.Sol_oeis_a269329_R1_H2_R1_H2_R1_H3

open OMA.Sol_oeis_a269329_R1_H2_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a269329_R1_H2_R1_H2_R1.H3 := by
  intro n h1 h2 x0
  by_cases c6001 : n ≤ 6500
  · exact C6001 n (by omega) c6001 x0
  by_cases c6501 : n ≤ 7000
  · exact C6501 n (by omega) c6501 x0
  by_cases c7001 : n ≤ 7500
  · exact C7001 n (by omega) c7001 x0
  by_cases c7501 : n ≤ 8000
  · exact C7501 n (by omega) c7501 x0
  by_cases c8001 : n ≤ 8500
  · exact C8001 n (by omega) c8001 x0
  exact C8501 n (by omega) h2 x0
