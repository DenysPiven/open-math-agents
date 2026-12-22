import OMAReductions.R_oeis_a269329_R1_H2_R1_H2_R1
import Mathlib

open  OMA.R_oeis_a269329_R1_H2_R1_H2_R1 in
theorem OMA.k (n p : ℕ) (h : 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) :
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := ⟨p, h⟩


namespace OMA.Sol_oeis_a269329_R1_H2_R1_H2_R1_H2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3001 : ∀ n : ℕ, 3001 ≤ n → n ≤ 3500 → Odd n → 
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 19, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 31, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 31,
    OMA.k _ 5, OMA.k _ 17, OMA.k _ 7, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 13, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 17, OMA.k _ 5, OMA.k _ 19, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 23, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 19,
    OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 61, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 11, OMA.k _ 23, OMA.k _ 13, OMA.k _ 11,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 17, OMA.k _ 5, OMA.k _ 19, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 29, OMA.k _ 139, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 13, OMA.k _ 5, OMA.k _ 41, OMA.k _ 7, OMA.k _ 17, OMA.k _ 17, OMA.k _ 19, OMA.k _ 11,
    OMA.k _ 41, OMA.k _ 13, OMA.k _ 23, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 31, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 37, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 17, OMA.k _ 5,
    OMA.k _ 19, OMA.k _ 7, OMA.k _ 29, OMA.k _ 13, OMA.k _ 23, OMA.k _ 11, OMA.k _ 31, OMA.k _ 2,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 5, OMA.k _ 13, OMA.k _ 7, OMA.k _ 17,
    OMA.k _ 19, OMA.k _ 17, OMA.k _ 11, OMA.k _ 19, OMA.k _ 13, OMA.k _ 23, OMA.k _ 67, OMA.k _ 2,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 37, OMA.k _ 2, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 23, OMA.k _ 7, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 7, OMA.k _ 23, OMA.k _ 31, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 17, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 17, OMA.k _ 7, OMA.k _ 11, OMA.k _ 29,
    OMA.k _ 13, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 17, OMA.k _ 5, OMA.k _ 19, OMA.k _ 7,
    OMA.k _ 29, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 43, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 7, OMA.k _ 11, OMA.k _ 13, OMA.k _ 11, OMA.k _ 11, OMA.k _ 13, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3501 : ∀ n : ℕ, 3501 ≤ n → n ≤ 4000 → Odd n → 
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 31, OMA.k _ 7, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 29, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 19, OMA.k _ 2,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 13, OMA.k _ 2, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11,
    OMA.k _ 5, OMA.k _ 13, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 31, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 13, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 43, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 19, OMA.k _ 7, OMA.k _ 11,
    OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 37, OMA.k _ 5, OMA.k _ 17, OMA.k _ 7, OMA.k _ 2,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 23, OMA.k _ 7,
    OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 19, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 31, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 37, OMA.k _ 7, OMA.k _ 11,
    OMA.k _ 19, OMA.k _ 13, OMA.k _ 11, OMA.k _ 31, OMA.k _ 2, OMA.k _ 3, OMA.k _ 73, OMA.k _ 2,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 11,
    OMA.k _ 41, OMA.k _ 13, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 13, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 17, OMA.k _ 5,
    OMA.k _ 19, OMA.k _ 7, OMA.k _ 29, OMA.k _ 13, OMA.k _ 23, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 19, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 41, OMA.k _ 7, OMA.k _ 17,
    OMA.k _ 11, OMA.k _ 19, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 23, OMA.k _ 5, OMA.k _ 31,
    OMA.k _ 7, OMA.k _ 47, OMA.k _ 19, OMA.k _ 29, OMA.k _ 11, OMA.k _ 31, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 37, OMA.k _ 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4001 : ∀ n : ℕ, 4001 ≤ n → n ≤ 4500 → Odd n → 
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 17, OMA.k _ 7, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 13, OMA.k _ 7, OMA.k _ 11, OMA.k _ 13, OMA.k _ 13,
    OMA.k _ 11, OMA.k _ 19, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 31, OMA.k _ 7, OMA.k _ 11, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 31, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 17, OMA.k _ 7, OMA.k _ 2,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 19,
    OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 37, OMA.k _ 7, OMA.k _ 17,
    OMA.k _ 19, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 11,
    OMA.k _ 19, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 31, OMA.k _ 7,
    OMA.k _ 17, OMA.k _ 19, OMA.k _ 19, OMA.k _ 11, OMA.k _ 31, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 41, OMA.k _ 5, OMA.k _ 37, OMA.k _ 2, OMA.k _ 3, OMA.k _ 31, OMA.k _ 2, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 61, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 11, OMA.k _ 5, OMA.k _ 13, OMA.k _ 7, OMA.k _ 41, OMA.k _ 13, OMA.k _ 17, OMA.k _ 11,
    OMA.k _ 19, OMA.k _ 13, OMA.k _ 41, OMA.k _ 19, OMA.k _ 23, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19,
    OMA.k _ 5, OMA.k _ 43, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 37, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 61, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 7, OMA.k _ 13, OMA.k _ 17, OMA.k _ 61, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 23, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 13, OMA.k _ 5, OMA.k _ 29, OMA.k _ 7, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 41, OMA.k _ 79, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 17, OMA.k _ 7, OMA.k _ 11,
    OMA.k _ 17, OMA.k _ 13, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4501 : ∀ n : ℕ, 4501 ≤ n → n ≤ 5000 → Odd n → 
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 19, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 11, OMA.k _ 11, OMA.k _ 13, OMA.k _ 11,
    OMA.k _ 17, OMA.k _ 13, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 31, OMA.k _ 7, OMA.k _ 11, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 37, OMA.k _ 5,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 61, OMA.k _ 7, OMA.k _ 11, OMA.k _ 19, OMA.k _ 13, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 43, OMA.k _ 7, OMA.k _ 17, OMA.k _ 61, OMA.k _ 2,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 17, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 23, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 29, OMA.k _ 7, OMA.k _ 23, OMA.k _ 29,
    OMA.k _ 37, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 13, OMA.k _ 11, OMA.k _ 31,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 17, OMA.k _ 5,
    OMA.k _ 19, OMA.k _ 7, OMA.k _ 23, OMA.k _ 13, OMA.k _ 23, OMA.k _ 11, OMA.k _ 31, OMA.k _ 13,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 23, OMA.k _ 7, OMA.k _ 17,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 5, OMA.k _ 13, OMA.k _ 7, OMA.k _ 17, OMA.k _ 31,
    OMA.k _ 17, OMA.k _ 11, OMA.k _ 19, OMA.k _ 13, OMA.k _ 23, OMA.k _ 31, OMA.k _ 23, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 37, OMA.k _ 2, OMA.k _ 3, OMA.k _ 31, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 29, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13,
    OMA.k _ 5, OMA.k _ 59, OMA.k _ 7, OMA.k _ 17, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 61, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 7, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 13, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 17, OMA.k _ 7, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 11, OMA.k _ 2, OMA.k _ 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5001 : ∀ n : ℕ, 5001 ≤ n → n ≤ 5500 → Odd n → 
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 2, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 23, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13,
    OMA.k _ 5, OMA.k _ 29, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 23, OMA.k _ 5, OMA.k _ 31, OMA.k _ 7, OMA.k _ 41, OMA.k _ 13, OMA.k _ 29,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 5, OMA.k _ 61, OMA.k _ 7, OMA.k _ 11, OMA.k _ 19, OMA.k _ 13, OMA.k _ 11, OMA.k _ 31,
    OMA.k _ 13, OMA.k _ 17, OMA.k _ 31, OMA.k _ 2, OMA.k _ 3, OMA.k _ 37, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 23, OMA.k _ 7, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 17, OMA.k _ 5, OMA.k _ 19,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5,
    OMA.k _ 19, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 37, OMA.k _ 7,
    OMA.k _ 23, OMA.k _ 19, OMA.k _ 29, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 11, OMA.k _ 11,
    OMA.k _ 13, OMA.k _ 11, OMA.k _ 17, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5,
    OMA.k _ 23, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 67, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 59, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 47, OMA.k _ 7, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 5, OMA.k _ 13,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 13, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 41, OMA.k _ 7, OMA.k _ 17,
    OMA.k _ 11, OMA.k _ 19, OMA.k _ 11, OMA.k _ 47, OMA.k _ 13, OMA.k _ 23, OMA.k _ 17, OMA.k _ 37,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 31, OMA.k _ 7,
    OMA.k _ 11, OMA.k _ 13, OMA.k _ 13, OMA.k _ 11, OMA.k _ 37, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19,
    OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 23,
    OMA.k _ 7, OMA.k _ 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5501 : ∀ n : ℕ, 5501 ≤ n → n ≤ 6000 → Odd n → 
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 11, OMA.k _ 13, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 5, OMA.k _ 41, OMA.k _ 7, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 13,
    OMA.k _ 11, OMA.k _ 37, OMA.k _ 11, OMA.k _ 17, OMA.k _ 13, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 17, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 31, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 31, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 13, OMA.k _ 23, OMA.k _ 19,
    OMA.k _ 11, OMA.k _ 17, OMA.k _ 13, OMA.k _ 19, OMA.k _ 29, OMA.k _ 61, OMA.k _ 17, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 29, OMA.k _ 5, OMA.k _ 31, OMA.k _ 7, OMA.k _ 29, OMA.k _ 61, OMA.k _ 2,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 13, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 31, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 13, OMA.k _ 5, OMA.k _ 31, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 23, OMA.k _ 7, OMA.k _ 11, OMA.k _ 17, OMA.k _ 13, OMA.k _ 11,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 61, OMA.k _ 7, OMA.k _ 11, OMA.k _ 13, OMA.k _ 13, OMA.k _ 11,
    OMA.k _ 31, OMA.k _ 13, OMA.k _ 17, OMA.k _ 19, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 37, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 29, OMA.k _ 5, OMA.k _ 31,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 5, OMA.k _ 13, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19,
    OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 13, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 2,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 23, OMA.k _ 19,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 17,
    OMA.k _ 7, OMA.k _ 11, OMA.k _ 41, OMA.k _ 13, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 29, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 43,
    OMA.k _ 5, OMA.k _ 41, OMA.k _ 7, OMA.k _ 29, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 5,
    OMA.k _ 13, OMA.k _ 7, OMA.k _ 23, OMA.k _ 37, OMA.k _ 17, OMA.k _ 11, OMA.k _ 19, OMA.k _ 13,
    OMA.k _ 29, OMA.k _ 43, OMA.k _ 2, OMA.k _ 3, OMA.k _ 31, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 5, OMA.k _ 23]

end OMA.Sol_oeis_a269329_R1_H2_R1_H2_R1_H2

open OMA.Sol_oeis_a269329_R1_H2_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a269329_R1_H2_R1_H2_R1.H2 := by
  intro n h1 h2 x0
  by_cases c3001 : n ≤ 3500
  · exact C3001 n (by omega) c3001 x0
  by_cases c3501 : n ≤ 4000
  · exact C3501 n (by omega) c3501 x0
  by_cases c4001 : n ≤ 4500
  · exact C4001 n (by omega) c4001 x0
  by_cases c4501 : n ≤ 5000
  · exact C4501 n (by omega) c4501 x0
  by_cases c5001 : n ≤ 5500
  · exact C5001 n (by omega) c5001 x0
  exact C5501 n (by omega) h2 x0
