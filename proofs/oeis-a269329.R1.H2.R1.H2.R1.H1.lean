import OMAReductions.R_oeis_a269329_R1_H2_R1_H2_R1
import Mathlib

open  OMA.R_oeis_a269329_R1_H2_R1_H2_R1 in
theorem OMA.k (n p : ℕ) (h : 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) :
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := ⟨p, h⟩


namespace OMA.Sol_oeis_a269329_R1_H2_R1_H2_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C813 : ∀ n : ℕ, 813 ≤ n → n ≤ 1312 → Odd n → 
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | exact absurd x0 (by decide) | skip
  exacts [OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 2, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 11,
    OMA.k _ 7, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 11, OMA.k _ 11, OMA.k _ 13,
    OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 23, OMA.k _ 5, OMA.k _ 37, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 23, OMA.k _ 7, OMA.k _ 11, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 13, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 19, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 2,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 19,
    OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 2, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 31, OMA.k _ 7,
    OMA.k _ 11, OMA.k _ 13, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 19, OMA.k _ 7, OMA.k _ 11, OMA.k _ 19,
    OMA.k _ 13, OMA.k _ 11, OMA.k _ 31, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 31, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13,
    OMA.k _ 5, OMA.k _ 37, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 5,
    OMA.k _ 13, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 13, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5,
    OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 13,
    OMA.k _ 23, OMA.k _ 31, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1313 : ∀ n : ℕ, 1313 ≤ n → n ≤ 1812 → Odd n → 
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | exact absurd x0 (by decide) | skip
  exacts [OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 19, OMA.k _ 7, OMA.k _ 11,
    OMA.k _ 13, OMA.k _ 13, OMA.k _ 11, OMA.k _ 31, OMA.k _ 13, OMA.k _ 17, OMA.k _ 19, OMA.k _ 19,
    OMA.k _ 17, OMA.k _ 31, OMA.k _ 2, OMA.k _ 3, OMA.k _ 31, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 5,
    OMA.k _ 13, OMA.k _ 7, OMA.k _ 47, OMA.k _ 13, OMA.k _ 17, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13,
    OMA.k _ 5, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 67, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7,
    OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 19,
    OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 37, OMA.k _ 2, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13,
    OMA.k _ 5, OMA.k _ 17, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 23, OMA.k _ 5, OMA.k _ 31, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 29,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 23, OMA.k _ 7, OMA.k _ 23,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 7, OMA.k _ 13, OMA.k _ 17, OMA.k _ 19, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 7, OMA.k _ 11, OMA.k _ 37, OMA.k _ 11, OMA.k _ 11, OMA.k _ 13, OMA.k _ 13,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 67, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 2, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 37, OMA.k _ 5,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 19, OMA.k _ 7, OMA.k _ 11,
    OMA.k _ 79, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 11, OMA.k _ 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1813 : ∀ n : ℕ, 1813 ≤ n → n ≤ 2312 → Odd n → 
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | exact absurd x0 (by decide) | skip
  exacts [OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 43, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 61, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5,
    OMA.k _ 61, OMA.k _ 7, OMA.k _ 23, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 61, OMA.k _ 5,
    OMA.k _ 29, OMA.k _ 7, OMA.k _ 31, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 5, OMA.k _ 23, OMA.k _ 7, OMA.k _ 11, OMA.k _ 29, OMA.k _ 13, OMA.k _ 2, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 41, OMA.k _ 19, OMA.k _ 2,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 17, OMA.k _ 19,
    OMA.k _ 11, OMA.k _ 11, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 37, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 13, OMA.k _ 2, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 37, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 7, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 5, OMA.k _ 13,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 37, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 41,
    OMA.k _ 7, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 23,
    OMA.k _ 31, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 31,
    OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 31, OMA.k _ 7, OMA.k _ 17,
    OMA.k _ 13, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 19, OMA.k _ 7,
    OMA.k _ 17, OMA.k _ 43, OMA.k _ 19, OMA.k _ 11, OMA.k _ 31, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 31, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 11, OMA.k _ 5, OMA.k _ 13, OMA.k _ 7, OMA.k _ 17, OMA.k _ 13, OMA.k _ 2,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 11, OMA.k _ 5, OMA.k _ 13, OMA.k _ 7, OMA.k _ 23, OMA.k _ 13, OMA.k _ 2, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2313 : ∀ n : ℕ, 2313 ≤ n → n ≤ 2812 → Odd n → 
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | exact absurd x0 (by decide) | skip
  exacts [OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 17,
    OMA.k _ 31, OMA.k _ 11, OMA.k _ 11, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 37, OMA.k _ 2,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 11, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 31, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 23, OMA.k _ 7, OMA.k _ 11,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 17, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 7, OMA.k _ 13, OMA.k _ 11, OMA.k _ 19, OMA.k _ 11, OMA.k _ 17, OMA.k _ 13,
    OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 17, OMA.k _ 5, OMA.k _ 19, OMA.k _ 7, OMA.k _ 23,
    OMA.k _ 31, OMA.k _ 23, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 37, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 31, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 37,
    OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 13, OMA.k _ 7, OMA.k _ 11, OMA.k _ 13, OMA.k _ 13, OMA.k _ 11, OMA.k _ 19, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 17, OMA.k _ 7, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 29, OMA.k _ 31, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 13, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5,
    OMA.k _ 41, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 31, OMA.k _ 5, OMA.k _ 47, OMA.k _ 7,
    OMA.k _ 29, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11, OMA.k _ 5, OMA.k _ 13, OMA.k _ 2, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 5, OMA.k _ 19, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 31, OMA.k _ 5, OMA.k _ 17, OMA.k _ 7, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 11,
    OMA.k _ 5, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 37, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7,
    OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2813 : ∀ n : ℕ, 2813 ≤ n → n ≤ 3000 → Odd n → 
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | exact absurd x0 (by decide) | skip
  exacts [OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 11, OMA.k _ 61, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 13, OMA.k _ 5, OMA.k _ 17, OMA.k _ 7, OMA.k _ 17, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 11, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 11,
    OMA.k _ 7, OMA.k _ 13, OMA.k _ 11, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 17, OMA.k _ 5, OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 2,
    OMA.k _ 3, OMA.k _ 11, OMA.k _ 5, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 7, OMA.k _ 2, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 17, OMA.k _ 7,
    OMA.k _ 19, OMA.k _ 2, OMA.k _ 3, OMA.k _ 2, OMA.k _ 3, OMA.k _ 13, OMA.k _ 2, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 2, OMA.k _ 2, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7,
    OMA.k _ 17, OMA.k _ 13, OMA.k _ 11, OMA.k _ 11, OMA.k _ 13, OMA.k _ 13, OMA.k _ 23]

end OMA.Sol_oeis_a269329_R1_H2_R1_H2_R1_H1

open OMA.Sol_oeis_a269329_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a269329_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 x0
  by_cases c813 : n ≤ 1312
  · exact C813 n (by omega) c813 x0
  by_cases c1313 : n ≤ 1812
  · exact C1313 n (by omega) c1313 x0
  by_cases c1813 : n ≤ 2312
  · exact C1813 n (by omega) c1813 x0
  by_cases c2313 : n ≤ 2812
  · exact C2313 n (by omega) c2313 x0
  exact C2813 n (by omega) h2 x0
