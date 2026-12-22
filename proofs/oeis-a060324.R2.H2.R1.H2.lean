import OMAReductions.R_oeis_a060324_R2_H2_R1
import Mathlib

open  OMA.R_oeis_a060324_R2_H2_R1 in
theorem OMA.k (n q : ℕ) (h : OMA.S_oeis_a060324.Good n q := by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩) :
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := ⟨q, h⟩


namespace OMA.Sol_oeis_a060324_R2_H2_R1_H2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5001 : ∀ n : ℕ, 5001 ≤ n → n ≤ 5500 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 17, OMA.k _ 3, OMA.k _ 5, OMA.k _ 11, OMA.k _ 11, OMA.k _ 7, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 13, OMA.k _ 5, OMA.k _ 11, OMA.k _ 5, OMA.k _ 41, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 13, OMA.k _ 3, OMA.k _ 29, OMA.k _ 13, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 13, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7,
    OMA.k _ 83, OMA.k _ 5, OMA.k _ 13, OMA.k _ 41, OMA.k _ 19, OMA.k _ 7, OMA.k _ 5, OMA.k _ 11,
    OMA.k _ 31, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 3, OMA.k _ 31, OMA.k _ 11, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 19, OMA.k _ 5, OMA.k _ 11, OMA.k _ 3, OMA.k _ 47, OMA.k _ 11, OMA.k _ 17,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 11, OMA.k _ 5, OMA.k _ 3, OMA.k _ 29, OMA.k _ 19,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 13, OMA.k _ 5, OMA.k _ 11, OMA.k _ 11, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 5, OMA.k _ 5, OMA.k _ 17, OMA.k _ 3, OMA.k _ 13, OMA.k _ 3,
    OMA.k _ 17, OMA.k _ 13, OMA.k _ 5, OMA.k _ 11, OMA.k _ 11, OMA.k _ 5, OMA.k _ 17, OMA.k _ 13,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 41, OMA.k _ 11, OMA.k _ 3, OMA.k _ 7, OMA.k _ 3, OMA.k _ 41,
    OMA.k _ 13, OMA.k _ 3, OMA.k _ 23, OMA.k _ 5, OMA.k _ 5, OMA.k _ 23, OMA.k _ 19, OMA.k _ 11,
    OMA.k _ 11, OMA.k _ 5, OMA.k _ 7, OMA.k _ 5, OMA.k _ 7, OMA.k _ 11, OMA.k _ 11, OMA.k _ 23,
    OMA.k _ 5, OMA.k _ 3, OMA.k _ 11, OMA.k _ 17, OMA.k _ 47, OMA.k _ 5, OMA.k _ 3, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 47, OMA.k _ 5, OMA.k _ 5, OMA.k _ 11, OMA.k _ 19, OMA.k _ 3,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 11, OMA.k _ 13, OMA.k _ 3, OMA.k _ 3, OMA.k _ 17,
    OMA.k _ 29, OMA.k _ 23, OMA.k _ 5, OMA.k _ 3, OMA.k _ 11, OMA.k _ 19, OMA.k _ 13, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 3, OMA.k _ 13, OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 3, OMA.k _ 11, OMA.k _ 3, OMA.k _ 17, OMA.k _ 7, OMA.k _ 13, OMA.k _ 41, OMA.k _ 11,
    OMA.k _ 29, OMA.k _ 3, OMA.k _ 13, OMA.k _ 53, OMA.k _ 83, OMA.k _ 5, OMA.k _ 3, OMA.k _ 107,
    OMA.k _ 5, OMA.k _ 3, OMA.k _ 11, OMA.k _ 7, OMA.k _ 5, OMA.k _ 3, OMA.k _ 13, OMA.k _ 11,
    OMA.k _ 89, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 17, OMA.k _ 17, OMA.k _ 59, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 17, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 5, OMA.k _ 11, OMA.k _ 3, OMA.k _ 17, OMA.k _ 5, OMA.k _ 3,
    OMA.k _ 29, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 17, OMA.k _ 13,
    OMA.k _ 7, OMA.k _ 11, OMA.k _ 11, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 29, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 41, OMA.k _ 7, OMA.k _ 17,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 13, OMA.k _ 19, OMA.k _ 101, OMA.k _ 17,
    OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 19, OMA.k _ 11, OMA.k _ 7, OMA.k _ 11, OMA.k _ 23,
    OMA.k _ 17, OMA.k _ 13, OMA.k _ 23, OMA.k _ 5, OMA.k _ 11, OMA.k _ 5, OMA.k _ 13, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5501 : ∀ n : ℕ, 5501 ≤ n → n ≤ 6000 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 17, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 11, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 7, OMA.k _ 3, OMA.k _ 11, OMA.k _ 11, OMA.k _ 3, OMA.k _ 17, OMA.k _ 19,
    OMA.k _ 11, OMA.k _ 13, OMA.k _ 5, OMA.k _ 5, OMA.k _ 11, OMA.k _ 5, OMA.k _ 47, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 29, OMA.k _ 5, OMA.k _ 3, OMA.k _ 3, OMA.k _ 13, OMA.k _ 3, OMA.k _ 11,
    OMA.k _ 7, OMA.k _ 17, OMA.k _ 23, OMA.k _ 5, OMA.k _ 5, OMA.k _ 29, OMA.k _ 13, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 11, OMA.k _ 5, OMA.k _ 5, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7,
    OMA.k _ 43, OMA.k _ 29, OMA.k _ 19, OMA.k _ 5, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 11,
    OMA.k _ 5, OMA.k _ 37, OMA.k _ 3, OMA.k _ 5, OMA.k _ 61, OMA.k _ 17, OMA.k _ 7, OMA.k _ 3,
    OMA.k _ 23, OMA.k _ 11, OMA.k _ 5, OMA.k _ 23, OMA.k _ 23, OMA.k _ 3, OMA.k _ 5, OMA.k _ 29,
    OMA.k _ 3, OMA.k _ 3, OMA.k _ 7, OMA.k _ 13, OMA.k _ 149, OMA.k _ 13, OMA.k _ 3, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 11, OMA.k _ 13, OMA.k _ 3, OMA.k _ 29, OMA.k _ 19, OMA.k _ 17,
    OMA.k _ 5, OMA.k _ 19, OMA.k _ 3, OMA.k _ 41, OMA.k _ 13, OMA.k _ 3, OMA.k _ 59, OMA.k _ 11,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 19, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 3, OMA.k _ 29, OMA.k _ 11, OMA.k _ 7, OMA.k _ 11, OMA.k _ 5, OMA.k _ 29,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 11, OMA.k _ 37, OMA.k _ 3, OMA.k _ 3, OMA.k _ 19,
    OMA.k _ 3, OMA.k _ 41, OMA.k _ 29, OMA.k _ 7, OMA.k _ 3, OMA.k _ 11, OMA.k _ 5, OMA.k _ 47,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 23, OMA.k _ 5, OMA.k _ 11, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 7, OMA.k _ 5, OMA.k _ 11, OMA.k _ 5, OMA.k _ 17, OMA.k _ 3, OMA.k _ 37,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 7, OMA.k _ 13, OMA.k _ 3, OMA.k _ 11, OMA.k _ 41, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 19, OMA.k _ 23, OMA.k _ 7, OMA.k _ 3,
    OMA.k _ 59, OMA.k _ 11, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 47, OMA.k _ 7,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 5, OMA.k _ 5, OMA.k _ 23, OMA.k _ 17, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 41, OMA.k _ 11, OMA.k _ 137, OMA.k _ 19, OMA.k _ 19, OMA.k _ 29, OMA.k _ 11, OMA.k _ 3,
    OMA.k _ 3, OMA.k _ 29, OMA.k _ 7, OMA.k _ 3, OMA.k _ 7, OMA.k _ 13, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 23, OMA.k _ 23, OMA.k _ 3, OMA.k _ 29, OMA.k _ 7, OMA.k _ 7, OMA.k _ 11,
    OMA.k _ 13, OMA.k _ 7, OMA.k _ 53, OMA.k _ 5, OMA.k _ 17, OMA.k _ 53, OMA.k _ 5, OMA.k _ 11,
    OMA.k _ 5, OMA.k _ 13, OMA.k _ 3, OMA.k _ 29, OMA.k _ 7, OMA.k _ 7, OMA.k _ 11, OMA.k _ 11,
    OMA.k _ 7, OMA.k _ 11, OMA.k _ 7, OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 23, OMA.k _ 23,
    OMA.k _ 19, OMA.k _ 5, OMA.k _ 17, OMA.k _ 19, OMA.k _ 5, OMA.k _ 3, OMA.k _ 41, OMA.k _ 17,
    OMA.k _ 29, OMA.k _ 5, OMA.k _ 19, OMA.k _ 11, OMA.k _ 5, OMA.k _ 13, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6001 : ∀ n : ℕ, 6001 ≤ n → n ≤ 6500 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 53, OMA.k _ 5, OMA.k _ 3, OMA.k _ 23, OMA.k _ 17, OMA.k _ 3, OMA.k _ 13,
    OMA.k _ 7, OMA.k _ 23, OMA.k _ 11, OMA.k _ 3, OMA.k _ 3, OMA.k _ 13, OMA.k _ 3, OMA.k _ 71,
    OMA.k _ 7, OMA.k _ 23, OMA.k _ 5, OMA.k _ 19, OMA.k _ 7, OMA.k _ 23, OMA.k _ 23, OMA.k _ 3,
    OMA.k _ 29, OMA.k _ 5, OMA.k _ 3, OMA.k _ 59, OMA.k _ 37, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 29, OMA.k _ 19, OMA.k _ 23, OMA.k _ 13, OMA.k _ 13, OMA.k _ 11,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 5, OMA.k _ 7, OMA.k _ 11, OMA.k _ 239, OMA.k _ 11, OMA.k _ 3,
    OMA.k _ 3, OMA.k _ 31, OMA.k _ 29, OMA.k _ 23, OMA.k _ 7, OMA.k _ 3, OMA.k _ 41, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 11, OMA.k _ 23, OMA.k _ 5, OMA.k _ 37, OMA.k _ 53, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 11, OMA.k _ 43, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 19,
    OMA.k _ 3, OMA.k _ 13, OMA.k _ 19, OMA.k _ 17, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 11,
    OMA.k _ 11, OMA.k _ 23, OMA.k _ 17, OMA.k _ 3, OMA.k _ 89, OMA.k _ 5, OMA.k _ 3, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 29, OMA.k _ 13, OMA.k _ 5, OMA.k _ 11, OMA.k _ 43, OMA.k _ 31,
    OMA.k _ 3, OMA.k _ 29, OMA.k _ 7, OMA.k _ 5, OMA.k _ 17, OMA.k _ 11, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 19, OMA.k _ 5, OMA.k _ 11, OMA.k _ 3, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 17,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 3, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 11,
    OMA.k _ 47, OMA.k _ 7, OMA.k _ 3, OMA.k _ 3, OMA.k _ 29, OMA.k _ 5, OMA.k _ 11, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 41, OMA.k _ 7, OMA.k _ 47, OMA.k _ 5, OMA.k _ 19, OMA.k _ 11,
    OMA.k _ 13, OMA.k _ 17, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 23, OMA.k _ 7, OMA.k _ 31,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 3, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 17, OMA.k _ 11,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 11, OMA.k _ 5, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 23,
    OMA.k _ 7, OMA.k _ 13, OMA.k _ 149, OMA.k _ 7, OMA.k _ 3, OMA.k _ 17, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 19, OMA.k _ 37, OMA.k _ 11, OMA.k _ 13, OMA.k _ 5, OMA.k _ 11, OMA.k _ 17,
    OMA.k _ 23, OMA.k _ 3, OMA.k _ 7, OMA.k _ 11, OMA.k _ 5, OMA.k _ 19, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 41, OMA.k _ 5, OMA.k _ 17, OMA.k _ 5, OMA.k _ 5, OMA.k _ 3,
    OMA.k _ 23, OMA.k _ 31, OMA.k _ 5, OMA.k _ 5, OMA.k _ 19, OMA.k _ 13, OMA.k _ 3, OMA.k _ 73,
    OMA.k _ 5, OMA.k _ 3, OMA.k _ 67, OMA.k _ 7, OMA.k _ 11, OMA.k _ 5, OMA.k _ 3, OMA.k _ 23,
    OMA.k _ 13, OMA.k _ 3, OMA.k _ 41, OMA.k _ 29, OMA.k _ 7, OMA.k _ 29, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 11, OMA.k _ 17, OMA.k _ 5, OMA.k _ 3, OMA.k _ 7, OMA.k _ 3, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 19, OMA.k _ 5, OMA.k _ 7, OMA.k _ 23, OMA.k _ 3, OMA.k _ 13, OMA.k _ 41, OMA.k _ 47,
    OMA.k _ 13, OMA.k _ 7, OMA.k _ 3, OMA.k _ 19, OMA.k _ 7, OMA.k _ 113, OMA.k _ 11, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 17, OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 23, OMA.k _ 13,
    OMA.k _ 37, OMA.k _ 59, OMA.k _ 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6501 : ∀ n : ℕ, 6501 ≤ n → n ≤ 7000 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 3, OMA.k _ 17, OMA.k _ 11, OMA.k _ 5, OMA.k _ 59, OMA.k _ 13, OMA.k _ 7,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 5, OMA.k _ 3, OMA.k _ 7, OMA.k _ 3, OMA.k _ 3, OMA.k _ 11,
    OMA.k _ 13, OMA.k _ 47, OMA.k _ 5, OMA.k _ 23, OMA.k _ 5, OMA.k _ 13, OMA.k _ 3, OMA.k _ 11,
    OMA.k _ 23, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 17, OMA.k _ 3, OMA.k _ 11, OMA.k _ 37,
    OMA.k _ 3, OMA.k _ 11, OMA.k _ 3, OMA.k _ 41, OMA.k _ 7, OMA.k _ 7, OMA.k _ 23, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 17, OMA.k _ 17, OMA.k _ 3, OMA.k _ 3, OMA.k _ 7, OMA.k _ 7, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 3, OMA.k _ 11, OMA.k _ 7, OMA.k _ 19, OMA.k _ 11, OMA.k _ 11, OMA.k _ 41,
    OMA.k _ 23, OMA.k _ 7, OMA.k _ 3, OMA.k _ 71, OMA.k _ 7, OMA.k _ 7, OMA.k _ 29, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 17, OMA.k _ 7, OMA.k _ 13, OMA.k _ 3, OMA.k _ 5, OMA.k _ 31, OMA.k _ 11,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 41, OMA.k _ 67, OMA.k _ 11, OMA.k _ 23, OMA.k _ 5, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 13, OMA.k _ 13, OMA.k _ 5, OMA.k _ 13, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 59, OMA.k _ 11, OMA.k _ 3, OMA.k _ 3, OMA.k _ 7, OMA.k _ 29, OMA.k _ 17,
    OMA.k _ 7, OMA.k _ 13, OMA.k _ 5, OMA.k _ 11, OMA.k _ 5, OMA.k _ 47, OMA.k _ 7, OMA.k _ 7,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 19, OMA.k _ 5, OMA.k _ 5, OMA.k _ 11, OMA.k _ 11, OMA.k _ 11,
    OMA.k _ 3, OMA.k _ 53, OMA.k _ 5, OMA.k _ 7, OMA.k _ 17, OMA.k _ 13, OMA.k _ 11, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 23, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 13, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 17, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 11, OMA.k _ 3, OMA.k _ 17, OMA.k _ 11, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 53, OMA.k _ 7, OMA.k _ 41, OMA.k _ 13, OMA.k _ 3, OMA.k _ 11, OMA.k _ 19, OMA.k _ 11,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 5, OMA.k _ 17, OMA.k _ 7, OMA.k _ 3, OMA.k _ 29,
    OMA.k _ 17, OMA.k _ 3, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 23,
    OMA.k _ 7, OMA.k _ 13, OMA.k _ 11, OMA.k _ 7, OMA.k _ 5, OMA.k _ 11, OMA.k _ 5, OMA.k _ 19,
    OMA.k _ 29, OMA.k _ 5, OMA.k _ 37, OMA.k _ 3, OMA.k _ 11, OMA.k _ 13, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 17, OMA.k _ 7, OMA.k _ 11, OMA.k _ 23, OMA.k _ 17, OMA.k _ 11,
    OMA.k _ 19, OMA.k _ 3, OMA.k _ 23, OMA.k _ 5, OMA.k _ 7, OMA.k _ 5, OMA.k _ 23, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 7, OMA.k _ 3, OMA.k _ 23, OMA.k _ 11, OMA.k _ 5, OMA.k _ 29, OMA.k _ 17,
    OMA.k _ 41, OMA.k _ 11, OMA.k _ 5, OMA.k _ 13, OMA.k _ 3, OMA.k _ 5, OMA.k _ 23, OMA.k _ 17,
    OMA.k _ 41, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 23, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 29, OMA.k _ 3, OMA.k _ 23, OMA.k _ 5, OMA.k _ 3, OMA.k _ 17, OMA.k _ 13,
    OMA.k _ 3, OMA.k _ 11, OMA.k _ 5, OMA.k _ 5, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 53,
    OMA.k _ 17, OMA.k _ 19, OMA.k _ 5, OMA.k _ 13, OMA.k _ 3, OMA.k _ 29, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7001 : ∀ n : ℕ, 7001 ≤ n → n ≤ 7500 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 11, OMA.k _ 5, OMA.k _ 3, OMA.k _ 3, OMA.k _ 67, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 17, OMA.k _ 7, OMA.k _ 13, OMA.k _ 3, OMA.k _ 13, OMA.k _ 11, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 13, OMA.k _ 3, OMA.k _ 3, OMA.k _ 43, OMA.k _ 19, OMA.k _ 11, OMA.k _ 7,
    OMA.k _ 7, OMA.k _ 23, OMA.k _ 11, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 13, OMA.k _ 7, OMA.k _ 5, OMA.k _ 31, OMA.k _ 5, OMA.k _ 11, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 17, OMA.k _ 3, OMA.k _ 3, OMA.k _ 11, OMA.k _ 5, OMA.k _ 131, OMA.k _ 11,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 11, OMA.k _ 5, OMA.k _ 3, OMA.k _ 11,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 5, OMA.k _ 11, OMA.k _ 3, OMA.k _ 11, OMA.k _ 11, OMA.k _ 3,
    OMA.k _ 3, OMA.k _ 13, OMA.k _ 7, OMA.k _ 3, OMA.k _ 7, OMA.k _ 3, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 47, OMA.k _ 5, OMA.k _ 31, OMA.k _ 5, OMA.k _ 7, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 29, OMA.k _ 17, OMA.k _ 3, OMA.k _ 17, OMA.k _ 19, OMA.k _ 11, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 29, OMA.k _ 17, OMA.k _ 31, OMA.k _ 23, OMA.k _ 29, OMA.k _ 19,
    OMA.k _ 37, OMA.k _ 3, OMA.k _ 13, OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 47, OMA.k _ 83,
    OMA.k _ 13, OMA.k _ 19, OMA.k _ 17, OMA.k _ 7, OMA.k _ 5, OMA.k _ 101, OMA.k _ 11, OMA.k _ 19,
    OMA.k _ 17, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 11, OMA.k _ 5, OMA.k _ 17,
    OMA.k _ 3, OMA.k _ 11, OMA.k _ 13, OMA.k _ 5, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 11,
    OMA.k _ 19, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 3, OMA.k _ 17, OMA.k _ 3,
    OMA.k _ 47, OMA.k _ 11, OMA.k _ 13, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 47, OMA.k _ 13,
    OMA.k _ 7, OMA.k _ 11, OMA.k _ 5, OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 11, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 29, OMA.k _ 17, OMA.k _ 5, OMA.k _ 5, OMA.k _ 47, OMA.k _ 5, OMA.k _ 3,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 3, OMA.k _ 17, OMA.k _ 13, OMA.k _ 3, OMA.k _ 29, OMA.k _ 11,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 19, OMA.k _ 19, OMA.k _ 3, OMA.k _ 17, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 3, OMA.k _ 23, OMA.k _ 5, OMA.k _ 11, OMA.k _ 5, OMA.k _ 13, OMA.k _ 3,
    OMA.k _ 17, OMA.k _ 11, OMA.k _ 11, OMA.k _ 23, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 59,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 7, OMA.k _ 11, OMA.k _ 5, OMA.k _ 29, OMA.k _ 29, OMA.k _ 53,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 11, OMA.k _ 19, OMA.k _ 3,
    OMA.k _ 53, OMA.k _ 13, OMA.k _ 5, OMA.k _ 5, OMA.k _ 13, OMA.k _ 5, OMA.k _ 47, OMA.k _ 11,
    OMA.k _ 11, OMA.k _ 3, OMA.k _ 17, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 29, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 3, OMA.k _ 11, OMA.k _ 13, OMA.k _ 17, OMA.k _ 41, OMA.k _ 13, OMA.k _ 19,
    OMA.k _ 29, OMA.k _ 7, OMA.k _ 5, OMA.k _ 3, OMA.k _ 11, OMA.k _ 11, OMA.k _ 17, OMA.k _ 11,
    OMA.k _ 11, OMA.k _ 29]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7501 : ∀ n : ℕ, 7501 ≤ n → n ≤ 8000 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 11, OMA.k _ 3, OMA.k _ 11, OMA.k _ 13, OMA.k _ 5, OMA.k _ 17, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 11, OMA.k _ 11, OMA.k _ 7, OMA.k _ 3, OMA.k _ 17, OMA.k _ 5, OMA.k _ 101,
    OMA.k _ 11, OMA.k _ 5, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 47, OMA.k _ 7, OMA.k _ 67,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 29, OMA.k _ 11,
    OMA.k _ 5, OMA.k _ 3, OMA.k _ 11, OMA.k _ 5, OMA.k _ 17, OMA.k _ 23, OMA.k _ 19, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 31, OMA.k _ 3, OMA.k _ 13, OMA.k _ 17, OMA.k _ 3, OMA.k _ 31,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 59, OMA.k _ 13, OMA.k _ 3, OMA.k _ 11,
    OMA.k _ 19, OMA.k _ 7, OMA.k _ 11, OMA.k _ 13, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 11,
    OMA.k _ 17, OMA.k _ 5, OMA.k _ 13, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 41, OMA.k _ 13,
    OMA.k _ 5, OMA.k _ 3, OMA.k _ 17, OMA.k _ 5, OMA.k _ 11, OMA.k _ 17, OMA.k _ 11, OMA.k _ 17,
    OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 37, OMA.k _ 7, OMA.k _ 11, OMA.k _ 11, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 7, OMA.k _ 5, OMA.k _ 11, OMA.k _ 3, OMA.k _ 149, OMA.k _ 5,
    OMA.k _ 13, OMA.k _ 11, OMA.k _ 7, OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 17,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 11, OMA.k _ 17, OMA.k _ 13, OMA.k _ 3, OMA.k _ 7, OMA.k _ 29,
    OMA.k _ 11, OMA.k _ 7, OMA.k _ 3, OMA.k _ 17, OMA.k _ 13, OMA.k _ 7, OMA.k _ 23, OMA.k _ 13,
    OMA.k _ 3, OMA.k _ 11, OMA.k _ 7, OMA.k _ 11, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 29,
    OMA.k _ 11, OMA.k _ 3, OMA.k _ 5, OMA.k _ 11, OMA.k _ 19, OMA.k _ 3, OMA.k _ 13, OMA.k _ 3,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 7, OMA.k _ 5, OMA.k _ 5, OMA.k _ 11, OMA.k _ 17, OMA.k _ 17,
    OMA.k _ 5, OMA.k _ 3, OMA.k _ 11, OMA.k _ 5, OMA.k _ 23, OMA.k _ 5, OMA.k _ 3, OMA.k _ 3,
    OMA.k _ 11, OMA.k _ 11, OMA.k _ 17, OMA.k _ 29, OMA.k _ 3, OMA.k _ 29, OMA.k _ 11, OMA.k _ 5,
    OMA.k _ 83, OMA.k _ 13, OMA.k _ 17, OMA.k _ 41, OMA.k _ 5, OMA.k _ 3, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 13, OMA.k _ 17, OMA.k _ 5, OMA.k _ 41, OMA.k _ 11, OMA.k _ 11, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 41, OMA.k _ 11, OMA.k _ 17, OMA.k _ 5, OMA.k _ 23, OMA.k _ 71, OMA.k _ 7, OMA.k _ 29,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 41, OMA.k _ 7, OMA.k _ 13, OMA.k _ 23, OMA.k _ 5,
    OMA.k _ 31, OMA.k _ 11, OMA.k _ 5, OMA.k _ 41, OMA.k _ 3, OMA.k _ 11, OMA.k _ 3, OMA.k _ 17,
    OMA.k _ 17, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 13, OMA.k _ 3, OMA.k _ 13, OMA.k _ 47,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 29, OMA.k _ 11, OMA.k _ 7, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 5, OMA.k _ 41, OMA.k _ 7, OMA.k _ 5, OMA.k _ 29, OMA.k _ 5, OMA.k _ 7, OMA.k _ 11,
    OMA.k _ 5, OMA.k _ 3, OMA.k _ 11, OMA.k _ 29, OMA.k _ 3, OMA.k _ 3, OMA.k _ 7, OMA.k _ 3,
    OMA.k _ 11, OMA.k _ 13, OMA.k _ 7, OMA.k _ 11, OMA.k _ 19, OMA.k _ 5, OMA.k _ 3, OMA.k _ 17,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 11]

end OMA.Sol_oeis_a060324_R2_H2_R1_H2

open OMA.Sol_oeis_a060324_R2_H2_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a060324_R2_H2_R1.H2 := by
  intro n h1 h2 x0
  by_cases c5001 : n ≤ 5500
  · exact C5001 n (by omega) c5001 x0
  by_cases c5501 : n ≤ 6000
  · exact C5501 n (by omega) c5501 x0
  by_cases c6001 : n ≤ 6500
  · exact C6001 n (by omega) c6001 x0
  by_cases c6501 : n ≤ 7000
  · exact C6501 n (by omega) c6501 x0
  by_cases c7001 : n ≤ 7500
  · exact C7001 n (by omega) c7001 x0
  exact C7501 n (by omega) h2 x0
