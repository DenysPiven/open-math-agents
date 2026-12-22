import OMAReductions.R_oeis_a060324_R2_H2_R1
import Mathlib

open  OMA.R_oeis_a060324_R2_H2_R1 in
theorem OMA.k (n q : ℕ) (h : OMA.S_oeis_a060324.Good n q := by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩) :
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := ⟨q, h⟩


namespace OMA.Sol_oeis_a060324_R2_H2_R1_H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8001 : ∀ n : ℕ, 8001 ≤ n → n ≤ 8500 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 3, OMA.k _ 17, OMA.k _ 13, OMA.k _ 3, OMA.k _ 3,
    OMA.k _ 13, OMA.k _ 7, OMA.k _ 3, OMA.k _ 17, OMA.k _ 3, OMA.k _ 11, OMA.k _ 7, OMA.k _ 19,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 5, OMA.k _ 17, OMA.k _ 7, OMA.k _ 13, OMA.k _ 47, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 3, OMA.k _ 13, OMA.k _ 7, OMA.k _ 5, OMA.k _ 5, OMA.k _ 11, OMA.k _ 3,
    OMA.k _ 11, OMA.k _ 19, OMA.k _ 5, OMA.k _ 7, OMA.k _ 5, OMA.k _ 3, OMA.k _ 23, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 23, OMA.k _ 5, OMA.k _ 3, OMA.k _ 3, OMA.k _ 13,
    OMA.k _ 13, OMA.k _ 5, OMA.k _ 43, OMA.k _ 3, OMA.k _ 11, OMA.k _ 11, OMA.k _ 7, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 7, OMA.k _ 19, OMA.k _ 3, OMA.k _ 11, OMA.k _ 3,
    OMA.k _ 11, OMA.k _ 11, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 3, OMA.k _ 11, OMA.k _ 3, OMA.k _ 3, OMA.k _ 7, OMA.k _ 11, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 13, OMA.k _ 5, OMA.k _ 59, OMA.k _ 31, OMA.k _ 29, OMA.k _ 5, OMA.k _ 53,
    OMA.k _ 3, OMA.k _ 17, OMA.k _ 7, OMA.k _ 17, OMA.k _ 5, OMA.k _ 5, OMA.k _ 17, OMA.k _ 19,
    OMA.k _ 3, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 3, OMA.k _ 23, OMA.k _ 11, OMA.k _ 29,
    OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 23, OMA.k _ 11, OMA.k _ 17, OMA.k _ 17,
    OMA.k _ 71, OMA.k _ 29, OMA.k _ 7, OMA.k _ 17, OMA.k _ 17, OMA.k _ 3, OMA.k _ 41, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 11, OMA.k _ 3, OMA.k _ 59, OMA.k _ 13, OMA.k _ 19, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 7, OMA.k _ 11, OMA.k _ 7, OMA.k _ 41, OMA.k _ 53, OMA.k _ 5, OMA.k _ 3,
    OMA.k _ 3, OMA.k _ 13, OMA.k _ 3, OMA.k _ 11, OMA.k _ 11, OMA.k _ 5, OMA.k _ 23, OMA.k _ 29,
    OMA.k _ 19, OMA.k _ 41, OMA.k _ 5, OMA.k _ 3, OMA.k _ 11, OMA.k _ 17, OMA.k _ 3, OMA.k _ 3,
    OMA.k _ 13, OMA.k _ 43, OMA.k _ 5, OMA.k _ 19, OMA.k _ 5, OMA.k _ 23, OMA.k _ 13, OMA.k _ 41,
    OMA.k _ 53, OMA.k _ 5, OMA.k _ 13, OMA.k _ 11, OMA.k _ 17, OMA.k _ 11, OMA.k _ 3, OMA.k _ 11,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 23, OMA.k _ 23, OMA.k _ 5, OMA.k _ 29, OMA.k _ 5, OMA.k _ 3,
    OMA.k _ 43, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 13, OMA.k _ 5, OMA.k _ 7, OMA.k _ 11,
    OMA.k _ 41, OMA.k _ 13, OMA.k _ 37, OMA.k _ 41, OMA.k _ 5, OMA.k _ 5, OMA.k _ 29, OMA.k _ 13,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 29, OMA.k _ 13, OMA.k _ 3, OMA.k _ 11,
    OMA.k _ 11, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 11, OMA.k _ 17, OMA.k _ 13,
    OMA.k _ 29, OMA.k _ 5, OMA.k _ 11, OMA.k _ 107, OMA.k _ 5, OMA.k _ 13, OMA.k _ 29, OMA.k _ 7,
    OMA.k _ 13, OMA.k _ 3, OMA.k _ 29, OMA.k _ 7, OMA.k _ 17, OMA.k _ 37, OMA.k _ 7, OMA.k _ 11,
    OMA.k _ 17, OMA.k _ 7, OMA.k _ 3, OMA.k _ 13, OMA.k _ 3, OMA.k _ 5, OMA.k _ 11, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 53, OMA.k _ 7, OMA.k _ 5, OMA.k _ 11, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 41, OMA.k _ 47, OMA.k _ 7, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8501 : ∀ n : ℕ, 8501 ≤ n → n ≤ 9000 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 23, OMA.k _ 7, OMA.k _ 3, OMA.k _ 29, OMA.k _ 7, OMA.k _ 7, OMA.k _ 23,
    OMA.k _ 17, OMA.k _ 11, OMA.k _ 47, OMA.k _ 11, OMA.k _ 5, OMA.k _ 11, OMA.k _ 19, OMA.k _ 17,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 7, OMA.k _ 23, OMA.k _ 3, OMA.k _ 11,
    OMA.k _ 11, OMA.k _ 11, OMA.k _ 11, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 17, OMA.k _ 17,
    OMA.k _ 13, OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 31, OMA.k _ 17, OMA.k _ 23, OMA.k _ 5, OMA.k _ 7, OMA.k _ 11, OMA.k _ 7,
    OMA.k _ 23, OMA.k _ 5, OMA.k _ 5, OMA.k _ 3, OMA.k _ 47, OMA.k _ 23, OMA.k _ 31, OMA.k _ 11,
    OMA.k _ 19, OMA.k _ 7, OMA.k _ 17, OMA.k _ 23, OMA.k _ 5, OMA.k _ 3, OMA.k _ 13, OMA.k _ 3,
    OMA.k _ 29, OMA.k _ 7, OMA.k _ 13, OMA.k _ 5, OMA.k _ 11, OMA.k _ 11, OMA.k _ 17, OMA.k _ 7,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 41, OMA.k _ 5, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 17, OMA.k _ 19, OMA.k _ 3, OMA.k _ 11, OMA.k _ 3, OMA.k _ 17, OMA.k _ 43, OMA.k _ 7,
    OMA.k _ 41, OMA.k _ 11, OMA.k _ 7, OMA.k _ 17, OMA.k _ 7, OMA.k _ 3, OMA.k _ 3, OMA.k _ 19,
    OMA.k _ 3, OMA.k _ 23, OMA.k _ 29, OMA.k _ 5, OMA.k _ 29, OMA.k _ 19, OMA.k _ 7, OMA.k _ 3,
    OMA.k _ 31, OMA.k _ 5, OMA.k _ 3, OMA.k _ 17, OMA.k _ 5, OMA.k _ 5, OMA.k _ 5, OMA.k _ 3,
    OMA.k _ 17, OMA.k _ 13, OMA.k _ 5, OMA.k _ 71, OMA.k _ 7, OMA.k _ 19, OMA.k _ 3, OMA.k _ 23,
    OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 23, OMA.k _ 7, OMA.k _ 31, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 13, OMA.k _ 3, OMA.k _ 3, OMA.k _ 23, OMA.k _ 11,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 29, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 11, OMA.k _ 19, OMA.k _ 29,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 19, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3,
    OMA.k _ 101, OMA.k _ 13, OMA.k _ 3, OMA.k _ 11, OMA.k _ 59, OMA.k _ 5, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 3, OMA.k _ 41, OMA.k _ 19, OMA.k _ 3, OMA.k _ 113, OMA.k _ 5, OMA.k _ 11, OMA.k _ 5,
    OMA.k _ 19, OMA.k _ 5, OMA.k _ 3, OMA.k _ 13, OMA.k _ 11, OMA.k _ 11, OMA.k _ 37, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 11, OMA.k _ 3, OMA.k _ 7, OMA.k _ 3, OMA.k _ 29, OMA.k _ 17,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 19, OMA.k _ 17, OMA.k _ 23, OMA.k _ 7, OMA.k _ 11, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 17, OMA.k _ 11, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 13,
    OMA.k _ 11, OMA.k _ 23, OMA.k _ 17, OMA.k _ 29, OMA.k _ 43, OMA.k _ 5, OMA.k _ 11, OMA.k _ 41,
    OMA.k _ 11, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 11,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 19, OMA.k _ 23, OMA.k _ 7, OMA.k _ 13,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 11, OMA.k _ 5, OMA.k _ 37, OMA.k _ 13, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 11, OMA.k _ 11, OMA.k _ 3, OMA.k _ 17,
    OMA.k _ 13, OMA.k _ 19, OMA.k _ 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C9001 : ∀ n : ℕ, 9001 ≤ n → n ≤ 9500 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 11, OMA.k _ 3, OMA.k _ 23, OMA.k _ 13, OMA.k _ 11, OMA.k _ 11, OMA.k _ 7,
    OMA.k _ 11, OMA.k _ 3, OMA.k _ 19, OMA.k _ 3, OMA.k _ 17, OMA.k _ 13, OMA.k _ 3, OMA.k _ 11,
    OMA.k _ 13, OMA.k _ 3, OMA.k _ 17, OMA.k _ 13, OMA.k _ 19, OMA.k _ 41, OMA.k _ 13, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 13, OMA.k _ 23, OMA.k _ 17, OMA.k _ 23, OMA.k _ 11, OMA.k _ 19,
    OMA.k _ 3, OMA.k _ 17, OMA.k _ 5, OMA.k _ 5, OMA.k _ 53, OMA.k _ 5, OMA.k _ 3, OMA.k _ 3,
    OMA.k _ 11, OMA.k _ 7, OMA.k _ 5, OMA.k _ 7, OMA.k _ 5, OMA.k _ 17, OMA.k _ 7, OMA.k _ 13,
    OMA.k _ 11, OMA.k _ 5, OMA.k _ 17, OMA.k _ 11, OMA.k _ 5, OMA.k _ 5, OMA.k _ 41, OMA.k _ 7,
    OMA.k _ 11, OMA.k _ 3, OMA.k _ 11, OMA.k _ 3, OMA.k _ 5, OMA.k _ 11, OMA.k _ 43, OMA.k _ 17,
    OMA.k _ 43, OMA.k _ 5, OMA.k _ 3, OMA.k _ 7, OMA.k _ 7, OMA.k _ 41, OMA.k _ 5, OMA.k _ 3,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 41, OMA.k _ 13, OMA.k _ 5, OMA.k _ 11, OMA.k _ 5,
    OMA.k _ 31, OMA.k _ 3, OMA.k _ 7, OMA.k _ 19, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 5, OMA.k _ 31, OMA.k _ 17, OMA.k _ 3, OMA.k _ 31, OMA.k _ 29,
    OMA.k _ 11, OMA.k _ 47, OMA.k _ 3, OMA.k _ 3, OMA.k _ 19, OMA.k _ 7, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 29, OMA.k _ 41, OMA.k _ 31, OMA.k _ 13, OMA.k _ 23, OMA.k _ 11, OMA.k _ 5, OMA.k _ 11,
    OMA.k _ 5, OMA.k _ 3, OMA.k _ 23, OMA.k _ 5, OMA.k _ 3, OMA.k _ 3, OMA.k _ 11, OMA.k _ 3,
    OMA.k _ 17, OMA.k _ 37, OMA.k _ 5, OMA.k _ 3, OMA.k _ 13, OMA.k _ 61, OMA.k _ 3, OMA.k _ 53,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 29, OMA.k _ 23, OMA.k _ 5, OMA.k _ 13, OMA.k _ 11,
    OMA.k _ 7, OMA.k _ 43, OMA.k _ 17, OMA.k _ 5, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 11, OMA.k _ 3, OMA.k _ 11, OMA.k _ 29, OMA.k _ 5, OMA.k _ 11,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 23, OMA.k _ 7, OMA.k _ 3, OMA.k _ 17, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 7, OMA.k _ 29, OMA.k _ 5, OMA.k _ 3, OMA.k _ 41, OMA.k _ 13, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 41, OMA.k _ 11, OMA.k _ 3, OMA.k _ 19, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 23, OMA.k _ 17, OMA.k _ 13, OMA.k _ 19, OMA.k _ 29, OMA.k _ 7, OMA.k _ 7, OMA.k _ 23,
    OMA.k _ 11, OMA.k _ 19, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 3, OMA.k _ 59, OMA.k _ 11,
    OMA.k _ 17, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 11, OMA.k _ 3, OMA.k _ 3, OMA.k _ 23,
    OMA.k _ 5, OMA.k _ 17, OMA.k _ 5, OMA.k _ 3, OMA.k _ 23, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 3, OMA.k _ 3, OMA.k _ 11, OMA.k _ 7,
    OMA.k _ 11, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 23, OMA.k _ 13,
    OMA.k _ 5, OMA.k _ 17, OMA.k _ 13, OMA.k _ 3, OMA.k _ 17, OMA.k _ 19, OMA.k _ 29, OMA.k _ 41,
    OMA.k _ 7, OMA.k _ 17, OMA.k _ 23, OMA.k _ 5, OMA.k _ 7, OMA.k _ 53, OMA.k _ 23, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 19, OMA.k _ 5, OMA.k _ 5, OMA.k _ 5, OMA.k _ 17, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 13, OMA.k _ 3, OMA.k _ 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C9501 : ∀ n : ℕ, 9501 ≤ n → n ≤ 10000 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 13, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 17, OMA.k _ 13, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 17, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 23, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 107, OMA.k _ 11, OMA.k _ 5, OMA.k _ 11, OMA.k _ 23, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 13, OMA.k _ 17, OMA.k _ 17, OMA.k _ 7, OMA.k _ 3, OMA.k _ 41, OMA.k _ 7, OMA.k _ 7,
    OMA.k _ 47, OMA.k _ 5, OMA.k _ 19, OMA.k _ 5, OMA.k _ 13, OMA.k _ 17, OMA.k _ 3, OMA.k _ 13,
    OMA.k _ 7, OMA.k _ 53, OMA.k _ 13, OMA.k _ 7, OMA.k _ 59, OMA.k _ 11, OMA.k _ 61, OMA.k _ 3,
    OMA.k _ 17, OMA.k _ 11, OMA.k _ 5, OMA.k _ 11, OMA.k _ 17, OMA.k _ 11, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 13, OMA.k _ 3, OMA.k _ 23, OMA.k _ 5, OMA.k _ 17, OMA.k _ 5, OMA.k _ 11,
    OMA.k _ 11, OMA.k _ 5, OMA.k _ 7, OMA.k _ 29, OMA.k _ 5, OMA.k _ 13, OMA.k _ 17, OMA.k _ 83,
    OMA.k _ 17, OMA.k _ 13, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 3, OMA.k _ 7, OMA.k _ 11,
    OMA.k _ 17, OMA.k _ 11, OMA.k _ 3, OMA.k _ 11, OMA.k _ 23, OMA.k _ 5, OMA.k _ 17, OMA.k _ 7,
    OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 23, OMA.k _ 5, OMA.k _ 3, OMA.k _ 29,
    OMA.k _ 7, OMA.k _ 7, OMA.k _ 5, OMA.k _ 13, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 11, OMA.k _ 7, OMA.k _ 3, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 13,
    OMA.k _ 3, OMA.k _ 71, OMA.k _ 13, OMA.k _ 11, OMA.k _ 3, OMA.k _ 7, OMA.k _ 11, OMA.k _ 23,
    OMA.k _ 11, OMA.k _ 13, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 17, OMA.k _ 7, OMA.k _ 13,
    OMA.k _ 3, OMA.k _ 23, OMA.k _ 79, OMA.k _ 3, OMA.k _ 19, OMA.k _ 13, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 53, OMA.k _ 13, OMA.k _ 3, OMA.k _ 17, OMA.k _ 11, OMA.k _ 19, OMA.k _ 3,
    OMA.k _ 11, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 11, OMA.k _ 11, OMA.k _ 31, OMA.k _ 17,
    OMA.k _ 83, OMA.k _ 7, OMA.k _ 3, OMA.k _ 29, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 5, OMA.k _ 11, OMA.k _ 29, OMA.k _ 17, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 17, OMA.k _ 43, OMA.k _ 3, OMA.k _ 5, OMA.k _ 11, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 29, OMA.k _ 3, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 19, OMA.k _ 59, OMA.k _ 17, OMA.k _ 43, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 11,
    OMA.k _ 7, OMA.k _ 11, OMA.k _ 23, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 29,
    OMA.k _ 5, OMA.k _ 37, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 11, OMA.k _ 19,
    OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 17, OMA.k _ 7, OMA.k _ 5, OMA.k _ 41,
    OMA.k _ 13, OMA.k _ 17, OMA.k _ 23, OMA.k _ 5, OMA.k _ 11, OMA.k _ 11, OMA.k _ 13, OMA.k _ 3,
    OMA.k _ 11, OMA.k _ 5, OMA.k _ 13, OMA.k _ 29, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 37, OMA.k _ 17, OMA.k _ 13, OMA.k _ 11, OMA.k _ 3, OMA.k _ 59, OMA.k _ 11, OMA.k _ 11,
    OMA.k _ 11, OMA.k _ 7, OMA.k _ 17, OMA.k _ 31, OMA.k _ 5, OMA.k _ 17, OMA.k _ 11, OMA.k _ 3,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10001 : ∀ n : ℕ, 10001 ≤ n → n ≤ 10500 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 11, OMA.k _ 5, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 23, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 29, OMA.k _ 7, OMA.k _ 13, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 71, OMA.k _ 17, OMA.k _ 3, OMA.k _ 5, OMA.k _ 11, OMA.k _ 11,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 5, OMA.k _ 29, OMA.k _ 13, OMA.k _ 5, OMA.k _ 23, OMA.k _ 23,
    OMA.k _ 11, OMA.k _ 29, OMA.k _ 5, OMA.k _ 3, OMA.k _ 29, OMA.k _ 5, OMA.k _ 23, OMA.k _ 11,
    OMA.k _ 17, OMA.k _ 5, OMA.k _ 5, OMA.k _ 5, OMA.k _ 11, OMA.k _ 137, OMA.k _ 13, OMA.k _ 11,
    OMA.k _ 3, OMA.k _ 19, OMA.k _ 13, OMA.k _ 5, OMA.k _ 11, OMA.k _ 3, OMA.k _ 41, OMA.k _ 17,
    OMA.k _ 29, OMA.k _ 3, OMA.k _ 11, OMA.k _ 17, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 23, OMA.k _ 5, OMA.k _ 29, OMA.k _ 17, OMA.k _ 19,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 11, OMA.k _ 23, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 17, OMA.k _ 17, OMA.k _ 5, OMA.k _ 11, OMA.k _ 11, OMA.k _ 13, OMA.k _ 3,
    OMA.k _ 23, OMA.k _ 11, OMA.k _ 47, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 11, OMA.k _ 3,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 11, OMA.k _ 19, OMA.k _ 13, OMA.k _ 3, OMA.k _ 13,
    OMA.k _ 5, OMA.k _ 17, OMA.k _ 7, OMA.k _ 11, OMA.k _ 3, OMA.k _ 31, OMA.k _ 3, OMA.k _ 17,
    OMA.k _ 7, OMA.k _ 13, OMA.k _ 47, OMA.k _ 7, OMA.k _ 13, OMA.k _ 3, OMA.k _ 31, OMA.k _ 11,
    OMA.k _ 11, OMA.k _ 7, OMA.k _ 5, OMA.k _ 11, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 11, OMA.k _ 5, OMA.k _ 13, OMA.k _ 3, OMA.k _ 47, OMA.k _ 11, OMA.k _ 5, OMA.k _ 29,
    OMA.k _ 5, OMA.k _ 17, OMA.k _ 11, OMA.k _ 5, OMA.k _ 17, OMA.k _ 3, OMA.k _ 7, OMA.k _ 41,
    OMA.k _ 41, OMA.k _ 11, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 41, OMA.k _ 3, OMA.k _ 13,
    OMA.k _ 47, OMA.k _ 3, OMA.k _ 7, OMA.k _ 3, OMA.k _ 137, OMA.k _ 13, OMA.k _ 11, OMA.k _ 59,
    OMA.k _ 7, OMA.k _ 17, OMA.k _ 3, OMA.k _ 5, OMA.k _ 41, OMA.k _ 17, OMA.k _ 17, OMA.k _ 19,
    OMA.k _ 53, OMA.k _ 11, OMA.k _ 7, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 101, OMA.k _ 17,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 101, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 13, OMA.k _ 3, OMA.k _ 31, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 11, OMA.k _ 31, OMA.k _ 23, OMA.k _ 13, OMA.k _ 3, OMA.k _ 41, OMA.k _ 17,
    OMA.k _ 3, OMA.k _ 3, OMA.k _ 19, OMA.k _ 3, OMA.k _ 11, OMA.k _ 13, OMA.k _ 3, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 19, OMA.k _ 41, OMA.k _ 7, OMA.k _ 5, OMA.k _ 101, OMA.k _ 7, OMA.k _ 13,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 11, OMA.k _ 5, OMA.k _ 13, OMA.k _ 3, OMA.k _ 11, OMA.k _ 23,
    OMA.k _ 7, OMA.k _ 41, OMA.k _ 23, OMA.k _ 7, OMA.k _ 23, OMA.k _ 5, OMA.k _ 3, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 11, OMA.k _ 11, OMA.k _ 19, OMA.k _ 41, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 23, OMA.k _ 5, OMA.k _ 17, OMA.k _ 3, OMA.k _ 7, OMA.k _ 19, OMA.k _ 23, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 59]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10501 : ∀ n : ℕ, 10501 ≤ n → n ≤ 11000 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 11, OMA.k _ 43, OMA.k _ 3, OMA.k _ 13, OMA.k _ 11, OMA.k _ 3, OMA.k _ 29,
    OMA.k _ 13, OMA.k _ 41, OMA.k _ 5, OMA.k _ 3, OMA.k _ 53, OMA.k _ 5, OMA.k _ 11, OMA.k _ 41,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 3, OMA.k _ 11, OMA.k _ 17, OMA.k _ 11, OMA.k _ 43, OMA.k _ 3,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 7, OMA.k _ 5, OMA.k _ 13, OMA.k _ 3, OMA.k _ 5, OMA.k _ 13,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 13, OMA.k _ 7, OMA.k _ 3, OMA.k _ 13, OMA.k _ 3, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 3, OMA.k _ 3, OMA.k _ 17, OMA.k _ 5, OMA.k _ 5, OMA.k _ 29, OMA.k _ 13,
    OMA.k _ 3, OMA.k _ 11, OMA.k _ 19, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 29, OMA.k _ 7,
    OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 17, OMA.k _ 7, OMA.k _ 3, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 47, OMA.k _ 13, OMA.k _ 5, OMA.k _ 11, OMA.k _ 29, OMA.k _ 11,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 11, OMA.k _ 29, OMA.k _ 13, OMA.k _ 3, OMA.k _ 5, OMA.k _ 13,
    OMA.k _ 17, OMA.k _ 3, OMA.k _ 5, OMA.k _ 11, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 19, OMA.k _ 11, OMA.k _ 7, OMA.k _ 13, OMA.k _ 5, OMA.k _ 29, OMA.k _ 29,
    OMA.k _ 11, OMA.k _ 5, OMA.k _ 11, OMA.k _ 3, OMA.k _ 17, OMA.k _ 7, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 11, OMA.k _ 71, OMA.k _ 13, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 17,
    OMA.k _ 17, OMA.k _ 3, OMA.k _ 23, OMA.k _ 5, OMA.k _ 3, OMA.k _ 23, OMA.k _ 11, OMA.k _ 23,
    OMA.k _ 5, OMA.k _ 13, OMA.k _ 13, OMA.k _ 3, OMA.k _ 19, OMA.k _ 7, OMA.k _ 3, OMA.k _ 29,
    OMA.k _ 3, OMA.k _ 11, OMA.k _ 5, OMA.k _ 41, OMA.k _ 3, OMA.k _ 31, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 17, OMA.k _ 7, OMA.k _ 29, OMA.k _ 5, OMA.k _ 11, OMA.k _ 17, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 7, OMA.k _ 11, OMA.k _ 29, OMA.k _ 11, OMA.k _ 5, OMA.k _ 5, OMA.k _ 13,
    OMA.k _ 5, OMA.k _ 53, OMA.k _ 29, OMA.k _ 5, OMA.k _ 29, OMA.k _ 5, OMA.k _ 29, OMA.k _ 5,
    OMA.k _ 19, OMA.k _ 3, OMA.k _ 3, OMA.k _ 7, OMA.k _ 29, OMA.k _ 29, OMA.k _ 11, OMA.k _ 3,
    OMA.k _ 17, OMA.k _ 11, OMA.k _ 5, OMA.k _ 17, OMA.k _ 7, OMA.k _ 19, OMA.k _ 41, OMA.k _ 17,
    OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 11, OMA.k _ 17, OMA.k _ 3, OMA.k _ 11,
    OMA.k _ 19, OMA.k _ 5, OMA.k _ 17, OMA.k _ 23, OMA.k _ 3, OMA.k _ 11, OMA.k _ 11, OMA.k _ 19,
    OMA.k _ 17, OMA.k _ 5, OMA.k _ 11, OMA.k _ 59, OMA.k _ 41, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 11, OMA.k _ 3, OMA.k _ 47, OMA.k _ 13, OMA.k _ 3,
    OMA.k _ 13, OMA.k _ 13, OMA.k _ 17, OMA.k _ 19, OMA.k _ 3, OMA.k _ 41, OMA.k _ 29, OMA.k _ 19,
    OMA.k _ 11, OMA.k _ 23, OMA.k _ 5, OMA.k _ 29, OMA.k _ 5, OMA.k _ 19, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 3, OMA.k _ 59, OMA.k _ 13, OMA.k _ 5, OMA.k _ 5, OMA.k _ 29, OMA.k _ 7, OMA.k _ 17,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 3, OMA.k _ 7, OMA.k _ 7, OMA.k _ 3, OMA.k _ 13, OMA.k _ 29,
    OMA.k _ 17, OMA.k _ 11, OMA.k _ 23, OMA.k _ 83, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 5]

end OMA.Sol_oeis_a060324_R2_H2_R1_H3

open OMA.Sol_oeis_a060324_R2_H2_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a060324_R2_H2_R1.H3 := by
  intro n h1 h2 x0
  by_cases c8001 : n ≤ 8500
  · exact C8001 n (by omega) c8001 x0
  by_cases c8501 : n ≤ 9000
  · exact C8501 n (by omega) c8501 x0
  by_cases c9001 : n ≤ 9500
  · exact C9001 n (by omega) c9001 x0
  by_cases c9501 : n ≤ 10000
  · exact C9501 n (by omega) c9501 x0
  by_cases c10001 : n ≤ 10500
  · exact C10001 n (by omega) c10001 x0
  exact C10501 n (by omega) h2 x0
