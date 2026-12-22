import OMAReductions.R_oeis_a060324_R2_H2_R1
import Mathlib

open  OMA.R_oeis_a060324_R2_H2_R1 in
theorem OMA.k (n q : ℕ) (h : OMA.S_oeis_a060324.Good n q := by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩) :
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := ⟨q, h⟩


namespace OMA.Sol_oeis_a060324_R2_H2_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2001 : ∀ n : ℕ, 2001 ≤ n → n ≤ 2500 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 7, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 7, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 3, OMA.k _ 29, OMA.k _ 13, OMA.k _ 3, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 29, OMA.k _ 11, OMA.k _ 47, OMA.k _ 3, OMA.k _ 11, OMA.k _ 17, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 41, OMA.k _ 11, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 5, OMA.k _ 17, OMA.k _ 23, OMA.k _ 47, OMA.k _ 3, OMA.k _ 23, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 17, OMA.k _ 19, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 17, OMA.k _ 23, OMA.k _ 19, OMA.k _ 11,
    OMA.k _ 17, OMA.k _ 7, OMA.k _ 17, OMA.k _ 3, OMA.k _ 5, OMA.k _ 11, OMA.k _ 3, OMA.k _ 19,
    OMA.k _ 7, OMA.k _ 11, OMA.k _ 5, OMA.k _ 7, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 17, OMA.k _ 47, OMA.k _ 5, OMA.k _ 7, OMA.k _ 23, OMA.k _ 5, OMA.k _ 3,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 11, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 11, OMA.k _ 23,
    OMA.k _ 23, OMA.k _ 3, OMA.k _ 13, OMA.k _ 11, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 17, OMA.k _ 37, OMA.k _ 179, OMA.k _ 17, OMA.k _ 3, OMA.k _ 5, OMA.k _ 29, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 11, OMA.k _ 19, OMA.k _ 3, OMA.k _ 5, OMA.k _ 19, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 19, OMA.k _ 11, OMA.k _ 11, OMA.k _ 3, OMA.k _ 11,
    OMA.k _ 19, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 13,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 23, OMA.k _ 41, OMA.k _ 17, OMA.k _ 5, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 23, OMA.k _ 5, OMA.k _ 11, OMA.k _ 3, OMA.k _ 17, OMA.k _ 3, OMA.k _ 17,
    OMA.k _ 5, OMA.k _ 3, OMA.k _ 71, OMA.k _ 13, OMA.k _ 5, OMA.k _ 11, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 17, OMA.k _ 29, OMA.k _ 11, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 13, OMA.k _ 5, OMA.k _ 19, OMA.k _ 3, OMA.k _ 17, OMA.k _ 5, OMA.k _ 17, OMA.k _ 3,
    OMA.k _ 13, OMA.k _ 3, OMA.k _ 11, OMA.k _ 5, OMA.k _ 13, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3,
    OMA.k _ 17, OMA.k _ 17, OMA.k _ 3, OMA.k _ 5, OMA.k _ 23, OMA.k _ 7, OMA.k _ 11, OMA.k _ 19,
    OMA.k _ 3, OMA.k _ 3, OMA.k _ 19, OMA.k _ 17, OMA.k _ 29, OMA.k _ 5, OMA.k _ 3, OMA.k _ 47,
    OMA.k _ 7, OMA.k _ 13, OMA.k _ 3, OMA.k _ 31, OMA.k _ 19, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5,
    OMA.k _ 41, OMA.k _ 11, OMA.k _ 13, OMA.k _ 5, OMA.k _ 5, OMA.k _ 5, OMA.k _ 11, OMA.k _ 7,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 47, OMA.k _ 5, OMA.k _ 5, OMA.k _ 3,
    OMA.k _ 11, OMA.k _ 3, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3,
    OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 3, OMA.k _ 19, OMA.k _ 13, OMA.k _ 3, OMA.k _ 17,
    OMA.k _ 3, OMA.k _ 3, OMA.k _ 11, OMA.k _ 19, OMA.k _ 11, OMA.k _ 7, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 19, OMA.k _ 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2501 : ∀ n : ℕ, 2501 ≤ n → n ≤ 3000 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 11, OMA.k _ 5, OMA.k _ 11, OMA.k _ 23, OMA.k _ 5, OMA.k _ 13, OMA.k _ 5,
    OMA.k _ 37, OMA.k _ 3, OMA.k _ 17, OMA.k _ 17, OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 17, OMA.k _ 13, OMA.k _ 3, OMA.k _ 23, OMA.k _ 5, OMA.k _ 3, OMA.k _ 23, OMA.k _ 5,
    OMA.k _ 43, OMA.k _ 41, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 13, OMA.k _ 11, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 11, OMA.k _ 23, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 3, OMA.k _ 11, OMA.k _ 13, OMA.k _ 17, OMA.k _ 11, OMA.k _ 7,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 29, OMA.k _ 7, OMA.k _ 17, OMA.k _ 5, OMA.k _ 3, OMA.k _ 11,
    OMA.k _ 7, OMA.k _ 7, OMA.k _ 3, OMA.k _ 13, OMA.k _ 19, OMA.k _ 23, OMA.k _ 5, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 13, OMA.k _ 3, OMA.k _ 5, OMA.k _ 11, OMA.k _ 11, OMA.k _ 13,
    OMA.k _ 7, OMA.k _ 17, OMA.k _ 5, OMA.k _ 7, OMA.k _ 17, OMA.k _ 23, OMA.k _ 11, OMA.k _ 3,
    OMA.k _ 11, OMA.k _ 13, OMA.k _ 3, OMA.k _ 7, OMA.k _ 3, OMA.k _ 11, OMA.k _ 11, OMA.k _ 3,
    OMA.k _ 11, OMA.k _ 5, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 71, OMA.k _ 29,
    OMA.k _ 17, OMA.k _ 3, OMA.k _ 7, OMA.k _ 11, OMA.k _ 5, OMA.k _ 11, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 13, OMA.k _ 5, OMA.k _ 11, OMA.k _ 23, OMA.k _ 3, OMA.k _ 3, OMA.k _ 7, OMA.k _ 3,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 17, OMA.k _ 11, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 53, OMA.k _ 7, OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 23,
    OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 13, OMA.k _ 19, OMA.k _ 3, OMA.k _ 11, OMA.k _ 31,
    OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 29, OMA.k _ 59, OMA.k _ 19, OMA.k _ 3, OMA.k _ 23, OMA.k _ 11, OMA.k _ 7, OMA.k _ 17,
    OMA.k _ 13, OMA.k _ 5, OMA.k _ 83, OMA.k _ 19, OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 7, OMA.k _ 5, OMA.k _ 3, OMA.k _ 11, OMA.k _ 29, OMA.k _ 17, OMA.k _ 17,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 47, OMA.k _ 13, OMA.k _ 13, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 11, OMA.k _ 11, OMA.k _ 7, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 29, OMA.k _ 3, OMA.k _ 3, OMA.k _ 11, OMA.k _ 13, OMA.k _ 29, OMA.k _ 23,
    OMA.k _ 7, OMA.k _ 17, OMA.k _ 5, OMA.k _ 5, OMA.k _ 23, OMA.k _ 7, OMA.k _ 3, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 23, OMA.k _ 5, OMA.k _ 17, OMA.k _ 11, OMA.k _ 17, OMA.k _ 31, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 29, OMA.k _ 11, OMA.k _ 11, OMA.k _ 53, OMA.k _ 3, OMA.k _ 89, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 13, OMA.k _ 11, OMA.k _ 11, OMA.k _ 5, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 19, OMA.k _ 17, OMA.k _ 7, OMA.k _ 5, OMA.k _ 3, OMA.k _ 7, OMA.k _ 7,
    OMA.k _ 47, OMA.k _ 5, OMA.k _ 3, OMA.k _ 17, OMA.k _ 7, OMA.k _ 5, OMA.k _ 17, OMA.k _ 19,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 13, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 37, OMA.k _ 3,
    OMA.k _ 23, OMA.k _ 3, OMA.k _ 59]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3001 : ∀ n : ℕ, 3001 ≤ n → n ≤ 3500 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 7, OMA.k _ 3, OMA.k _ 29, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 41, OMA.k _ 7, OMA.k _ 11, OMA.k _ 17, OMA.k _ 5, OMA.k _ 3, OMA.k _ 17, OMA.k _ 7,
    OMA.k _ 13, OMA.k _ 17, OMA.k _ 53, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 11,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 13, OMA.k _ 3,
    OMA.k _ 11, OMA.k _ 5, OMA.k _ 5, OMA.k _ 41, OMA.k _ 17, OMA.k _ 11, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 3, OMA.k _ 29, OMA.k _ 11, OMA.k _ 3, OMA.k _ 29, OMA.k _ 19, OMA.k _ 17, OMA.k _ 3,
    OMA.k _ 31, OMA.k _ 5, OMA.k _ 17, OMA.k _ 5, OMA.k _ 17, OMA.k _ 23, OMA.k _ 11, OMA.k _ 17,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 13,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 5, OMA.k _ 3, OMA.k _ 3, OMA.k _ 7, OMA.k _ 7, OMA.k _ 23,
    OMA.k _ 5, OMA.k _ 19, OMA.k _ 17, OMA.k _ 11, OMA.k _ 3, OMA.k _ 3, OMA.k _ 23, OMA.k _ 11,
    OMA.k _ 17, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 5, OMA.k _ 13,
    OMA.k _ 31, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 37, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 13, OMA.k _ 5, OMA.k _ 31, OMA.k _ 19, OMA.k _ 17, OMA.k _ 7, OMA.k _ 43,
    OMA.k _ 29, OMA.k _ 13, OMA.k _ 7, OMA.k _ 5, OMA.k _ 5, OMA.k _ 31, OMA.k _ 11, OMA.k _ 13,
    OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 17, OMA.k _ 13, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 5, OMA.k _ 3, OMA.k _ 31, OMA.k _ 17, OMA.k _ 3, OMA.k _ 13, OMA.k _ 13,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 13, OMA.k _ 11, OMA.k _ 11,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 17, OMA.k _ 11, OMA.k _ 5, OMA.k _ 5, OMA.k _ 3,
    OMA.k _ 29, OMA.k _ 3, OMA.k _ 3, OMA.k _ 19, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 47, OMA.k _ 13, OMA.k _ 3, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 47, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 41, OMA.k _ 23, OMA.k _ 7, OMA.k _ 11, OMA.k _ 29, OMA.k _ 17,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 11, OMA.k _ 29, OMA.k _ 17, OMA.k _ 3, OMA.k _ 71, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 47, OMA.k _ 13, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 13, OMA.k _ 13, OMA.k _ 5, OMA.k _ 7, OMA.k _ 5, OMA.k _ 5, OMA.k _ 11, OMA.k _ 5,
    OMA.k _ 41, OMA.k _ 17, OMA.k _ 3, OMA.k _ 3, OMA.k _ 7, OMA.k _ 19, OMA.k _ 5, OMA.k _ 13,
    OMA.k _ 13, OMA.k _ 71, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 13, OMA.k _ 7, OMA.k _ 3,
    OMA.k _ 19, OMA.k _ 7, OMA.k _ 11, OMA.k _ 37, OMA.k _ 3, OMA.k _ 29, OMA.k _ 19, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 5, OMA.k _ 17, OMA.k _ 13, OMA.k _ 5, OMA.k _ 17, OMA.k _ 13,
    OMA.k _ 3, OMA.k _ 11, OMA.k _ 7, OMA.k _ 3, OMA.k _ 47, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 23, OMA.k _ 5, OMA.k _ 17, OMA.k _ 3, OMA.k _ 7, OMA.k _ 19,
    OMA.k _ 5, OMA.k _ 17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3501 : ∀ n : ℕ, 3501 ≤ n → n ≤ 4000 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 19, OMA.k _ 3, OMA.k _ 13, OMA.k _ 11, OMA.k _ 29, OMA.k _ 7, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 7, OMA.k _ 5, OMA.k _ 3, OMA.k _ 17,
    OMA.k _ 13, OMA.k _ 47, OMA.k _ 7, OMA.k _ 5, OMA.k _ 11, OMA.k _ 11, OMA.k _ 17, OMA.k _ 5,
    OMA.k _ 53, OMA.k _ 19, OMA.k _ 11, OMA.k _ 5, OMA.k _ 7, OMA.k _ 5, OMA.k _ 37, OMA.k _ 3,
    OMA.k _ 3, OMA.k _ 29, OMA.k _ 5, OMA.k _ 29, OMA.k _ 13, OMA.k _ 13, OMA.k _ 11, OMA.k _ 11,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 7, OMA.k _ 11, OMA.k _ 3, OMA.k _ 7, OMA.k _ 13, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 3, OMA.k _ 17, OMA.k _ 7, OMA.k _ 3, OMA.k _ 3, OMA.k _ 11, OMA.k _ 7,
    OMA.k _ 11, OMA.k _ 13, OMA.k _ 31, OMA.k _ 5, OMA.k _ 5, OMA.k _ 11, OMA.k _ 5, OMA.k _ 11,
    OMA.k _ 13, OMA.k _ 5, OMA.k _ 13, OMA.k _ 7, OMA.k _ 29, OMA.k _ 5, OMA.k _ 29, OMA.k _ 3,
    OMA.k _ 13, OMA.k _ 17, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 23, OMA.k _ 5, OMA.k _ 3,
    OMA.k _ 47, OMA.k _ 7, OMA.k _ 5, OMA.k _ 23, OMA.k _ 23, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 11, OMA.k _ 5, OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 3, OMA.k _ 19, OMA.k _ 5, OMA.k _ 17, OMA.k _ 17, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 3, OMA.k _ 3, OMA.k _ 11, OMA.k _ 3, OMA.k _ 107, OMA.k _ 11,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 13, OMA.k _ 17, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 29, OMA.k _ 5, OMA.k _ 5, OMA.k _ 11, OMA.k _ 23, OMA.k _ 13,
    OMA.k _ 17, OMA.k _ 5, OMA.k _ 7, OMA.k _ 11, OMA.k _ 7, OMA.k _ 7, OMA.k _ 23, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 3, OMA.k _ 23, OMA.k _ 3, OMA.k _ 107, OMA.k _ 19, OMA.k _ 3, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 37, OMA.k _ 11, OMA.k _ 13, OMA.k _ 5, OMA.k _ 3, OMA.k _ 7, OMA.k _ 31,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 3, OMA.k _ 5, OMA.k _ 13, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 17, OMA.k _ 5, OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 11, OMA.k _ 3,
    OMA.k _ 17, OMA.k _ 5, OMA.k _ 41, OMA.k _ 7, OMA.k _ 5, OMA.k _ 47, OMA.k _ 5, OMA.k _ 11,
    OMA.k _ 17, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 7, OMA.k _ 3, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 47, OMA.k _ 11, OMA.k _ 7, OMA.k _ 11, OMA.k _ 11, OMA.k _ 17, OMA.k _ 17,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 5, OMA.k _ 5, OMA.k _ 11, OMA.k _ 5, OMA.k _ 5, OMA.k _ 31,
    OMA.k _ 17, OMA.k _ 11, OMA.k _ 5, OMA.k _ 3, OMA.k _ 19, OMA.k _ 7, OMA.k _ 3, OMA.k _ 19,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 31, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 5, OMA.k _ 11,
    OMA.k _ 23, OMA.k _ 3, OMA.k _ 3, OMA.k _ 13, OMA.k _ 5, OMA.k _ 17, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 11, OMA.k _ 3, OMA.k _ 17, OMA.k _ 11, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7,
    OMA.k _ 17, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 29, OMA.k _ 13, OMA.k _ 7, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 3, OMA.k _ 17, OMA.k _ 5, OMA.k _ 11, OMA.k _ 41, OMA.k _ 17, OMA.k _ 3,
    OMA.k _ 11, OMA.k _ 5, OMA.k _ 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4001 : ∀ n : ℕ, 4001 ≤ n → n ≤ 4500 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 47, OMA.k _ 13, OMA.k _ 5, OMA.k _ 23, OMA.k _ 17, OMA.k _ 11, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 43, OMA.k _ 3, OMA.k _ 11, OMA.k _ 13, OMA.k _ 41,
    OMA.k _ 11, OMA.k _ 5, OMA.k _ 3, OMA.k _ 41, OMA.k _ 17, OMA.k _ 7, OMA.k _ 149, OMA.k _ 7,
    OMA.k _ 3, OMA.k _ 29, OMA.k _ 11, OMA.k _ 5, OMA.k _ 5, OMA.k _ 23, OMA.k _ 17, OMA.k _ 11,
    OMA.k _ 7, OMA.k _ 11, OMA.k _ 3, OMA.k _ 5, OMA.k _ 13, OMA.k _ 53, OMA.k _ 31, OMA.k _ 13,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 29, OMA.k _ 3, OMA.k _ 11, OMA.k _ 5, OMA.k _ 3, OMA.k _ 13,
    OMA.k _ 11, OMA.k _ 23, OMA.k _ 5, OMA.k _ 11, OMA.k _ 3, OMA.k _ 7, OMA.k _ 3, OMA.k _ 11,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 29, OMA.k _ 13, OMA.k _ 37, OMA.k _ 11, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 11, OMA.k _ 11, OMA.k _ 17, OMA.k _ 23, OMA.k _ 5, OMA.k _ 3, OMA.k _ 11, OMA.k _ 13,
    OMA.k _ 17, OMA.k _ 11, OMA.k _ 13, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 23,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 13, OMA.k _ 5, OMA.k _ 11, OMA.k _ 3,
    OMA.k _ 3, OMA.k _ 11, OMA.k _ 5, OMA.k _ 23, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3, OMA.k _ 17,
    OMA.k _ 3, OMA.k _ 29, OMA.k _ 5, OMA.k _ 3, OMA.k _ 11, OMA.k _ 11, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 13, OMA.k _ 5, OMA.k _ 3, OMA.k _ 7, OMA.k _ 13, OMA.k _ 5, OMA.k _ 7, OMA.k _ 3,
    OMA.k _ 137, OMA.k _ 5, OMA.k _ 11, OMA.k _ 5, OMA.k _ 13, OMA.k _ 3, OMA.k _ 5, OMA.k _ 41,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 3, OMA.k _ 17, OMA.k _ 13, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 41, OMA.k _ 11, OMA.k _ 5, OMA.k _ 5, OMA.k _ 5, OMA.k _ 31,
    OMA.k _ 23, OMA.k _ 7, OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 17, OMA.k _ 11,
    OMA.k _ 13, OMA.k _ 5, OMA.k _ 7, OMA.k _ 13, OMA.k _ 11, OMA.k _ 11, OMA.k _ 5, OMA.k _ 3,
    OMA.k _ 29, OMA.k _ 7, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 23, OMA.k _ 5, OMA.k _ 11,
    OMA.k _ 5, OMA.k _ 13, OMA.k _ 3, OMA.k _ 3, OMA.k _ 19, OMA.k _ 7, OMA.k _ 11, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 11, OMA.k _ 13, OMA.k _ 17, OMA.k _ 7, OMA.k _ 3, OMA.k _ 29,
    OMA.k _ 7, OMA.k _ 23, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 37, OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 41, OMA.k _ 11,
    OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 11, OMA.k _ 5, OMA.k _ 3, OMA.k _ 23,
    OMA.k _ 5, OMA.k _ 13, OMA.k _ 5, OMA.k _ 11, OMA.k _ 3, OMA.k _ 41, OMA.k _ 17, OMA.k _ 13,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 3, OMA.k _ 17, OMA.k _ 13, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 17, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 11, OMA.k _ 5, OMA.k _ 5, OMA.k _ 3, OMA.k _ 7, OMA.k _ 41,
    OMA.k _ 3, OMA.k _ 17, OMA.k _ 5, OMA.k _ 5, OMA.k _ 29, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 11, OMA.k _ 3,
    OMA.k _ 11, OMA.k _ 3, OMA.k _ 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4501 : ∀ n : ℕ, 4501 ≤ n → n ≤ 5000 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 7, OMA.k _ 5, OMA.k _ 11, OMA.k _ 11, OMA.k _ 37, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 41, OMA.k _ 7, OMA.k _ 11, OMA.k _ 83, OMA.k _ 19, OMA.k _ 11, OMA.k _ 11,
    OMA.k _ 11, OMA.k _ 3, OMA.k _ 11, OMA.k _ 11, OMA.k _ 17, OMA.k _ 17, OMA.k _ 7, OMA.k _ 11,
    OMA.k _ 5, OMA.k _ 41, OMA.k _ 19, OMA.k _ 3, OMA.k _ 5, OMA.k _ 19, OMA.k _ 29, OMA.k _ 13,
    OMA.k _ 3, OMA.k _ 11, OMA.k _ 59, OMA.k _ 7, OMA.k _ 11, OMA.k _ 5, OMA.k _ 5, OMA.k _ 3,
    OMA.k _ 17, OMA.k _ 17, OMA.k _ 17, OMA.k _ 5, OMA.k _ 13, OMA.k _ 17, OMA.k _ 23, OMA.k _ 3,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 7, OMA.k _ 131, OMA.k _ 5, OMA.k _ 11, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 29, OMA.k _ 13, OMA.k _ 5, OMA.k _ 5,
    OMA.k _ 31, OMA.k _ 5, OMA.k _ 3, OMA.k _ 23, OMA.k _ 3, OMA.k _ 29, OMA.k _ 11, OMA.k _ 11,
    OMA.k _ 23, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 17, OMA.k _ 5, OMA.k _ 47, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 17, OMA.k _ 13, OMA.k _ 5, OMA.k _ 29, OMA.k _ 13, OMA.k _ 3,
    OMA.k _ 11, OMA.k _ 11, OMA.k _ 17, OMA.k _ 7, OMA.k _ 3, OMA.k _ 5, OMA.k _ 13, OMA.k _ 7,
    OMA.k _ 17, OMA.k _ 13, OMA.k _ 13, OMA.k _ 3, OMA.k _ 7, OMA.k _ 3, OMA.k _ 17, OMA.k _ 5,
    OMA.k _ 23, OMA.k _ 17, OMA.k _ 11, OMA.k _ 5, OMA.k _ 3, OMA.k _ 13, OMA.k _ 19, OMA.k _ 17,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 41, OMA.k _ 7, OMA.k _ 7, OMA.k _ 17, OMA.k _ 5, OMA.k _ 3,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 37, OMA.k _ 3, OMA.k _ 11, OMA.k _ 5, OMA.k _ 17, OMA.k _ 5,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 11, OMA.k _ 11, OMA.k _ 3, OMA.k _ 7, OMA.k _ 11, OMA.k _ 41,
    OMA.k _ 7, OMA.k _ 7, OMA.k _ 5, OMA.k _ 5, OMA.k _ 7, OMA.k _ 23, OMA.k _ 5, OMA.k _ 3,
    OMA.k _ 29, OMA.k _ 11, OMA.k _ 3, OMA.k _ 47, OMA.k _ 13, OMA.k _ 13, OMA.k _ 5, OMA.k _ 13,
    OMA.k _ 3, OMA.k _ 3, OMA.k _ 41, OMA.k _ 17, OMA.k _ 11, OMA.k _ 19, OMA.k _ 3, OMA.k _ 3,
    OMA.k _ 29, OMA.k _ 7, OMA.k _ 17, OMA.k _ 5, OMA.k _ 5, OMA.k _ 11, OMA.k _ 31, OMA.k _ 17,
    OMA.k _ 5, OMA.k _ 5, OMA.k _ 5, OMA.k _ 41, OMA.k _ 13, OMA.k _ 3, OMA.k _ 3, OMA.k _ 7,
    OMA.k _ 3, OMA.k _ 23, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 13, OMA.k _ 7, OMA.k _ 11,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 3, OMA.k _ 19, OMA.k _ 19, OMA.k _ 3, OMA.k _ 19, OMA.k _ 7,
    OMA.k _ 3, OMA.k _ 7, OMA.k _ 29, OMA.k _ 5, OMA.k _ 13, OMA.k _ 3, OMA.k _ 29, OMA.k _ 11,
    OMA.k _ 7, OMA.k _ 3, OMA.k _ 23, OMA.k _ 5, OMA.k _ 29, OMA.k _ 5, OMA.k _ 17, OMA.k _ 23,
    OMA.k _ 11, OMA.k _ 5, OMA.k _ 41, OMA.k _ 7, OMA.k _ 5, OMA.k _ 3, OMA.k _ 11, OMA.k _ 5,
    OMA.k _ 23, OMA.k _ 13, OMA.k _ 3, OMA.k _ 11, OMA.k _ 5, OMA.k _ 3, OMA.k _ 53, OMA.k _ 5,
    OMA.k _ 13, OMA.k _ 11, OMA.k _ 7, OMA.k _ 5, OMA.k _ 3, OMA.k _ 5, OMA.k _ 5, OMA.k _ 3,
    OMA.k _ 7, OMA.k _ 5, OMA.k _ 3, OMA.k _ 11, OMA.k _ 11, OMA.k _ 3, OMA.k _ 7, OMA.k _ 11,
    OMA.k _ 5, OMA.k _ 7, OMA.k _ 7, OMA.k _ 53, OMA.k _ 5, OMA.k _ 61, OMA.k _ 3, OMA.k _ 19,
    OMA.k _ 3, OMA.k _ 29, OMA.k _ 29]

end OMA.Sol_oeis_a060324_R2_H2_R1_H1

open OMA.Sol_oeis_a060324_R2_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a060324_R2_H2_R1.H1 := by
  intro n h1 h2 x0
  by_cases c2001 : n ≤ 2500
  · exact C2001 n (by omega) c2001 x0
  by_cases c2501 : n ≤ 3000
  · exact C2501 n (by omega) c2501 x0
  by_cases c3001 : n ≤ 3500
  · exact C3001 n (by omega) c3001 x0
  by_cases c3501 : n ≤ 4000
  · exact C3501 n (by omega) c3501 x0
  by_cases c4001 : n ≤ 4500
  · exact C4001 n (by omega) c4001 x0
  exact C4501 n (by omega) h2 x0
