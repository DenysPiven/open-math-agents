import OMAReductions.R_oeis_a047949_R2_H2_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a047949_R2_H2_R1_H2_R1_H2

theorem kk_ (n m : ℕ) (h : m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by refine ⟨by norm_num, by norm_num, by norm_num⟩) :
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := ⟨m, h⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C30001 : ∀ n : ℕ, 30001 ≤ n → n ≤ 30500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 135, kk_ _ 87, kk_ _ 23, kk_ _ 81, kk_ _ 93, kk_ _ 1, kk_ _ 147, kk_ _ 153,
    kk_ _ 29, kk_ _ 9, kk_ _ 75, kk_ _ 35, kk_ _ 267, kk_ _ 69, kk_ _ 17, kk_ _ 105, kk_ _ 75,
    kk_ _ 23, kk_ _ 9, kk_ _ 51, kk_ _ 29, kk_ _ 15, kk_ _ 57, kk_ _ 65, kk_ _ 21, kk_ _ 39,
    kk_ _ 43, kk_ _ 237, kk_ _ 45, kk_ _ 31, kk_ _ 51, kk_ _ 75, kk_ _ 37, kk_ _ 21, kk_ _ 111,
    kk_ _ 25, kk_ _ 15, kk_ _ 63, kk_ _ 19, kk_ _ 9, kk_ _ 99, kk_ _ 13, kk_ _ 27, kk_ _ 99,
    kk_ _ 1, kk_ _ 21, kk_ _ 3, kk_ _ 7, kk_ _ 39, kk_ _ 3, kk_ _ 11, kk_ _ 15, kk_ _ 3, kk_ _ 5,
    kk_ _ 51, kk_ _ 21, kk_ _ 5, kk_ _ 3, kk_ _ 15, kk_ _ 17, kk_ _ 75, kk_ _ 15, kk_ _ 7, kk_ _ 9,
    kk_ _ 39, kk_ _ 29, kk_ _ 63, kk_ _ 3, kk_ _ 1, kk_ _ 21, kk_ _ 39, kk_ _ 25, kk_ _ 57,
    kk_ _ 39, kk_ _ 11, kk_ _ 141, kk_ _ 15, kk_ _ 47, kk_ _ 39, kk_ _ 21, kk_ _ 25, kk_ _ 105,
    kk_ _ 57, kk_ _ 29, kk_ _ 33, kk_ _ 39, kk_ _ 13, kk_ _ 117, kk_ _ 9, kk_ _ 43, kk_ _ 21,
    kk_ _ 3, kk_ _ 17, kk_ _ 159, kk_ _ 21, kk_ _ 5, kk_ _ 75, kk_ _ 15, kk_ _ 61, kk_ _ 3,
    kk_ _ 21, kk_ _ 7, kk_ _ 87, kk_ _ 99, kk_ _ 13, kk_ _ 285, kk_ _ 27, kk_ _ 55, kk_ _ 105,
    kk_ _ 33, kk_ _ 19, kk_ _ 165, kk_ _ 15, kk_ _ 25, kk_ _ 93, kk_ _ 9, kk_ _ 37, kk_ _ 33,
    kk_ _ 15, kk_ _ 29, kk_ _ 81, kk_ _ 63, kk_ _ 23, kk_ _ 45, kk_ _ 9, kk_ _ 41, kk_ _ 93,
    kk_ _ 3, kk_ _ 35, kk_ _ 63, kk_ _ 9, kk_ _ 5, kk_ _ 447, kk_ _ 45, kk_ _ 1, kk_ _ 69,
    kk_ _ 33, kk_ _ 17, kk_ _ 189, kk_ _ 27, kk_ _ 11, kk_ _ 147, kk_ _ 27, kk_ _ 19, kk_ _ 177,
    kk_ _ 21, kk_ _ 25, kk_ _ 27, kk_ _ 129, kk_ _ 7, kk_ _ 165, kk_ _ 63, kk_ _ 13, kk_ _ 15,
    kk_ _ 3, kk_ _ 115, kk_ _ 117, kk_ _ 3, kk_ _ 5, kk_ _ 27, kk_ _ 69, kk_ _ 17, kk_ _ 123,
    kk_ _ 75, kk_ _ 11, kk_ _ 9, kk_ _ 93, kk_ _ 67, kk_ _ 201, kk_ _ 27, kk_ _ 49, kk_ _ 3,
    kk_ _ 123, kk_ _ 41, kk_ _ 81, kk_ _ 39, kk_ _ 13, kk_ _ 33, kk_ _ 45, kk_ _ 67, kk_ _ 69,
    kk_ _ 105, kk_ _ 25, kk_ _ 21, kk_ _ 57, kk_ _ 31, kk_ _ 303, kk_ _ 117, kk_ _ 11, kk_ _ 87,
    kk_ _ 111, kk_ _ 43, kk_ _ 45, kk_ _ 81, kk_ _ 1, kk_ _ 99, kk_ _ 75, kk_ _ 7, kk_ _ 51,
    kk_ _ 93, kk_ _ 89, kk_ _ 63, kk_ _ 87, kk_ _ 19, kk_ _ 21, kk_ _ 105, kk_ _ 95, kk_ _ 75,
    kk_ _ 51, kk_ _ 29, kk_ _ 75, kk_ _ 105, kk_ _ 23, kk_ _ 39, kk_ _ 39, kk_ _ 65, kk_ _ 237,
    kk_ _ 33, kk_ _ 11, kk_ _ 9, kk_ _ 51, kk_ _ 53, kk_ _ 243, kk_ _ 21, kk_ _ 19, kk_ _ 105,
    kk_ _ 63, kk_ _ 53, kk_ _ 9, kk_ _ 33, kk_ _ 31, kk_ _ 33, kk_ _ 63, kk_ _ 1, kk_ _ 21,
    kk_ _ 45, kk_ _ 43, kk_ _ 363, kk_ _ 51, kk_ _ 11, kk_ _ 15, kk_ _ 93, kk_ _ 145, kk_ _ 21,
    kk_ _ 63, kk_ _ 1, kk_ _ 3, kk_ _ 285, kk_ _ 31, kk_ _ 9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C30501 : ∀ n : ℕ, 30501 ≤ n → n ≤ 31000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 75, kk_ _ 13, kk_ _ 165, kk_ _ 141, kk_ _ 19, kk_ _ 45, kk_ _ 45, kk_ _ 23,
    kk_ _ 21, kk_ _ 117, kk_ _ 31, kk_ _ 15, kk_ _ 33, kk_ _ 11, kk_ _ 63, kk_ _ 105, kk_ _ 5,
    kk_ _ 267, kk_ _ 21, kk_ _ 91, kk_ _ 51, kk_ _ 15, kk_ _ 7, kk_ _ 9, kk_ _ 81, kk_ _ 85,
    kk_ _ 123, kk_ _ 3, kk_ _ 1, kk_ _ 111, kk_ _ 69, kk_ _ 67, kk_ _ 27, kk_ _ 9, kk_ _ 61,
    kk_ _ 105, kk_ _ 57, kk_ _ 17, kk_ _ 111, kk_ _ 51, kk_ _ 89, kk_ _ 87, kk_ _ 57, kk_ _ 49,
    kk_ _ 81, kk_ _ 39, kk_ _ 37, kk_ _ 207, kk_ _ 39, kk_ _ 43, kk_ _ 105, kk_ _ 27, kk_ _ 97,
    kk_ _ 69, kk_ _ 33, kk_ _ 19, kk_ _ 57, kk_ _ 87, kk_ _ 25, kk_ _ 153, kk_ _ 105, kk_ _ 47,
    kk_ _ 87, kk_ _ 69, kk_ _ 73, kk_ _ 39, kk_ _ 3, kk_ _ 77, kk_ _ 171, kk_ _ 3, kk_ _ 65,
    kk_ _ 195, kk_ _ 3, kk_ _ 55, kk_ _ 57, kk_ _ 9, kk_ _ 17, kk_ _ 117, kk_ _ 99, kk_ _ 11,
    kk_ _ 231, kk_ _ 33, kk_ _ 5, kk_ _ 171, kk_ _ 27, kk_ _ 35, kk_ _ 3, kk_ _ 27, kk_ _ 29,
    kk_ _ 9, kk_ _ 21, kk_ _ 13, kk_ _ 195, kk_ _ 39, kk_ _ 13, kk_ _ 15, kk_ _ 33, kk_ _ 7,
    kk_ _ 9, kk_ _ 3, kk_ _ 5, kk_ _ 147, kk_ _ 57, kk_ _ 5, kk_ _ 3, kk_ _ 15, kk_ _ 43,
    kk_ _ 123, kk_ _ 141, kk_ _ 7, kk_ _ 51, kk_ _ 93, kk_ _ 37, kk_ _ 525, kk_ _ 27, kk_ _ 25,
    kk_ _ 177, kk_ _ 93, kk_ _ 25, kk_ _ 33, kk_ _ 15, kk_ _ 37, kk_ _ 57, kk_ _ 105, kk_ _ 23,
    kk_ _ 159, kk_ _ 27, kk_ _ 53, kk_ _ 45, kk_ _ 3, kk_ _ 55, kk_ _ 75, kk_ _ 63, kk_ _ 5,
    kk_ _ 81, kk_ _ 9, kk_ _ 67, kk_ _ 63, kk_ _ 51, kk_ _ 23, kk_ _ 69, kk_ _ 57, kk_ _ 23,
    kk_ _ 15, kk_ _ 27, kk_ _ 11, kk_ _ 87, kk_ _ 33, kk_ _ 41, kk_ _ 93, kk_ _ 39, kk_ _ 47,
    kk_ _ 3, kk_ _ 45, kk_ _ 7, kk_ _ 39, kk_ _ 57, kk_ _ 13, kk_ _ 261, kk_ _ 39, kk_ _ 19,
    kk_ _ 15, kk_ _ 45, kk_ _ 11, kk_ _ 21, kk_ _ 105, kk_ _ 5, kk_ _ 33, kk_ _ 21, kk_ _ 1,
    kk_ _ 39, kk_ _ 15, kk_ _ 5, kk_ _ 45, kk_ _ 9, kk_ _ 1, kk_ _ 15, kk_ _ 3, kk_ _ 155, kk_ _ 9,
    kk_ _ 9, kk_ _ 5, kk_ _ 15, kk_ _ 165, kk_ _ 1, kk_ _ 21, kk_ _ 57, kk_ _ 5, kk_ _ 105,
    kk_ _ 51, kk_ _ 11, kk_ _ 195, kk_ _ 45, kk_ _ 49, kk_ _ 21, kk_ _ 39, kk_ _ 43, kk_ _ 15,
    kk_ _ 39, kk_ _ 31, kk_ _ 9, kk_ _ 33, kk_ _ 25, kk_ _ 69, kk_ _ 39, kk_ _ 19, kk_ _ 63,
    kk_ _ 135, kk_ _ 59, kk_ _ 51, kk_ _ 141, kk_ _ 13, kk_ _ 15, kk_ _ 111, kk_ _ 19, kk_ _ 39,
    kk_ _ 3, kk_ _ 5, kk_ _ 45, kk_ _ 9, kk_ _ 71, kk_ _ 33, kk_ _ 87, kk_ _ 131, kk_ _ 69,
    kk_ _ 81, kk_ _ 17, kk_ _ 15, kk_ _ 105, kk_ _ 11, kk_ _ 21, kk_ _ 105, kk_ _ 17, kk_ _ 255,
    kk_ _ 99, kk_ _ 41, kk_ _ 3, kk_ _ 105, kk_ _ 41, kk_ _ 3, kk_ _ 51, kk_ _ 35, kk_ _ 93,
    kk_ _ 51, kk_ _ 49, kk_ _ 21, kk_ _ 45, kk_ _ 55, kk_ _ 15, kk_ _ 51]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C31001 : ∀ n : ℕ, 31001 ≤ n → n ≤ 31500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 31, kk_ _ 135, kk_ _ 57, kk_ _ 25, kk_ _ 69, kk_ _ 141, kk_ _ 37, kk_ _ 3,
    kk_ _ 159, kk_ _ 43, kk_ _ 129, kk_ _ 153, kk_ _ 7, kk_ _ 51, kk_ _ 93, kk_ _ 19, kk_ _ 57,
    kk_ _ 3, kk_ _ 25, kk_ _ 99, kk_ _ 9, kk_ _ 25, kk_ _ 33, kk_ _ 15, kk_ _ 31, kk_ _ 39,
    kk_ _ 15, kk_ _ 23, kk_ _ 81, kk_ _ 9, kk_ _ 29, kk_ _ 87, kk_ _ 3, kk_ _ 55, kk_ _ 51,
    kk_ _ 9, kk_ _ 5, kk_ _ 63, kk_ _ 45, kk_ _ 1, kk_ _ 69, kk_ _ 135, kk_ _ 5, kk_ _ 105,
    kk_ _ 57, kk_ _ 29, kk_ _ 153, kk_ _ 27, kk_ _ 79, kk_ _ 21, kk_ _ 21, kk_ _ 35, kk_ _ 15,
    kk_ _ 39, kk_ _ 29, kk_ _ 135, kk_ _ 33, kk_ _ 35, kk_ _ 105, kk_ _ 39, kk_ _ 1, kk_ _ 147,
    kk_ _ 57, kk_ _ 49, kk_ _ 9, kk_ _ 51, kk_ _ 13, kk_ _ 15, kk_ _ 15, kk_ _ 19, kk_ _ 51,
    kk_ _ 75, kk_ _ 7, kk_ _ 129, kk_ _ 3, kk_ _ 1, kk_ _ 183, kk_ _ 3, kk_ _ 19, kk_ _ 21,
    kk_ _ 15, kk_ _ 13, kk_ _ 15, kk_ _ 9, kk_ _ 11, kk_ _ 21, kk_ _ 15, kk_ _ 17, kk_ _ 99,
    kk_ _ 3, kk_ _ 1, kk_ _ 63, kk_ _ 3, kk_ _ 5, kk_ _ 69, kk_ _ 39, kk_ _ 43, kk_ _ 57, kk_ _ 21,
    kk_ _ 19, kk_ _ 21, kk_ _ 15, kk_ _ 13, kk_ _ 15, kk_ _ 21, kk_ _ 19, kk_ _ 33, kk_ _ 33,
    kk_ _ 29, kk_ _ 27, kk_ _ 45, kk_ _ 35, kk_ _ 33, kk_ _ 9, kk_ _ 7, kk_ _ 39, kk_ _ 3,
    kk_ _ 13, kk_ _ 15, kk_ _ 9, kk_ _ 5, kk_ _ 63, kk_ _ 87, kk_ _ 1, kk_ _ 3, kk_ _ 15, kk_ _ 5,
    kk_ _ 3, kk_ _ 9, kk_ _ 7, kk_ _ 9, kk_ _ 213, kk_ _ 113, kk_ _ 9, kk_ _ 51, kk_ _ 5, kk_ _ 3,
    kk_ _ 45, kk_ _ 29, kk_ _ 27, kk_ _ 45, kk_ _ 35, kk_ _ 33, kk_ _ 39, kk_ _ 31, kk_ _ 15,
    kk_ _ 27, kk_ _ 25, kk_ _ 21, kk_ _ 33, kk_ _ 25, kk_ _ 33, kk_ _ 87, kk_ _ 49, kk_ _ 87,
    kk_ _ 45, kk_ _ 7, kk_ _ 63, kk_ _ 69, kk_ _ 1, kk_ _ 15, kk_ _ 3, kk_ _ 7, kk_ _ 9, kk_ _ 3,
    kk_ _ 5, kk_ _ 57, kk_ _ 153, kk_ _ 19, kk_ _ 201, kk_ _ 15, kk_ _ 125, kk_ _ 123, kk_ _ 129,
    kk_ _ 29, kk_ _ 45, kk_ _ 33, kk_ _ 23, kk_ _ 21, kk_ _ 27, kk_ _ 25, kk_ _ 27, kk_ _ 147,
    kk_ _ 11, kk_ _ 99, kk_ _ 15, kk_ _ 17, kk_ _ 105, kk_ _ 111, kk_ _ 109, kk_ _ 129, kk_ _ 147,
    kk_ _ 7, kk_ _ 9, kk_ _ 3, kk_ _ 1, kk_ _ 3, kk_ _ 147, kk_ _ 71, kk_ _ 81, kk_ _ 75, kk_ _ 77,
    kk_ _ 135, kk_ _ 81, kk_ _ 103, kk_ _ 105, kk_ _ 477, kk_ _ 95, kk_ _ 99, kk_ _ 93, kk_ _ 89,
    kk_ _ 45, kk_ _ 105, kk_ _ 41, kk_ _ 39, kk_ _ 45, kk_ _ 43, kk_ _ 45, kk_ _ 51, kk_ _ 49,
    kk_ _ 105, kk_ _ 87, kk_ _ 67, kk_ _ 69, kk_ _ 63, kk_ _ 59, kk_ _ 57, kk_ _ 207, kk_ _ 125,
    kk_ _ 81, kk_ _ 69, kk_ _ 67, kk_ _ 75, kk_ _ 75, kk_ _ 73, kk_ _ 75, kk_ _ 153, kk_ _ 97,
    kk_ _ 171, kk_ _ 87, kk_ _ 85, kk_ _ 165, kk_ _ 237, kk_ _ 95, kk_ _ 21, kk_ _ 135, kk_ _ 17,
    kk_ _ 15, kk_ _ 165, kk_ _ 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C31501 : ∀ n : ℕ, 31501 ≤ n → n ≤ 32000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 105, kk_ _ 27, kk_ _ 25, kk_ _ 39, kk_ _ 21, kk_ _ 1, kk_ _ 3, kk_ _ 27, kk_ _ 29,
    kk_ _ 123, kk_ _ 9, kk_ _ 7, kk_ _ 15, kk_ _ 15, kk_ _ 13, kk_ _ 15, kk_ _ 207, kk_ _ 5,
    kk_ _ 69, kk_ _ 27, kk_ _ 1, kk_ _ 3, kk_ _ 153, kk_ _ 35, kk_ _ 33, kk_ _ 21, kk_ _ 13,
    kk_ _ 45, kk_ _ 15, kk_ _ 13, kk_ _ 21, kk_ _ 177, kk_ _ 35, kk_ _ 99, kk_ _ 3, kk_ _ 29,
    kk_ _ 27, kk_ _ 87, kk_ _ 5, kk_ _ 63, kk_ _ 105, kk_ _ 17, kk_ _ 207, kk_ _ 75, kk_ _ 17,
    kk_ _ 9, kk_ _ 63, kk_ _ 53, kk_ _ 51, kk_ _ 27, kk_ _ 55, kk_ _ 3, kk_ _ 93, kk_ _ 35,
    kk_ _ 141, kk_ _ 45, kk_ _ 13, kk_ _ 33, kk_ _ 45, kk_ _ 37, kk_ _ 21, kk_ _ 147, kk_ _ 95,
    kk_ _ 21, kk_ _ 57, kk_ _ 25, kk_ _ 33, kk_ _ 63, kk_ _ 11, kk_ _ 129, kk_ _ 15, kk_ _ 43,
    kk_ _ 3, kk_ _ 75, kk_ _ 7, kk_ _ 69, kk_ _ 87, kk_ _ 7, kk_ _ 9, kk_ _ 3, kk_ _ 5, kk_ _ 57,
    kk_ _ 417, kk_ _ 19, kk_ _ 123, kk_ _ 15, kk_ _ 25, kk_ _ 75, kk_ _ 21, kk_ _ 113, kk_ _ 39,
    kk_ _ 57, kk_ _ 37, kk_ _ 39, kk_ _ 33, kk_ _ 29, kk_ _ 27, kk_ _ 33, kk_ _ 31, kk_ _ 51,
    kk_ _ 39, kk_ _ 17, kk_ _ 63, kk_ _ 21, kk_ _ 11, kk_ _ 105, kk_ _ 15, kk_ _ 53, kk_ _ 51,
    kk_ _ 21, kk_ _ 1, kk_ _ 3, kk_ _ 3, kk_ _ 1, kk_ _ 63, kk_ _ 9, kk_ _ 7, kk_ _ 15, kk_ _ 111,
    kk_ _ 11, kk_ _ 75, kk_ _ 213, kk_ _ 5, kk_ _ 21, kk_ _ 21, kk_ _ 65, kk_ _ 105, kk_ _ 15,
    kk_ _ 35, kk_ _ 9, kk_ _ 195, kk_ _ 35, kk_ _ 117, kk_ _ 81, kk_ _ 1, kk_ _ 21, kk_ _ 75,
    kk_ _ 233, kk_ _ 129, kk_ _ 93, kk_ _ 11, kk_ _ 15, kk_ _ 63, kk_ _ 59, kk_ _ 69, kk_ _ 165,
    kk_ _ 23, kk_ _ 3, kk_ _ 75, kk_ _ 49, kk_ _ 81, kk_ _ 177, kk_ _ 77, kk_ _ 9, kk_ _ 39,
    kk_ _ 61, kk_ _ 45, kk_ _ 75, kk_ _ 89, kk_ _ 27, kk_ _ 51, kk_ _ 25, kk_ _ 33, kk_ _ 129,
    kk_ _ 61, kk_ _ 15, kk_ _ 147, kk_ _ 37, kk_ _ 21, kk_ _ 117, kk_ _ 49, kk_ _ 297, kk_ _ 117,
    kk_ _ 1, kk_ _ 33, kk_ _ 111, kk_ _ 5, kk_ _ 135, kk_ _ 171, kk_ _ 13, kk_ _ 45, kk_ _ 93,
    kk_ _ 7, kk_ _ 141, kk_ _ 21, kk_ _ 101, kk_ _ 153, kk_ _ 105, kk_ _ 5, kk_ _ 111, kk_ _ 9,
    kk_ _ 143, kk_ _ 87, kk_ _ 189, kk_ _ 17, kk_ _ 99, kk_ _ 165, kk_ _ 155, kk_ _ 105, kk_ _ 129,
    kk_ _ 55, kk_ _ 87, kk_ _ 57, kk_ _ 49, kk_ _ 63, kk_ _ 171, kk_ _ 67, kk_ _ 57, kk_ _ 45,
    kk_ _ 37, kk_ _ 105, kk_ _ 33, kk_ _ 77, kk_ _ 45, kk_ _ 159, kk_ _ 25, kk_ _ 75, kk_ _ 45,
    kk_ _ 65, kk_ _ 33, kk_ _ 201, kk_ _ 37, kk_ _ 63, kk_ _ 225, kk_ _ 59, kk_ _ 105, kk_ _ 105,
    kk_ _ 73, kk_ _ 51, kk_ _ 3, kk_ _ 89, kk_ _ 105, kk_ _ 93, kk_ _ 5, kk_ _ 87, kk_ _ 9,
    kk_ _ 17, kk_ _ 93, kk_ _ 105, kk_ _ 23, kk_ _ 9, kk_ _ 93, kk_ _ 5, kk_ _ 15, kk_ _ 99,
    kk_ _ 11, kk_ _ 147, kk_ _ 33, kk_ _ 91, kk_ _ 9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C32001 : ∀ n : ℕ, 32001 ≤ n → n ≤ 32500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 231, kk_ _ 23, kk_ _ 3, kk_ _ 51, kk_ _ 19, kk_ _ 39, kk_ _ 243, kk_ _ 13, kk_ _ 9,
    kk_ _ 39, kk_ _ 41, kk_ _ 33, kk_ _ 63, kk_ _ 1, kk_ _ 21, kk_ _ 51, kk_ _ 25, kk_ _ 27,
    kk_ _ 81, kk_ _ 11, kk_ _ 15, kk_ _ 15, kk_ _ 17, kk_ _ 21, kk_ _ 69, kk_ _ 25, kk_ _ 3,
    kk_ _ 27, kk_ _ 1, kk_ _ 3, kk_ _ 81, kk_ _ 5, kk_ _ 3, kk_ _ 9, kk_ _ 7, kk_ _ 45, kk_ _ 15,
    kk_ _ 7, kk_ _ 21, kk_ _ 3, kk_ _ 91, kk_ _ 15, kk_ _ 3, kk_ _ 11, kk_ _ 27, kk_ _ 111,
    kk_ _ 5, kk_ _ 45, kk_ _ 21, kk_ _ 17, kk_ _ 39, kk_ _ 15, kk_ _ 37, kk_ _ 9, kk_ _ 33,
    kk_ _ 29, kk_ _ 45, kk_ _ 27, kk_ _ 1, kk_ _ 21, kk_ _ 231, kk_ _ 35, kk_ _ 57, kk_ _ 45,
    kk_ _ 11, kk_ _ 81, kk_ _ 57, kk_ _ 37, kk_ _ 21, kk_ _ 51, kk_ _ 1, kk_ _ 45, kk_ _ 27,
    kk_ _ 65, kk_ _ 9, kk_ _ 171, kk_ _ 35, kk_ _ 57, kk_ _ 15, kk_ _ 43, kk_ _ 21, kk_ _ 87,
    kk_ _ 7, kk_ _ 69, kk_ _ 81, kk_ _ 31, kk_ _ 15, kk_ _ 57, kk_ _ 5, kk_ _ 81, kk_ _ 9,
    kk_ _ 67, kk_ _ 3, kk_ _ 15, kk_ _ 1, kk_ _ 129, kk_ _ 105, kk_ _ 7, kk_ _ 15, kk_ _ 57,
    kk_ _ 11, kk_ _ 105, kk_ _ 117, kk_ _ 5, kk_ _ 27, kk_ _ 21, kk_ _ 23, kk_ _ 147, kk_ _ 15,
    kk_ _ 17, kk_ _ 39, kk_ _ 33, kk_ _ 35, kk_ _ 69, kk_ _ 27, kk_ _ 19, kk_ _ 75, kk_ _ 63,
    kk_ _ 65, kk_ _ 57, kk_ _ 9, kk_ _ 7, kk_ _ 57, kk_ _ 75, kk_ _ 47, kk_ _ 69, kk_ _ 3, kk_ _ 5,
    kk_ _ 45, kk_ _ 117, kk_ _ 59, kk_ _ 105, kk_ _ 33, kk_ _ 31, kk_ _ 33, kk_ _ 69, kk_ _ 23,
    kk_ _ 87, kk_ _ 21, kk_ _ 19, kk_ _ 21, kk_ _ 93, kk_ _ 35, kk_ _ 75, kk_ _ 33, kk_ _ 31,
    kk_ _ 33, kk_ _ 45, kk_ _ 1, kk_ _ 3, kk_ _ 51, kk_ _ 5, kk_ _ 3, kk_ _ 51, kk_ _ 11, kk_ _ 9,
    kk_ _ 57, kk_ _ 7, kk_ _ 9, kk_ _ 21, kk_ _ 1, kk_ _ 3, kk_ _ 27, kk_ _ 25, kk_ _ 33, kk_ _ 9,
    kk_ _ 7, kk_ _ 27, kk_ _ 15, kk_ _ 13, kk_ _ 21, kk_ _ 153, kk_ _ 23, kk_ _ 21, kk_ _ 9,
    kk_ _ 11, kk_ _ 27, kk_ _ 3, kk_ _ 5, kk_ _ 51, kk_ _ 9, kk_ _ 5, kk_ _ 3, kk_ _ 9, kk_ _ 1,
    kk_ _ 9, kk_ _ 3, kk_ _ 5, kk_ _ 51, kk_ _ 21, kk_ _ 19, kk_ _ 57, kk_ _ 15, kk_ _ 25,
    kk_ _ 21, kk_ _ 21, kk_ _ 17, kk_ _ 15, kk_ _ 45, kk_ _ 23, kk_ _ 21, kk_ _ 63, kk_ _ 5,
    kk_ _ 99, kk_ _ 33, kk_ _ 1, kk_ _ 93, kk_ _ 63, kk_ _ 5, kk_ _ 9, kk_ _ 21, kk_ _ 43, kk_ _ 3,
    kk_ _ 15, kk_ _ 49, kk_ _ 9, kk_ _ 33, kk_ _ 7, kk_ _ 69, kk_ _ 27, kk_ _ 1, kk_ _ 63,
    kk_ _ 33, kk_ _ 19, kk_ _ 81, kk_ _ 39, kk_ _ 13, kk_ _ 75, kk_ _ 45, kk_ _ 19, kk_ _ 99,
    kk_ _ 105, kk_ _ 25, kk_ _ 39, kk_ _ 27, kk_ _ 31, kk_ _ 33, kk_ _ 135, kk_ _ 55, kk_ _ 51,
    kk_ _ 15, kk_ _ 103, kk_ _ 45, kk_ _ 9, kk_ _ 47, kk_ _ 69, kk_ _ 3, kk_ _ 67, kk_ _ 75,
    kk_ _ 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C32501 : ∀ n : ℕ, 32501 ≤ n → n ≤ 33000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 5, kk_ _ 75, kk_ _ 27, kk_ _ 29, kk_ _ 69, kk_ _ 21, kk_ _ 17, kk_ _ 87, kk_ _ 15,
    kk_ _ 13, kk_ _ 15, kk_ _ 45, kk_ _ 35, kk_ _ 105, kk_ _ 33, kk_ _ 1, kk_ _ 3, kk_ _ 33,
    kk_ _ 31, kk_ _ 33, kk_ _ 45, kk_ _ 65, kk_ _ 15, kk_ _ 15, kk_ _ 13, kk_ _ 21, kk_ _ 57,
    kk_ _ 23, kk_ _ 21, kk_ _ 27, kk_ _ 1, kk_ _ 57, kk_ _ 3, kk_ _ 5, kk_ _ 9, kk_ _ 39, kk_ _ 5,
    kk_ _ 3, kk_ _ 9, kk_ _ 7, kk_ _ 21, kk_ _ 213, kk_ _ 17, kk_ _ 15, kk_ _ 21, kk_ _ 19,
    kk_ _ 15, kk_ _ 117, kk_ _ 11, kk_ _ 21, kk_ _ 105, kk_ _ 17, kk_ _ 3, kk_ _ 39, kk_ _ 1,
    kk_ _ 9, kk_ _ 135, kk_ _ 5, kk_ _ 15, kk_ _ 33, kk_ _ 11, kk_ _ 63, kk_ _ 93, kk_ _ 19,
    kk_ _ 57, kk_ _ 21, kk_ _ 13, kk_ _ 57, kk_ _ 69, kk_ _ 7, kk_ _ 201, kk_ _ 75, kk_ _ 67,
    kk_ _ 39, kk_ _ 3, kk_ _ 41, kk_ _ 33, kk_ _ 93, kk_ _ 49, kk_ _ 27, kk_ _ 51, kk_ _ 43,
    kk_ _ 105, kk_ _ 81, kk_ _ 17, kk_ _ 99, kk_ _ 105, kk_ _ 43, kk_ _ 105, kk_ _ 27, kk_ _ 35,
    kk_ _ 105, kk_ _ 33, kk_ _ 101, kk_ _ 3, kk_ _ 105, kk_ _ 85, kk_ _ 75, kk_ _ 51, kk_ _ 7,
    kk_ _ 15, kk_ _ 93, kk_ _ 13, kk_ _ 75, kk_ _ 3, kk_ _ 5, kk_ _ 273, kk_ _ 3, kk_ _ 1,
    kk_ _ 111, kk_ _ 75, kk_ _ 77, kk_ _ 105, kk_ _ 21, kk_ _ 109, kk_ _ 39, kk_ _ 15, kk_ _ 43,
    kk_ _ 45, kk_ _ 93, kk_ _ 29, kk_ _ 27, kk_ _ 33, kk_ _ 31, kk_ _ 33, kk_ _ 45, kk_ _ 35,
    kk_ _ 153, kk_ _ 39, kk_ _ 11, kk_ _ 69, kk_ _ 15, kk_ _ 17, kk_ _ 75, kk_ _ 63, kk_ _ 59,
    kk_ _ 57, kk_ _ 27, kk_ _ 61, kk_ _ 9, kk_ _ 129, kk_ _ 5, kk_ _ 3, kk_ _ 9, kk_ _ 7, kk_ _ 9,
    kk_ _ 45, kk_ _ 7, kk_ _ 111, kk_ _ 3, kk_ _ 1, kk_ _ 183, kk_ _ 27, kk_ _ 25, kk_ _ 21,
    kk_ _ 99, kk_ _ 17, kk_ _ 15, kk_ _ 15, kk_ _ 19, kk_ _ 21, kk_ _ 45, kk_ _ 43, kk_ _ 111,
    kk_ _ 81, kk_ _ 1, kk_ _ 273, kk_ _ 3, kk_ _ 5, kk_ _ 69, kk_ _ 45, kk_ _ 43, kk_ _ 63,
    kk_ _ 69, kk_ _ 19, kk_ _ 81, kk_ _ 15, kk_ _ 13, kk_ _ 75, kk_ _ 27, kk_ _ 79, kk_ _ 75,
    kk_ _ 117, kk_ _ 65, kk_ _ 39, kk_ _ 39, kk_ _ 35, kk_ _ 33, kk_ _ 9, kk_ _ 37, kk_ _ 51,
    kk_ _ 87, kk_ _ 47, kk_ _ 45, kk_ _ 21, kk_ _ 49, kk_ _ 63, kk_ _ 117, kk_ _ 11, kk_ _ 57,
    kk_ _ 15, kk_ _ 35, kk_ _ 63, kk_ _ 75, kk_ _ 1, kk_ _ 81, kk_ _ 3, kk_ _ 77, kk_ _ 75,
    kk_ _ 51, kk_ _ 11, kk_ _ 15, kk_ _ 15, kk_ _ 11, kk_ _ 99, kk_ _ 219, kk_ _ 23, kk_ _ 3,
    kk_ _ 99, kk_ _ 1, kk_ _ 111, kk_ _ 27, kk_ _ 37, kk_ _ 9, kk_ _ 33, kk_ _ 19, kk_ _ 15,
    kk_ _ 15, kk_ _ 25, kk_ _ 27, kk_ _ 21, kk_ _ 7, kk_ _ 27, kk_ _ 81, kk_ _ 1, kk_ _ 15,
    kk_ _ 63, kk_ _ 7, kk_ _ 9, kk_ _ 69, kk_ _ 11, kk_ _ 15, kk_ _ 237, kk_ _ 5, kk_ _ 3,
    kk_ _ 21, kk_ _ 55, kk_ _ 3, kk_ _ 15, kk_ _ 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C33001 : ∀ n : ℕ, 33001 ≤ n → n ≤ 33500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 69, kk_ _ 33, kk_ _ 7, kk_ _ 15, kk_ _ 27, kk_ _ 25, kk_ _ 15, kk_ _ 33, kk_ _ 5,
    kk_ _ 33, kk_ _ 51, kk_ _ 25, kk_ _ 3, kk_ _ 45, kk_ _ 7, kk_ _ 39, kk_ _ 117, kk_ _ 13,
    kk_ _ 15, kk_ _ 171, kk_ _ 29, kk_ _ 75, kk_ _ 105, kk_ _ 25, kk_ _ 21, kk_ _ 39, kk_ _ 17,
    kk_ _ 27, kk_ _ 141, kk_ _ 11, kk_ _ 9, kk_ _ 27, kk_ _ 17, kk_ _ 15, kk_ _ 21, kk_ _ 1,
    kk_ _ 45, kk_ _ 105, kk_ _ 5, kk_ _ 27, kk_ _ 9, kk_ _ 35, kk_ _ 33, kk_ _ 201, kk_ _ 17,
    kk_ _ 21, kk_ _ 57, kk_ _ 23, kk_ _ 15, kk_ _ 51, kk_ _ 11, kk_ _ 75, kk_ _ 93, kk_ _ 71,
    kk_ _ 3, kk_ _ 39, kk_ _ 65, kk_ _ 3, kk_ _ 81, kk_ _ 29, kk_ _ 39, kk_ _ 75, kk_ _ 35,
    kk_ _ 21, kk_ _ 81, kk_ _ 19, kk_ _ 15, kk_ _ 45, kk_ _ 65, kk_ _ 21, kk_ _ 69, kk_ _ 37,
    kk_ _ 33, kk_ _ 75, kk_ _ 1, kk_ _ 39, kk_ _ 237, kk_ _ 5, kk_ _ 45, kk_ _ 87, kk_ _ 49,
    kk_ _ 15, kk_ _ 15, kk_ _ 55, kk_ _ 9, kk_ _ 159, kk_ _ 25, kk_ _ 15, kk_ _ 165, kk_ _ 1,
    kk_ _ 21, kk_ _ 147, kk_ _ 5, kk_ _ 159, kk_ _ 9, kk_ _ 11, kk_ _ 123, kk_ _ 15, kk_ _ 49,
    kk_ _ 87, kk_ _ 21, kk_ _ 43, kk_ _ 123, kk_ _ 135, kk_ _ 91, kk_ _ 99, kk_ _ 33, kk_ _ 133,
    kk_ _ 69, kk_ _ 69, kk_ _ 109, kk_ _ 63, kk_ _ 75, kk_ _ 115, kk_ _ 81, kk_ _ 159, kk_ _ 53,
    kk_ _ 75, kk_ _ 165, kk_ _ 49, kk_ _ 135, kk_ _ 45, kk_ _ 43, kk_ _ 69, kk_ _ 39, kk_ _ 49,
    kk_ _ 63, kk_ _ 33, kk_ _ 59, kk_ _ 57, kk_ _ 39, kk_ _ 53, kk_ _ 63, kk_ _ 21, kk_ _ 47,
    kk_ _ 81, kk_ _ 27, kk_ _ 53, kk_ _ 75, kk_ _ 69, kk_ _ 35, kk_ _ 93, kk_ _ 63, kk_ _ 1,
    kk_ _ 87, kk_ _ 111, kk_ _ 7, kk_ _ 117, kk_ _ 51, kk_ _ 11, kk_ _ 15, kk_ _ 105, kk_ _ 5,
    kk_ _ 21, kk_ _ 21, kk_ _ 65, kk_ _ 3, kk_ _ 15, kk_ _ 29, kk_ _ 9, kk_ _ 21, kk_ _ 7,
    kk_ _ 135, kk_ _ 81, kk_ _ 1, kk_ _ 15, kk_ _ 123, kk_ _ 7, kk_ _ 9, kk_ _ 9, kk_ _ 11,
    kk_ _ 15, kk_ _ 3, kk_ _ 1, kk_ _ 3, kk_ _ 51, kk_ _ 5, kk_ _ 3, kk_ _ 69, kk_ _ 17, kk_ _ 15,
    kk_ _ 63, kk_ _ 37, kk_ _ 9, kk_ _ 21, kk_ _ 19, kk_ _ 87, kk_ _ 27, kk_ _ 25, kk_ _ 33,
    kk_ _ 231, kk_ _ 7, kk_ _ 27, kk_ _ 39, kk_ _ 13, kk_ _ 189, kk_ _ 63, kk_ _ 65, kk_ _ 81,
    kk_ _ 9, kk_ _ 11, kk_ _ 57, kk_ _ 3, kk_ _ 5, kk_ _ 51, kk_ _ 81, kk_ _ 55, kk_ _ 63, kk_ _ 9,
    kk_ _ 7, kk_ _ 111, kk_ _ 33, kk_ _ 35, kk_ _ 51, kk_ _ 27, kk_ _ 29, kk_ _ 87, kk_ _ 33,
    kk_ _ 91, kk_ _ 63, kk_ _ 15, kk_ _ 17, kk_ _ 33, kk_ _ 21, kk_ _ 37, kk_ _ 135, kk_ _ 123,
    kk_ _ 47, kk_ _ 45, kk_ _ 33, kk_ _ 59, kk_ _ 105, kk_ _ 63, kk_ _ 11, kk_ _ 9, kk_ _ 15,
    kk_ _ 5, kk_ _ 123, kk_ _ 9, kk_ _ 23, kk_ _ 21, kk_ _ 93, kk_ _ 7, kk_ _ 75, kk_ _ 3,
    kk_ _ 89, kk_ _ 135, kk_ _ 93, kk_ _ 5, kk_ _ 21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C33501 : ∀ n : ℕ, 33501 ≤ n → n ≤ 34000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 45, kk_ _ 17, kk_ _ 27, kk_ _ 21, kk_ _ 23, kk_ _ 9, kk_ _ 87, kk_ _ 13, kk_ _ 15,
    kk_ _ 27, kk_ _ 65, kk_ _ 45, kk_ _ 177, kk_ _ 35, kk_ _ 51, kk_ _ 45, kk_ _ 13, kk_ _ 33,
    kk_ _ 9, kk_ _ 7, kk_ _ 21, kk_ _ 57, kk_ _ 17, kk_ _ 15, kk_ _ 63, kk_ _ 49, kk_ _ 33,
    kk_ _ 63, kk_ _ 11, kk_ _ 27, kk_ _ 15, kk_ _ 17, kk_ _ 3, kk_ _ 21, kk_ _ 7, kk_ _ 9,
    kk_ _ 27, kk_ _ 13, kk_ _ 9, kk_ _ 33, kk_ _ 5, kk_ _ 3, kk_ _ 93, kk_ _ 1, kk_ _ 9, kk_ _ 45,
    kk_ _ 5, kk_ _ 27, kk_ _ 21, kk_ _ 1, kk_ _ 15, kk_ _ 15, kk_ _ 7, kk_ _ 9, kk_ _ 9, kk_ _ 11,
    kk_ _ 15, kk_ _ 3, kk_ _ 1, kk_ _ 3, kk_ _ 129, kk_ _ 5, kk_ _ 3, kk_ _ 9, kk_ _ 7, kk_ _ 9,
    kk_ _ 45, kk_ _ 67, kk_ _ 9, kk_ _ 39, kk_ _ 5, kk_ _ 3, kk_ _ 33, kk_ _ 31, kk_ _ 63,
    kk_ _ 51, kk_ _ 25, kk_ _ 57, kk_ _ 21, kk_ _ 19, kk_ _ 129, kk_ _ 75, kk_ _ 37, kk_ _ 45,
    kk_ _ 33, kk_ _ 31, kk_ _ 75, kk_ _ 63, kk_ _ 61, kk_ _ 33, kk_ _ 69, kk_ _ 37, kk_ _ 63,
    kk_ _ 51, kk_ _ 49, kk_ _ 75, kk_ _ 57, kk_ _ 17, kk_ _ 51, kk_ _ 21, kk_ _ 55, kk_ _ 63,
    kk_ _ 105, kk_ _ 5, kk_ _ 63, kk_ _ 9, kk_ _ 35, kk_ _ 75, kk_ _ 39, kk_ _ 91, kk_ _ 75,
    kk_ _ 45, kk_ _ 13, kk_ _ 81, kk_ _ 9, kk_ _ 19, kk_ _ 93, kk_ _ 15, kk_ _ 35, kk_ _ 27,
    kk_ _ 129, kk_ _ 5, kk_ _ 105, kk_ _ 9, kk_ _ 1, kk_ _ 39, kk_ _ 3, kk_ _ 17, kk_ _ 9, kk_ _ 9,
    kk_ _ 5, kk_ _ 147, kk_ _ 45, kk_ _ 1, kk_ _ 3, kk_ _ 159, kk_ _ 17, kk_ _ 135, kk_ _ 159,
    kk_ _ 11, kk_ _ 9, kk_ _ 27, kk_ _ 65, kk_ _ 21, kk_ _ 21, kk_ _ 19, kk_ _ 3, kk_ _ 75,
    kk_ _ 29, kk_ _ 9, kk_ _ 165, kk_ _ 7, kk_ _ 57, kk_ _ 129, kk_ _ 1, kk_ _ 15, kk_ _ 57,
    kk_ _ 47, kk_ _ 9, kk_ _ 9, kk_ _ 49, kk_ _ 27, kk_ _ 105, kk_ _ 1, kk_ _ 21, kk_ _ 129,
    kk_ _ 23, kk_ _ 27, kk_ _ 99, kk_ _ 11, kk_ _ 15, kk_ _ 87, kk_ _ 17, kk_ _ 75, kk_ _ 21,
    kk_ _ 41, kk_ _ 3, kk_ _ 105, kk_ _ 31, kk_ _ 3, kk_ _ 105, kk_ _ 7, kk_ _ 57, kk_ _ 99,
    kk_ _ 19, kk_ _ 21, kk_ _ 63, kk_ _ 13, kk_ _ 15, kk_ _ 9, kk_ _ 11, kk_ _ 27, kk_ _ 75,
    kk_ _ 79, kk_ _ 33, kk_ _ 141, kk_ _ 37, kk_ _ 45, kk_ _ 69, kk_ _ 11, kk_ _ 9, kk_ _ 33,
    kk_ _ 17, kk_ _ 15, kk_ _ 21, kk_ _ 19, kk_ _ 105, kk_ _ 45, kk_ _ 121, kk_ _ 111, kk_ _ 111,
    kk_ _ 13, kk_ _ 15, kk_ _ 39, kk_ _ 7, kk_ _ 9, kk_ _ 3, kk_ _ 5, kk_ _ 81, kk_ _ 183,
    kk_ _ 19, kk_ _ 87, kk_ _ 15, kk_ _ 85, kk_ _ 177, kk_ _ 15, kk_ _ 13, kk_ _ 63, kk_ _ 189,
    kk_ _ 37, kk_ _ 69, kk_ _ 3, kk_ _ 73, kk_ _ 159, kk_ _ 159, kk_ _ 61, kk_ _ 183, kk_ _ 147,
    kk_ _ 41, kk_ _ 39, kk_ _ 15, kk_ _ 47, kk_ _ 45, kk_ _ 51, kk_ _ 29, kk_ _ 69, kk_ _ 63,
    kk_ _ 35, kk_ _ 285, kk_ _ 33]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C34001 : ∀ n : ℕ, 34001 ≤ n → n ≤ 34500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 139, kk_ _ 153, kk_ _ 117, kk_ _ 11, kk_ _ 117, kk_ _ 45, kk_ _ 17, kk_ _ 243,
    kk_ _ 21, kk_ _ 109, kk_ _ 195, kk_ _ 135, kk_ _ 7, kk_ _ 231, kk_ _ 93, kk_ _ 1, kk_ _ 93,
    kk_ _ 3, kk_ _ 19, kk_ _ 21, kk_ _ 81, kk_ _ 13, kk_ _ 15, kk_ _ 9, kk_ _ 11, kk_ _ 159,
    kk_ _ 87, kk_ _ 115, kk_ _ 195, kk_ _ 63, kk_ _ 65, kk_ _ 153, kk_ _ 105, kk_ _ 145, kk_ _ 147,
    kk_ _ 75, kk_ _ 55, kk_ _ 135, kk_ _ 45, kk_ _ 47, kk_ _ 171, kk_ _ 45, kk_ _ 55, kk_ _ 69,
    kk_ _ 33, kk_ _ 31, kk_ _ 33, kk_ _ 63, kk_ _ 59, kk_ _ 159, kk_ _ 45, kk_ _ 43, kk_ _ 195,
    kk_ _ 51, kk_ _ 49, kk_ _ 171, kk_ _ 57, kk_ _ 55, kk_ _ 99, kk_ _ 63, kk_ _ 61, kk_ _ 93,
    kk_ _ 3, kk_ _ 1, kk_ _ 189, kk_ _ 9, kk_ _ 7, kk_ _ 75, kk_ _ 9, kk_ _ 17, kk_ _ 15, kk_ _ 3,
    kk_ _ 85, kk_ _ 255, kk_ _ 9, kk_ _ 5, kk_ _ 213, kk_ _ 15, kk_ _ 1, kk_ _ 99, kk_ _ 21,
    kk_ _ 7, kk_ _ 135, kk_ _ 45, kk_ _ 13, kk_ _ 45, kk_ _ 177, kk_ _ 35, kk_ _ 159, kk_ _ 33,
    kk_ _ 35, kk_ _ 27, kk_ _ 27, kk_ _ 29, kk_ _ 63, kk_ _ 21, kk_ _ 23, kk_ _ 165, kk_ _ 15,
    kk_ _ 17, kk_ _ 309, kk_ _ 57, kk_ _ 47, kk_ _ 51, kk_ _ 51, kk_ _ 1, kk_ _ 3, kk_ _ 45,
    kk_ _ 35, kk_ _ 63, kk_ _ 9, kk_ _ 7, kk_ _ 195, kk_ _ 45, kk_ _ 71, kk_ _ 21, kk_ _ 63,
    kk_ _ 23, kk_ _ 21, kk_ _ 27, kk_ _ 11, kk_ _ 117, kk_ _ 15, kk_ _ 35, kk_ _ 33, kk_ _ 21,
    kk_ _ 43, kk_ _ 3, kk_ _ 45, kk_ _ 1, kk_ _ 51, kk_ _ 3, kk_ _ 7, kk_ _ 15, kk_ _ 3, kk_ _ 11,
    kk_ _ 63, kk_ _ 93, kk_ _ 5, kk_ _ 21, kk_ _ 15, kk_ _ 17, kk_ _ 27, kk_ _ 15, kk_ _ 7,
    kk_ _ 9, kk_ _ 33, kk_ _ 23, kk_ _ 15, kk_ _ 3, kk_ _ 1, kk_ _ 285, kk_ _ 45, kk_ _ 5, kk_ _ 9,
    kk_ _ 15, kk_ _ 13, kk_ _ 3, kk_ _ 51, kk_ _ 7, kk_ _ 39, kk_ _ 27, kk_ _ 25, kk_ _ 9,
    kk_ _ 99, kk_ _ 5, kk_ _ 33, kk_ _ 33, kk_ _ 65, kk_ _ 21, kk_ _ 39, kk_ _ 7, kk_ _ 93,
    kk_ _ 21, kk_ _ 31, kk_ _ 15, kk_ _ 27, kk_ _ 5, kk_ _ 45, kk_ _ 9, kk_ _ 59, kk_ _ 3,
    kk_ _ 15, kk_ _ 1, kk_ _ 33, kk_ _ 99, kk_ _ 7, kk_ _ 63, kk_ _ 51, kk_ _ 77, kk_ _ 21,
    kk_ _ 87, kk_ _ 17, kk_ _ 51, kk_ _ 39, kk_ _ 11, kk_ _ 27, kk_ _ 123, kk_ _ 31, kk_ _ 39,
    kk_ _ 99, kk_ _ 35, kk_ _ 93, kk_ _ 105, kk_ _ 29, kk_ _ 9, kk_ _ 87, kk_ _ 13, kk_ _ 51,
    kk_ _ 51, kk_ _ 61, kk_ _ 63, kk_ _ 45, kk_ _ 59, kk_ _ 9, kk_ _ 51, kk_ _ 5, kk_ _ 33,
    kk_ _ 111, kk_ _ 59, kk_ _ 141, kk_ _ 75, kk_ _ 25, kk_ _ 9, kk_ _ 21, kk_ _ 31, kk_ _ 15,
    kk_ _ 27, kk_ _ 29, kk_ _ 39, kk_ _ 81, kk_ _ 7, kk_ _ 45, kk_ _ 339, kk_ _ 1, kk_ _ 15,
    kk_ _ 45, kk_ _ 7, kk_ _ 9, kk_ _ 111, kk_ _ 61, kk_ _ 15, kk_ _ 15, kk_ _ 31, kk_ _ 21,
    kk_ _ 9, kk_ _ 7, kk_ _ 93, kk_ _ 15, kk_ _ 1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C34501 : ∀ n : ℕ, 34501 ≤ n → n ≤ 35000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 81, kk_ _ 33, kk_ _ 5, kk_ _ 105, kk_ _ 9, kk_ _ 1, kk_ _ 75, kk_ _ 3, kk_ _ 19,
    kk_ _ 63, kk_ _ 21, kk_ _ 13, kk_ _ 57, kk_ _ 9, kk_ _ 19, kk_ _ 75, kk_ _ 15, kk_ _ 53,
    kk_ _ 51, kk_ _ 3, kk_ _ 41, kk_ _ 45, kk_ _ 3, kk_ _ 35, kk_ _ 39, kk_ _ 39, kk_ _ 35,
    kk_ _ 57, kk_ _ 45, kk_ _ 23, kk_ _ 51, kk_ _ 27, kk_ _ 17, kk_ _ 81, kk_ _ 21, kk_ _ 35,
    kk_ _ 75, kk_ _ 27, kk_ _ 29, kk_ _ 69, kk_ _ 69, kk_ _ 47, kk_ _ 3, kk_ _ 105, kk_ _ 1,
    kk_ _ 81, kk_ _ 57, kk_ _ 7, kk_ _ 9, kk_ _ 51, kk_ _ 11, kk_ _ 117, kk_ _ 87, kk_ _ 5,
    kk_ _ 3, kk_ _ 75, kk_ _ 65, kk_ _ 33, kk_ _ 69, kk_ _ 29, kk_ _ 9, kk_ _ 105, kk_ _ 23,
    kk_ _ 21, kk_ _ 117, kk_ _ 19, kk_ _ 45, kk_ _ 93, kk_ _ 35, kk_ _ 9, kk_ _ 51, kk_ _ 95,
    kk_ _ 33, kk_ _ 45, kk_ _ 1, kk_ _ 21, kk_ _ 105, kk_ _ 65, kk_ _ 9, kk_ _ 69, kk_ _ 11,
    kk_ _ 15, kk_ _ 63, kk_ _ 19, kk_ _ 3, kk_ _ 21, kk_ _ 83, kk_ _ 3, kk_ _ 129, kk_ _ 7,
    kk_ _ 75, kk_ _ 135, kk_ _ 7, kk_ _ 15, kk_ _ 3, kk_ _ 89, kk_ _ 27, kk_ _ 147, kk_ _ 5,
    kk_ _ 21, kk_ _ 321, kk_ _ 17, kk_ _ 33, kk_ _ 21, kk_ _ 37, kk_ _ 9, kk_ _ 345, kk_ _ 13,
    kk_ _ 39, kk_ _ 27, kk_ _ 35, kk_ _ 57, kk_ _ 33, kk_ _ 35, kk_ _ 9, kk_ _ 231, kk_ _ 5,
    kk_ _ 105, kk_ _ 9, kk_ _ 19, kk_ _ 21, kk_ _ 15, kk_ _ 17, kk_ _ 9, kk_ _ 57, kk_ _ 5,
    kk_ _ 87, kk_ _ 63, kk_ _ 1, kk_ _ 3, kk_ _ 219, kk_ _ 17, kk_ _ 117, kk_ _ 39, kk_ _ 11,
    kk_ _ 9, kk_ _ 45, kk_ _ 73, kk_ _ 99, kk_ _ 243, kk_ _ 25, kk_ _ 63, kk_ _ 57, kk_ _ 31,
    kk_ _ 51, kk_ _ 105, kk_ _ 13, kk_ _ 75, kk_ _ 51, kk_ _ 19, kk_ _ 39, kk_ _ 45, kk_ _ 43,
    kk_ _ 69, kk_ _ 273, kk_ _ 31, kk_ _ 33, kk_ _ 123, kk_ _ 59, kk_ _ 57, kk_ _ 75, kk_ _ 17,
    kk_ _ 45, kk_ _ 21, kk_ _ 11, kk_ _ 51, kk_ _ 15, kk_ _ 77, kk_ _ 75, kk_ _ 249, kk_ _ 1,
    kk_ _ 3, kk_ _ 3, kk_ _ 1, kk_ _ 69, kk_ _ 45, kk_ _ 95, kk_ _ 15, kk_ _ 39, kk_ _ 11,
    kk_ _ 15, kk_ _ 117, kk_ _ 17, kk_ _ 201, kk_ _ 27, kk_ _ 25, kk_ _ 3, kk_ _ 147, kk_ _ 35,
    kk_ _ 3, kk_ _ 339, kk_ _ 13, kk_ _ 165, kk_ _ 195, kk_ _ 7, kk_ _ 21, kk_ _ 45, kk_ _ 53,
    kk_ _ 15, kk_ _ 81, kk_ _ 59, kk_ _ 57, kk_ _ 57, kk_ _ 11, kk_ _ 39, kk_ _ 69, kk_ _ 67,
    kk_ _ 3, kk_ _ 21, kk_ _ 43, kk_ _ 39, kk_ _ 165, kk_ _ 13, kk_ _ 171, kk_ _ 33, kk_ _ 49,
    kk_ _ 15, kk_ _ 87, kk_ _ 25, kk_ _ 21, kk_ _ 339, kk_ _ 5, kk_ _ 105, kk_ _ 105, kk_ _ 11,
    kk_ _ 75, kk_ _ 105, kk_ _ 7, kk_ _ 111, kk_ _ 21, kk_ _ 1, kk_ _ 87, kk_ _ 117, kk_ _ 55,
    kk_ _ 57, kk_ _ 9, kk_ _ 77, kk_ _ 93, kk_ _ 81, kk_ _ 103, kk_ _ 69, kk_ _ 165, kk_ _ 37,
    kk_ _ 39, kk_ _ 93, kk_ _ 31, kk_ _ 33, kk_ _ 57, kk_ _ 85, kk_ _ 51]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C35001 : ∀ n : ℕ, 35001 ≤ n → n ≤ 35500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 21, kk_ _ 23, kk_ _ 45, kk_ _ 45, kk_ _ 49, kk_ _ 99, kk_ _ 75, kk_ _ 35, kk_ _ 99,
    kk_ _ 39, kk_ _ 59, kk_ _ 75, kk_ _ 63, kk_ _ 79, kk_ _ 69, kk_ _ 51, kk_ _ 73, kk_ _ 75,
    kk_ _ 15, kk_ _ 13, kk_ _ 129, kk_ _ 63, kk_ _ 23, kk_ _ 21, kk_ _ 201, kk_ _ 1, kk_ _ 27,
    kk_ _ 3, kk_ _ 31, kk_ _ 9, kk_ _ 165, kk_ _ 5, kk_ _ 15, kk_ _ 15, kk_ _ 11, kk_ _ 45,
    kk_ _ 15, kk_ _ 7, kk_ _ 51, kk_ _ 27, kk_ _ 1, kk_ _ 15, kk_ _ 3, kk_ _ 19, kk_ _ 9,
    kk_ _ 129, kk_ _ 5, kk_ _ 15, kk_ _ 9, kk_ _ 11, kk_ _ 51, kk_ _ 45, kk_ _ 23, kk_ _ 9,
    kk_ _ 147, kk_ _ 5, kk_ _ 3, kk_ _ 33, kk_ _ 11, kk_ _ 9, kk_ _ 99, kk_ _ 17, kk_ _ 15,
    kk_ _ 21, kk_ _ 19, kk_ _ 21, kk_ _ 285, kk_ _ 85, kk_ _ 21, kk_ _ 81, kk_ _ 59, kk_ _ 15,
    kk_ _ 165, kk_ _ 79, kk_ _ 9, kk_ _ 69, kk_ _ 5, kk_ _ 3, kk_ _ 69, kk_ _ 11, kk_ _ 9,
    kk_ _ 57, kk_ _ 55, kk_ _ 99, kk_ _ 81, kk_ _ 55, kk_ _ 93, kk_ _ 333, kk_ _ 49, kk_ _ 21,
    kk_ _ 75, kk_ _ 43, kk_ _ 15, kk_ _ 39, kk_ _ 31, kk_ _ 75, kk_ _ 87, kk_ _ 25, kk_ _ 69,
    kk_ _ 51, kk_ _ 49, kk_ _ 63, kk_ _ 117, kk_ _ 49, kk_ _ 57, kk_ _ 105, kk_ _ 13, kk_ _ 63,
    kk_ _ 135, kk_ _ 61, kk_ _ 69, kk_ _ 3, kk_ _ 25, kk_ _ 99, kk_ _ 81, kk_ _ 79, kk_ _ 33,
    kk_ _ 15, kk_ _ 79, kk_ _ 39, kk_ _ 15, kk_ _ 23, kk_ _ 45, kk_ _ 159, kk_ _ 29, kk_ _ 111,
    kk_ _ 3, kk_ _ 35, kk_ _ 105, kk_ _ 177, kk_ _ 5, kk_ _ 63, kk_ _ 15, kk_ _ 11, kk_ _ 69,
    kk_ _ 45, kk_ _ 7, kk_ _ 105, kk_ _ 129, kk_ _ 1, kk_ _ 81, kk_ _ 27, kk_ _ 5, kk_ _ 135,
    kk_ _ 33, kk_ _ 25, kk_ _ 153, kk_ _ 15, kk_ _ 19, kk_ _ 147, kk_ _ 21, kk_ _ 13, kk_ _ 225,
    kk_ _ 201, kk_ _ 29, kk_ _ 111, kk_ _ 3, kk_ _ 37, kk_ _ 189, kk_ _ 3, kk_ _ 5, kk_ _ 57,
    kk_ _ 75, kk_ _ 11, kk_ _ 51, kk_ _ 21, kk_ _ 67, kk_ _ 45, kk_ _ 15, kk_ _ 13, kk_ _ 51,
    kk_ _ 63, kk_ _ 7, kk_ _ 189, kk_ _ 69, kk_ _ 29, kk_ _ 27, kk_ _ 45, kk_ _ 5, kk_ _ 21,
    kk_ _ 39, kk_ _ 37, kk_ _ 27, kk_ _ 51, kk_ _ 31, kk_ _ 9, kk_ _ 63, kk_ _ 85, kk_ _ 15,
    kk_ _ 27, kk_ _ 19, kk_ _ 213, kk_ _ 33, kk_ _ 35, kk_ _ 339, kk_ _ 69, kk_ _ 13, kk_ _ 195,
    kk_ _ 171, kk_ _ 7, kk_ _ 21, kk_ _ 3, kk_ _ 13, kk_ _ 15, kk_ _ 9, kk_ _ 11, kk_ _ 33,
    kk_ _ 93, kk_ _ 91, kk_ _ 27, kk_ _ 15, kk_ _ 23, kk_ _ 147, kk_ _ 9, kk_ _ 7, kk_ _ 105,
    kk_ _ 15, kk_ _ 13, kk_ _ 99, kk_ _ 21, kk_ _ 5, kk_ _ 63, kk_ _ 45, kk_ _ 1, kk_ _ 57,
    kk_ _ 141, kk_ _ 7, kk_ _ 75, kk_ _ 51, kk_ _ 67, kk_ _ 69, kk_ _ 27, kk_ _ 43, kk_ _ 75,
    kk_ _ 21, kk_ _ 35, kk_ _ 273, kk_ _ 15, kk_ _ 29, kk_ _ 57, kk_ _ 45, kk_ _ 23, kk_ _ 105,
    kk_ _ 39, kk_ _ 41, kk_ _ 45, kk_ _ 33, kk_ _ 35, kk_ _ 75, kk_ _ 9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C35501 : ∀ n : ℕ, 35501 ≤ n → n ≤ 36000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 41, kk_ _ 225, kk_ _ 15, kk_ _ 1, kk_ _ 63, kk_ _ 21, kk_ _ 7, kk_ _ 237, kk_ _ 9,
    kk_ _ 11, kk_ _ 15, kk_ _ 3, kk_ _ 5, kk_ _ 201, kk_ _ 3, kk_ _ 1, kk_ _ 3, kk_ _ 135, kk_ _ 5,
    kk_ _ 3, kk_ _ 51, kk_ _ 53, kk_ _ 183, kk_ _ 21, kk_ _ 19, kk_ _ 21, kk_ _ 63, kk_ _ 13,
    kk_ _ 15, kk_ _ 33, kk_ _ 29, kk_ _ 27, kk_ _ 105, kk_ _ 25, kk_ _ 27, kk_ _ 45, kk_ _ 43,
    kk_ _ 153, kk_ _ 225, kk_ _ 11, kk_ _ 9, kk_ _ 93, kk_ _ 17, kk_ _ 15, kk_ _ 81, kk_ _ 1,
    kk_ _ 3, kk_ _ 75, kk_ _ 5, kk_ _ 3, kk_ _ 69, kk_ _ 13, kk_ _ 225, kk_ _ 189, kk_ _ 7,
    kk_ _ 189, kk_ _ 195, kk_ _ 155, kk_ _ 111, kk_ _ 51, kk_ _ 49, kk_ _ 177, kk_ _ 105,
    kk_ _ 101, kk_ _ 99, kk_ _ 39, kk_ _ 37, kk_ _ 93, kk_ _ 201, kk_ _ 37, kk_ _ 105, kk_ _ 27,
    kk_ _ 113, kk_ _ 105, kk_ _ 81, kk_ _ 79, kk_ _ 117, kk_ _ 147, kk_ _ 89, kk_ _ 69, kk_ _ 69,
    kk_ _ 67, kk_ _ 63, kk_ _ 135, kk_ _ 77, kk_ _ 75, kk_ _ 3, kk_ _ 83, kk_ _ 75, kk_ _ 159,
    kk_ _ 65, kk_ _ 87, kk_ _ 117, kk_ _ 71, kk_ _ 147, kk_ _ 159, kk_ _ 77, kk_ _ 105, kk_ _ 105,
    kk_ _ 29, kk_ _ 99, kk_ _ 27, kk_ _ 103, kk_ _ 171, kk_ _ 93, kk_ _ 35, kk_ _ 117, kk_ _ 123,
    kk_ _ 41, kk_ _ 117, kk_ _ 129, kk_ _ 47, kk_ _ 153, kk_ _ 111, kk_ _ 1, kk_ _ 201, kk_ _ 63,
    kk_ _ 65, kk_ _ 9, kk_ _ 63, kk_ _ 11, kk_ _ 15, kk_ _ 153, kk_ _ 131, kk_ _ 3, kk_ _ 159,
    kk_ _ 77, kk_ _ 3, kk_ _ 81, kk_ _ 163, kk_ _ 9, kk_ _ 33, kk_ _ 35, kk_ _ 165, kk_ _ 39,
    kk_ _ 25, kk_ _ 27, kk_ _ 207, kk_ _ 19, kk_ _ 21, kk_ _ 255, kk_ _ 13, kk_ _ 15, kk_ _ 111,
    kk_ _ 19, kk_ _ 39, kk_ _ 117, kk_ _ 43, kk_ _ 39, kk_ _ 3, kk_ _ 1, kk_ _ 33, kk_ _ 3,
    kk_ _ 55, kk_ _ 207, kk_ _ 195, kk_ _ 17, kk_ _ 15, kk_ _ 21, kk_ _ 11, kk_ _ 75, kk_ _ 15,
    kk_ _ 25, kk_ _ 69, kk_ _ 21, kk_ _ 31, kk_ _ 3, kk_ _ 27, kk_ _ 1, kk_ _ 39, kk_ _ 165,
    kk_ _ 7, kk_ _ 87, kk_ _ 51, kk_ _ 13, kk_ _ 81, kk_ _ 15, kk_ _ 55, kk_ _ 21, kk_ _ 9,
    kk_ _ 61, kk_ _ 33, kk_ _ 3, kk_ _ 29, kk_ _ 99, kk_ _ 141, kk_ _ 5, kk_ _ 75, kk_ _ 309,
    kk_ _ 17, kk_ _ 51, kk_ _ 15, kk_ _ 47, kk_ _ 9, kk_ _ 21, kk_ _ 41, kk_ _ 57, kk_ _ 27,
    kk_ _ 1, kk_ _ 63, kk_ _ 105, kk_ _ 7, kk_ _ 27, kk_ _ 69, kk_ _ 13, kk_ _ 81, kk_ _ 63,
    kk_ _ 17, kk_ _ 81, kk_ _ 57, kk_ _ 11, kk_ _ 27, kk_ _ 57, kk_ _ 5, kk_ _ 33, kk_ _ 81,
    kk_ _ 35, kk_ _ 57, kk_ _ 39, kk_ _ 29, kk_ _ 9, kk_ _ 33, kk_ _ 23, kk_ _ 15, kk_ _ 27,
    kk_ _ 41, kk_ _ 57, kk_ _ 57, kk_ _ 25, kk_ _ 9, kk_ _ 51, kk_ _ 13, kk_ _ 3, kk_ _ 45,
    kk_ _ 7, kk_ _ 21, kk_ _ 63, kk_ _ 7, kk_ _ 15, kk_ _ 3, kk_ _ 31, kk_ _ 15, kk_ _ 75, kk_ _ 5,
    kk_ _ 21, kk_ _ 15, kk_ _ 17, kk_ _ 3, kk_ _ 15, kk_ _ 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C36001 : ∀ n : ℕ, 36001 ≤ n → n ≤ 36500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 9, kk_ _ 93, kk_ _ 7, kk_ _ 9, kk_ _ 3, kk_ _ 1, kk_ _ 3, kk_ _ 93, kk_ _ 19,
    kk_ _ 87, kk_ _ 15, kk_ _ 13, kk_ _ 57, kk_ _ 45, kk_ _ 31, kk_ _ 99, kk_ _ 27, kk_ _ 25,
    kk_ _ 45, kk_ _ 27, kk_ _ 25, kk_ _ 93, kk_ _ 63, kk_ _ 35, kk_ _ 33, kk_ _ 15, kk_ _ 43,
    kk_ _ 105, kk_ _ 51, kk_ _ 23, kk_ _ 45, kk_ _ 3, kk_ _ 143, kk_ _ 69, kk_ _ 3, kk_ _ 11,
    kk_ _ 57, kk_ _ 153, kk_ _ 5, kk_ _ 81, kk_ _ 15, kk_ _ 23, kk_ _ 75, kk_ _ 21, kk_ _ 7,
    kk_ _ 99, kk_ _ 57, kk_ _ 13, kk_ _ 165, kk_ _ 87, kk_ _ 5, kk_ _ 87, kk_ _ 45, kk_ _ 1,
    kk_ _ 27, kk_ _ 39, kk_ _ 17, kk_ _ 147, kk_ _ 111, kk_ _ 11, kk_ _ 15, kk_ _ 27, kk_ _ 65,
    kk_ _ 135, kk_ _ 21, kk_ _ 59, kk_ _ 3, kk_ _ 237, kk_ _ 71, kk_ _ 123, kk_ _ 45, kk_ _ 7,
    kk_ _ 15, kk_ _ 39, kk_ _ 41, kk_ _ 141, kk_ _ 87, kk_ _ 5, kk_ _ 51, kk_ _ 147, kk_ _ 25,
    kk_ _ 27, kk_ _ 153, kk_ _ 61, kk_ _ 39, kk_ _ 105, kk_ _ 13, kk_ _ 15, kk_ _ 141, kk_ _ 29,
    kk_ _ 171, kk_ _ 33, kk_ _ 55, kk_ _ 81, kk_ _ 39, kk_ _ 85, kk_ _ 57, kk_ _ 45, kk_ _ 11,
    kk_ _ 9, kk_ _ 15, kk_ _ 13, kk_ _ 45, kk_ _ 21, kk_ _ 19, kk_ _ 51, kk_ _ 27, kk_ _ 25,
    kk_ _ 81, kk_ _ 123, kk_ _ 71, kk_ _ 117, kk_ _ 117, kk_ _ 41, kk_ _ 21, kk_ _ 45, kk_ _ 17,
    kk_ _ 27, kk_ _ 231, kk_ _ 11, kk_ _ 51, kk_ _ 207, kk_ _ 5, kk_ _ 141, kk_ _ 63, kk_ _ 11,
    kk_ _ 45, kk_ _ 195, kk_ _ 41, kk_ _ 9, kk_ _ 45, kk_ _ 13, kk_ _ 3, kk_ _ 39, kk_ _ 7,
    kk_ _ 21, kk_ _ 33, kk_ _ 67, kk_ _ 15, kk_ _ 39, kk_ _ 31, kk_ _ 15, kk_ _ 57, kk_ _ 11,
    kk_ _ 99, kk_ _ 15, kk_ _ 25, kk_ _ 3, kk_ _ 21, kk_ _ 7, kk_ _ 39, kk_ _ 153, kk_ _ 7,
    kk_ _ 45, kk_ _ 3, kk_ _ 61, kk_ _ 153, kk_ _ 3, kk_ _ 25, kk_ _ 21, kk_ _ 135, kk_ _ 17,
    kk_ _ 27, kk_ _ 15, kk_ _ 11, kk_ _ 141, kk_ _ 117, kk_ _ 17, kk_ _ 45, kk_ _ 33, kk_ _ 1,
    kk_ _ 45, kk_ _ 27, kk_ _ 5, kk_ _ 213, kk_ _ 255, kk_ _ 35, kk_ _ 195, kk_ _ 15, kk_ _ 91,
    kk_ _ 21, kk_ _ 87, kk_ _ 23, kk_ _ 15, kk_ _ 63, kk_ _ 79, kk_ _ 105, kk_ _ 57, kk_ _ 5,
    kk_ _ 87, kk_ _ 69, kk_ _ 85, kk_ _ 3, kk_ _ 45, kk_ _ 77, kk_ _ 261, kk_ _ 75, kk_ _ 55,
    kk_ _ 99, kk_ _ 57, kk_ _ 49, kk_ _ 63, kk_ _ 63, kk_ _ 25, kk_ _ 57, kk_ _ 39, kk_ _ 115,
    kk_ _ 63, kk_ _ 75, kk_ _ 31, kk_ _ 129, kk_ _ 105, kk_ _ 43, kk_ _ 39, kk_ _ 111, kk_ _ 91,
    kk_ _ 45, kk_ _ 93, kk_ _ 55, kk_ _ 57, kk_ _ 9, kk_ _ 193, kk_ _ 105, kk_ _ 75, kk_ _ 17,
    kk_ _ 99, kk_ _ 3, kk_ _ 23, kk_ _ 69, kk_ _ 9, kk_ _ 5, kk_ _ 123, kk_ _ 93, kk_ _ 1, kk_ _ 3,
    kk_ _ 21, kk_ _ 5, kk_ _ 3, kk_ _ 45, kk_ _ 13, kk_ _ 15, kk_ _ 207, kk_ _ 7, kk_ _ 9,
    kk_ _ 33, kk_ _ 35, kk_ _ 105, kk_ _ 27, kk_ _ 25, kk_ _ 27]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C36501 : ∀ n : ℕ, 36501 ≤ n → n ≤ 37000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 69, kk_ _ 25, kk_ _ 123, kk_ _ 15, kk_ _ 13, kk_ _ 15, kk_ _ 45, kk_ _ 43,
    kk_ _ 45, kk_ _ 51, kk_ _ 29, kk_ _ 27, kk_ _ 3, kk_ _ 1, kk_ _ 33, kk_ _ 9, kk_ _ 7, kk_ _ 63,
    kk_ _ 45, kk_ _ 11, kk_ _ 45, kk_ _ 15, kk_ _ 5, kk_ _ 51, kk_ _ 9, kk_ _ 11, kk_ _ 75,
    kk_ _ 15, kk_ _ 29, kk_ _ 93, kk_ _ 21, kk_ _ 23, kk_ _ 87, kk_ _ 39, kk_ _ 29, kk_ _ 99,
    kk_ _ 33, kk_ _ 53, kk_ _ 51, kk_ _ 57, kk_ _ 55, kk_ _ 87, kk_ _ 57, kk_ _ 65, kk_ _ 39,
    kk_ _ 51, kk_ _ 35, kk_ _ 33, kk_ _ 39, kk_ _ 29, kk_ _ 51, kk_ _ 33, kk_ _ 23, kk_ _ 21,
    kk_ _ 27, kk_ _ 25, kk_ _ 15, kk_ _ 75, kk_ _ 11, kk_ _ 33, kk_ _ 15, kk_ _ 53, kk_ _ 27,
    kk_ _ 69, kk_ _ 23, kk_ _ 45, kk_ _ 63, kk_ _ 7, kk_ _ 39, kk_ _ 3, kk_ _ 35, kk_ _ 117,
    kk_ _ 63, kk_ _ 5, kk_ _ 21, kk_ _ 45, kk_ _ 17, kk_ _ 27, kk_ _ 51, kk_ _ 17, kk_ _ 9,
    kk_ _ 27, kk_ _ 83, kk_ _ 15, kk_ _ 27, kk_ _ 19, kk_ _ 3, kk_ _ 33, kk_ _ 35, kk_ _ 3,
    kk_ _ 39, kk_ _ 7, kk_ _ 123, kk_ _ 51, kk_ _ 7, kk_ _ 21, kk_ _ 3, kk_ _ 13, kk_ _ 15,
    kk_ _ 9, kk_ _ 11, kk_ _ 75, kk_ _ 15, kk_ _ 31, kk_ _ 39, kk_ _ 69, kk_ _ 77, kk_ _ 33,
    kk_ _ 21, kk_ _ 29, kk_ _ 39, kk_ _ 15, kk_ _ 13, kk_ _ 51, kk_ _ 9, kk_ _ 35, kk_ _ 57,
    kk_ _ 45, kk_ _ 29, kk_ _ 27, kk_ _ 45, kk_ _ 5, kk_ _ 33, kk_ _ 39, kk_ _ 11, kk_ _ 39,
    kk_ _ 33, kk_ _ 35, kk_ _ 9, kk_ _ 21, kk_ _ 71, kk_ _ 3, kk_ _ 27, kk_ _ 19, kk_ _ 9,
    kk_ _ 75, kk_ _ 7, kk_ _ 15, kk_ _ 69, kk_ _ 1, kk_ _ 105, kk_ _ 3, kk_ _ 5, kk_ _ 21, kk_ _ 3,
    kk_ _ 1, kk_ _ 15, kk_ _ 75, kk_ _ 11, kk_ _ 9, kk_ _ 111, kk_ _ 17, kk_ _ 15, kk_ _ 69,
    kk_ _ 23, kk_ _ 21, kk_ _ 33, kk_ _ 55, kk_ _ 39, kk_ _ 27, kk_ _ 35, kk_ _ 33, kk_ _ 45,
    kk_ _ 19, kk_ _ 69, kk_ _ 39, kk_ _ 13, kk_ _ 87, kk_ _ 141, kk_ _ 7, kk_ _ 81, kk_ _ 57,
    kk_ _ 25, kk_ _ 39, kk_ _ 63, kk_ _ 5, kk_ _ 33, kk_ _ 63, kk_ _ 65, kk_ _ 27, kk_ _ 15,
    kk_ _ 7, kk_ _ 33, kk_ _ 75, kk_ _ 49, kk_ _ 15, kk_ _ 3, kk_ _ 43, kk_ _ 21, kk_ _ 33,
    kk_ _ 5, kk_ _ 63, kk_ _ 15, kk_ _ 11, kk_ _ 33, kk_ _ 21, kk_ _ 7, kk_ _ 117, kk_ _ 21,
    kk_ _ 1, kk_ _ 45, kk_ _ 27, kk_ _ 7, kk_ _ 21, kk_ _ 9, kk_ _ 11, kk_ _ 15, kk_ _ 3, kk_ _ 5,
    kk_ _ 99, kk_ _ 9, kk_ _ 5, kk_ _ 3, kk_ _ 15, kk_ _ 1, kk_ _ 165, kk_ _ 63, kk_ _ 7, kk_ _ 9,
    kk_ _ 39, kk_ _ 55, kk_ _ 153, kk_ _ 27, kk_ _ 25, kk_ _ 63, kk_ _ 21, kk_ _ 25, kk_ _ 57,
    kk_ _ 15, kk_ _ 13, kk_ _ 291, kk_ _ 33, kk_ _ 37, kk_ _ 45, kk_ _ 27, kk_ _ 25, kk_ _ 45,
    kk_ _ 3, kk_ _ 35, kk_ _ 33, kk_ _ 39, kk_ _ 37, kk_ _ 63, kk_ _ 9, kk_ _ 59, kk_ _ 69,
    kk_ _ 63, kk_ _ 17, kk_ _ 51, kk_ _ 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C37001 : ∀ n : ℕ, 37001 ≤ n → n ≤ 37500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 55, kk_ _ 57, kk_ _ 33, kk_ _ 5, kk_ _ 87, kk_ _ 9, kk_ _ 35, kk_ _ 3, kk_ _ 21,
    kk_ _ 1, kk_ _ 75, kk_ _ 93, kk_ _ 13, kk_ _ 171, kk_ _ 9, kk_ _ 29, kk_ _ 15, kk_ _ 123,
    kk_ _ 19, kk_ _ 21, kk_ _ 45, kk_ _ 5, kk_ _ 267, kk_ _ 9, kk_ _ 11, kk_ _ 129, kk_ _ 33,
    kk_ _ 83, kk_ _ 39, kk_ _ 57, kk_ _ 119, kk_ _ 117, kk_ _ 93, kk_ _ 19, kk_ _ 147, kk_ _ 15,
    kk_ _ 13, kk_ _ 63, kk_ _ 39, kk_ _ 59, kk_ _ 135, kk_ _ 87, kk_ _ 37, kk_ _ 165, kk_ _ 33,
    kk_ _ 5, kk_ _ 45, kk_ _ 75, kk_ _ 41, kk_ _ 39, kk_ _ 15, kk_ _ 55, kk_ _ 93, kk_ _ 51,
    kk_ _ 13, kk_ _ 165, kk_ _ 57, kk_ _ 55, kk_ _ 21, kk_ _ 3, kk_ _ 101, kk_ _ 75, kk_ _ 147,
    kk_ _ 11, kk_ _ 69, kk_ _ 111, kk_ _ 37, kk_ _ 87, kk_ _ 21, kk_ _ 83, kk_ _ 81, kk_ _ 27,
    kk_ _ 97, kk_ _ 51, kk_ _ 93, kk_ _ 29, kk_ _ 207, kk_ _ 33, kk_ _ 41, kk_ _ 21, kk_ _ 39,
    kk_ _ 25, kk_ _ 147, kk_ _ 171, kk_ _ 11, kk_ _ 225, kk_ _ 15, kk_ _ 5, kk_ _ 39, kk_ _ 9,
    kk_ _ 95, kk_ _ 123, kk_ _ 15, kk_ _ 29, kk_ _ 9, kk_ _ 171, kk_ _ 5, kk_ _ 57, kk_ _ 75,
    kk_ _ 1, kk_ _ 21, kk_ _ 117, kk_ _ 17, kk_ _ 9, kk_ _ 153, kk_ _ 11, kk_ _ 165, kk_ _ 27,
    kk_ _ 59, kk_ _ 3, kk_ _ 21, kk_ _ 53, kk_ _ 27, kk_ _ 111, kk_ _ 13, kk_ _ 285, kk_ _ 75,
    kk_ _ 37, kk_ _ 15, kk_ _ 69, kk_ _ 71, kk_ _ 63, kk_ _ 75, kk_ _ 5, kk_ _ 27, kk_ _ 195,
    kk_ _ 53, kk_ _ 57, kk_ _ 15, kk_ _ 17, kk_ _ 45, kk_ _ 75, kk_ _ 43, kk_ _ 45, kk_ _ 69,
    kk_ _ 49, kk_ _ 135, kk_ _ 33, kk_ _ 35, kk_ _ 27, kk_ _ 39, kk_ _ 85, kk_ _ 225, kk_ _ 201,
    kk_ _ 17, kk_ _ 15, kk_ _ 207, kk_ _ 43, kk_ _ 81, kk_ _ 57, kk_ _ 59, kk_ _ 105, kk_ _ 33,
    kk_ _ 1, kk_ _ 3, kk_ _ 111, kk_ _ 7, kk_ _ 63, kk_ _ 45, kk_ _ 43, kk_ _ 15, kk_ _ 15,
    kk_ _ 13, kk_ _ 51, kk_ _ 9, kk_ _ 25, kk_ _ 27, kk_ _ 27, kk_ _ 1, kk_ _ 123, kk_ _ 21,
    kk_ _ 35, kk_ _ 33, kk_ _ 9, kk_ _ 11, kk_ _ 45, kk_ _ 15, kk_ _ 133, kk_ _ 21, kk_ _ 3,
    kk_ _ 1, kk_ _ 147, kk_ _ 3, kk_ _ 11, kk_ _ 9, kk_ _ 51, kk_ _ 5, kk_ _ 153, kk_ _ 69,
    kk_ _ 17, kk_ _ 129, kk_ _ 63, kk_ _ 23, kk_ _ 9, kk_ _ 33, kk_ _ 31, kk_ _ 15, kk_ _ 27,
    kk_ _ 85, kk_ _ 63, kk_ _ 39, kk_ _ 43, kk_ _ 183, kk_ _ 39, kk_ _ 13, kk_ _ 51, kk_ _ 75,
    kk_ _ 7, kk_ _ 111, kk_ _ 63, kk_ _ 25, kk_ _ 87, kk_ _ 57, kk_ _ 19, kk_ _ 33, kk_ _ 9,
    kk_ _ 55, kk_ _ 27, kk_ _ 69, kk_ _ 43, kk_ _ 105, kk_ _ 3, kk_ _ 37, kk_ _ 69, kk_ _ 87,
    kk_ _ 11, kk_ _ 57, kk_ _ 33, kk_ _ 35, kk_ _ 51, kk_ _ 21, kk_ _ 85, kk_ _ 105, kk_ _ 21,
    kk_ _ 23, kk_ _ 75, kk_ _ 27, kk_ _ 13, kk_ _ 15, kk_ _ 57, kk_ _ 19, kk_ _ 87, kk_ _ 3,
    kk_ _ 5, kk_ _ 27, kk_ _ 9, kk_ _ 53, kk_ _ 33, kk_ _ 9, kk_ _ 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C37501 : ∀ n : ℕ, 37501 ≤ n → n ≤ 38000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 9, kk_ _ 3, kk_ _ 5, kk_ _ 99, kk_ _ 27, kk_ _ 5, kk_ _ 3, kk_ _ 33, kk_ _ 11,
    kk_ _ 9, kk_ _ 15, kk_ _ 13, kk_ _ 63, kk_ _ 21, kk_ _ 19, kk_ _ 15, kk_ _ 27, kk_ _ 25,
    kk_ _ 9, kk_ _ 33, kk_ _ 5, kk_ _ 27, kk_ _ 45, kk_ _ 1, kk_ _ 21, kk_ _ 15, kk_ _ 7, kk_ _ 63,
    kk_ _ 9, kk_ _ 11, kk_ _ 45, kk_ _ 3, kk_ _ 5, kk_ _ 21, kk_ _ 3, kk_ _ 1, kk_ _ 45, kk_ _ 3,
    kk_ _ 11, kk_ _ 9, kk_ _ 9, kk_ _ 5, kk_ _ 57, kk_ _ 105, kk_ _ 1, kk_ _ 99, kk_ _ 105,
    kk_ _ 23, kk_ _ 9, kk_ _ 33, kk_ _ 31, kk_ _ 15, kk_ _ 27, kk_ _ 35, kk_ _ 39, kk_ _ 21,
    kk_ _ 35, kk_ _ 27, kk_ _ 39, kk_ _ 13, kk_ _ 159, kk_ _ 33, kk_ _ 7, kk_ _ 21, kk_ _ 63,
    kk_ _ 25, kk_ _ 15, kk_ _ 57, kk_ _ 5, kk_ _ 51, kk_ _ 51, kk_ _ 55, kk_ _ 3, kk_ _ 15,
    kk_ _ 7, kk_ _ 159, kk_ _ 63, kk_ _ 7, kk_ _ 141, kk_ _ 3, kk_ _ 29, kk_ _ 117, kk_ _ 33,
    kk_ _ 25, kk_ _ 21, kk_ _ 111, kk_ _ 17, kk_ _ 105, kk_ _ 15, kk_ _ 37, kk_ _ 165, kk_ _ 147,
    kk_ _ 95, kk_ _ 159, kk_ _ 27, kk_ _ 1, kk_ _ 87, kk_ _ 3, kk_ _ 49, kk_ _ 81, kk_ _ 45,
    kk_ _ 13, kk_ _ 483, kk_ _ 9, kk_ _ 103, kk_ _ 69, kk_ _ 147, kk_ _ 67, kk_ _ 129, kk_ _ 27,
    kk_ _ 59, kk_ _ 75, kk_ _ 135, kk_ _ 71, kk_ _ 81, kk_ _ 15, kk_ _ 77, kk_ _ 45, kk_ _ 45,
    kk_ _ 41, kk_ _ 225, kk_ _ 87, kk_ _ 53, kk_ _ 99, kk_ _ 33, kk_ _ 59, kk_ _ 135, kk_ _ 57,
    kk_ _ 41, kk_ _ 111, kk_ _ 69, kk_ _ 17, kk_ _ 123, kk_ _ 111, kk_ _ 77, kk_ _ 81, kk_ _ 57,
    kk_ _ 77, kk_ _ 129, kk_ _ 33, kk_ _ 1, kk_ _ 213, kk_ _ 93, kk_ _ 169, kk_ _ 9, kk_ _ 159,
    kk_ _ 77, kk_ _ 15, kk_ _ 15, kk_ _ 53, kk_ _ 195, kk_ _ 57, kk_ _ 7, kk_ _ 159, kk_ _ 147,
    kk_ _ 1, kk_ _ 33, kk_ _ 237, kk_ _ 35, kk_ _ 171, kk_ _ 9, kk_ _ 133, kk_ _ 27, kk_ _ 129,
    kk_ _ 17, kk_ _ 21, kk_ _ 117, kk_ _ 25, kk_ _ 231, kk_ _ 57, kk_ _ 11, kk_ _ 45, kk_ _ 15,
    kk_ _ 49, kk_ _ 3, kk_ _ 105, kk_ _ 7, kk_ _ 213, kk_ _ 195, kk_ _ 29, kk_ _ 9, kk_ _ 33,
    kk_ _ 5, kk_ _ 21, kk_ _ 9, kk_ _ 25, kk_ _ 93, kk_ _ 177, kk_ _ 79, kk_ _ 9, kk_ _ 69,
    kk_ _ 5, kk_ _ 105, kk_ _ 9, kk_ _ 77, kk_ _ 285, kk_ _ 63, kk_ _ 97, kk_ _ 9, kk_ _ 87,
    kk_ _ 5, kk_ _ 93, kk_ _ 45, kk_ _ 55, kk_ _ 57, kk_ _ 51, kk_ _ 43, kk_ _ 267, kk_ _ 39,
    kk_ _ 31, kk_ _ 69, kk_ _ 27, kk_ _ 37, kk_ _ 39, kk_ _ 33, kk_ _ 25, kk_ _ 63, kk_ _ 57,
    kk_ _ 49, kk_ _ 51, kk_ _ 45, kk_ _ 47, kk_ _ 93, kk_ _ 135, kk_ _ 43, kk_ _ 45, kk_ _ 3,
    kk_ _ 157, kk_ _ 111, kk_ _ 3, kk_ _ 5, kk_ _ 75, kk_ _ 87, kk_ _ 71, kk_ _ 99, kk_ _ 15,
    kk_ _ 17, kk_ _ 177, kk_ _ 15, kk_ _ 13, kk_ _ 15, kk_ _ 27, kk_ _ 97, kk_ _ 81, kk_ _ 3,
    kk_ _ 1, kk_ _ 3, kk_ _ 117, kk_ _ 41, kk_ _ 153]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C38001 : ∀ n : ℕ, 38001 ≤ n → n ≤ 38500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 9, kk_ _ 7, kk_ _ 195, kk_ _ 45, kk_ _ 43, kk_ _ 141, kk_ _ 135, kk_ _ 23,
    kk_ _ 21, kk_ _ 27, kk_ _ 25, kk_ _ 153, kk_ _ 213, kk_ _ 41, kk_ _ 39, kk_ _ 21, kk_ _ 155,
    kk_ _ 147, kk_ _ 45, kk_ _ 29, kk_ _ 135, kk_ _ 327, kk_ _ 7, kk_ _ 141, kk_ _ 3, kk_ _ 61,
    kk_ _ 15, kk_ _ 63, kk_ _ 11, kk_ _ 93, kk_ _ 51, kk_ _ 113, kk_ _ 195, kk_ _ 15, kk_ _ 79,
    kk_ _ 81, kk_ _ 123, kk_ _ 7, kk_ _ 111, kk_ _ 33, kk_ _ 71, kk_ _ 93, kk_ _ 33, kk_ _ 95,
    kk_ _ 93, kk_ _ 105, kk_ _ 25, kk_ _ 57, kk_ _ 15, kk_ _ 53, kk_ _ 135, kk_ _ 93, kk_ _ 95,
    kk_ _ 69, kk_ _ 57, kk_ _ 65, kk_ _ 75, kk_ _ 3, kk_ _ 35, kk_ _ 81, kk_ _ 75, kk_ _ 77,
    kk_ _ 57, kk_ _ 171, kk_ _ 47, kk_ _ 141, kk_ _ 15, kk_ _ 17, kk_ _ 99, kk_ _ 27, kk_ _ 59,
    kk_ _ 75, kk_ _ 93, kk_ _ 29, kk_ _ 81, kk_ _ 165, kk_ _ 35, kk_ _ 117, kk_ _ 9, kk_ _ 7,
    kk_ _ 165, kk_ _ 117, kk_ _ 17, kk_ _ 15, kk_ _ 117, kk_ _ 5, kk_ _ 177, kk_ _ 63, kk_ _ 11,
    kk_ _ 3, kk_ _ 15, kk_ _ 17, kk_ _ 3, kk_ _ 141, kk_ _ 7, kk_ _ 9, kk_ _ 45, kk_ _ 43,
    kk_ _ 21, kk_ _ 81, kk_ _ 35, kk_ _ 15, kk_ _ 93, kk_ _ 11, kk_ _ 9, kk_ _ 159, kk_ _ 17,
    kk_ _ 15, kk_ _ 21, kk_ _ 19, kk_ _ 39, kk_ _ 57, kk_ _ 73, kk_ _ 9, kk_ _ 147, kk_ _ 49,
    kk_ _ 3, kk_ _ 225, kk_ _ 1, kk_ _ 21, kk_ _ 45, kk_ _ 43, kk_ _ 15, kk_ _ 51, kk_ _ 11,
    kk_ _ 21, kk_ _ 207, kk_ _ 17, kk_ _ 69, kk_ _ 21, kk_ _ 25, kk_ _ 63, kk_ _ 183, kk_ _ 31,
    kk_ _ 33, kk_ _ 105, kk_ _ 13, kk_ _ 45, kk_ _ 39, kk_ _ 7, kk_ _ 21, kk_ _ 3, kk_ _ 13,
    kk_ _ 15, kk_ _ 9, kk_ _ 11, kk_ _ 33, kk_ _ 333, kk_ _ 79, kk_ _ 27, kk_ _ 15, kk_ _ 17,
    kk_ _ 45, kk_ _ 9, kk_ _ 7, kk_ _ 9, kk_ _ 15, kk_ _ 13, kk_ _ 15, kk_ _ 237, kk_ _ 5, kk_ _ 3,
    kk_ _ 45, kk_ _ 1, kk_ _ 3, kk_ _ 45, kk_ _ 17, kk_ _ 15, kk_ _ 39, kk_ _ 11, kk_ _ 9,
    kk_ _ 27, kk_ _ 25, kk_ _ 45, kk_ _ 21, kk_ _ 19, kk_ _ 93, kk_ _ 75, kk_ _ 209, kk_ _ 33,
    kk_ _ 195, kk_ _ 13, kk_ _ 93, kk_ _ 81, kk_ _ 83, kk_ _ 21, kk_ _ 3, kk_ _ 55, kk_ _ 75,
    kk_ _ 51, kk_ _ 11, kk_ _ 63, kk_ _ 267, kk_ _ 59, kk_ _ 57, kk_ _ 279, kk_ _ 65, kk_ _ 63,
    kk_ _ 159, kk_ _ 49, kk_ _ 51, kk_ _ 27, kk_ _ 55, kk_ _ 135, kk_ _ 39, kk_ _ 19, kk_ _ 87,
    kk_ _ 45, kk_ _ 41, kk_ _ 27, kk_ _ 135, kk_ _ 137, kk_ _ 33, kk_ _ 129, kk_ _ 113, kk_ _ 111,
    kk_ _ 135, kk_ _ 65, kk_ _ 105, kk_ _ 9, kk_ _ 11, kk_ _ 117, kk_ _ 15, kk_ _ 1, kk_ _ 3,
    kk_ _ 255, kk_ _ 5, kk_ _ 3, kk_ _ 171, kk_ _ 1, kk_ _ 141, kk_ _ 93, kk_ _ 35, kk_ _ 75,
    kk_ _ 99, kk_ _ 95, kk_ _ 27, kk_ _ 177, kk_ _ 151, kk_ _ 21, kk_ _ 111, kk_ _ 155, kk_ _ 153,
    kk_ _ 189, kk_ _ 113, kk_ _ 159, kk_ _ 63, kk_ _ 47, kk_ _ 45, kk_ _ 69]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C38501 : ∀ n : ℕ, 38501 ≤ n → n ≤ 39000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 41, kk_ _ 57, kk_ _ 207, kk_ _ 49, kk_ _ 51, kk_ _ 81, kk_ _ 53, kk_ _ 123,
    kk_ _ 189, kk_ _ 73, kk_ _ 21, kk_ _ 147, kk_ _ 67, kk_ _ 75, kk_ _ 81, kk_ _ 71, kk_ _ 33,
    kk_ _ 75, kk_ _ 91, kk_ _ 189, kk_ _ 111, kk_ _ 85, kk_ _ 93, kk_ _ 219, kk_ _ 7, kk_ _ 9,
    kk_ _ 123, kk_ _ 13, kk_ _ 111, kk_ _ 111, kk_ _ 5, kk_ _ 3, kk_ _ 105, kk_ _ 1, kk_ _ 69,
    kk_ _ 141, kk_ _ 125, kk_ _ 33, kk_ _ 129, kk_ _ 13, kk_ _ 21, kk_ _ 27, kk_ _ 17, kk_ _ 21,
    kk_ _ 21, kk_ _ 131, kk_ _ 135, kk_ _ 225, kk_ _ 5, kk_ _ 39, kk_ _ 9, kk_ _ 35, kk_ _ 3,
    kk_ _ 159, kk_ _ 1, kk_ _ 111, kk_ _ 57, kk_ _ 13, kk_ _ 51, kk_ _ 9, kk_ _ 29, kk_ _ 15,
    kk_ _ 165, kk_ _ 25, kk_ _ 21, kk_ _ 21, kk_ _ 5, kk_ _ 33, kk_ _ 69, kk_ _ 11, kk_ _ 81,
    kk_ _ 33, kk_ _ 7, kk_ _ 45, kk_ _ 21, kk_ _ 1, kk_ _ 15, kk_ _ 195, kk_ _ 19, kk_ _ 9,
    kk_ _ 9, kk_ _ 13, kk_ _ 27, kk_ _ 39, kk_ _ 1, kk_ _ 21, kk_ _ 3, kk_ _ 23, kk_ _ 69,
    kk_ _ 27, kk_ _ 11, kk_ _ 15, kk_ _ 117, kk_ _ 11, kk_ _ 21, kk_ _ 15, kk_ _ 17, kk_ _ 3,
    kk_ _ 69, kk_ _ 7, kk_ _ 9, kk_ _ 33, kk_ _ 7, kk_ _ 15, kk_ _ 3, kk_ _ 1, kk_ _ 15, kk_ _ 87,
    kk_ _ 5, kk_ _ 9, kk_ _ 15, kk_ _ 13, kk_ _ 3, kk_ _ 21, kk_ _ 7, kk_ _ 129, kk_ _ 57,
    kk_ _ 13, kk_ _ 9, kk_ _ 27, kk_ _ 5, kk_ _ 177, kk_ _ 75, kk_ _ 1, kk_ _ 111, kk_ _ 15,
    kk_ _ 85, kk_ _ 27, kk_ _ 9, kk_ _ 23, kk_ _ 111, kk_ _ 27, kk_ _ 17, kk_ _ 99, kk_ _ 21,
    kk_ _ 49, kk_ _ 273, kk_ _ 27, kk_ _ 55, kk_ _ 81, kk_ _ 69, kk_ _ 37, kk_ _ 75, kk_ _ 51,
    kk_ _ 43, kk_ _ 69, kk_ _ 27, kk_ _ 125, kk_ _ 69, kk_ _ 33, kk_ _ 19, kk_ _ 57, kk_ _ 15,
    kk_ _ 25, kk_ _ 63, kk_ _ 9, kk_ _ 47, kk_ _ 87, kk_ _ 15, kk_ _ 53, kk_ _ 39, kk_ _ 147,
    kk_ _ 35, kk_ _ 45, kk_ _ 9, kk_ _ 29, kk_ _ 87, kk_ _ 3, kk_ _ 35, kk_ _ 93, kk_ _ 9,
    kk_ _ 23, kk_ _ 147, kk_ _ 111, kk_ _ 11, kk_ _ 69, kk_ _ 63, kk_ _ 5, kk_ _ 75, kk_ _ 57,
    kk_ _ 11, kk_ _ 3, kk_ _ 153, kk_ _ 35, kk_ _ 3, kk_ _ 51, kk_ _ 145, kk_ _ 15, kk_ _ 39,
    kk_ _ 41, kk_ _ 9, kk_ _ 33, kk_ _ 35, kk_ _ 15, kk_ _ 69, kk_ _ 25, kk_ _ 27, kk_ _ 57,
    kk_ _ 25, kk_ _ 33, kk_ _ 51, kk_ _ 13, kk_ _ 15, kk_ _ 69, kk_ _ 7, kk_ _ 9, kk_ _ 63,
    kk_ _ 43, kk_ _ 15, kk_ _ 3, kk_ _ 1, kk_ _ 195, kk_ _ 93, kk_ _ 5, kk_ _ 63, kk_ _ 111,
    kk_ _ 43, kk_ _ 153, kk_ _ 15, kk_ _ 19, kk_ _ 51, kk_ _ 27, kk_ _ 13, kk_ _ 45, kk_ _ 27,
    kk_ _ 19, kk_ _ 87, kk_ _ 3, kk_ _ 35, kk_ _ 87, kk_ _ 9, kk_ _ 125, kk_ _ 75, kk_ _ 9,
    kk_ _ 49, kk_ _ 51, kk_ _ 3, kk_ _ 17, kk_ _ 45, kk_ _ 63, kk_ _ 11, kk_ _ 63, kk_ _ 33,
    kk_ _ 35, kk_ _ 57, kk_ _ 141, kk_ _ 103, kk_ _ 93, kk_ _ 21, kk_ _ 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C39001 : ∀ n : ℕ, 39001 ≤ n → n ≤ 39500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 111, kk_ _ 153, kk_ _ 13, kk_ _ 15, kk_ _ 33, kk_ _ 35, kk_ _ 93, kk_ _ 63,
    kk_ _ 25, kk_ _ 27, kk_ _ 219, kk_ _ 65, kk_ _ 93, kk_ _ 51, kk_ _ 11, kk_ _ 9, kk_ _ 63,
    kk_ _ 43, kk_ _ 171, kk_ _ 63, kk_ _ 1, kk_ _ 3, kk_ _ 87, kk_ _ 55, kk_ _ 57, kk_ _ 81,
    kk_ _ 35, kk_ _ 33, kk_ _ 39, kk_ _ 19, kk_ _ 129, kk_ _ 93, kk_ _ 23, kk_ _ 21, kk_ _ 27,
    kk_ _ 25, kk_ _ 33, kk_ _ 57, kk_ _ 35, kk_ _ 33, kk_ _ 159, kk_ _ 5, kk_ _ 153, kk_ _ 9,
    kk_ _ 43, kk_ _ 69, kk_ _ 123, kk_ _ 7, kk_ _ 9, kk_ _ 3, kk_ _ 5, kk_ _ 15, kk_ _ 27, kk_ _ 5,
    kk_ _ 3, kk_ _ 69, kk_ _ 25, kk_ _ 3, kk_ _ 15, kk_ _ 13, kk_ _ 129, kk_ _ 105, kk_ _ 7,
    kk_ _ 81, kk_ _ 27, kk_ _ 25, kk_ _ 27, kk_ _ 3, kk_ _ 19, kk_ _ 21, kk_ _ 39, kk_ _ 37,
    kk_ _ 105, kk_ _ 9, kk_ _ 11, kk_ _ 39, kk_ _ 75, kk_ _ 43, kk_ _ 51, kk_ _ 3, kk_ _ 1,
    kk_ _ 45, kk_ _ 33, kk_ _ 49, kk_ _ 57, kk_ _ 9, kk_ _ 17, kk_ _ 15, kk_ _ 21, kk_ _ 19,
    kk_ _ 69, kk_ _ 45, kk_ _ 5, kk_ _ 195, kk_ _ 9, kk_ _ 35, kk_ _ 33, kk_ _ 33, kk_ _ 35,
    kk_ _ 9, kk_ _ 39, kk_ _ 5, kk_ _ 45, kk_ _ 9, kk_ _ 19, kk_ _ 21, kk_ _ 15, kk_ _ 17, kk_ _ 9,
    kk_ _ 21, kk_ _ 5, kk_ _ 15, kk_ _ 87, kk_ _ 1, kk_ _ 3, kk_ _ 69, kk_ _ 5, kk_ _ 3, kk_ _ 75,
    kk_ _ 1, kk_ _ 9, kk_ _ 165, kk_ _ 5, kk_ _ 135, kk_ _ 51, kk_ _ 61, kk_ _ 63, kk_ _ 57,
    kk_ _ 59, kk_ _ 33, kk_ _ 81, kk_ _ 37, kk_ _ 27, kk_ _ 105, kk_ _ 31, kk_ _ 21, kk_ _ 93,
    kk_ _ 25, kk_ _ 39, kk_ _ 63, kk_ _ 31, kk_ _ 33, kk_ _ 57, kk_ _ 55, kk_ _ 51, kk_ _ 51,
    kk_ _ 65, kk_ _ 45, kk_ _ 69, kk_ _ 59, kk_ _ 69, kk_ _ 63, kk_ _ 65, kk_ _ 15, kk_ _ 129,
    kk_ _ 11, kk_ _ 105, kk_ _ 135, kk_ _ 5, kk_ _ 3, kk_ _ 21, kk_ _ 73, kk_ _ 33, kk_ _ 15,
    kk_ _ 13, kk_ _ 9, kk_ _ 33, kk_ _ 23, kk_ _ 21, kk_ _ 27, kk_ _ 1, kk_ _ 27, kk_ _ 105,
    kk_ _ 25, kk_ _ 9, kk_ _ 189, kk_ _ 13, kk_ _ 15, kk_ _ 15, kk_ _ 37, kk_ _ 21, kk_ _ 135,
    kk_ _ 7, kk_ _ 51, kk_ _ 3, kk_ _ 1, kk_ _ 135, kk_ _ 33, kk_ _ 5, kk_ _ 39, kk_ _ 15,
    kk_ _ 13, kk_ _ 135, kk_ _ 21, kk_ _ 7, kk_ _ 51, kk_ _ 213, kk_ _ 13, kk_ _ 105, kk_ _ 99,
    kk_ _ 59, kk_ _ 165, kk_ _ 33, kk_ _ 11, kk_ _ 51, kk_ _ 39, kk_ _ 5, kk_ _ 45, kk_ _ 21,
    kk_ _ 23, kk_ _ 39, kk_ _ 15, kk_ _ 17, kk_ _ 135, kk_ _ 21, kk_ _ 89, kk_ _ 75, kk_ _ 63,
    kk_ _ 65, kk_ _ 21, kk_ _ 69, kk_ _ 77, kk_ _ 63, kk_ _ 51, kk_ _ 11, kk_ _ 9, kk_ _ 45,
    kk_ _ 5, kk_ _ 165, kk_ _ 51, kk_ _ 79, kk_ _ 45, kk_ _ 153, kk_ _ 95, kk_ _ 51, kk_ _ 159,
    kk_ _ 35, kk_ _ 33, kk_ _ 249, kk_ _ 19, kk_ _ 21, kk_ _ 183, kk_ _ 25, kk_ _ 171, kk_ _ 51,
    kk_ _ 49, kk_ _ 75, kk_ _ 45, kk_ _ 125, kk_ _ 81]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C39501 : ∀ n : ℕ, 39501 ≤ n → n ≤ 40000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 105, kk_ _ 5, kk_ _ 3, kk_ _ 99, kk_ _ 1, kk_ _ 9, kk_ _ 105, kk_ _ 5, kk_ _ 201,
    kk_ _ 21, kk_ _ 19, kk_ _ 297, kk_ _ 15, kk_ _ 131, kk_ _ 21, kk_ _ 135, kk_ _ 35, kk_ _ 15,
    kk_ _ 129, kk_ _ 29, kk_ _ 21, kk_ _ 135, kk_ _ 5, kk_ _ 231, kk_ _ 153, kk_ _ 11, kk_ _ 195,
    kk_ _ 147, kk_ _ 49, kk_ _ 9, kk_ _ 165, kk_ _ 43, kk_ _ 3, kk_ _ 159, kk_ _ 49, kk_ _ 9,
    kk_ _ 33, kk_ _ 55, kk_ _ 261, kk_ _ 39, kk_ _ 41, kk_ _ 75, kk_ _ 45, kk_ _ 19, kk_ _ 69,
    kk_ _ 141, kk_ _ 13, kk_ _ 27, kk_ _ 201, kk_ _ 19, kk_ _ 21, kk_ _ 63, kk_ _ 25, kk_ _ 249,
    kk_ _ 69, kk_ _ 91, kk_ _ 45, kk_ _ 117, kk_ _ 49, kk_ _ 39, kk_ _ 81, kk_ _ 43, kk_ _ 45,
    kk_ _ 219, kk_ _ 49, kk_ _ 129, kk_ _ 93, kk_ _ 67, kk_ _ 219, kk_ _ 129, kk_ _ 61, kk_ _ 75,
    kk_ _ 195, kk_ _ 79, kk_ _ 69, kk_ _ 285, kk_ _ 73, kk_ _ 93, kk_ _ 51, kk_ _ 109, kk_ _ 99,
    kk_ _ 45, kk_ _ 43, kk_ _ 159, kk_ _ 39, kk_ _ 169, kk_ _ 105, kk_ _ 57, kk_ _ 55, kk_ _ 99,
    kk_ _ 51, kk_ _ 25, kk_ _ 63, kk_ _ 21, kk_ _ 19, kk_ _ 69, kk_ _ 15, kk_ _ 37, kk_ _ 129,
    kk_ _ 33, kk_ _ 31, kk_ _ 45, kk_ _ 3, kk_ _ 41, kk_ _ 39, kk_ _ 171, kk_ _ 5, kk_ _ 45,
    kk_ _ 9, kk_ _ 41, kk_ _ 99, kk_ _ 45, kk_ _ 7, kk_ _ 159, kk_ _ 3, kk_ _ 29, kk_ _ 15,
    kk_ _ 33, kk_ _ 11, kk_ _ 21, kk_ _ 135, kk_ _ 17, kk_ _ 75, kk_ _ 21, kk_ _ 41, kk_ _ 201,
    kk_ _ 45, kk_ _ 23, kk_ _ 99, kk_ _ 81, kk_ _ 29, kk_ _ 15, kk_ _ 33, kk_ _ 59, kk_ _ 9,
    kk_ _ 69, kk_ _ 5, kk_ _ 15, kk_ _ 51, kk_ _ 11, kk_ _ 201, kk_ _ 15, kk_ _ 53, kk_ _ 39,
    kk_ _ 57, kk_ _ 65, kk_ _ 33, kk_ _ 87, kk_ _ 29, kk_ _ 21, kk_ _ 75, kk_ _ 25, kk_ _ 15,
    kk_ _ 39, kk_ _ 11, kk_ _ 51, kk_ _ 15, kk_ _ 25, kk_ _ 39, kk_ _ 21, kk_ _ 61, kk_ _ 3,
    kk_ _ 57, kk_ _ 1, kk_ _ 9, kk_ _ 105, kk_ _ 5, kk_ _ 117, kk_ _ 9, kk_ _ 1, kk_ _ 15, kk_ _ 3,
    kk_ _ 17, kk_ _ 9, kk_ _ 51, kk_ _ 5, kk_ _ 15, kk_ _ 27, kk_ _ 11, kk_ _ 3, kk_ _ 15,
    kk_ _ 23, kk_ _ 3, kk_ _ 69, kk_ _ 7, kk_ _ 15, kk_ _ 27, kk_ _ 7, kk_ _ 9, kk_ _ 3, kk_ _ 5,
    kk_ _ 45, kk_ _ 153, kk_ _ 41, kk_ _ 63, kk_ _ 9, kk_ _ 7, kk_ _ 33, kk_ _ 165, kk_ _ 37,
    kk_ _ 81, kk_ _ 75, kk_ _ 23, kk_ _ 21, kk_ _ 27, kk_ _ 25, kk_ _ 57, kk_ _ 147, kk_ _ 35,
    kk_ _ 33, kk_ _ 189, kk_ _ 47, kk_ _ 57, kk_ _ 51, kk_ _ 53, kk_ _ 105, kk_ _ 105, kk_ _ 35,
    kk_ _ 51, kk_ _ 39, kk_ _ 41, kk_ _ 87, kk_ _ 63, kk_ _ 61, kk_ _ 21, kk_ _ 111, kk_ _ 17,
    kk_ _ 27, kk_ _ 21, kk_ _ 23, kk_ _ 9, kk_ _ 123, kk_ _ 13, kk_ _ 15, kk_ _ 69, kk_ _ 115,
    kk_ _ 153, kk_ _ 135, kk_ _ 109, kk_ _ 9, kk_ _ 81, kk_ _ 5, kk_ _ 3, kk_ _ 51, kk_ _ 19,
    kk_ _ 21, kk_ _ 15, kk_ _ 13, kk_ _ 15, kk_ _ 63]

end OMA.Sol_oeis_a047949_R2_H2_R1_H2_R1_H2

open OMA.Sol_oeis_a047949_R2_H2_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a047949_R2_H2_R1_H2_R1.H2 := by
  intro n h1 h2 x0 x1
  by_cases c30001 : n ≤ 30500
  · exact C30001 n (by omega) c30001 x0 x1
  by_cases c30501 : n ≤ 31000
  · exact C30501 n (by omega) c30501 x0 x1
  by_cases c31001 : n ≤ 31500
  · exact C31001 n (by omega) c31001 x0 x1
  by_cases c31501 : n ≤ 32000
  · exact C31501 n (by omega) c31501 x0 x1
  by_cases c32001 : n ≤ 32500
  · exact C32001 n (by omega) c32001 x0 x1
  by_cases c32501 : n ≤ 33000
  · exact C32501 n (by omega) c32501 x0 x1
  by_cases c33001 : n ≤ 33500
  · exact C33001 n (by omega) c33001 x0 x1
  by_cases c33501 : n ≤ 34000
  · exact C33501 n (by omega) c33501 x0 x1
  by_cases c34001 : n ≤ 34500
  · exact C34001 n (by omega) c34001 x0 x1
  by_cases c34501 : n ≤ 35000
  · exact C34501 n (by omega) c34501 x0 x1
  by_cases c35001 : n ≤ 35500
  · exact C35001 n (by omega) c35001 x0 x1
  by_cases c35501 : n ≤ 36000
  · exact C35501 n (by omega) c35501 x0 x1
  by_cases c36001 : n ≤ 36500
  · exact C36001 n (by omega) c36001 x0 x1
  by_cases c36501 : n ≤ 37000
  · exact C36501 n (by omega) c36501 x0 x1
  by_cases c37001 : n ≤ 37500
  · exact C37001 n (by omega) c37001 x0 x1
  by_cases c37501 : n ≤ 38000
  · exact C37501 n (by omega) c37501 x0 x1
  by_cases c38001 : n ≤ 38500
  · exact C38001 n (by omega) c38001 x0 x1
  by_cases c38501 : n ≤ 39000
  · exact C38501 n (by omega) c38501 x0 x1
  by_cases c39001 : n ≤ 39500
  · exact C39001 n (by omega) c39001 x0 x1
  exact C39501 n (by omega) h2 x0 x1
