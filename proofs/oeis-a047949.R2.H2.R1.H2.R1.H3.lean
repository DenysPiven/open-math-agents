import OMAReductions.R_oeis_a047949_R2_H2_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a047949_R2_H2_R1_H2_R1_H3

theorem kk_ (n m : ℕ) (h : m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by refine ⟨by norm_num, by norm_num, by norm_num⟩) :
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := ⟨m, h⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C40001 : ∀ n : ℕ, 40001 ≤ n → n ≤ 40500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 125, kk_ _ 33, kk_ _ 105, kk_ _ 29, kk_ _ 21, kk_ _ 75, kk_ _ 25, kk_ _ 147,
    kk_ _ 81, kk_ _ 11, kk_ _ 9, kk_ _ 15, kk_ _ 13, kk_ _ 99, kk_ _ 93, kk_ _ 61, kk_ _ 3,
    kk_ _ 27, kk_ _ 1, kk_ _ 87, kk_ _ 195, kk_ _ 55, kk_ _ 117, kk_ _ 39, kk_ _ 13, kk_ _ 99,
    kk_ _ 45, kk_ _ 43, kk_ _ 69, kk_ _ 51, kk_ _ 25, kk_ _ 177, kk_ _ 27, kk_ _ 31, kk_ _ 57,
    kk_ _ 621, kk_ _ 37, kk_ _ 87, kk_ _ 15, kk_ _ 43, kk_ _ 45, kk_ _ 45, kk_ _ 77, kk_ _ 75,
    kk_ _ 3, kk_ _ 61, kk_ _ 57, kk_ _ 3, kk_ _ 115, kk_ _ 63, kk_ _ 9, kk_ _ 65, kk_ _ 135,
    kk_ _ 15, kk_ _ 17, kk_ _ 81, kk_ _ 15, kk_ _ 53, kk_ _ 135, kk_ _ 9, kk_ _ 29, kk_ _ 153,
    kk_ _ 3, kk_ _ 1, kk_ _ 147, kk_ _ 21, kk_ _ 35, kk_ _ 105, kk_ _ 15, kk_ _ 11, kk_ _ 111,
    kk_ _ 33, kk_ _ 17, kk_ _ 21, kk_ _ 27, kk_ _ 1, kk_ _ 123, kk_ _ 33, kk_ _ 5, kk_ _ 9,
    kk_ _ 51, kk_ _ 13, kk_ _ 3, kk_ _ 45, kk_ _ 7, kk_ _ 21, kk_ _ 63, kk_ _ 13, kk_ _ 15,
    kk_ _ 51, kk_ _ 31, kk_ _ 57, kk_ _ 285, kk_ _ 25, kk_ _ 63, kk_ _ 39, kk_ _ 43, kk_ _ 45,
    kk_ _ 159, kk_ _ 31, kk_ _ 39, kk_ _ 27, kk_ _ 77, kk_ _ 45, kk_ _ 21, kk_ _ 19, kk_ _ 63,
    kk_ _ 207, kk_ _ 65, kk_ _ 57, kk_ _ 9, kk_ _ 137, kk_ _ 57, kk_ _ 129, kk_ _ 53, kk_ _ 195,
    kk_ _ 3, kk_ _ 5, kk_ _ 45, kk_ _ 111, kk_ _ 11, kk_ _ 117, kk_ _ 183, kk_ _ 35, kk_ _ 237,
    kk_ _ 99, kk_ _ 23, kk_ _ 87, kk_ _ 129, kk_ _ 23, kk_ _ 21, kk_ _ 87, kk_ _ 77, kk_ _ 15,
    kk_ _ 81, kk_ _ 79, kk_ _ 285, kk_ _ 147, kk_ _ 65, kk_ _ 3, kk_ _ 69, kk_ _ 245, kk_ _ 3,
    kk_ _ 99, kk_ _ 53, kk_ _ 51, kk_ _ 57, kk_ _ 55, kk_ _ 45, kk_ _ 87, kk_ _ 49, kk_ _ 273,
    kk_ _ 117, kk_ _ 115, kk_ _ 33, kk_ _ 75, kk_ _ 37, kk_ _ 27, kk_ _ 105, kk_ _ 31, kk_ _ 39,
    kk_ _ 135, kk_ _ 133, kk_ _ 159, kk_ _ 93, kk_ _ 55, kk_ _ 93, kk_ _ 123, kk_ _ 49, kk_ _ 87,
    kk_ _ 129, kk_ _ 155, kk_ _ 153, kk_ _ 111, kk_ _ 7, kk_ _ 9, kk_ _ 3, kk_ _ 5, kk_ _ 69,
    kk_ _ 123, kk_ _ 109, kk_ _ 123, kk_ _ 153, kk_ _ 91, kk_ _ 117, kk_ _ 15, kk_ _ 13, kk_ _ 123,
    kk_ _ 141, kk_ _ 91, kk_ _ 105, kk_ _ 147, kk_ _ 43, kk_ _ 45, kk_ _ 33, kk_ _ 31, kk_ _ 33,
    kk_ _ 243, kk_ _ 109, kk_ _ 159, kk_ _ 189, kk_ _ 115, kk_ _ 123, kk_ _ 21, kk_ _ 23,
    kk_ _ 171, kk_ _ 57, kk_ _ 55, kk_ _ 75, kk_ _ 63, kk_ _ 61, kk_ _ 63, kk_ _ 3, kk_ _ 1,
    kk_ _ 3, kk_ _ 75, kk_ _ 73, kk_ _ 93, kk_ _ 81, kk_ _ 53, kk_ _ 405, kk_ _ 15, kk_ _ 13,
    kk_ _ 435, kk_ _ 21, kk_ _ 19, kk_ _ 285, kk_ _ 27, kk_ _ 25, kk_ _ 27, kk_ _ 231, kk_ _ 35,
    kk_ _ 33, kk_ _ 39, kk_ _ 37, kk_ _ 111, kk_ _ 45, kk_ _ 17, kk_ _ 51, kk_ _ 51, kk_ _ 11,
    kk_ _ 357, kk_ _ 57, kk_ _ 5, kk_ _ 3, kk_ _ 105, kk_ _ 35, kk_ _ 3, kk_ _ 111, kk_ _ 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C40501 : ∀ n : ℕ, 40501 ≤ n → n ≤ 41000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 75, kk_ _ 267, kk_ _ 13, kk_ _ 21, kk_ _ 81, kk_ _ 19, kk_ _ 15, kk_ _ 93,
    kk_ _ 11, kk_ _ 177, kk_ _ 171, kk_ _ 5, kk_ _ 33, kk_ _ 69, kk_ _ 1, kk_ _ 45, kk_ _ 63,
    kk_ _ 7, kk_ _ 39, kk_ _ 57, kk_ _ 35, kk_ _ 15, kk_ _ 63, kk_ _ 29, kk_ _ 189, kk_ _ 45,
    kk_ _ 23, kk_ _ 27, kk_ _ 39, kk_ _ 17, kk_ _ 75, kk_ _ 33, kk_ _ 73, kk_ _ 9, kk_ _ 27,
    kk_ _ 65, kk_ _ 213, kk_ _ 33, kk_ _ 19, kk_ _ 3, kk_ _ 111, kk_ _ 7, kk_ _ 153, kk_ _ 105,
    kk_ _ 7, kk_ _ 105, kk_ _ 3, kk_ _ 13, kk_ _ 39, kk_ _ 9, kk_ _ 25, kk_ _ 105, kk_ _ 87,
    kk_ _ 31, kk_ _ 27, kk_ _ 15, kk_ _ 23, kk_ _ 123, kk_ _ 9, kk_ _ 77, kk_ _ 129, kk_ _ 15,
    kk_ _ 67, kk_ _ 69, kk_ _ 171, kk_ _ 5, kk_ _ 75, kk_ _ 165, kk_ _ 1, kk_ _ 57, kk_ _ 51,
    kk_ _ 53, kk_ _ 63, kk_ _ 51, kk_ _ 59, kk_ _ 309, kk_ _ 45, kk_ _ 157, kk_ _ 81, kk_ _ 33,
    kk_ _ 35, kk_ _ 87, kk_ _ 27, kk_ _ 29, kk_ _ 93, kk_ _ 129, kk_ _ 35, kk_ _ 147, kk_ _ 81,
    kk_ _ 71, kk_ _ 105, kk_ _ 75, kk_ _ 77, kk_ _ 51, kk_ _ 81, kk_ _ 95, kk_ _ 57, kk_ _ 3,
    kk_ _ 1, kk_ _ 63, kk_ _ 111, kk_ _ 5, kk_ _ 123, kk_ _ 111, kk_ _ 113, kk_ _ 75, kk_ _ 87,
    kk_ _ 23, kk_ _ 21, kk_ _ 81, kk_ _ 29, kk_ _ 15, kk_ _ 33, kk_ _ 31, kk_ _ 21, kk_ _ 39,
    kk_ _ 25, kk_ _ 27, kk_ _ 111, kk_ _ 31, kk_ _ 45, kk_ _ 105, kk_ _ 107, kk_ _ 39, kk_ _ 51,
    kk_ _ 115, kk_ _ 195, kk_ _ 57, kk_ _ 61, kk_ _ 63, kk_ _ 135, kk_ _ 55, kk_ _ 57, kk_ _ 129,
    kk_ _ 31, kk_ _ 75, kk_ _ 75, kk_ _ 25, kk_ _ 69, kk_ _ 21, kk_ _ 19, kk_ _ 45, kk_ _ 15,
    kk_ _ 25, kk_ _ 39, kk_ _ 21, kk_ _ 7, kk_ _ 33, kk_ _ 99, kk_ _ 13, kk_ _ 39, kk_ _ 45,
    kk_ _ 35, kk_ _ 21, kk_ _ 9, kk_ _ 11, kk_ _ 27, kk_ _ 3, kk_ _ 5, kk_ _ 33, kk_ _ 195,
    kk_ _ 5, kk_ _ 3, kk_ _ 69, kk_ _ 11, kk_ _ 9, kk_ _ 15, kk_ _ 13, kk_ _ 9, kk_ _ 27, kk_ _ 41,
    kk_ _ 3, kk_ _ 33, kk_ _ 1, kk_ _ 3, kk_ _ 51, kk_ _ 13, kk_ _ 27, kk_ _ 9, kk_ _ 7, kk_ _ 21,
    kk_ _ 15, kk_ _ 13, kk_ _ 15, kk_ _ 57, kk_ _ 25, kk_ _ 87, kk_ _ 27, kk_ _ 25, kk_ _ 93,
    kk_ _ 15, kk_ _ 43, kk_ _ 63, kk_ _ 9, kk_ _ 7, kk_ _ 69, kk_ _ 45, kk_ _ 43, kk_ _ 51,
    kk_ _ 3, kk_ _ 115, kk_ _ 57, kk_ _ 27, kk_ _ 25, kk_ _ 63, kk_ _ 15, kk_ _ 35, kk_ _ 33,
    kk_ _ 15, kk_ _ 41, kk_ _ 39, kk_ _ 123, kk_ _ 23, kk_ _ 45, kk_ _ 3, kk_ _ 29, kk_ _ 105,
    kk_ _ 3, kk_ _ 11, kk_ _ 99, kk_ _ 75, kk_ _ 5, kk_ _ 93, kk_ _ 45, kk_ _ 11, kk_ _ 99,
    kk_ _ 57, kk_ _ 17, kk_ _ 219, kk_ _ 33, kk_ _ 95, kk_ _ 117, kk_ _ 27, kk_ _ 71, kk_ _ 87,
    kk_ _ 39, kk_ _ 77, kk_ _ 213, kk_ _ 39, kk_ _ 31, kk_ _ 99, kk_ _ 165, kk_ _ 25, kk_ _ 201,
    kk_ _ 57, kk_ _ 19, kk_ _ 45, kk_ _ 117, kk_ _ 25, kk_ _ 39]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C41001 : ∀ n : ℕ, 41001 ≤ n → n ≤ 41500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 9, kk_ _ 43, kk_ _ 33, kk_ _ 15, kk_ _ 37, kk_ _ 39, kk_ _ 3, kk_ _ 23, kk_ _ 165,
    kk_ _ 3, kk_ _ 29, kk_ _ 177, kk_ _ 87, kk_ _ 11, kk_ _ 147, kk_ _ 15, kk_ _ 17, kk_ _ 153,
    kk_ _ 105, kk_ _ 17, kk_ _ 159, kk_ _ 33, kk_ _ 35, kk_ _ 9, kk_ _ 27, kk_ _ 5, kk_ _ 3,
    kk_ _ 123, kk_ _ 19, kk_ _ 21, kk_ _ 15, kk_ _ 13, kk_ _ 15, kk_ _ 45, kk_ _ 47, kk_ _ 111,
    kk_ _ 57, kk_ _ 37, kk_ _ 39, kk_ _ 33, kk_ _ 31, kk_ _ 33, kk_ _ 63, kk_ _ 95, kk_ _ 51,
    kk_ _ 69, kk_ _ 37, kk_ _ 45, kk_ _ 51, kk_ _ 43, kk_ _ 129, kk_ _ 27, kk_ _ 25, kk_ _ 69,
    kk_ _ 33, kk_ _ 31, kk_ _ 63, kk_ _ 105, kk_ _ 61, kk_ _ 63, kk_ _ 9, kk_ _ 7, kk_ _ 75,
    kk_ _ 15, kk_ _ 13, kk_ _ 51, kk_ _ 87, kk_ _ 5, kk_ _ 315, kk_ _ 9, kk_ _ 1, kk_ _ 87,
    kk_ _ 3, kk_ _ 31, kk_ _ 33, kk_ _ 9, kk_ _ 23, kk_ _ 75, kk_ _ 45, kk_ _ 17, kk_ _ 21,
    kk_ _ 15, kk_ _ 17, kk_ _ 219, kk_ _ 9, kk_ _ 11, kk_ _ 57, kk_ _ 27, kk_ _ 1, kk_ _ 3,
    kk_ _ 21, kk_ _ 5, kk_ _ 3, kk_ _ 39, kk_ _ 11, kk_ _ 9, kk_ _ 33, kk_ _ 7, kk_ _ 15, kk_ _ 21,
    kk_ _ 1, kk_ _ 27, kk_ _ 27, kk_ _ 5, kk_ _ 21, kk_ _ 9, kk_ _ 13, kk_ _ 15, kk_ _ 15, kk_ _ 7,
    kk_ _ 9, kk_ _ 3, kk_ _ 5, kk_ _ 15, kk_ _ 3, kk_ _ 1, kk_ _ 117, kk_ _ 33, kk_ _ 5, kk_ _ 159,
    kk_ _ 15, kk_ _ 13, kk_ _ 105, kk_ _ 15, kk_ _ 7, kk_ _ 135, kk_ _ 27, kk_ _ 13, kk_ _ 75,
    kk_ _ 3, kk_ _ 19, kk_ _ 87, kk_ _ 3, kk_ _ 65, kk_ _ 81, kk_ _ 9, kk_ _ 113, kk_ _ 75,
    kk_ _ 21, kk_ _ 53, kk_ _ 51, kk_ _ 15, kk_ _ 55, kk_ _ 45, kk_ _ 9, kk_ _ 49, kk_ _ 63,
    kk_ _ 93, kk_ _ 35, kk_ _ 57, kk_ _ 39, kk_ _ 47, kk_ _ 75, kk_ _ 81, kk_ _ 41, kk_ _ 69,
    kk_ _ 153, kk_ _ 17, kk_ _ 135, kk_ _ 21, kk_ _ 59, kk_ _ 183, kk_ _ 63, kk_ _ 29, kk_ _ 189,
    kk_ _ 111, kk_ _ 53, kk_ _ 285, kk_ _ 75, kk_ _ 41, kk_ _ 9, kk_ _ 45, kk_ _ 5, kk_ _ 105,
    kk_ _ 93, kk_ _ 139, kk_ _ 3, kk_ _ 57, kk_ _ 95, kk_ _ 27, kk_ _ 81, kk_ _ 23, kk_ _ 15,
    kk_ _ 99, kk_ _ 19, kk_ _ 15, kk_ _ 93, kk_ _ 35, kk_ _ 21, kk_ _ 99, kk_ _ 31, kk_ _ 3,
    kk_ _ 105, kk_ _ 1, kk_ _ 9, kk_ _ 51, kk_ _ 5, kk_ _ 15, kk_ _ 141, kk_ _ 11, kk_ _ 51,
    kk_ _ 63, kk_ _ 7, kk_ _ 195, kk_ _ 69, kk_ _ 1, kk_ _ 183, kk_ _ 27, kk_ _ 61, kk_ _ 33,
    kk_ _ 189, kk_ _ 43, kk_ _ 27, kk_ _ 15, kk_ _ 49, kk_ _ 21, kk_ _ 45, kk_ _ 55, kk_ _ 81,
    kk_ _ 27, kk_ _ 101, kk_ _ 63, kk_ _ 33, kk_ _ 5, kk_ _ 63, kk_ _ 39, kk_ _ 65, kk_ _ 57,
    kk_ _ 159, kk_ _ 7, kk_ _ 51, kk_ _ 75, kk_ _ 13, kk_ _ 81, kk_ _ 171, kk_ _ 19, kk_ _ 75,
    kk_ _ 63, kk_ _ 35, kk_ _ 27, kk_ _ 39, kk_ _ 95, kk_ _ 33, kk_ _ 231, kk_ _ 23, kk_ _ 105,
    kk_ _ 27, kk_ _ 17, kk_ _ 45, kk_ _ 21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C41501 : ∀ n : ℕ, 41501 ≤ n → n ≤ 42000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 11, kk_ _ 93, kk_ _ 15, kk_ _ 41, kk_ _ 3, kk_ _ 99, kk_ _ 7, kk_ _ 3, kk_ _ 75,
    kk_ _ 1, kk_ _ 165, kk_ _ 135, kk_ _ 13, kk_ _ 15, kk_ _ 9, kk_ _ 11, kk_ _ 15, kk_ _ 57,
    kk_ _ 59, kk_ _ 87, kk_ _ 51, kk_ _ 5, kk_ _ 3, kk_ _ 69, kk_ _ 29, kk_ _ 45, kk_ _ 63,
    kk_ _ 37, kk_ _ 39, kk_ _ 81, kk_ _ 41, kk_ _ 15, kk_ _ 27, kk_ _ 25, kk_ _ 27, kk_ _ 291,
    kk_ _ 35, kk_ _ 27, kk_ _ 39, kk_ _ 31, kk_ _ 39, kk_ _ 63, kk_ _ 7, kk_ _ 9, kk_ _ 51,
    kk_ _ 49, kk_ _ 15, kk_ _ 255, kk_ _ 5, kk_ _ 3, kk_ _ 9, kk_ _ 7, kk_ _ 3, kk_ _ 129, kk_ _ 1,
    kk_ _ 9, kk_ _ 3, kk_ _ 5, kk_ _ 9, kk_ _ 27, kk_ _ 5, kk_ _ 3, kk_ _ 15, kk_ _ 19, kk_ _ 21,
    kk_ _ 15, kk_ _ 7, kk_ _ 15, kk_ _ 21, kk_ _ 19, kk_ _ 39, kk_ _ 3, kk_ _ 5, kk_ _ 21, kk_ _ 9,
    kk_ _ 35, kk_ _ 27, kk_ _ 63, kk_ _ 11, kk_ _ 9, kk_ _ 249, kk_ _ 5, kk_ _ 15, kk_ _ 51,
    kk_ _ 11, kk_ _ 129, kk_ _ 63, kk_ _ 83, kk_ _ 9, kk_ _ 39, kk_ _ 55, kk_ _ 3, kk_ _ 75,
    kk_ _ 41, kk_ _ 39, kk_ _ 45, kk_ _ 25, kk_ _ 75, kk_ _ 39, kk_ _ 19, kk_ _ 75, kk_ _ 57,
    kk_ _ 55, kk_ _ 21, kk_ _ 51, kk_ _ 25, kk_ _ 45, kk_ _ 177, kk_ _ 59, kk_ _ 39, kk_ _ 129,
    kk_ _ 5, kk_ _ 45, kk_ _ 9, kk_ _ 71, kk_ _ 45, kk_ _ 75, kk_ _ 77, kk_ _ 111, kk_ _ 21,
    kk_ _ 101, kk_ _ 15, kk_ _ 105, kk_ _ 11, kk_ _ 21, kk_ _ 111, kk_ _ 17, kk_ _ 87, kk_ _ 315,
    kk_ _ 1, kk_ _ 81, kk_ _ 45, kk_ _ 5, kk_ _ 9, kk_ _ 123, kk_ _ 91, kk_ _ 3, kk_ _ 117,
    kk_ _ 109, kk_ _ 21, kk_ _ 165, kk_ _ 25, kk_ _ 15, kk_ _ 171, kk_ _ 19, kk_ _ 21, kk_ _ 57,
    kk_ _ 67, kk_ _ 129, kk_ _ 63, kk_ _ 41, kk_ _ 45, kk_ _ 45, kk_ _ 71, kk_ _ 33, kk_ _ 51,
    kk_ _ 37, kk_ _ 87, kk_ _ 201, kk_ _ 43, kk_ _ 21, kk_ _ 63, kk_ _ 17, kk_ _ 15, kk_ _ 21,
    kk_ _ 19, kk_ _ 63, kk_ _ 27, kk_ _ 25, kk_ _ 39, kk_ _ 105, kk_ _ 35, kk_ _ 3, kk_ _ 39,
    kk_ _ 1, kk_ _ 51, kk_ _ 93, kk_ _ 7, kk_ _ 45, kk_ _ 51, kk_ _ 49, kk_ _ 15, kk_ _ 147,
    kk_ _ 19, kk_ _ 27, kk_ _ 21, kk_ _ 23, kk_ _ 27, kk_ _ 15, kk_ _ 17, kk_ _ 201, kk_ _ 75,
    kk_ _ 7, kk_ _ 9, kk_ _ 3, kk_ _ 5, kk_ _ 123, kk_ _ 45, kk_ _ 5, kk_ _ 3, kk_ _ 9, kk_ _ 7,
    kk_ _ 63, kk_ _ 45, kk_ _ 17, kk_ _ 15, kk_ _ 27, kk_ _ 37, kk_ _ 39, kk_ _ 27, kk_ _ 19,
    kk_ _ 45, kk_ _ 15, kk_ _ 25, kk_ _ 27, kk_ _ 21, kk_ _ 7, kk_ _ 33, kk_ _ 45, kk_ _ 13,
    kk_ _ 15, kk_ _ 3, kk_ _ 35, kk_ _ 21, kk_ _ 3, kk_ _ 5, kk_ _ 27, kk_ _ 3, kk_ _ 1, kk_ _ 57,
    kk_ _ 21, kk_ _ 5, kk_ _ 117, kk_ _ 15, kk_ _ 11, kk_ _ 45, kk_ _ 87, kk_ _ 7, kk_ _ 21,
    kk_ _ 33, kk_ _ 1, kk_ _ 15, kk_ _ 27, kk_ _ 29, kk_ _ 9, kk_ _ 51, kk_ _ 25, kk_ _ 27,
    kk_ _ 15, kk_ _ 17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C42001 : ∀ n : ℕ, 42001 ≤ n → n ≤ 42500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 21, kk_ _ 57, kk_ _ 7, kk_ _ 9, kk_ _ 51, kk_ _ 31, kk_ _ 57, kk_ _ 3, kk_ _ 1,
    kk_ _ 3, kk_ _ 39, kk_ _ 65, kk_ _ 45, kk_ _ 15, kk_ _ 13, kk_ _ 51, kk_ _ 123, kk_ _ 37,
    kk_ _ 141, kk_ _ 21, kk_ _ 19, kk_ _ 27, kk_ _ 27, kk_ _ 25, kk_ _ 33, kk_ _ 9, kk_ _ 35,
    kk_ _ 33, kk_ _ 15, kk_ _ 41, kk_ _ 39, kk_ _ 105, kk_ _ 5, kk_ _ 111, kk_ _ 87, kk_ _ 1,
    kk_ _ 57, kk_ _ 63, kk_ _ 5, kk_ _ 9, kk_ _ 99, kk_ _ 85, kk_ _ 3, kk_ _ 69, kk_ _ 67, kk_ _ 9,
    kk_ _ 75, kk_ _ 35, kk_ _ 81, kk_ _ 39, kk_ _ 29, kk_ _ 105, kk_ _ 33, kk_ _ 85, kk_ _ 21,
    kk_ _ 69, kk_ _ 25, kk_ _ 15, kk_ _ 75, kk_ _ 19, kk_ _ 99, kk_ _ 63, kk_ _ 43, kk_ _ 111,
    kk_ _ 57, kk_ _ 49, kk_ _ 45, kk_ _ 195, kk_ _ 49, kk_ _ 39, kk_ _ 81, kk_ _ 13, kk_ _ 63,
    kk_ _ 9, kk_ _ 19, kk_ _ 69, kk_ _ 15, kk_ _ 25, kk_ _ 69, kk_ _ 21, kk_ _ 31, kk_ _ 33,
    kk_ _ 27, kk_ _ 11, kk_ _ 39, kk_ _ 15, kk_ _ 5, kk_ _ 45, kk_ _ 9, kk_ _ 1, kk_ _ 99, kk_ _ 3,
    kk_ _ 7, kk_ _ 9, kk_ _ 3, kk_ _ 5, kk_ _ 15, kk_ _ 27, kk_ _ 11, kk_ _ 21, kk_ _ 21, kk_ _ 17,
    kk_ _ 75, kk_ _ 15, kk_ _ 13, kk_ _ 15, kk_ _ 195, kk_ _ 7, kk_ _ 9, kk_ _ 63, kk_ _ 1,
    kk_ _ 3, kk_ _ 57, kk_ _ 71, kk_ _ 9, kk_ _ 51, kk_ _ 47, kk_ _ 57, kk_ _ 45, kk_ _ 17,
    kk_ _ 15, kk_ _ 63, kk_ _ 37, kk_ _ 9, kk_ _ 57, kk_ _ 29, kk_ _ 27, kk_ _ 75, kk_ _ 35,
    kk_ _ 21, kk_ _ 69, kk_ _ 43, kk_ _ 27, kk_ _ 81, kk_ _ 13, kk_ _ 51, kk_ _ 105, kk_ _ 55,
    kk_ _ 21, kk_ _ 57, kk_ _ 1, kk_ _ 75, kk_ _ 63, kk_ _ 5, kk_ _ 9, kk_ _ 99, kk_ _ 13, kk_ _ 3,
    kk_ _ 75, kk_ _ 7, kk_ _ 21, kk_ _ 147, kk_ _ 25, kk_ _ 15, kk_ _ 27, kk_ _ 19, kk_ _ 93,
    kk_ _ 33, kk_ _ 19, kk_ _ 39, kk_ _ 15, kk_ _ 25, kk_ _ 33, kk_ _ 21, kk_ _ 7, kk_ _ 75,
    kk_ _ 3, kk_ _ 13, kk_ _ 99, kk_ _ 9, kk_ _ 49, kk_ _ 63, kk_ _ 63, kk_ _ 11, kk_ _ 57,
    kk_ _ 21, kk_ _ 5, kk_ _ 117, kk_ _ 21, kk_ _ 37, kk_ _ 81, kk_ _ 15, kk_ _ 7, kk_ _ 69,
    kk_ _ 21, kk_ _ 35, kk_ _ 93, kk_ _ 3, kk_ _ 19, kk_ _ 57, kk_ _ 9, kk_ _ 25, kk_ _ 87,
    kk_ _ 9, kk_ _ 17, kk_ _ 69, kk_ _ 3, kk_ _ 37, kk_ _ 39, kk_ _ 3, kk_ _ 5, kk_ _ 105, kk_ _ 3,
    kk_ _ 1, kk_ _ 51, kk_ _ 21, kk_ _ 23, kk_ _ 57, kk_ _ 15, kk_ _ 13, kk_ _ 15, kk_ _ 27,
    kk_ _ 17, kk_ _ 105, kk_ _ 21, kk_ _ 25, kk_ _ 27, kk_ _ 27, kk_ _ 5, kk_ _ 3, kk_ _ 9,
    kk_ _ 7, kk_ _ 87, kk_ _ 15, kk_ _ 7, kk_ _ 9, kk_ _ 3, kk_ _ 5, kk_ _ 15, kk_ _ 3, kk_ _ 1,
    kk_ _ 3, kk_ _ 33, kk_ _ 5, kk_ _ 3, kk_ _ 15, kk_ _ 13, kk_ _ 15, kk_ _ 21, kk_ _ 7, kk_ _ 9,
    kk_ _ 87, kk_ _ 13, kk_ _ 21, kk_ _ 81, kk_ _ 41, kk_ _ 195, kk_ _ 93, kk_ _ 11, kk_ _ 9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C42501 : ∀ n : ℕ, 42501 ≤ n → n ≤ 43000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 69, kk_ _ 5, kk_ _ 63, kk_ _ 135, kk_ _ 23, kk_ _ 21, kk_ _ 57, kk_ _ 17, kk_ _ 51,
    kk_ _ 57, kk_ _ 35, kk_ _ 33, kk_ _ 63, kk_ _ 29, kk_ _ 39, kk_ _ 45, kk_ _ 35, kk_ _ 75,
    kk_ _ 39, kk_ _ 31, kk_ _ 69, kk_ _ 45, kk_ _ 95, kk_ _ 141, kk_ _ 93, kk_ _ 19, kk_ _ 87,
    kk_ _ 93, kk_ _ 85, kk_ _ 51, kk_ _ 105, kk_ _ 7, kk_ _ 75, kk_ _ 81, kk_ _ 1, kk_ _ 39,
    kk_ _ 3, kk_ _ 67, kk_ _ 105, kk_ _ 9, kk_ _ 95, kk_ _ 27, kk_ _ 123, kk_ _ 55, kk_ _ 21,
    kk_ _ 105, kk_ _ 17, kk_ _ 87, kk_ _ 99, kk_ _ 11, kk_ _ 135, kk_ _ 105, kk_ _ 35, kk_ _ 75,
    kk_ _ 33, kk_ _ 55, kk_ _ 105, kk_ _ 27, kk_ _ 49, kk_ _ 63, kk_ _ 45, kk_ _ 53, kk_ _ 15,
    kk_ _ 39, kk_ _ 19, kk_ _ 141, kk_ _ 63, kk_ _ 47, kk_ _ 81, kk_ _ 63, kk_ _ 1, kk_ _ 33,
    kk_ _ 3, kk_ _ 71, kk_ _ 39, kk_ _ 75, kk_ _ 13, kk_ _ 45, kk_ _ 9, kk_ _ 17, kk_ _ 21,
    kk_ _ 87, kk_ _ 17, kk_ _ 99, kk_ _ 27, kk_ _ 5, kk_ _ 63, kk_ _ 27, kk_ _ 11, kk_ _ 3,
    kk_ _ 15, kk_ _ 17, kk_ _ 3, kk_ _ 21, kk_ _ 7, kk_ _ 9, kk_ _ 207, kk_ _ 7, kk_ _ 21, kk_ _ 3,
    kk_ _ 1, kk_ _ 15, kk_ _ 3, kk_ _ 11, kk_ _ 9, kk_ _ 15, kk_ _ 5, kk_ _ 27, kk_ _ 9, kk_ _ 17,
    kk_ _ 21, kk_ _ 27, kk_ _ 17, kk_ _ 9, kk_ _ 21, kk_ _ 5, kk_ _ 33, kk_ _ 93, kk_ _ 29,
    kk_ _ 3, kk_ _ 45, kk_ _ 7, kk_ _ 27, kk_ _ 39, kk_ _ 23, kk_ _ 15, kk_ _ 87, kk_ _ 37,
    kk_ _ 15, kk_ _ 33, kk_ _ 11, kk_ _ 75, kk_ _ 63, kk_ _ 25, kk_ _ 3, kk_ _ 21, kk_ _ 23,
    kk_ _ 87, kk_ _ 51, kk_ _ 7, kk_ _ 15, kk_ _ 57, kk_ _ 35, kk_ _ 51, kk_ _ 3, kk_ _ 5,
    kk_ _ 27, kk_ _ 45, kk_ _ 31, kk_ _ 63, kk_ _ 51, kk_ _ 17, kk_ _ 33, kk_ _ 21, kk_ _ 43,
    kk_ _ 111, kk_ _ 27, kk_ _ 23, kk_ _ 21, kk_ _ 33, kk_ _ 79, kk_ _ 105, kk_ _ 33, kk_ _ 31,
    kk_ _ 9, kk_ _ 105, kk_ _ 5, kk_ _ 63, kk_ _ 129, kk_ _ 1, kk_ _ 21, kk_ _ 15, kk_ _ 7,
    kk_ _ 51, kk_ _ 9, kk_ _ 11, kk_ _ 135, kk_ _ 3, kk_ _ 5, kk_ _ 39, kk_ _ 75, kk_ _ 35,
    kk_ _ 123, kk_ _ 75, kk_ _ 29, kk_ _ 51, kk_ _ 87, kk_ _ 23, kk_ _ 111, kk_ _ 21, kk_ _ 19,
    kk_ _ 45, kk_ _ 57, kk_ _ 35, kk_ _ 123, kk_ _ 51, kk_ _ 35, kk_ _ 33, kk_ _ 39, kk_ _ 1,
    kk_ _ 135, kk_ _ 63, kk_ _ 47, kk_ _ 45, kk_ _ 51, kk_ _ 11, kk_ _ 15, kk_ _ 63, kk_ _ 19,
    kk_ _ 99, kk_ _ 21, kk_ _ 65, kk_ _ 3, kk_ _ 75, kk_ _ 7, kk_ _ 135, kk_ _ 33, kk_ _ 7,
    kk_ _ 15, kk_ _ 3, kk_ _ 19, kk_ _ 45, kk_ _ 105, kk_ _ 5, kk_ _ 87, kk_ _ 9, kk_ _ 25,
    kk_ _ 33, kk_ _ 21, kk_ _ 7, kk_ _ 141, kk_ _ 3, kk_ _ 13, kk_ _ 45, kk_ _ 9, kk_ _ 131,
    kk_ _ 45, kk_ _ 75, kk_ _ 11, kk_ _ 57, kk_ _ 21, kk_ _ 5, kk_ _ 33, kk_ _ 129, kk_ _ 23,
    kk_ _ 291, kk_ _ 57, kk_ _ 7, kk_ _ 69, kk_ _ 63]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C43001 : ∀ n : ℕ, 43001 ≤ n → n ≤ 43500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 35, kk_ _ 15, kk_ _ 45, kk_ _ 5, kk_ _ 57, kk_ _ 51, kk_ _ 35, kk_ _ 3, kk_ _ 75,
    kk_ _ 17, kk_ _ 201, kk_ _ 165, kk_ _ 23, kk_ _ 9, kk_ _ 63, kk_ _ 19, kk_ _ 15, kk_ _ 57,
    kk_ _ 25, kk_ _ 27, kk_ _ 75, kk_ _ 7, kk_ _ 57, kk_ _ 45, kk_ _ 1, kk_ _ 15, kk_ _ 153,
    kk_ _ 7, kk_ _ 9, kk_ _ 57, kk_ _ 139, kk_ _ 267, kk_ _ 123, kk_ _ 49, kk_ _ 33, kk_ _ 21,
    kk_ _ 85, kk_ _ 27, kk_ _ 15, kk_ _ 13, kk_ _ 69, kk_ _ 33, kk_ _ 73, kk_ _ 135, kk_ _ 27,
    kk_ _ 25, kk_ _ 57, kk_ _ 93, kk_ _ 5, kk_ _ 33, kk_ _ 99, kk_ _ 55, kk_ _ 117, kk_ _ 129,
    kk_ _ 7, kk_ _ 159, kk_ _ 63, kk_ _ 155, kk_ _ 15, kk_ _ 57, kk_ _ 29, kk_ _ 195, kk_ _ 33,
    kk_ _ 61, kk_ _ 93, kk_ _ 69, kk_ _ 17, kk_ _ 87, kk_ _ 21, kk_ _ 37, kk_ _ 9, kk_ _ 93,
    kk_ _ 13, kk_ _ 135, kk_ _ 57, kk_ _ 49, kk_ _ 117, kk_ _ 105, kk_ _ 65, kk_ _ 111, kk_ _ 45,
    kk_ _ 13, kk_ _ 117, kk_ _ 9, kk_ _ 19, kk_ _ 159, kk_ _ 15, kk_ _ 25, kk_ _ 45, kk_ _ 21,
    kk_ _ 79, kk_ _ 135, kk_ _ 135, kk_ _ 95, kk_ _ 123, kk_ _ 15, kk_ _ 43, kk_ _ 207, kk_ _ 9,
    kk_ _ 23, kk_ _ 69, kk_ _ 3, kk_ _ 17, kk_ _ 75, kk_ _ 51, kk_ _ 11, kk_ _ 177, kk_ _ 357,
    kk_ _ 101, kk_ _ 171, kk_ _ 15, kk_ _ 47, kk_ _ 93, kk_ _ 369, kk_ _ 7, kk_ _ 81, kk_ _ 27,
    kk_ _ 35, kk_ _ 189, kk_ _ 51, kk_ _ 19, kk_ _ 207, kk_ _ 45, kk_ _ 71, kk_ _ 147, kk_ _ 159,
    kk_ _ 17, kk_ _ 243, kk_ _ 141, kk_ _ 23, kk_ _ 129, kk_ _ 27, kk_ _ 5, kk_ _ 45, kk_ _ 303,
    kk_ _ 11, kk_ _ 123, kk_ _ 15, kk_ _ 41, kk_ _ 147, kk_ _ 315, kk_ _ 47, kk_ _ 363, kk_ _ 111,
    kk_ _ 29, kk_ _ 21, kk_ _ 105, kk_ _ 25, kk_ _ 15, kk_ _ 99, kk_ _ 11, kk_ _ 153, kk_ _ 15,
    kk_ _ 119, kk_ _ 87, kk_ _ 261, kk_ _ 77, kk_ _ 3, kk_ _ 81, kk_ _ 1, kk_ _ 9, kk_ _ 87,
    kk_ _ 5, kk_ _ 279, kk_ _ 69, kk_ _ 71, kk_ _ 63, kk_ _ 75, kk_ _ 149, kk_ _ 57, kk_ _ 249,
    kk_ _ 53, kk_ _ 195, kk_ _ 231, kk_ _ 149, kk_ _ 39, kk_ _ 237, kk_ _ 35, kk_ _ 39, kk_ _ 39,
    kk_ _ 41, kk_ _ 33, kk_ _ 45, kk_ _ 131, kk_ _ 57, kk_ _ 171, kk_ _ 53, kk_ _ 105, kk_ _ 201,
    kk_ _ 61, kk_ _ 69, kk_ _ 195, kk_ _ 55, kk_ _ 69, kk_ _ 153, kk_ _ 185, kk_ _ 3, kk_ _ 195,
    kk_ _ 1, kk_ _ 3, kk_ _ 141, kk_ _ 7, kk_ _ 75, kk_ _ 171, kk_ _ 89, kk_ _ 15, kk_ _ 177,
    kk_ _ 25, kk_ _ 99, kk_ _ 21, kk_ _ 19, kk_ _ 27, kk_ _ 15, kk_ _ 29, kk_ _ 27, kk_ _ 111,
    kk_ _ 7, kk_ _ 45, kk_ _ 231, kk_ _ 41, kk_ _ 15, kk_ _ 153, kk_ _ 5, kk_ _ 51, kk_ _ 129,
    kk_ _ 121, kk_ _ 3, kk_ _ 135, kk_ _ 59, kk_ _ 57, kk_ _ 171, kk_ _ 23, kk_ _ 15, kk_ _ 291,
    kk_ _ 29, kk_ _ 15, kk_ _ 153, kk_ _ 65, kk_ _ 21, kk_ _ 189, kk_ _ 91, kk_ _ 3, kk_ _ 87,
    kk_ _ 85, kk_ _ 9, kk_ _ 51, kk_ _ 83, kk_ _ 45, kk_ _ 99, kk_ _ 43]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C43501 : ∀ n : ℕ, 43501 ≤ n → n ≤ 44000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 15, kk_ _ 93, kk_ _ 103, kk_ _ 9, kk_ _ 69, kk_ _ 31, kk_ _ 27, kk_ _ 75, kk_ _ 61,
    kk_ _ 21, kk_ _ 111, kk_ _ 67, kk_ _ 123, kk_ _ 339, kk_ _ 13, kk_ _ 45, kk_ _ 93, kk_ _ 37,
    kk_ _ 39, kk_ _ 129, kk_ _ 1, kk_ _ 63, kk_ _ 105, kk_ _ 31, kk_ _ 63, kk_ _ 231, kk_ _ 37,
    kk_ _ 57, kk_ _ 15, kk_ _ 17, kk_ _ 45, kk_ _ 153, kk_ _ 25, kk_ _ 81, kk_ _ 27, kk_ _ 55,
    kk_ _ 33, kk_ _ 3, kk_ _ 1, kk_ _ 81, kk_ _ 9, kk_ _ 7, kk_ _ 105, kk_ _ 9, kk_ _ 17, kk_ _ 15,
    kk_ _ 3, kk_ _ 17, kk_ _ 195, kk_ _ 9, kk_ _ 5, kk_ _ 87, kk_ _ 27, kk_ _ 1, kk_ _ 3, kk_ _ 15,
    kk_ _ 35, kk_ _ 75, kk_ _ 9, kk_ _ 7, kk_ _ 165, kk_ _ 27, kk_ _ 35, kk_ _ 21, kk_ _ 3,
    kk_ _ 19, kk_ _ 27, kk_ _ 315, kk_ _ 11, kk_ _ 141, kk_ _ 9, kk_ _ 17, kk_ _ 147, kk_ _ 21,
    kk_ _ 1, kk_ _ 39, kk_ _ 57, kk_ _ 5, kk_ _ 231, kk_ _ 9, kk_ _ 29, kk_ _ 57, kk_ _ 87,
    kk_ _ 91, kk_ _ 21, kk_ _ 39, kk_ _ 47, kk_ _ 15, kk_ _ 81, kk_ _ 11, kk_ _ 105, kk_ _ 33,
    kk_ _ 25, kk_ _ 201, kk_ _ 21, kk_ _ 85, kk_ _ 87, kk_ _ 63, kk_ _ 85, kk_ _ 87, kk_ _ 51,
    kk_ _ 13, kk_ _ 15, kk_ _ 75, kk_ _ 49, kk_ _ 231, kk_ _ 3, kk_ _ 5, kk_ _ 69, kk_ _ 69,
    kk_ _ 31, kk_ _ 63, kk_ _ 57, kk_ _ 59, kk_ _ 123, kk_ _ 21, kk_ _ 43, kk_ _ 45, kk_ _ 21,
    kk_ _ 19, kk_ _ 51, kk_ _ 33, kk_ _ 35, kk_ _ 141, kk_ _ 33, kk_ _ 31, kk_ _ 33, kk_ _ 3,
    kk_ _ 109, kk_ _ 153, kk_ _ 129, kk_ _ 103, kk_ _ 225, kk_ _ 9, kk_ _ 11, kk_ _ 81, kk_ _ 15,
    kk_ _ 17, kk_ _ 165, kk_ _ 3, kk_ _ 1, kk_ _ 3, kk_ _ 3, kk_ _ 1, kk_ _ 3, kk_ _ 9, kk_ _ 7,
    kk_ _ 147, kk_ _ 165, kk_ _ 89, kk_ _ 111, kk_ _ 87, kk_ _ 47, kk_ _ 321, kk_ _ 57, kk_ _ 101,
    kk_ _ 207, kk_ _ 147, kk_ _ 35, kk_ _ 33, kk_ _ 45, kk_ _ 43, kk_ _ 135, kk_ _ 39, kk_ _ 37,
    kk_ _ 111, kk_ _ 33, kk_ _ 53, kk_ _ 51, kk_ _ 51, kk_ _ 49, kk_ _ 153, kk_ _ 45, kk_ _ 65,
    kk_ _ 63, kk_ _ 99, kk_ _ 133, kk_ _ 135, kk_ _ 75, kk_ _ 7, kk_ _ 81, kk_ _ 87, kk_ _ 77,
    kk_ _ 75, kk_ _ 81, kk_ _ 19, kk_ _ 87, kk_ _ 75, kk_ _ 11, kk_ _ 93, kk_ _ 81, kk_ _ 103,
    kk_ _ 105, kk_ _ 99, kk_ _ 1, kk_ _ 99, kk_ _ 93, kk_ _ 95, kk_ _ 45, kk_ _ 33, kk_ _ 11,
    kk_ _ 117, kk_ _ 123, kk_ _ 55, kk_ _ 117, kk_ _ 21, kk_ _ 47, kk_ _ 27, kk_ _ 51, kk_ _ 31,
    kk_ _ 69, kk_ _ 135, kk_ _ 35, kk_ _ 15, kk_ _ 39, kk_ _ 19, kk_ _ 153, kk_ _ 135, kk_ _ 5,
    kk_ _ 51, kk_ _ 9, kk_ _ 53, kk_ _ 165, kk_ _ 15, kk_ _ 37, kk_ _ 9, kk_ _ 63, kk_ _ 5,
    kk_ _ 15, kk_ _ 9, kk_ _ 1, kk_ _ 243, kk_ _ 3, kk_ _ 5, kk_ _ 27, kk_ _ 81, kk_ _ 13,
    kk_ _ 15, kk_ _ 9, kk_ _ 7, kk_ _ 9, kk_ _ 33, kk_ _ 35, kk_ _ 99, kk_ _ 27, kk_ _ 5, kk_ _ 3,
    kk_ _ 33, kk_ _ 29, kk_ _ 27]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C44001 : ∀ n : ℕ, 44001 ≤ n → n ≤ 44500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 15, kk_ _ 13, kk_ _ 15, kk_ _ 21, kk_ _ 19, kk_ _ 15, kk_ _ 27, kk_ _ 25,
    kk_ _ 105, kk_ _ 33, kk_ _ 5, kk_ _ 3, kk_ _ 63, kk_ _ 1, kk_ _ 57, kk_ _ 69, kk_ _ 7,
    kk_ _ 75, kk_ _ 21, kk_ _ 13, kk_ _ 45, kk_ _ 15, kk_ _ 25, kk_ _ 75, kk_ _ 9, kk_ _ 35,
    kk_ _ 33, kk_ _ 3, kk_ _ 29, kk_ _ 63, kk_ _ 9, kk_ _ 23, kk_ _ 45, kk_ _ 51, kk_ _ 17,
    kk_ _ 51, kk_ _ 15, kk_ _ 35, kk_ _ 51, kk_ _ 9, kk_ _ 29, kk_ _ 87, kk_ _ 15, kk_ _ 1,
    kk_ _ 69, kk_ _ 39, kk_ _ 7, kk_ _ 75, kk_ _ 81, kk_ _ 11, kk_ _ 105, kk_ _ 15, kk_ _ 5,
    kk_ _ 21, kk_ _ 9, kk_ _ 11, kk_ _ 87, kk_ _ 15, kk_ _ 89, kk_ _ 9, kk_ _ 81, kk_ _ 5, kk_ _ 3,
    kk_ _ 75, kk_ _ 1, kk_ _ 135, kk_ _ 45, kk_ _ 35, kk_ _ 51, kk_ _ 39, kk_ _ 115, kk_ _ 15,
    kk_ _ 57, kk_ _ 59, kk_ _ 21, kk_ _ 51, kk_ _ 25, kk_ _ 33, kk_ _ 99, kk_ _ 29, kk_ _ 39,
    kk_ _ 93, kk_ _ 35, kk_ _ 39, kk_ _ 51, kk_ _ 49, kk_ _ 15, kk_ _ 45, kk_ _ 89, kk_ _ 9,
    kk_ _ 81, kk_ _ 5, kk_ _ 15, kk_ _ 69, kk_ _ 11, kk_ _ 81, kk_ _ 63, kk_ _ 7, kk_ _ 9,
    kk_ _ 21, kk_ _ 1, kk_ _ 3, kk_ _ 75, kk_ _ 49, kk_ _ 39, kk_ _ 9, kk_ _ 7, kk_ _ 57, kk_ _ 39,
    kk_ _ 49, kk_ _ 51, kk_ _ 45, kk_ _ 23, kk_ _ 21, kk_ _ 27, kk_ _ 25, kk_ _ 33, kk_ _ 33,
    kk_ _ 31, kk_ _ 33, kk_ _ 21, kk_ _ 23, kk_ _ 135, kk_ _ 45, kk_ _ 29, kk_ _ 129, kk_ _ 135,
    kk_ _ 7, kk_ _ 9, kk_ _ 3, kk_ _ 5, kk_ _ 15, kk_ _ 3, kk_ _ 1, kk_ _ 3, kk_ _ 9, kk_ _ 5,
    kk_ _ 3, kk_ _ 15, kk_ _ 1, kk_ _ 75, kk_ _ 105, kk_ _ 7, kk_ _ 129, kk_ _ 159, kk_ _ 89,
    kk_ _ 87, kk_ _ 75, kk_ _ 91, kk_ _ 51, kk_ _ 81, kk_ _ 47, kk_ _ 147, kk_ _ 189, kk_ _ 41,
    kk_ _ 39, kk_ _ 57, kk_ _ 35, kk_ _ 39, kk_ _ 51, kk_ _ 29, kk_ _ 57, kk_ _ 45, kk_ _ 55,
    kk_ _ 51, kk_ _ 39, kk_ _ 55, kk_ _ 147, kk_ _ 45, kk_ _ 77, kk_ _ 75, kk_ _ 243, kk_ _ 145,
    kk_ _ 69, kk_ _ 147, kk_ _ 131, kk_ _ 3, kk_ _ 93, kk_ _ 91, kk_ _ 93, kk_ _ 261, kk_ _ 7,
    kk_ _ 15, kk_ _ 165, kk_ _ 13, kk_ _ 165, kk_ _ 117, kk_ _ 5, kk_ _ 105, kk_ _ 9, kk_ _ 1,
    kk_ _ 33, kk_ _ 3, kk_ _ 95, kk_ _ 111, kk_ _ 99, kk_ _ 23, kk_ _ 123, kk_ _ 135, kk_ _ 17,
    kk_ _ 51, kk_ _ 183, kk_ _ 113, kk_ _ 129, kk_ _ 39, kk_ _ 41, kk_ _ 135, kk_ _ 33, kk_ _ 35,
    kk_ _ 63, kk_ _ 141, kk_ _ 67, kk_ _ 75, kk_ _ 135, kk_ _ 149, kk_ _ 51, kk_ _ 63, kk_ _ 47,
    kk_ _ 81, kk_ _ 51, kk_ _ 59, kk_ _ 63, kk_ _ 177, kk_ _ 59, kk_ _ 33, kk_ _ 81, kk_ _ 37,
    kk_ _ 75, kk_ _ 75, kk_ _ 71, kk_ _ 45, kk_ _ 183, kk_ _ 17, kk_ _ 15, kk_ _ 21, kk_ _ 19,
    kk_ _ 57, kk_ _ 87, kk_ _ 29, kk_ _ 27, kk_ _ 201, kk_ _ 35, kk_ _ 33, kk_ _ 99, kk_ _ 7,
    kk_ _ 9, kk_ _ 3, kk_ _ 5, kk_ _ 45, kk_ _ 117]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C44501 : ∀ n : ℕ, 44501 ≤ n → n ≤ 45000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 5, kk_ _ 3, kk_ _ 57, kk_ _ 11, kk_ _ 9, kk_ _ 21, kk_ _ 17, kk_ _ 15, kk_ _ 69,
    kk_ _ 13, kk_ _ 15, kk_ _ 393, kk_ _ 7, kk_ _ 9, kk_ _ 33, kk_ _ 1, kk_ _ 3, kk_ _ 87, kk_ _ 5,
    kk_ _ 3, kk_ _ 45, kk_ _ 43, kk_ _ 3, kk_ _ 15, kk_ _ 13, kk_ _ 69, kk_ _ 63, kk_ _ 7,
    kk_ _ 21, kk_ _ 27, kk_ _ 25, kk_ _ 15, kk_ _ 75, kk_ _ 19, kk_ _ 51, kk_ _ 75, kk_ _ 43,
    kk_ _ 45, kk_ _ 45, kk_ _ 37, kk_ _ 39, kk_ _ 213, kk_ _ 37, kk_ _ 45, kk_ _ 27, kk_ _ 29,
    kk_ _ 57, kk_ _ 105, kk_ _ 19, kk_ _ 21, kk_ _ 15, kk_ _ 17, kk_ _ 27, kk_ _ 75, kk_ _ 23,
    kk_ _ 75, kk_ _ 27, kk_ _ 67, kk_ _ 39, kk_ _ 3, kk_ _ 1, kk_ _ 75, kk_ _ 333, kk_ _ 5,
    kk_ _ 81, kk_ _ 9, kk_ _ 13, kk_ _ 15, kk_ _ 249, kk_ _ 7, kk_ _ 9, kk_ _ 3, kk_ _ 5,
    kk_ _ 105, kk_ _ 33, kk_ _ 5, kk_ _ 3, kk_ _ 525, kk_ _ 25, kk_ _ 27, kk_ _ 21, kk_ _ 23,
    kk_ _ 33, kk_ _ 105, kk_ _ 13, kk_ _ 15, kk_ _ 27, kk_ _ 25, kk_ _ 21, kk_ _ 93, kk_ _ 59,
    kk_ _ 27, kk_ _ 123, kk_ _ 41, kk_ _ 39, kk_ _ 9, kk_ _ 7, kk_ _ 45, kk_ _ 75, kk_ _ 1,
    kk_ _ 51, kk_ _ 213, kk_ _ 5, kk_ _ 21, kk_ _ 63, kk_ _ 29, kk_ _ 15, kk_ _ 93, kk_ _ 35,
    kk_ _ 9, kk_ _ 75, kk_ _ 73, kk_ _ 15, kk_ _ 45, kk_ _ 43, kk_ _ 21, kk_ _ 117, kk_ _ 35,
    kk_ _ 39, kk_ _ 57, kk_ _ 31, kk_ _ 33, kk_ _ 63, kk_ _ 49, kk_ _ 21, kk_ _ 135, kk_ _ 43,
    kk_ _ 15, kk_ _ 135, kk_ _ 49, kk_ _ 9, kk_ _ 123, kk_ _ 143, kk_ _ 111, kk_ _ 69, kk_ _ 1,
    kk_ _ 3, kk_ _ 75, kk_ _ 131, kk_ _ 9, kk_ _ 135, kk_ _ 13, kk_ _ 33, kk_ _ 105, kk_ _ 19,
    kk_ _ 51, kk_ _ 93, kk_ _ 23, kk_ _ 21, kk_ _ 117, kk_ _ 49, kk_ _ 15, kk_ _ 33, kk_ _ 11,
    kk_ _ 33, kk_ _ 39, kk_ _ 5, kk_ _ 27, kk_ _ 21, kk_ _ 23, kk_ _ 45, kk_ _ 15, kk_ _ 17,
    kk_ _ 39, kk_ _ 21, kk_ _ 35, kk_ _ 45, kk_ _ 135, kk_ _ 29, kk_ _ 69, kk_ _ 45, kk_ _ 35,
    kk_ _ 93, kk_ _ 39, kk_ _ 77, kk_ _ 75, kk_ _ 153, kk_ _ 37, kk_ _ 69, kk_ _ 477, kk_ _ 65,
    kk_ _ 45, kk_ _ 27, kk_ _ 25, kk_ _ 93, kk_ _ 21, kk_ _ 35, kk_ _ 33, kk_ _ 39, kk_ _ 13,
    kk_ _ 105, kk_ _ 33, kk_ _ 7, kk_ _ 21, kk_ _ 3, kk_ _ 25, kk_ _ 15, kk_ _ 57, kk_ _ 11,
    kk_ _ 279, kk_ _ 15, kk_ _ 217, kk_ _ 177, kk_ _ 99, kk_ _ 17, kk_ _ 141, kk_ _ 213, kk_ _ 23,
    kk_ _ 9, kk_ _ 33, kk_ _ 5, kk_ _ 15, kk_ _ 33, kk_ _ 11, kk_ _ 153, kk_ _ 39, kk_ _ 25,
    kk_ _ 27, kk_ _ 21, kk_ _ 13, kk_ _ 189, kk_ _ 27, kk_ _ 7, kk_ _ 39, kk_ _ 33, kk_ _ 35,
    kk_ _ 165, kk_ _ 3, kk_ _ 5, kk_ _ 93, kk_ _ 9, kk_ _ 97, kk_ _ 87, kk_ _ 15, kk_ _ 17,
    kk_ _ 105, kk_ _ 87, kk_ _ 37, kk_ _ 99, kk_ _ 27, kk_ _ 95, kk_ _ 195, kk_ _ 27, kk_ _ 25,
    kk_ _ 63, kk_ _ 21, kk_ _ 67, kk_ _ 57, kk_ _ 15, kk_ _ 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C45001 : ∀ n : ℕ, 45001 ≤ n → n ≤ 45500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 75, kk_ _ 117, kk_ _ 47, kk_ _ 45, kk_ _ 3, kk_ _ 41, kk_ _ 105, kk_ _ 45,
    kk_ _ 35, kk_ _ 33, kk_ _ 39, kk_ _ 37, kk_ _ 207, kk_ _ 111, kk_ _ 23, kk_ _ 45, kk_ _ 27,
    kk_ _ 83, kk_ _ 99, kk_ _ 81, kk_ _ 35, kk_ _ 117, kk_ _ 75, kk_ _ 35, kk_ _ 87, kk_ _ 69,
    kk_ _ 67, kk_ _ 177, kk_ _ 249, kk_ _ 77, kk_ _ 75, kk_ _ 57, kk_ _ 53, kk_ _ 15, kk_ _ 57,
    kk_ _ 11, kk_ _ 87, kk_ _ 63, kk_ _ 119, kk_ _ 3, kk_ _ 99, kk_ _ 77, kk_ _ 33, kk_ _ 171,
    kk_ _ 29, kk_ _ 39, kk_ _ 33, kk_ _ 35, kk_ _ 21, kk_ _ 39, kk_ _ 19, kk_ _ 27, kk_ _ 153,
    kk_ _ 31, kk_ _ 27, kk_ _ 195, kk_ _ 175, kk_ _ 63, kk_ _ 201, kk_ _ 1, kk_ _ 39, kk_ _ 3,
    kk_ _ 5, kk_ _ 9, kk_ _ 9, kk_ _ 5, kk_ _ 3, kk_ _ 123, kk_ _ 1, kk_ _ 21, kk_ _ 291, kk_ _ 17,
    kk_ _ 15, kk_ _ 141, kk_ _ 11, kk_ _ 165, kk_ _ 27, kk_ _ 25, kk_ _ 21, kk_ _ 21, kk_ _ 35,
    kk_ _ 27, kk_ _ 153, kk_ _ 29, kk_ _ 9, kk_ _ 165, kk_ _ 167, kk_ _ 15, kk_ _ 165, kk_ _ 1,
    kk_ _ 51, kk_ _ 63, kk_ _ 5, kk_ _ 9, kk_ _ 69, kk_ _ 55, kk_ _ 3, kk_ _ 237, kk_ _ 61,
    kk_ _ 63, kk_ _ 141, kk_ _ 43, kk_ _ 27, kk_ _ 81, kk_ _ 49, kk_ _ 21, kk_ _ 33, kk_ _ 77,
    kk_ _ 99, kk_ _ 39, kk_ _ 25, kk_ _ 93, kk_ _ 213, kk_ _ 31, kk_ _ 33, kk_ _ 105, kk_ _ 55,
    kk_ _ 45, kk_ _ 99, kk_ _ 7, kk_ _ 51, kk_ _ 63, kk_ _ 13, kk_ _ 15, kk_ _ 69, kk_ _ 55,
    kk_ _ 63, kk_ _ 285, kk_ _ 61, kk_ _ 69, kk_ _ 81, kk_ _ 17, kk_ _ 75, kk_ _ 21, kk_ _ 11,
    kk_ _ 9, kk_ _ 15, kk_ _ 13, kk_ _ 15, kk_ _ 153, kk_ _ 35, kk_ _ 93, kk_ _ 147, kk_ _ 29,
    kk_ _ 27, kk_ _ 45, kk_ _ 13, kk_ _ 33, kk_ _ 9, kk_ _ 7, kk_ _ 39, kk_ _ 15, kk_ _ 13,
    kk_ _ 189, kk_ _ 51, kk_ _ 5, kk_ _ 177, kk_ _ 27, kk_ _ 1, kk_ _ 57, kk_ _ 15, kk_ _ 5,
    kk_ _ 63, kk_ _ 9, kk_ _ 11, kk_ _ 171, kk_ _ 27, kk_ _ 7, kk_ _ 75, kk_ _ 3, kk_ _ 1,
    kk_ _ 147, kk_ _ 57, kk_ _ 29, kk_ _ 153, kk_ _ 9, kk_ _ 35, kk_ _ 177, kk_ _ 69, kk_ _ 17,
    kk_ _ 129, kk_ _ 75, kk_ _ 23, kk_ _ 135, kk_ _ 33, kk_ _ 31, kk_ _ 183, kk_ _ 57, kk_ _ 35,
    kk_ _ 117, kk_ _ 21, kk_ _ 43, kk_ _ 105, kk_ _ 45, kk_ _ 13, kk_ _ 99, kk_ _ 33, kk_ _ 7,
    kk_ _ 105, kk_ _ 39, kk_ _ 25, kk_ _ 87, kk_ _ 117, kk_ _ 5, kk_ _ 81, kk_ _ 69, kk_ _ 25,
    kk_ _ 75, kk_ _ 15, kk_ _ 7, kk_ _ 81, kk_ _ 117, kk_ _ 13, kk_ _ 231, kk_ _ 3, kk_ _ 71,
    kk_ _ 57, kk_ _ 3, kk_ _ 95, kk_ _ 51, kk_ _ 39, kk_ _ 125, kk_ _ 57, kk_ _ 105, kk_ _ 47,
    kk_ _ 39, kk_ _ 27, kk_ _ 67, kk_ _ 45, kk_ _ 21, kk_ _ 29, kk_ _ 123, kk_ _ 123, kk_ _ 29,
    kk_ _ 129, kk_ _ 69, kk_ _ 113, kk_ _ 183, kk_ _ 45, kk_ _ 53, kk_ _ 105, kk_ _ 57, kk_ _ 5,
    kk_ _ 99, kk_ _ 51, kk_ _ 11, kk_ _ 3, kk_ _ 57, kk_ _ 59, kk_ _ 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C45501 : ∀ n : ℕ, 45501 ≤ n → n ≤ 46000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 21, kk_ _ 65, kk_ _ 93, kk_ _ 81, kk_ _ 13, kk_ _ 21, kk_ _ 75, kk_ _ 25, kk_ _ 15,
    kk_ _ 93, kk_ _ 19, kk_ _ 33, kk_ _ 87, kk_ _ 5, kk_ _ 27, kk_ _ 9, kk_ _ 53, kk_ _ 33,
    kk_ _ 15, kk_ _ 17, kk_ _ 45, kk_ _ 207, kk_ _ 23, kk_ _ 51, kk_ _ 117, kk_ _ 61, kk_ _ 213,
    kk_ _ 33, kk_ _ 55, kk_ _ 27, kk_ _ 129, kk_ _ 23, kk_ _ 33, kk_ _ 45, kk_ _ 17, kk_ _ 15,
    kk_ _ 93, kk_ _ 23, kk_ _ 9, kk_ _ 177, kk_ _ 49, kk_ _ 15, kk_ _ 45, kk_ _ 1, kk_ _ 87,
    kk_ _ 39, kk_ _ 5, kk_ _ 63, kk_ _ 75, kk_ _ 13, kk_ _ 105, kk_ _ 63, kk_ _ 7, kk_ _ 51,
    kk_ _ 21, kk_ _ 55, kk_ _ 27, kk_ _ 75, kk_ _ 49, kk_ _ 21, kk_ _ 9, kk_ _ 35, kk_ _ 237,
    kk_ _ 39, kk_ _ 43, kk_ _ 45, kk_ _ 207, kk_ _ 5, kk_ _ 39, kk_ _ 27, kk_ _ 55, kk_ _ 315,
    kk_ _ 105, kk_ _ 49, kk_ _ 9, kk_ _ 21, kk_ _ 13, kk_ _ 123, kk_ _ 105, kk_ _ 47, kk_ _ 75,
    kk_ _ 33, kk_ _ 7, kk_ _ 9, kk_ _ 3, kk_ _ 5, kk_ _ 33, kk_ _ 87, kk_ _ 19, kk_ _ 147, kk_ _ 9,
    kk_ _ 7, kk_ _ 183, kk_ _ 75, kk_ _ 17, kk_ _ 15, kk_ _ 3, kk_ _ 55, kk_ _ 39, kk_ _ 393,
    kk_ _ 5, kk_ _ 63, kk_ _ 117, kk_ _ 49, kk_ _ 69, kk_ _ 39, kk_ _ 23, kk_ _ 117, kk_ _ 45,
    kk_ _ 43, kk_ _ 15, kk_ _ 27, kk_ _ 53, kk_ _ 51, kk_ _ 33, kk_ _ 25, kk_ _ 93, kk_ _ 105,
    kk_ _ 41, kk_ _ 81, kk_ _ 75, kk_ _ 7, kk_ _ 87, kk_ _ 75, kk_ _ 13, kk_ _ 15, kk_ _ 3,
    kk_ _ 65, kk_ _ 21, kk_ _ 3, kk_ _ 5, kk_ _ 57, kk_ _ 75, kk_ _ 11, kk_ _ 63, kk_ _ 81,
    kk_ _ 67, kk_ _ 117, kk_ _ 165, kk_ _ 43, kk_ _ 45, kk_ _ 33, kk_ _ 35, kk_ _ 81, kk_ _ 27,
    kk_ _ 25, kk_ _ 27, kk_ _ 45, kk_ _ 19, kk_ _ 21, kk_ _ 39, kk_ _ 37, kk_ _ 27, kk_ _ 45,
    kk_ _ 31, kk_ _ 75, kk_ _ 333, kk_ _ 37, kk_ _ 51, kk_ _ 3, kk_ _ 1, kk_ _ 3, kk_ _ 153,
    kk_ _ 5, kk_ _ 3, kk_ _ 9, kk_ _ 7, kk_ _ 57, kk_ _ 15, kk_ _ 13, kk_ _ 21, kk_ _ 177,
    kk_ _ 23, kk_ _ 15, kk_ _ 93, kk_ _ 11, kk_ _ 33, kk_ _ 93, kk_ _ 5, kk_ _ 27, kk_ _ 165,
    kk_ _ 23, kk_ _ 3, kk_ _ 111, kk_ _ 17, kk_ _ 231, kk_ _ 177, kk_ _ 113, kk_ _ 9, kk_ _ 63,
    kk_ _ 61, kk_ _ 105, kk_ _ 63, kk_ _ 55, kk_ _ 3, kk_ _ 51, kk_ _ 77, kk_ _ 63, kk_ _ 45,
    kk_ _ 59, kk_ _ 69, kk_ _ 147, kk_ _ 37, kk_ _ 45, kk_ _ 69, kk_ _ 59, kk_ _ 45, kk_ _ 63,
    kk_ _ 25, kk_ _ 33, kk_ _ 99, kk_ _ 55, kk_ _ 33, kk_ _ 165, kk_ _ 97, kk_ _ 39, kk_ _ 93,
    kk_ _ 43, kk_ _ 51, kk_ _ 87, kk_ _ 79, kk_ _ 117, kk_ _ 3, kk_ _ 5, kk_ _ 123, kk_ _ 99,
    kk_ _ 5, kk_ _ 3, kk_ _ 135, kk_ _ 11, kk_ _ 9, kk_ _ 15, kk_ _ 13, kk_ _ 81, kk_ _ 129,
    kk_ _ 79, kk_ _ 15, kk_ _ 123, kk_ _ 115, kk_ _ 9, kk_ _ 39, kk_ _ 5, kk_ _ 117, kk_ _ 39,
    kk_ _ 31, kk_ _ 99, kk_ _ 153, kk_ _ 25, kk_ _ 105, kk_ _ 21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C46001 : ∀ n : ℕ, 46001 ≤ n → n ≤ 46500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 49, kk_ _ 45, kk_ _ 165, kk_ _ 19, kk_ _ 39, kk_ _ 159, kk_ _ 35, kk_ _ 45,
    kk_ _ 75, kk_ _ 31, kk_ _ 51, kk_ _ 3, kk_ _ 47, kk_ _ 75, kk_ _ 189, kk_ _ 61, kk_ _ 147,
    kk_ _ 15, kk_ _ 11, kk_ _ 51, kk_ _ 99, kk_ _ 17, kk_ _ 57, kk_ _ 99, kk_ _ 1, kk_ _ 81,
    kk_ _ 297, kk_ _ 5, kk_ _ 171, kk_ _ 33, kk_ _ 11, kk_ _ 237, kk_ _ 87, kk_ _ 79, kk_ _ 21,
    kk_ _ 21, kk_ _ 25, kk_ _ 15, kk_ _ 321, kk_ _ 19, kk_ _ 9, kk_ _ 57, kk_ _ 13, kk_ _ 15,
    kk_ _ 63, kk_ _ 1, kk_ _ 105, kk_ _ 3, kk_ _ 5, kk_ _ 129, kk_ _ 51, kk_ _ 43, kk_ _ 243,
    kk_ _ 129, kk_ _ 37, kk_ _ 21, kk_ _ 165, kk_ _ 17, kk_ _ 15, kk_ _ 21, kk_ _ 19, kk_ _ 63,
    kk_ _ 27, kk_ _ 25, kk_ _ 57, kk_ _ 39, kk_ _ 85, kk_ _ 45, kk_ _ 45, kk_ _ 7, kk_ _ 39,
    kk_ _ 3, kk_ _ 53, kk_ _ 159, kk_ _ 3, kk_ _ 19, kk_ _ 183, kk_ _ 15, kk_ _ 25, kk_ _ 27,
    kk_ _ 9, kk_ _ 17, kk_ _ 33, kk_ _ 15, kk_ _ 17, kk_ _ 99, kk_ _ 153, kk_ _ 5, kk_ _ 129,
    kk_ _ 39, kk_ _ 1, kk_ _ 3, kk_ _ 33, kk_ _ 41, kk_ _ 9, kk_ _ 45, kk_ _ 133, kk_ _ 105,
    kk_ _ 249, kk_ _ 19, kk_ _ 69, kk_ _ 33, kk_ _ 23, kk_ _ 21, kk_ _ 27, kk_ _ 25, kk_ _ 15,
    kk_ _ 45, kk_ _ 19, kk_ _ 87, kk_ _ 39, kk_ _ 5, kk_ _ 45, kk_ _ 9, kk_ _ 31, kk_ _ 279,
    kk_ _ 93, kk_ _ 37, kk_ _ 285, kk_ _ 21, kk_ _ 59, kk_ _ 57, kk_ _ 27, kk_ _ 61, kk_ _ 21,
    kk_ _ 99, kk_ _ 17, kk_ _ 183, kk_ _ 21, kk_ _ 41, kk_ _ 75, kk_ _ 45, kk_ _ 5, kk_ _ 39,
    kk_ _ 9, kk_ _ 1, kk_ _ 75, kk_ _ 3, kk_ _ 49, kk_ _ 177, kk_ _ 45, kk_ _ 23, kk_ _ 15,
    kk_ _ 189, kk_ _ 11, kk_ _ 159, kk_ _ 15, kk_ _ 115, kk_ _ 225, kk_ _ 27, kk_ _ 149, kk_ _ 3,
    kk_ _ 45, kk_ _ 1, kk_ _ 39, kk_ _ 39, kk_ _ 13, kk_ _ 135, kk_ _ 9, kk_ _ 91, kk_ _ 15,
    kk_ _ 87, kk_ _ 25, kk_ _ 21, kk_ _ 21, kk_ _ 5, kk_ _ 105, kk_ _ 63, kk_ _ 11, kk_ _ 111,
    kk_ _ 69, kk_ _ 7, kk_ _ 165, kk_ _ 129, kk_ _ 1, kk_ _ 171, kk_ _ 27, kk_ _ 55, kk_ _ 285,
    kk_ _ 51, kk_ _ 89, kk_ _ 93, kk_ _ 15, kk_ _ 31, kk_ _ 69, kk_ _ 99, kk_ _ 25, kk_ _ 75,
    kk_ _ 69, kk_ _ 31, kk_ _ 75, kk_ _ 57, kk_ _ 85, kk_ _ 51, kk_ _ 9, kk_ _ 55, kk_ _ 45,
    kk_ _ 15, kk_ _ 49, kk_ _ 51, kk_ _ 75, kk_ _ 53, kk_ _ 105, kk_ _ 81, kk_ _ 29, kk_ _ 111,
    kk_ _ 33, kk_ _ 35, kk_ _ 81, kk_ _ 21, kk_ _ 85, kk_ _ 75, kk_ _ 15, kk_ _ 29, kk_ _ 81,
    kk_ _ 159, kk_ _ 23, kk_ _ 87, kk_ _ 39, kk_ _ 1, kk_ _ 261, kk_ _ 3, kk_ _ 5, kk_ _ 9,
    kk_ _ 39, kk_ _ 5, kk_ _ 3, kk_ _ 15, kk_ _ 19, kk_ _ 159, kk_ _ 15, kk_ _ 7, kk_ _ 237,
    kk_ _ 21, kk_ _ 19, kk_ _ 171, kk_ _ 3, kk_ _ 35, kk_ _ 21, kk_ _ 9, kk_ _ 25, kk_ _ 27,
    kk_ _ 87, kk_ _ 11, kk_ _ 33, kk_ _ 15, kk_ _ 5, kk_ _ 147, kk_ _ 9, kk_ _ 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C46501 : ∀ n : ℕ, 46501 ≤ n → n ≤ 47000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 201, kk_ _ 63, kk_ _ 17, kk_ _ 51, kk_ _ 39, kk_ _ 55, kk_ _ 75, kk_ _ 75,
    kk_ _ 41, kk_ _ 69, kk_ _ 45, kk_ _ 25, kk_ _ 75, kk_ _ 21, kk_ _ 19, kk_ _ 195, kk_ _ 57,
    kk_ _ 13, kk_ _ 81, kk_ _ 33, kk_ _ 31, kk_ _ 45, kk_ _ 135, kk_ _ 25, kk_ _ 39, kk_ _ 81,
    kk_ _ 5, kk_ _ 33, kk_ _ 9, kk_ _ 83, kk_ _ 39, kk_ _ 75, kk_ _ 7, kk_ _ 111, kk_ _ 3,
    kk_ _ 61, kk_ _ 15, kk_ _ 87, kk_ _ 11, kk_ _ 21, kk_ _ 9, kk_ _ 17, kk_ _ 63, kk_ _ 99,
    kk_ _ 1, kk_ _ 135, kk_ _ 45, kk_ _ 5, kk_ _ 159, kk_ _ 33, kk_ _ 79, kk_ _ 15, kk_ _ 33,
    kk_ _ 35, kk_ _ 9, kk_ _ 21, kk_ _ 25, kk_ _ 27, kk_ _ 45, kk_ _ 19, kk_ _ 21, kk_ _ 57,
    kk_ _ 7, kk_ _ 129, kk_ _ 57, kk_ _ 31, kk_ _ 15, kk_ _ 3, kk_ _ 5, kk_ _ 39, kk_ _ 165,
    kk_ _ 5, kk_ _ 3, kk_ _ 15, kk_ _ 31, kk_ _ 51, kk_ _ 165, kk_ _ 7, kk_ _ 69, kk_ _ 21,
    kk_ _ 19, kk_ _ 15, kk_ _ 195, kk_ _ 19, kk_ _ 21, kk_ _ 9, kk_ _ 73, kk_ _ 27, kk_ _ 45,
    kk_ _ 1, kk_ _ 171, kk_ _ 3, kk_ _ 5, kk_ _ 39, kk_ _ 57, kk_ _ 11, kk_ _ 75, kk_ _ 123,
    kk_ _ 49, kk_ _ 51, kk_ _ 21, kk_ _ 23, kk_ _ 63, kk_ _ 159, kk_ _ 47, kk_ _ 189, kk_ _ 33,
    kk_ _ 35, kk_ _ 39, kk_ _ 87, kk_ _ 35, kk_ _ 33, kk_ _ 45, kk_ _ 41, kk_ _ 27, kk_ _ 99,
    kk_ _ 85, kk_ _ 33, kk_ _ 411, kk_ _ 17, kk_ _ 15, kk_ _ 63, kk_ _ 23, kk_ _ 21, kk_ _ 69,
    kk_ _ 5, kk_ _ 3, kk_ _ 75, kk_ _ 11, kk_ _ 9, kk_ _ 99, kk_ _ 7, kk_ _ 63, kk_ _ 291, kk_ _ 1,
    kk_ _ 45, kk_ _ 87, kk_ _ 53, kk_ _ 51, kk_ _ 213, kk_ _ 25, kk_ _ 27, kk_ _ 147, kk_ _ 19,
    kk_ _ 21, kk_ _ 69, kk_ _ 23, kk_ _ 93, kk_ _ 135, kk_ _ 29, kk_ _ 51, kk_ _ 57, kk_ _ 55,
    kk_ _ 81, kk_ _ 123, kk_ _ 5, kk_ _ 3, kk_ _ 45, kk_ _ 1, kk_ _ 9, kk_ _ 135, kk_ _ 5,
    kk_ _ 75, kk_ _ 105, kk_ _ 1, kk_ _ 21, kk_ _ 27, kk_ _ 17, kk_ _ 81, kk_ _ 21, kk_ _ 11,
    kk_ _ 33, kk_ _ 15, kk_ _ 19, kk_ _ 39, kk_ _ 81, kk_ _ 23, kk_ _ 45, kk_ _ 135, kk_ _ 7,
    kk_ _ 135, kk_ _ 3, kk_ _ 35, kk_ _ 51, kk_ _ 63, kk_ _ 5, kk_ _ 45, kk_ _ 57, kk_ _ 11,
    kk_ _ 177, kk_ _ 51, kk_ _ 17, kk_ _ 33, kk_ _ 69, kk_ _ 29, kk_ _ 165, kk_ _ 63, kk_ _ 145,
    kk_ _ 21, kk_ _ 33, kk_ _ 91, kk_ _ 15, kk_ _ 87, kk_ _ 89, kk_ _ 9, kk_ _ 45, kk_ _ 83,
    kk_ _ 213, kk_ _ 99, kk_ _ 173, kk_ _ 165, kk_ _ 93, kk_ _ 7, kk_ _ 159, kk_ _ 63, kk_ _ 65,
    kk_ _ 117, kk_ _ 105, kk_ _ 19, kk_ _ 111, kk_ _ 75, kk_ _ 113, kk_ _ 177, kk_ _ 201,
    kk_ _ 143, kk_ _ 99, kk_ _ 87, kk_ _ 37, kk_ _ 39, kk_ _ 99, kk_ _ 95, kk_ _ 87, kk_ _ 195,
    kk_ _ 49, kk_ _ 81, kk_ _ 165, kk_ _ 85, kk_ _ 75, kk_ _ 159, kk_ _ 61, kk_ _ 105, kk_ _ 153,
    kk_ _ 125, kk_ _ 69, kk_ _ 129, kk_ _ 59, kk_ _ 93, kk_ _ 63, kk_ _ 121, kk_ _ 111]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C47001 : ∀ n : ℕ, 47001 ≤ n → n ≤ 47500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 135, kk_ _ 47, kk_ _ 87, kk_ _ 51, kk_ _ 77, kk_ _ 111, kk_ _ 147, kk_ _ 127,
    kk_ _ 129, kk_ _ 201, kk_ _ 29, kk_ _ 27, kk_ _ 33, kk_ _ 31, kk_ _ 177, kk_ _ 261, kk_ _ 17,
    kk_ _ 267, kk_ _ 21, kk_ _ 47, kk_ _ 45, kk_ _ 177, kk_ _ 5, kk_ _ 159, kk_ _ 9, kk_ _ 35,
    kk_ _ 3, kk_ _ 63, kk_ _ 1, kk_ _ 63, kk_ _ 231, kk_ _ 23, kk_ _ 213, kk_ _ 51, kk_ _ 53,
    kk_ _ 15, kk_ _ 213, kk_ _ 17, kk_ _ 159, kk_ _ 39, kk_ _ 41, kk_ _ 27, kk_ _ 267, kk_ _ 31,
    kk_ _ 3, kk_ _ 51, kk_ _ 35, kk_ _ 207, kk_ _ 39, kk_ _ 43, kk_ _ 9, kk_ _ 45, kk_ _ 13,
    kk_ _ 15, kk_ _ 51, kk_ _ 25, kk_ _ 195, kk_ _ 453, kk_ _ 25, kk_ _ 9, kk_ _ 129, kk_ _ 5,
    kk_ _ 3, kk_ _ 9, kk_ _ 7, kk_ _ 75, kk_ _ 15, kk_ _ 7, kk_ _ 9, kk_ _ 3, kk_ _ 5, kk_ _ 93,
    kk_ _ 3, kk_ _ 1, kk_ _ 39, kk_ _ 9, kk_ _ 7, kk_ _ 33, kk_ _ 339, kk_ _ 109, kk_ _ 75,
    kk_ _ 105, kk_ _ 23, kk_ _ 21, kk_ _ 51, kk_ _ 35, kk_ _ 63, kk_ _ 117, kk_ _ 29, kk_ _ 57,
    kk_ _ 39, kk_ _ 23, kk_ _ 93, kk_ _ 129, kk_ _ 47, kk_ _ 45, kk_ _ 57, kk_ _ 73, kk_ _ 9,
    kk_ _ 51, kk_ _ 91, kk_ _ 75, kk_ _ 45, kk_ _ 61, kk_ _ 87, kk_ _ 75, kk_ _ 7, kk_ _ 87,
    kk_ _ 69, kk_ _ 31, kk_ _ 15, kk_ _ 63, kk_ _ 77, kk_ _ 81, kk_ _ 87, kk_ _ 71, kk_ _ 45,
    kk_ _ 15, kk_ _ 31, kk_ _ 111, kk_ _ 249, kk_ _ 7, kk_ _ 57, kk_ _ 105, kk_ _ 29, kk_ _ 45,
    kk_ _ 33, kk_ _ 95, kk_ _ 21, kk_ _ 9, kk_ _ 25, kk_ _ 75, kk_ _ 123, kk_ _ 119, kk_ _ 33,
    kk_ _ 21, kk_ _ 5, kk_ _ 87, kk_ _ 9, kk_ _ 29, kk_ _ 135, kk_ _ 33, kk_ _ 7, kk_ _ 9, kk_ _ 3,
    kk_ _ 5, kk_ _ 15, kk_ _ 135, kk_ _ 5, kk_ _ 3, kk_ _ 15, kk_ _ 35, kk_ _ 3, kk_ _ 189,
    kk_ _ 7, kk_ _ 75, kk_ _ 93, kk_ _ 23, kk_ _ 21, kk_ _ 33, kk_ _ 29, kk_ _ 15, kk_ _ 105,
    kk_ _ 11, kk_ _ 21, kk_ _ 189, kk_ _ 17, kk_ _ 27, kk_ _ 51, kk_ _ 23, kk_ _ 39, kk_ _ 75,
    kk_ _ 7, kk_ _ 39, kk_ _ 57, kk_ _ 1, kk_ _ 147, kk_ _ 63, kk_ _ 5, kk_ _ 21, kk_ _ 45,
    kk_ _ 25, kk_ _ 15, kk_ _ 51, kk_ _ 17, kk_ _ 9, kk_ _ 57, kk_ _ 13, kk_ _ 39, kk_ _ 27,
    kk_ _ 131, kk_ _ 3, kk_ _ 33, kk_ _ 1, kk_ _ 27, kk_ _ 39, kk_ _ 13, kk_ _ 45, kk_ _ 9,
    kk_ _ 19, kk_ _ 15, kk_ _ 15, kk_ _ 25, kk_ _ 99, kk_ _ 21, kk_ _ 5, kk_ _ 27, kk_ _ 147,
    kk_ _ 1, kk_ _ 39, kk_ _ 69, kk_ _ 7, kk_ _ 75, kk_ _ 135, kk_ _ 11, kk_ _ 69, kk_ _ 147,
    kk_ _ 5, kk_ _ 21, kk_ _ 51, kk_ _ 55, kk_ _ 57, kk_ _ 153, kk_ _ 59, kk_ _ 9, kk_ _ 45,
    kk_ _ 37, kk_ _ 153, kk_ _ 39, kk_ _ 41, kk_ _ 45, kk_ _ 33, kk_ _ 25, kk_ _ 171, kk_ _ 51,
    kk_ _ 41, kk_ _ 33, kk_ _ 45, kk_ _ 19, kk_ _ 21, kk_ _ 51, kk_ _ 43, kk_ _ 27, kk_ _ 81,
    kk_ _ 31, kk_ _ 51, kk_ _ 3, kk_ _ 5, kk_ _ 111, kk_ _ 69]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C47501 : ∀ n : ℕ, 47501 ≤ n → n ≤ 48000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 5, kk_ _ 3, kk_ _ 15, kk_ _ 91, kk_ _ 3, kk_ _ 15, kk_ _ 7, kk_ _ 75, kk_ _ 111,
    kk_ _ 7, kk_ _ 21, kk_ _ 3, kk_ _ 173, kk_ _ 15, kk_ _ 3, kk_ _ 11, kk_ _ 75, kk_ _ 45,
    kk_ _ 5, kk_ _ 99, kk_ _ 21, kk_ _ 37, kk_ _ 45, kk_ _ 15, kk_ _ 49, kk_ _ 39, kk_ _ 27,
    kk_ _ 13, kk_ _ 51, kk_ _ 39, kk_ _ 19, kk_ _ 147, kk_ _ 3, kk_ _ 41, kk_ _ 69, kk_ _ 9,
    kk_ _ 83, kk_ _ 33, kk_ _ 45, kk_ _ 11, kk_ _ 75, kk_ _ 15, kk_ _ 5, kk_ _ 129, kk_ _ 9,
    kk_ _ 65, kk_ _ 87, kk_ _ 27, kk_ _ 55, kk_ _ 9, kk_ _ 21, kk_ _ 5, kk_ _ 93, kk_ _ 45,
    kk_ _ 19, kk_ _ 69, kk_ _ 15, kk_ _ 7, kk_ _ 159, kk_ _ 39, kk_ _ 31, kk_ _ 15, kk_ _ 3,
    kk_ _ 29, kk_ _ 87, kk_ _ 69, kk_ _ 5, kk_ _ 45, kk_ _ 15, kk_ _ 17, kk_ _ 99, kk_ _ 15,
    kk_ _ 7, kk_ _ 9, kk_ _ 51, kk_ _ 29, kk_ _ 45, kk_ _ 3, kk_ _ 1, kk_ _ 21, kk_ _ 39, kk_ _ 35,
    kk_ _ 75, kk_ _ 45, kk_ _ 11, kk_ _ 165, kk_ _ 105, kk_ _ 23, kk_ _ 21, kk_ _ 21, kk_ _ 29,
    kk_ _ 27, kk_ _ 27, kk_ _ 29, kk_ _ 9, kk_ _ 165, kk_ _ 85, kk_ _ 15, kk_ _ 39, kk_ _ 1,
    kk_ _ 201, kk_ _ 75, kk_ _ 5, kk_ _ 9, kk_ _ 81, kk_ _ 1, kk_ _ 3, kk_ _ 63, kk_ _ 19,
    kk_ _ 21, kk_ _ 21, kk_ _ 13, kk_ _ 15, kk_ _ 15, kk_ _ 13, kk_ _ 75, kk_ _ 75, kk_ _ 55,
    kk_ _ 39, kk_ _ 3, kk_ _ 1, kk_ _ 33, kk_ _ 33, kk_ _ 31, kk_ _ 69, kk_ _ 39, kk_ _ 37,
    kk_ _ 147, kk_ _ 21, kk_ _ 17, kk_ _ 45, kk_ _ 27, kk_ _ 25, kk_ _ 51, kk_ _ 27, kk_ _ 35,
    kk_ _ 33, kk_ _ 33, kk_ _ 1, kk_ _ 39, kk_ _ 129, kk_ _ 7, kk_ _ 147, kk_ _ 9, kk_ _ 47,
    kk_ _ 15, kk_ _ 3, kk_ _ 85, kk_ _ 21, kk_ _ 9, kk_ _ 5, kk_ _ 147, kk_ _ 63, kk_ _ 1,
    kk_ _ 33, kk_ _ 69, kk_ _ 5, kk_ _ 117, kk_ _ 39, kk_ _ 23, kk_ _ 15, kk_ _ 33, kk_ _ 17,
    kk_ _ 9, kk_ _ 39, kk_ _ 25, kk_ _ 117, kk_ _ 45, kk_ _ 19, kk_ _ 3, kk_ _ 105, kk_ _ 25,
    kk_ _ 105, kk_ _ 69, kk_ _ 7, kk_ _ 111, kk_ _ 57, kk_ _ 13, kk_ _ 81, kk_ _ 51, kk_ _ 19,
    kk_ _ 87, kk_ _ 207, kk_ _ 49, kk_ _ 33, kk_ _ 75, kk_ _ 37, kk_ _ 57, kk_ _ 69, kk_ _ 23,
    kk_ _ 141, kk_ _ 27, kk_ _ 17, kk_ _ 45, kk_ _ 21, kk_ _ 11, kk_ _ 57, kk_ _ 15, kk_ _ 41,
    kk_ _ 63, kk_ _ 45, kk_ _ 35, kk_ _ 63, kk_ _ 39, kk_ _ 7, kk_ _ 69, kk_ _ 3, kk_ _ 35,
    kk_ _ 15, kk_ _ 129, kk_ _ 11, kk_ _ 105, kk_ _ 147, kk_ _ 11, kk_ _ 87, kk_ _ 15, kk_ _ 17,
    kk_ _ 3, kk_ _ 141, kk_ _ 7, kk_ _ 9, kk_ _ 33, kk_ _ 35, kk_ _ 15, kk_ _ 141, kk_ _ 71,
    kk_ _ 15, kk_ _ 165, kk_ _ 11, kk_ _ 9, kk_ _ 15, kk_ _ 13, kk_ _ 3, kk_ _ 111, kk_ _ 7,
    kk_ _ 9, kk_ _ 105, kk_ _ 73, kk_ _ 39, kk_ _ 69, kk_ _ 35, kk_ _ 33, kk_ _ 105, kk_ _ 41,
    kk_ _ 27, kk_ _ 81, kk_ _ 55, kk_ _ 27, kk_ _ 51, kk_ _ 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C48001 : ∀ n : ℕ, 48001 ≤ n → n ≤ 48500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 21, kk_ _ 87, kk_ _ 43, kk_ _ 171, kk_ _ 63, kk_ _ 61, kk_ _ 207, kk_ _ 105,
    kk_ _ 55, kk_ _ 3, kk_ _ 141, kk_ _ 55, kk_ _ 3, kk_ _ 51, kk_ _ 49, kk_ _ 99, kk_ _ 57,
    kk_ _ 13, kk_ _ 201, kk_ _ 123, kk_ _ 79, kk_ _ 75, kk_ _ 267, kk_ _ 25, kk_ _ 69, kk_ _ 105,
    kk_ _ 25, kk_ _ 75, kk_ _ 189, kk_ _ 31, kk_ _ 159, kk_ _ 15, kk_ _ 43, kk_ _ 51, kk_ _ 21,
    kk_ _ 49, kk_ _ 45, kk_ _ 3, kk_ _ 101, kk_ _ 51, kk_ _ 9, kk_ _ 35, kk_ _ 135, kk_ _ 171,
    kk_ _ 41, kk_ _ 129, kk_ _ 15, kk_ _ 23, kk_ _ 81, kk_ _ 9, kk_ _ 29, kk_ _ 75, kk_ _ 15,
    kk_ _ 79, kk_ _ 87, kk_ _ 135, kk_ _ 5, kk_ _ 165, kk_ _ 39, kk_ _ 1, kk_ _ 99, kk_ _ 33,
    kk_ _ 5, kk_ _ 111, kk_ _ 57, kk_ _ 115, kk_ _ 105, kk_ _ 27, kk_ _ 19, kk_ _ 159, kk_ _ 21,
    kk_ _ 13, kk_ _ 165, kk_ _ 39, kk_ _ 29, kk_ _ 129, kk_ _ 33, kk_ _ 37, kk_ _ 39, kk_ _ 3,
    kk_ _ 31, kk_ _ 33, kk_ _ 93, kk_ _ 11, kk_ _ 51, kk_ _ 15, kk_ _ 65, kk_ _ 45, kk_ _ 15,
    kk_ _ 17, kk_ _ 159, kk_ _ 63, kk_ _ 7, kk_ _ 9, kk_ _ 3, kk_ _ 5, kk_ _ 177, kk_ _ 75,
    kk_ _ 41, kk_ _ 21, kk_ _ 45, kk_ _ 17, kk_ _ 75, kk_ _ 51, kk_ _ 89, kk_ _ 195, kk_ _ 57,
    kk_ _ 23, kk_ _ 21, kk_ _ 27, kk_ _ 25, kk_ _ 255, kk_ _ 33, kk_ _ 31, kk_ _ 9, kk_ _ 39,
    kk_ _ 13, kk_ _ 105, kk_ _ 75, kk_ _ 19, kk_ _ 111, kk_ _ 153, kk_ _ 25, kk_ _ 51, kk_ _ 63,
    kk_ _ 59, kk_ _ 57, kk_ _ 207, kk_ _ 79, kk_ _ 21, kk_ _ 75, kk_ _ 17, kk_ _ 45, kk_ _ 195,
    kk_ _ 11, kk_ _ 141, kk_ _ 297, kk_ _ 5, kk_ _ 159, kk_ _ 33, kk_ _ 89, kk_ _ 87, kk_ _ 27,
    kk_ _ 49, kk_ _ 9, kk_ _ 21, kk_ _ 47, kk_ _ 15, kk_ _ 39, kk_ _ 41, kk_ _ 81, kk_ _ 33,
    kk_ _ 7, kk_ _ 129, kk_ _ 153, kk_ _ 1, kk_ _ 93, kk_ _ 207, kk_ _ 19, kk_ _ 21, kk_ _ 75,
    kk_ _ 13, kk_ _ 15, kk_ _ 69, kk_ _ 83, kk_ _ 21, kk_ _ 63, kk_ _ 77, kk_ _ 99, kk_ _ 69,
    kk_ _ 29, kk_ _ 63, kk_ _ 225, kk_ _ 35, kk_ _ 129, kk_ _ 189, kk_ _ 17, kk_ _ 15, kk_ _ 165,
    kk_ _ 23, kk_ _ 9, kk_ _ 117, kk_ _ 107, kk_ _ 15, kk_ _ 111, kk_ _ 35, kk_ _ 33, kk_ _ 105,
    kk_ _ 119, kk_ _ 27, kk_ _ 189, kk_ _ 13, kk_ _ 87, kk_ _ 75, kk_ _ 7, kk_ _ 21, kk_ _ 147,
    kk_ _ 13, kk_ _ 15, kk_ _ 63, kk_ _ 5, kk_ _ 33, kk_ _ 135, kk_ _ 1, kk_ _ 3, kk_ _ 75,
    kk_ _ 73, kk_ _ 33, kk_ _ 105, kk_ _ 67, kk_ _ 15, kk_ _ 165, kk_ _ 55, kk_ _ 21, kk_ _ 33,
    kk_ _ 49, kk_ _ 63, kk_ _ 27, kk_ _ 25, kk_ _ 33, kk_ _ 45, kk_ _ 35, kk_ _ 33, kk_ _ 39,
    kk_ _ 13, kk_ _ 39, kk_ _ 117, kk_ _ 7, kk_ _ 21, kk_ _ 63, kk_ _ 25, kk_ _ 15, kk_ _ 57,
    kk_ _ 5, kk_ _ 21, kk_ _ 9, kk_ _ 65, kk_ _ 3, kk_ _ 141, kk_ _ 1, kk_ _ 9, kk_ _ 3, kk_ _ 5,
    kk_ _ 9, kk_ _ 81, kk_ _ 5, kk_ _ 3, kk_ _ 183, kk_ _ 25, kk_ _ 27]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C48501 : ∀ n : ℕ, 48501 ≤ n → n ≤ 49000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 21, kk_ _ 23, kk_ _ 27, kk_ _ 111, kk_ _ 13, kk_ _ 15, kk_ _ 27, kk_ _ 25,
    kk_ _ 21, kk_ _ 261, kk_ _ 41, kk_ _ 87, kk_ _ 45, kk_ _ 5, kk_ _ 3, kk_ _ 9, kk_ _ 7, kk_ _ 3,
    kk_ _ 51, kk_ _ 1, kk_ _ 51, kk_ _ 135, kk_ _ 65, kk_ _ 15, kk_ _ 69, kk_ _ 11, kk_ _ 57,
    kk_ _ 15, kk_ _ 31, kk_ _ 33, kk_ _ 99, kk_ _ 25, kk_ _ 27, kk_ _ 81, kk_ _ 79, kk_ _ 39,
    kk_ _ 87, kk_ _ 13, kk_ _ 15, kk_ _ 9, kk_ _ 11, kk_ _ 93, kk_ _ 63, kk_ _ 61, kk_ _ 57,
    kk_ _ 69, kk_ _ 53, kk_ _ 183, kk_ _ 75, kk_ _ 11, kk_ _ 9, kk_ _ 15, kk_ _ 13, kk_ _ 15,
    kk_ _ 39, kk_ _ 49, kk_ _ 117, kk_ _ 45, kk_ _ 29, kk_ _ 27, kk_ _ 51, kk_ _ 53, kk_ _ 135,
    kk_ _ 105, kk_ _ 19, kk_ _ 99, kk_ _ 15, kk_ _ 13, kk_ _ 141, kk_ _ 21, kk_ _ 19, kk_ _ 33,
    kk_ _ 27, kk_ _ 1, kk_ _ 27, kk_ _ 81, kk_ _ 7, kk_ _ 123, kk_ _ 249, kk_ _ 13, kk_ _ 15,
    kk_ _ 15, kk_ _ 95, kk_ _ 141, kk_ _ 9, kk_ _ 61, kk_ _ 135, kk_ _ 3, kk_ _ 1, kk_ _ 87,
    kk_ _ 141, kk_ _ 73, kk_ _ 75, kk_ _ 69, kk_ _ 41, kk_ _ 69, kk_ _ 105, kk_ _ 35, kk_ _ 159,
    kk_ _ 51, kk_ _ 29, kk_ _ 27, kk_ _ 27, kk_ _ 59, kk_ _ 99, kk_ _ 39, kk_ _ 37, kk_ _ 93,
    kk_ _ 39, kk_ _ 41, kk_ _ 45, kk_ _ 63, kk_ _ 53, kk_ _ 51, kk_ _ 51, kk_ _ 1, kk_ _ 87,
    kk_ _ 63, kk_ _ 61, kk_ _ 117, kk_ _ 9, kk_ _ 13, kk_ _ 15, kk_ _ 69, kk_ _ 17, kk_ _ 105,
    kk_ _ 3, kk_ _ 5, kk_ _ 111, kk_ _ 27, kk_ _ 5, kk_ _ 3, kk_ _ 15, kk_ _ 11, kk_ _ 9, kk_ _ 15,
    kk_ _ 7, kk_ _ 45, kk_ _ 21, kk_ _ 1, kk_ _ 171, kk_ _ 3, kk_ _ 35, kk_ _ 21, kk_ _ 9,
    kk_ _ 25, kk_ _ 15, kk_ _ 63, kk_ _ 11, kk_ _ 21, kk_ _ 15, kk_ _ 5, kk_ _ 183, kk_ _ 9,
    kk_ _ 11, kk_ _ 45, kk_ _ 33, kk_ _ 7, kk_ _ 39, kk_ _ 3, kk_ _ 1, kk_ _ 45, kk_ _ 45,
    kk_ _ 19, kk_ _ 207, kk_ _ 15, kk_ _ 13, kk_ _ 273, kk_ _ 21, kk_ _ 17, kk_ _ 111, kk_ _ 27,
    kk_ _ 23, kk_ _ 171, kk_ _ 33, kk_ _ 5, kk_ _ 93, kk_ _ 33, kk_ _ 1, kk_ _ 93, kk_ _ 45,
    kk_ _ 5, kk_ _ 87, kk_ _ 21, kk_ _ 1, kk_ _ 249, kk_ _ 15, kk_ _ 7, kk_ _ 69, kk_ _ 9,
    kk_ _ 25, kk_ _ 63, kk_ _ 3, kk_ _ 19, kk_ _ 129, kk_ _ 111, kk_ _ 95, kk_ _ 135, kk_ _ 9,
    kk_ _ 53, kk_ _ 45, kk_ _ 87, kk_ _ 47, kk_ _ 39, kk_ _ 63, kk_ _ 41, kk_ _ 105, kk_ _ 57,
    kk_ _ 29, kk_ _ 99, kk_ _ 51, kk_ _ 65, kk_ _ 105, kk_ _ 45, kk_ _ 23, kk_ _ 111, kk_ _ 75,
    kk_ _ 53, kk_ _ 81, kk_ _ 33, kk_ _ 95, kk_ _ 75, kk_ _ 57, kk_ _ 41, kk_ _ 3, kk_ _ 81,
    kk_ _ 65, kk_ _ 87, kk_ _ 51, kk_ _ 13, kk_ _ 141, kk_ _ 93, kk_ _ 77, kk_ _ 21, kk_ _ 63,
    kk_ _ 19, kk_ _ 165, kk_ _ 93, kk_ _ 25, kk_ _ 123, kk_ _ 9, kk_ _ 125, kk_ _ 33, kk_ _ 15,
    kk_ _ 1, kk_ _ 39, kk_ _ 87, kk_ _ 7, kk_ _ 45, kk_ _ 9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C49001 : ∀ n : ℕ, 49001 ≤ n → n ≤ 49500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 29, kk_ _ 15, kk_ _ 3, kk_ _ 35, kk_ _ 21, kk_ _ 21, kk_ _ 5, kk_ _ 27, kk_ _ 15,
    kk_ _ 11, kk_ _ 201, kk_ _ 33, kk_ _ 7, kk_ _ 9, kk_ _ 27, kk_ _ 1, kk_ _ 3, kk_ _ 33, kk_ _ 5,
    kk_ _ 3, kk_ _ 39, kk_ _ 13, kk_ _ 57, kk_ _ 75, kk_ _ 7, kk_ _ 105, kk_ _ 63, kk_ _ 13,
    kk_ _ 111, kk_ _ 57, kk_ _ 19, kk_ _ 45, kk_ _ 57, kk_ _ 35, kk_ _ 33, kk_ _ 99, kk_ _ 43,
    kk_ _ 33, kk_ _ 45, kk_ _ 23, kk_ _ 39, kk_ _ 93, kk_ _ 17, kk_ _ 51, kk_ _ 33, kk_ _ 11,
    kk_ _ 63, kk_ _ 27, kk_ _ 41, kk_ _ 57, kk_ _ 21, kk_ _ 35, kk_ _ 3, kk_ _ 99, kk_ _ 7,
    kk_ _ 9, kk_ _ 57, kk_ _ 7, kk_ _ 75, kk_ _ 3, kk_ _ 1, kk_ _ 15, kk_ _ 45, kk_ _ 11, kk_ _ 9,
    kk_ _ 75, kk_ _ 65, kk_ _ 33, kk_ _ 69, kk_ _ 17, kk_ _ 111, kk_ _ 27, kk_ _ 23, kk_ _ 9,
    kk_ _ 27, kk_ _ 49, kk_ _ 15, kk_ _ 123, kk_ _ 19, kk_ _ 39, kk_ _ 39, kk_ _ 7, kk_ _ 27,
    kk_ _ 111, kk_ _ 1, kk_ _ 51, kk_ _ 3, kk_ _ 157, kk_ _ 21, kk_ _ 99, kk_ _ 11, kk_ _ 15,
    kk_ _ 15, kk_ _ 11, kk_ _ 21, kk_ _ 15, kk_ _ 17, kk_ _ 3, kk_ _ 81, kk_ _ 1, kk_ _ 9, kk_ _ 3,
    kk_ _ 5, kk_ _ 15, kk_ _ 87, kk_ _ 11, kk_ _ 93, kk_ _ 45, kk_ _ 61, kk_ _ 111, kk_ _ 141,
    kk_ _ 53, kk_ _ 27, kk_ _ 51, kk_ _ 23, kk_ _ 21, kk_ _ 27, kk_ _ 25, kk_ _ 15, kk_ _ 39,
    kk_ _ 19, kk_ _ 33, kk_ _ 123, kk_ _ 49, kk_ _ 27, kk_ _ 45, kk_ _ 43, kk_ _ 135, kk_ _ 81,
    kk_ _ 37, kk_ _ 69, kk_ _ 147, kk_ _ 13, kk_ _ 99, kk_ _ 9, kk_ _ 61, kk_ _ 117, kk_ _ 153,
    kk_ _ 1, kk_ _ 27, kk_ _ 81, kk_ _ 23, kk_ _ 147, kk_ _ 9, kk_ _ 79, kk_ _ 15, kk_ _ 117,
    kk_ _ 35, kk_ _ 261, kk_ _ 39, kk_ _ 5, kk_ _ 27, kk_ _ 27, kk_ _ 31, kk_ _ 57, kk_ _ 51,
    kk_ _ 17, kk_ _ 93, kk_ _ 21, kk_ _ 13, kk_ _ 45, kk_ _ 45, kk_ _ 65, kk_ _ 105, kk_ _ 33,
    kk_ _ 1, kk_ _ 57, kk_ _ 3, kk_ _ 31, kk_ _ 141, kk_ _ 135, kk_ _ 47, kk_ _ 135, kk_ _ 15,
    kk_ _ 17, kk_ _ 99, kk_ _ 15, kk_ _ 77, kk_ _ 51, kk_ _ 99, kk_ _ 29, kk_ _ 87, kk_ _ 3,
    kk_ _ 1, kk_ _ 39, kk_ _ 39, kk_ _ 35, kk_ _ 123, kk_ _ 15, kk_ _ 11, kk_ _ 51, kk_ _ 45,
    kk_ _ 23, kk_ _ 21, kk_ _ 21, kk_ _ 1, kk_ _ 87, kk_ _ 33, kk_ _ 31, kk_ _ 9, kk_ _ 9,
    kk_ _ 13, kk_ _ 75, kk_ _ 69, kk_ _ 1, kk_ _ 21, kk_ _ 3, kk_ _ 47, kk_ _ 111, kk_ _ 9,
    kk_ _ 11, kk_ _ 57, kk_ _ 33, kk_ _ 35, kk_ _ 21, kk_ _ 99, kk_ _ 17, kk_ _ 27, kk_ _ 21,
    kk_ _ 11, kk_ _ 9, kk_ _ 15, kk_ _ 13, kk_ _ 15, kk_ _ 81, kk_ _ 85, kk_ _ 45, kk_ _ 93,
    kk_ _ 41, kk_ _ 69, kk_ _ 69, kk_ _ 13, kk_ _ 15, kk_ _ 9, kk_ _ 7, kk_ _ 9, kk_ _ 57,
    kk_ _ 47, kk_ _ 45, kk_ _ 51, kk_ _ 49, kk_ _ 75, kk_ _ 117, kk_ _ 11, kk_ _ 9, kk_ _ 291,
    kk_ _ 35, kk_ _ 33, kk_ _ 39, kk_ _ 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C49501 : ∀ n : ℕ, 49501 ≤ n → n ≤ 50000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 21, kk_ _ 27, kk_ _ 25, kk_ _ 231, kk_ _ 93, kk_ _ 35, kk_ _ 15, kk_ _ 87,
    kk_ _ 19, kk_ _ 39, kk_ _ 105, kk_ _ 25, kk_ _ 3, kk_ _ 69, kk_ _ 1, kk_ _ 81, kk_ _ 3,
    kk_ _ 13, kk_ _ 9, kk_ _ 9, kk_ _ 5, kk_ _ 15, kk_ _ 87, kk_ _ 1, kk_ _ 117, kk_ _ 75, kk_ _ 5,
    kk_ _ 57, kk_ _ 81, kk_ _ 37, kk_ _ 195, kk_ _ 33, kk_ _ 37, kk_ _ 45, kk_ _ 33, kk_ _ 25,
    kk_ _ 93, kk_ _ 27, kk_ _ 19, kk_ _ 33, kk_ _ 45, kk_ _ 55, kk_ _ 27, kk_ _ 39, kk_ _ 43,
    kk_ _ 261, kk_ _ 45, kk_ _ 37, kk_ _ 69, kk_ _ 3, kk_ _ 65, kk_ _ 123, kk_ _ 57, kk_ _ 5,
    kk_ _ 87, kk_ _ 15, kk_ _ 55, kk_ _ 207, kk_ _ 15, kk_ _ 7, kk_ _ 75, kk_ _ 87, kk_ _ 13,
    kk_ _ 69, kk_ _ 3, kk_ _ 35, kk_ _ 105, kk_ _ 3, kk_ _ 25, kk_ _ 27, kk_ _ 39, kk_ _ 95,
    kk_ _ 165, kk_ _ 15, kk_ _ 17, kk_ _ 105, kk_ _ 15, kk_ _ 127, kk_ _ 99, kk_ _ 21, kk_ _ 35,
    kk_ _ 213, kk_ _ 3, kk_ _ 1, kk_ _ 57, kk_ _ 9, kk_ _ 7, kk_ _ 63, kk_ _ 129, kk_ _ 17,
    kk_ _ 15, kk_ _ 57, kk_ _ 53, kk_ _ 165, kk_ _ 21, kk_ _ 65, kk_ _ 243, kk_ _ 15, kk_ _ 29,
    kk_ _ 87, kk_ _ 39, kk_ _ 7, kk_ _ 147, kk_ _ 39, kk_ _ 29, kk_ _ 15, kk_ _ 33, kk_ _ 283,
    kk_ _ 21, kk_ _ 81, kk_ _ 25, kk_ _ 195, kk_ _ 15, kk_ _ 59, kk_ _ 207, kk_ _ 51, kk_ _ 7,
    kk_ _ 207, kk_ _ 69, kk_ _ 1, kk_ _ 15, kk_ _ 3, kk_ _ 65, kk_ _ 9, kk_ _ 39, kk_ _ 5,
    kk_ _ 57, kk_ _ 45, kk_ _ 31, kk_ _ 63, kk_ _ 21, kk_ _ 23, kk_ _ 153, kk_ _ 21, kk_ _ 13,
    kk_ _ 15, kk_ _ 27, kk_ _ 35, kk_ _ 165, kk_ _ 111, kk_ _ 25, kk_ _ 27, kk_ _ 3, kk_ _ 1,
    kk_ _ 33, kk_ _ 9, kk_ _ 7, kk_ _ 57, kk_ _ 9, kk_ _ 11, kk_ _ 75, kk_ _ 3, kk_ _ 5, kk_ _ 69,
    kk_ _ 21, kk_ _ 11, kk_ _ 57, kk_ _ 15, kk_ _ 35, kk_ _ 33, kk_ _ 21, kk_ _ 67, kk_ _ 267,
    kk_ _ 165, kk_ _ 23, kk_ _ 21, kk_ _ 87, kk_ _ 35, kk_ _ 15, kk_ _ 51, kk_ _ 11, kk_ _ 33,
    kk_ _ 45, kk_ _ 5, kk_ _ 27, kk_ _ 69, kk_ _ 23, kk_ _ 297, kk_ _ 69, kk_ _ 17, kk_ _ 9,
    kk_ _ 57, kk_ _ 55, kk_ _ 201, kk_ _ 69, kk_ _ 19, kk_ _ 3, kk_ _ 45, kk_ _ 121, kk_ _ 57,
    kk_ _ 39, kk_ _ 7, kk_ _ 33, kk_ _ 105, kk_ _ 37, kk_ _ 195, kk_ _ 63, kk_ _ 25, kk_ _ 21,
    kk_ _ 57, kk_ _ 25, kk_ _ 33, kk_ _ 15, kk_ _ 31, kk_ _ 33, kk_ _ 81, kk_ _ 23, kk_ _ 105,
    kk_ _ 75, kk_ _ 1, kk_ _ 69, kk_ _ 3, kk_ _ 73, kk_ _ 9, kk_ _ 9, kk_ _ 5, kk_ _ 57, kk_ _ 195,
    kk_ _ 1, kk_ _ 3, kk_ _ 15, kk_ _ 133, kk_ _ 75, kk_ _ 9, kk_ _ 7, kk_ _ 81, kk_ _ 123,
    kk_ _ 35, kk_ _ 135, kk_ _ 33, kk_ _ 71, kk_ _ 27, kk_ _ 27, kk_ _ 25, kk_ _ 51, kk_ _ 51,
    kk_ _ 17, kk_ _ 57, kk_ _ 21, kk_ _ 41, kk_ _ 39, kk_ _ 63, kk_ _ 47, kk_ _ 45, kk_ _ 33,
    kk_ _ 1, kk_ _ 57, kk_ _ 3, kk_ _ 55, kk_ _ 123]

end OMA.Sol_oeis_a047949_R2_H2_R1_H2_R1_H3

open OMA.Sol_oeis_a047949_R2_H2_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a047949_R2_H2_R1_H2_R1.H3 := by
  intro n h1 h2 x0 x1
  by_cases c40001 : n ≤ 40500
  · exact C40001 n (by omega) c40001 x0 x1
  by_cases c40501 : n ≤ 41000
  · exact C40501 n (by omega) c40501 x0 x1
  by_cases c41001 : n ≤ 41500
  · exact C41001 n (by omega) c41001 x0 x1
  by_cases c41501 : n ≤ 42000
  · exact C41501 n (by omega) c41501 x0 x1
  by_cases c42001 : n ≤ 42500
  · exact C42001 n (by omega) c42001 x0 x1
  by_cases c42501 : n ≤ 43000
  · exact C42501 n (by omega) c42501 x0 x1
  by_cases c43001 : n ≤ 43500
  · exact C43001 n (by omega) c43001 x0 x1
  by_cases c43501 : n ≤ 44000
  · exact C43501 n (by omega) c43501 x0 x1
  by_cases c44001 : n ≤ 44500
  · exact C44001 n (by omega) c44001 x0 x1
  by_cases c44501 : n ≤ 45000
  · exact C44501 n (by omega) c44501 x0 x1
  by_cases c45001 : n ≤ 45500
  · exact C45001 n (by omega) c45001 x0 x1
  by_cases c45501 : n ≤ 46000
  · exact C45501 n (by omega) c45501 x0 x1
  by_cases c46001 : n ≤ 46500
  · exact C46001 n (by omega) c46001 x0 x1
  by_cases c46501 : n ≤ 47000
  · exact C46501 n (by omega) c46501 x0 x1
  by_cases c47001 : n ≤ 47500
  · exact C47001 n (by omega) c47001 x0 x1
  by_cases c47501 : n ≤ 48000
  · exact C47501 n (by omega) c47501 x0 x1
  by_cases c48001 : n ≤ 48500
  · exact C48001 n (by omega) c48001 x0 x1
  by_cases c48501 : n ≤ 49000
  · exact C48501 n (by omega) c48501 x0 x1
  by_cases c49001 : n ≤ 49500
  · exact C49001 n (by omega) c49001 x0 x1
  exact C49501 n (by omega) h2 x0 x1
