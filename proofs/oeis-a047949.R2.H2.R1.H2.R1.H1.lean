import OMAReductions.R_oeis_a047949_R2_H2_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a047949_R2_H2_R1_H2_R1_H1

theorem kk_ (n m : ℕ) (h : m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by refine ⟨by norm_num, by norm_num, by norm_num⟩) :
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := ⟨m, h⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C20151 : ∀ n : ℕ, 20151 ≤ n → n ≤ 20650 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 9, kk_ _ 7, kk_ _ 27, kk_ _ 15, kk_ _ 13, kk_ _ 15, kk_ _ 345, kk_ _ 17, kk_ _ 51,
    kk_ _ 63, kk_ _ 11, kk_ _ 27, kk_ _ 147, kk_ _ 5, kk_ _ 3, kk_ _ 159, kk_ _ 35, kk_ _ 63,
    kk_ _ 45, kk_ _ 29, kk_ _ 9, kk_ _ 93, kk_ _ 23, kk_ _ 21, kk_ _ 87, kk_ _ 29, kk_ _ 27,
    kk_ _ 63, kk_ _ 25, kk_ _ 9, kk_ _ 111, kk_ _ 113, kk_ _ 15, kk_ _ 69, kk_ _ 77, kk_ _ 39,
    kk_ _ 63, kk_ _ 7, kk_ _ 99, kk_ _ 57, kk_ _ 1, kk_ _ 15, kk_ _ 87, kk_ _ 89, kk_ _ 9,
    kk_ _ 81, kk_ _ 25, kk_ _ 15, kk_ _ 75, kk_ _ 19, kk_ _ 75, kk_ _ 93, kk_ _ 113, kk_ _ 39,
    kk_ _ 27, kk_ _ 61, kk_ _ 33, kk_ _ 93, kk_ _ 19, kk_ _ 87, kk_ _ 159, kk_ _ 13, kk_ _ 57,
    kk_ _ 9, kk_ _ 47, kk_ _ 51, kk_ _ 123, kk_ _ 37, kk_ _ 39, kk_ _ 57, kk_ _ 5, kk_ _ 33,
    kk_ _ 27, kk_ _ 29, kk_ _ 69, kk_ _ 129, kk_ _ 43, kk_ _ 87, kk_ _ 39, kk_ _ 13, kk_ _ 15,
    kk_ _ 27, kk_ _ 83, kk_ _ 189, kk_ _ 33, kk_ _ 25, kk_ _ 75, kk_ _ 153, kk_ _ 5, kk_ _ 3,
    kk_ _ 9, kk_ _ 7, kk_ _ 75, kk_ _ 15, kk_ _ 7, kk_ _ 15, kk_ _ 3, kk_ _ 13, kk_ _ 21, kk_ _ 3,
    kk_ _ 5, kk_ _ 57, kk_ _ 3, kk_ _ 1, kk_ _ 33, kk_ _ 189, kk_ _ 5, kk_ _ 33, kk_ _ 21,
    kk_ _ 23, kk_ _ 39, kk_ _ 15, kk_ _ 17, kk_ _ 21, kk_ _ 27, kk_ _ 25, kk_ _ 15, kk_ _ 45,
    kk_ _ 19, kk_ _ 21, kk_ _ 39, kk_ _ 5, kk_ _ 3, kk_ _ 9, kk_ _ 7, kk_ _ 9, kk_ _ 117, kk_ _ 37,
    kk_ _ 75, kk_ _ 21, kk_ _ 19, kk_ _ 213, kk_ _ 27, kk_ _ 25, kk_ _ 21, kk_ _ 99, kk_ _ 17,
    kk_ _ 15, kk_ _ 81, kk_ _ 77, kk_ _ 75, kk_ _ 45, kk_ _ 5, kk_ _ 39, kk_ _ 81, kk_ _ 1,
    kk_ _ 33, kk_ _ 87, kk_ _ 59, kk_ _ 57, kk_ _ 99, kk_ _ 23, kk_ _ 87, kk_ _ 51, kk_ _ 17,
    kk_ _ 21, kk_ _ 57, kk_ _ 55, kk_ _ 75, kk_ _ 39, kk_ _ 61, kk_ _ 33, kk_ _ 33, kk_ _ 1,
    kk_ _ 3, kk_ _ 39, kk_ _ 115, kk_ _ 153, kk_ _ 45, kk_ _ 59, kk_ _ 15, kk_ _ 15, kk_ _ 13,
    kk_ _ 129, kk_ _ 21, kk_ _ 19, kk_ _ 135, kk_ _ 27, kk_ _ 1, kk_ _ 33, kk_ _ 81, kk_ _ 7,
    kk_ _ 33, kk_ _ 75, kk_ _ 13, kk_ _ 195, kk_ _ 117, kk_ _ 17, kk_ _ 21, kk_ _ 21, kk_ _ 11,
    kk_ _ 93, kk_ _ 15, kk_ _ 5, kk_ _ 99, kk_ _ 9, kk_ _ 67, kk_ _ 3, kk_ _ 15, kk_ _ 1, kk_ _ 75,
    kk_ _ 45, kk_ _ 7, kk_ _ 81, kk_ _ 39, kk_ _ 79, kk_ _ 153, kk_ _ 33, kk_ _ 25, kk_ _ 93,
    kk_ _ 21, kk_ _ 25, kk_ _ 177, kk_ _ 15, kk_ _ 31, kk_ _ 99, kk_ _ 225, kk_ _ 53, kk_ _ 39,
    kk_ _ 159, kk_ _ 49, kk_ _ 45, kk_ _ 3, kk_ _ 65, kk_ _ 93, kk_ _ 9, kk_ _ 127, kk_ _ 57,
    kk_ _ 99, kk_ _ 17, kk_ _ 69, kk_ _ 93, kk_ _ 23, kk_ _ 75, kk_ _ 21, kk_ _ 59, kk_ _ 147,
    kk_ _ 15, kk_ _ 35, kk_ _ 87, kk_ _ 99, kk_ _ 7, kk_ _ 153, kk_ _ 105, kk_ _ 1, kk_ _ 165,
    kk_ _ 165, kk_ _ 35, kk_ _ 99, kk_ _ 57]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C20651 : ∀ n : ℕ, 20651 ≤ n → n ≤ 21150 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 11, kk_ _ 27, kk_ _ 63, kk_ _ 59, kk_ _ 21, kk_ _ 69, kk_ _ 53, kk_ _ 27, kk_ _ 75,
    kk_ _ 77, kk_ _ 9, kk_ _ 33, kk_ _ 77, kk_ _ 15, kk_ _ 39, kk_ _ 71, kk_ _ 327, kk_ _ 45,
    kk_ _ 61, kk_ _ 27, kk_ _ 51, kk_ _ 13, kk_ _ 57, kk_ _ 189, kk_ _ 7, kk_ _ 195, kk_ _ 105,
    kk_ _ 13, kk_ _ 45, kk_ _ 99, kk_ _ 5, kk_ _ 33, kk_ _ 183, kk_ _ 1, kk_ _ 27, kk_ _ 279,
    kk_ _ 7, kk_ _ 33, kk_ _ 21, kk_ _ 13, kk_ _ 15, kk_ _ 15, kk_ _ 17, kk_ _ 21, kk_ _ 9,
    kk_ _ 11, kk_ _ 27, kk_ _ 3, kk_ _ 1, kk_ _ 3, kk_ _ 21, kk_ _ 5, kk_ _ 3, kk_ _ 15, kk_ _ 11,
    kk_ _ 9, kk_ _ 45, kk_ _ 7, kk_ _ 21, kk_ _ 39, kk_ _ 1, kk_ _ 15, kk_ _ 33, kk_ _ 29, kk_ _ 9,
    kk_ _ 75, kk_ _ 25, kk_ _ 93, kk_ _ 69, kk_ _ 17, kk_ _ 111, kk_ _ 63, kk_ _ 53, kk_ _ 9,
    kk_ _ 57, kk_ _ 55, kk_ _ 45, kk_ _ 195, kk_ _ 1, kk_ _ 39, kk_ _ 171, kk_ _ 43, kk_ _ 57,
    kk_ _ 69, kk_ _ 67, kk_ _ 51, kk_ _ 75, kk_ _ 53, kk_ _ 21, kk_ _ 57, kk_ _ 25, kk_ _ 45,
    kk_ _ 63, kk_ _ 49, kk_ _ 33, kk_ _ 279, kk_ _ 35, kk_ _ 57, kk_ _ 39, kk_ _ 79, kk_ _ 45,
    kk_ _ 45, kk_ _ 47, kk_ _ 105, kk_ _ 87, kk_ _ 119, kk_ _ 15, kk_ _ 93, kk_ _ 11, kk_ _ 111,
    kk_ _ 15, kk_ _ 25, kk_ _ 3, kk_ _ 21, kk_ _ 7, kk_ _ 129, kk_ _ 75, kk_ _ 13, kk_ _ 9,
    kk_ _ 141, kk_ _ 5, kk_ _ 45, kk_ _ 87, kk_ _ 1, kk_ _ 3, kk_ _ 45, kk_ _ 17, kk_ _ 33,
    kk_ _ 21, kk_ _ 11, kk_ _ 9, kk_ _ 15, kk_ _ 13, kk_ _ 21, kk_ _ 63, kk_ _ 25, kk_ _ 135,
    kk_ _ 195, kk_ _ 31, kk_ _ 9, kk_ _ 189, kk_ _ 5, kk_ _ 87, kk_ _ 9, kk_ _ 19, kk_ _ 21,
    kk_ _ 15, kk_ _ 17, kk_ _ 69, kk_ _ 51, kk_ _ 31, kk_ _ 57, kk_ _ 27, kk_ _ 55, kk_ _ 21,
    kk_ _ 105, kk_ _ 17, kk_ _ 45, kk_ _ 195, kk_ _ 11, kk_ _ 9, kk_ _ 27, kk_ _ 37, kk_ _ 39,
    kk_ _ 21, kk_ _ 1, kk_ _ 105, kk_ _ 27, kk_ _ 25, kk_ _ 27, kk_ _ 9, kk_ _ 65, kk_ _ 15,
    kk_ _ 15, kk_ _ 17, kk_ _ 21, kk_ _ 57, kk_ _ 5, kk_ _ 135, kk_ _ 9, kk_ _ 1, kk_ _ 3, kk_ _ 3,
    kk_ _ 1, kk_ _ 3, kk_ _ 9, kk_ _ 7, kk_ _ 63, kk_ _ 129, kk_ _ 29, kk_ _ 69, kk_ _ 33,
    kk_ _ 23, kk_ _ 21, kk_ _ 21, kk_ _ 19, kk_ _ 63, kk_ _ 15, kk_ _ 101, kk_ _ 39, kk_ _ 69,
    kk_ _ 35, kk_ _ 33, kk_ _ 99, kk_ _ 1, kk_ _ 39, kk_ _ 3, kk_ _ 35, kk_ _ 279, kk_ _ 51,
    kk_ _ 49, kk_ _ 15, kk_ _ 45, kk_ _ 11, kk_ _ 21, kk_ _ 81, kk_ _ 17, kk_ _ 63, kk_ _ 69,
    kk_ _ 31, kk_ _ 129, kk_ _ 27, kk_ _ 73, kk_ _ 9, kk_ _ 39, kk_ _ 41, kk_ _ 3, kk_ _ 87,
    kk_ _ 41, kk_ _ 207, kk_ _ 45, kk_ _ 7, kk_ _ 27, kk_ _ 51, kk_ _ 19, kk_ _ 21, kk_ _ 63,
    kk_ _ 37, kk_ _ 21, kk_ _ 9, kk_ _ 11, kk_ _ 45, kk_ _ 75, kk_ _ 31, kk_ _ 39, kk_ _ 21,
    kk_ _ 5, kk_ _ 3, kk_ _ 9, kk_ _ 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C21151 : ∀ n : ℕ, 21151 ≤ n → n ≤ 21650 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 171, kk_ _ 15, kk_ _ 7, kk_ _ 69, kk_ _ 3, kk_ _ 151, kk_ _ 15, kk_ _ 3, kk_ _ 11,
    kk_ _ 21, kk_ _ 15, kk_ _ 5, kk_ _ 165, kk_ _ 9, kk_ _ 11, kk_ _ 39, kk_ _ 27, kk_ _ 7,
    kk_ _ 39, kk_ _ 3, kk_ _ 1, kk_ _ 183, kk_ _ 183, kk_ _ 29, kk_ _ 21, kk_ _ 9, kk_ _ 17,
    kk_ _ 15, kk_ _ 39, kk_ _ 17, kk_ _ 105, kk_ _ 183, kk_ _ 5, kk_ _ 129, kk_ _ 27, kk_ _ 101,
    kk_ _ 3, kk_ _ 57, kk_ _ 41, kk_ _ 39, kk_ _ 45, kk_ _ 13, kk_ _ 87, kk_ _ 45, kk_ _ 29,
    kk_ _ 99, kk_ _ 33, kk_ _ 67, kk_ _ 21, kk_ _ 63, kk_ _ 25, kk_ _ 63, kk_ _ 63, kk_ _ 11,
    kk_ _ 81, kk_ _ 15, kk_ _ 53, kk_ _ 75, kk_ _ 111, kk_ _ 43, kk_ _ 45, kk_ _ 105, kk_ _ 7,
    kk_ _ 99, kk_ _ 3, kk_ _ 35, kk_ _ 57, kk_ _ 93, kk_ _ 95, kk_ _ 111, kk_ _ 99, kk_ _ 25,
    kk_ _ 27, kk_ _ 15, kk_ _ 17, kk_ _ 75, kk_ _ 93, kk_ _ 85, kk_ _ 39, kk_ _ 123, kk_ _ 29,
    kk_ _ 87, kk_ _ 3, kk_ _ 1, kk_ _ 3, kk_ _ 75, kk_ _ 55, kk_ _ 57, kk_ _ 51, kk_ _ 11, kk_ _ 9,
    kk_ _ 57, kk_ _ 145, kk_ _ 69, kk_ _ 57, kk_ _ 59, kk_ _ 3, kk_ _ 33, kk_ _ 29, kk_ _ 27,
    kk_ _ 39, kk_ _ 37, kk_ _ 135, kk_ _ 39, kk_ _ 19, kk_ _ 15, kk_ _ 117, kk_ _ 25, kk_ _ 51,
    kk_ _ 123, kk_ _ 25, kk_ _ 27, kk_ _ 57, kk_ _ 1, kk_ _ 3, kk_ _ 99, kk_ _ 7, kk_ _ 117,
    kk_ _ 9, kk_ _ 7, kk_ _ 9, kk_ _ 3, kk_ _ 5, kk_ _ 21, kk_ _ 81, kk_ _ 5, kk_ _ 3, kk_ _ 27,
    kk_ _ 11, kk_ _ 9, kk_ _ 21, kk_ _ 67, kk_ _ 75, kk_ _ 99, kk_ _ 13, kk_ _ 45, kk_ _ 105,
    kk_ _ 7, kk_ _ 159, kk_ _ 51, kk_ _ 35, kk_ _ 33, kk_ _ 45, kk_ _ 55, kk_ _ 63, kk_ _ 45,
    kk_ _ 37, kk_ _ 45, kk_ _ 51, kk_ _ 17, kk_ _ 51, kk_ _ 63, kk_ _ 37, kk_ _ 111, kk_ _ 27,
    kk_ _ 29, kk_ _ 57, kk_ _ 33, kk_ _ 35, kk_ _ 51, kk_ _ 189, kk_ _ 7, kk_ _ 93, kk_ _ 45,
    kk_ _ 13, kk_ _ 75, kk_ _ 3, kk_ _ 5, kk_ _ 69, kk_ _ 3, kk_ _ 1, kk_ _ 27, kk_ _ 3, kk_ _ 5,
    kk_ _ 99, kk_ _ 15, kk_ _ 13, kk_ _ 15, kk_ _ 9, kk_ _ 7, kk_ _ 9, kk_ _ 15, kk_ _ 13,
    kk_ _ 51, kk_ _ 3, kk_ _ 1, kk_ _ 33, kk_ _ 3, kk_ _ 29, kk_ _ 27, kk_ _ 45, kk_ _ 35,
    kk_ _ 33, kk_ _ 21, kk_ _ 17, kk_ _ 21, kk_ _ 15, kk_ _ 17, kk_ _ 165, kk_ _ 27, kk_ _ 35,
    kk_ _ 33, kk_ _ 33, kk_ _ 1, kk_ _ 3, kk_ _ 39, kk_ _ 5, kk_ _ 3, kk_ _ 9, kk_ _ 7, kk_ _ 15,
    kk_ _ 15, kk_ _ 13, kk_ _ 9, kk_ _ 21, kk_ _ 5, kk_ _ 15, kk_ _ 27, kk_ _ 1, kk_ _ 21,
    kk_ _ 69, kk_ _ 5, kk_ _ 105, kk_ _ 75, kk_ _ 1, kk_ _ 15, kk_ _ 45, kk_ _ 5, kk_ _ 9,
    kk_ _ 51, kk_ _ 1, kk_ _ 3, kk_ _ 57, kk_ _ 29, kk_ _ 63, kk_ _ 105, kk_ _ 23, kk_ _ 57,
    kk_ _ 99, kk_ _ 17, kk_ _ 15, kk_ _ 105, kk_ _ 25, kk_ _ 75, kk_ _ 111, kk_ _ 31, kk_ _ 57,
    kk_ _ 153, kk_ _ 1, kk_ _ 33]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C21651 : ∀ n : ℕ, 21651 ≤ n → n ≤ 22150 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 75, kk_ _ 7, kk_ _ 45, kk_ _ 69, kk_ _ 13, kk_ _ 51, kk_ _ 63, kk_ _ 17, kk_ _ 69,
    kk_ _ 57, kk_ _ 11, kk_ _ 27, kk_ _ 63, kk_ _ 5, kk_ _ 33, kk_ _ 69, kk_ _ 67, kk_ _ 87,
    kk_ _ 39, kk_ _ 77, kk_ _ 9, kk_ _ 33, kk_ _ 107, kk_ _ 15, kk_ _ 27, kk_ _ 55, kk_ _ 117,
    kk_ _ 33, kk_ _ 59, kk_ _ 27, kk_ _ 39, kk_ _ 13, kk_ _ 105, kk_ _ 69, kk_ _ 7, kk_ _ 159,
    kk_ _ 63, kk_ _ 13, kk_ _ 45, kk_ _ 57, kk_ _ 5, kk_ _ 33, kk_ _ 63, kk_ _ 1, kk_ _ 27,
    kk_ _ 15, kk_ _ 7, kk_ _ 135, kk_ _ 9, kk_ _ 23, kk_ _ 15, kk_ _ 3, kk_ _ 17, kk_ _ 45,
    kk_ _ 99, kk_ _ 5, kk_ _ 117, kk_ _ 93, kk_ _ 31, kk_ _ 3, kk_ _ 15, kk_ _ 47, kk_ _ 63,
    kk_ _ 21, kk_ _ 7, kk_ _ 69, kk_ _ 33, kk_ _ 13, kk_ _ 15, kk_ _ 51, kk_ _ 25, kk_ _ 27,
    kk_ _ 45, kk_ _ 41, kk_ _ 63, kk_ _ 15, kk_ _ 17, kk_ _ 33, kk_ _ 9, kk_ _ 7, kk_ _ 9,
    kk_ _ 27, kk_ _ 43, kk_ _ 45, kk_ _ 21, kk_ _ 19, kk_ _ 57, kk_ _ 165, kk_ _ 11, kk_ _ 9,
    kk_ _ 105, kk_ _ 17, kk_ _ 15, kk_ _ 21, kk_ _ 1, kk_ _ 21, kk_ _ 27, kk_ _ 5, kk_ _ 45,
    kk_ _ 9, kk_ _ 11, kk_ _ 237, kk_ _ 15, kk_ _ 71, kk_ _ 21, kk_ _ 75, kk_ _ 47, kk_ _ 15,
    kk_ _ 69, kk_ _ 11, kk_ _ 9, kk_ _ 87, kk_ _ 5, kk_ _ 15, kk_ _ 63, kk_ _ 11, kk_ _ 45,
    kk_ _ 225, kk_ _ 49, kk_ _ 39, kk_ _ 51, kk_ _ 35, kk_ _ 15, kk_ _ 39, kk_ _ 29, kk_ _ 9,
    kk_ _ 33, kk_ _ 55, kk_ _ 69, kk_ _ 51, kk_ _ 31, kk_ _ 63, kk_ _ 45, kk_ _ 25, kk_ _ 9,
    kk_ _ 81, kk_ _ 13, kk_ _ 87, kk_ _ 69, kk_ _ 67, kk_ _ 81, kk_ _ 63, kk_ _ 7, kk_ _ 75,
    kk_ _ 3, kk_ _ 49, kk_ _ 33, kk_ _ 105, kk_ _ 55, kk_ _ 87, kk_ _ 9, kk_ _ 43, kk_ _ 75,
    kk_ _ 171, kk_ _ 17, kk_ _ 51, kk_ _ 27, kk_ _ 37, kk_ _ 105, kk_ _ 27, kk_ _ 79, kk_ _ 63,
    kk_ _ 15, kk_ _ 35, kk_ _ 51, kk_ _ 21, kk_ _ 7, kk_ _ 93, kk_ _ 51, kk_ _ 13, kk_ _ 81,
    kk_ _ 3, kk_ _ 35, kk_ _ 69, kk_ _ 3, kk_ _ 11, kk_ _ 27, kk_ _ 45, kk_ _ 5, kk_ _ 81,
    kk_ _ 15, kk_ _ 17, kk_ _ 177, kk_ _ 21, kk_ _ 7, kk_ _ 9, kk_ _ 27, kk_ _ 13, kk_ _ 51,
    kk_ _ 33, kk_ _ 5, kk_ _ 3, kk_ _ 75, kk_ _ 1, kk_ _ 27, kk_ _ 51, kk_ _ 7, kk_ _ 33, kk_ _ 45,
    kk_ _ 13, kk_ _ 15, kk_ _ 57, kk_ _ 17, kk_ _ 21, kk_ _ 33, kk_ _ 11, kk_ _ 27, kk_ _ 27,
    kk_ _ 5, kk_ _ 3, kk_ _ 21, kk_ _ 35, kk_ _ 3, kk_ _ 15, kk_ _ 13, kk_ _ 9, kk_ _ 45, kk_ _ 7,
    kk_ _ 21, kk_ _ 39, kk_ _ 1, kk_ _ 15, kk_ _ 33, kk_ _ 25, kk_ _ 9, kk_ _ 9, kk_ _ 25,
    kk_ _ 27, kk_ _ 15, kk_ _ 1, kk_ _ 21, kk_ _ 75, kk_ _ 7, kk_ _ 39, kk_ _ 9, kk_ _ 11,
    kk_ _ 33, kk_ _ 3, kk_ _ 5, kk_ _ 63, kk_ _ 21, kk_ _ 23, kk_ _ 57, kk_ _ 9, kk_ _ 7, kk_ _ 51,
    kk_ _ 15, kk_ _ 13, kk_ _ 81, kk_ _ 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C22151 : ∀ n : ℕ, 22151 ≤ n → n ≤ 22650 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 5, kk_ _ 75, kk_ _ 3, kk_ _ 1, kk_ _ 69, kk_ _ 9, kk_ _ 7, kk_ _ 93, kk_ _ 21,
    kk_ _ 23, kk_ _ 99, kk_ _ 15, kk_ _ 17, kk_ _ 69, kk_ _ 9, kk_ _ 11, kk_ _ 75, kk_ _ 93,
    kk_ _ 41, kk_ _ 57, kk_ _ 81, kk_ _ 35, kk_ _ 63, kk_ _ 75, kk_ _ 29, kk_ _ 45, kk_ _ 75,
    kk_ _ 53, kk_ _ 51, kk_ _ 63, kk_ _ 59, kk_ _ 57, kk_ _ 57, kk_ _ 29, kk_ _ 27, kk_ _ 51,
    kk_ _ 35, kk_ _ 33, kk_ _ 75, kk_ _ 41, kk_ _ 39, kk_ _ 45, kk_ _ 43, kk_ _ 9, kk_ _ 51,
    kk_ _ 49, kk_ _ 15, kk_ _ 57, kk_ _ 55, kk_ _ 21, kk_ _ 129, kk_ _ 25, kk_ _ 27, kk_ _ 111,
    kk_ _ 13, kk_ _ 15, kk_ _ 105, kk_ _ 7, kk_ _ 9, kk_ _ 99, kk_ _ 1, kk_ _ 3, kk_ _ 3, kk_ _ 1,
    kk_ _ 3, kk_ _ 9, kk_ _ 7, kk_ _ 57, kk_ _ 15, kk_ _ 13, kk_ _ 15, kk_ _ 147, kk_ _ 137,
    kk_ _ 51, kk_ _ 141, kk_ _ 131, kk_ _ 45, kk_ _ 135, kk_ _ 35, kk_ _ 33, kk_ _ 141, kk_ _ 35,
    kk_ _ 33, kk_ _ 129, kk_ _ 29, kk_ _ 45, kk_ _ 45, kk_ _ 23, kk_ _ 21, kk_ _ 39, kk_ _ 49,
    kk_ _ 57, kk_ _ 33, kk_ _ 31, kk_ _ 57, kk_ _ 39, kk_ _ 37, kk_ _ 3, kk_ _ 195, kk_ _ 47,
    kk_ _ 45, kk_ _ 195, kk_ _ 13, kk_ _ 9, kk_ _ 81, kk_ _ 19, kk_ _ 105, kk_ _ 75, kk_ _ 1,
    kk_ _ 21, kk_ _ 69, kk_ _ 7, kk_ _ 33, kk_ _ 75, kk_ _ 11, kk_ _ 15, kk_ _ 237, kk_ _ 5,
    kk_ _ 21, kk_ _ 111, kk_ _ 49, kk_ _ 3, kk_ _ 105, kk_ _ 49, kk_ _ 9, kk_ _ 99, kk_ _ 37,
    kk_ _ 63, kk_ _ 39, kk_ _ 43, kk_ _ 21, kk_ _ 33, kk_ _ 25, kk_ _ 51, kk_ _ 129, kk_ _ 25,
    kk_ _ 57, kk_ _ 57, kk_ _ 19, kk_ _ 39, kk_ _ 51, kk_ _ 67, kk_ _ 45, kk_ _ 135, kk_ _ 7,
    kk_ _ 99, kk_ _ 3, kk_ _ 37, kk_ _ 165, kk_ _ 3, kk_ _ 161, kk_ _ 57, kk_ _ 75, kk_ _ 11,
    kk_ _ 51, kk_ _ 21, kk_ _ 17, kk_ _ 75, kk_ _ 15, kk_ _ 61, kk_ _ 39, kk_ _ 27, kk_ _ 7,
    kk_ _ 135, kk_ _ 189, kk_ _ 1, kk_ _ 87, kk_ _ 45, kk_ _ 55, kk_ _ 21, kk_ _ 9, kk_ _ 47,
    kk_ _ 15, kk_ _ 45, kk_ _ 31, kk_ _ 69, kk_ _ 63, kk_ _ 5, kk_ _ 111, kk_ _ 57, kk_ _ 29,
    kk_ _ 105, kk_ _ 15, kk_ _ 49, kk_ _ 51, kk_ _ 21, kk_ _ 43, kk_ _ 15, kk_ _ 45, kk_ _ 19,
    kk_ _ 165, kk_ _ 33, kk_ _ 5, kk_ _ 105, kk_ _ 9, kk_ _ 1, kk_ _ 75, kk_ _ 3, kk_ _ 65,
    kk_ _ 69, kk_ _ 21, kk_ _ 13, kk_ _ 15, kk_ _ 9, kk_ _ 11, kk_ _ 51, kk_ _ 453, kk_ _ 55,
    kk_ _ 159, kk_ _ 3, kk_ _ 1, kk_ _ 63, kk_ _ 45, kk_ _ 35, kk_ _ 39, kk_ _ 39, kk_ _ 35,
    kk_ _ 105, kk_ _ 219, kk_ _ 23, kk_ _ 21, kk_ _ 27, kk_ _ 23, kk_ _ 129, kk_ _ 51, kk_ _ 35,
    kk_ _ 33, kk_ _ 33, kk_ _ 35, kk_ _ 69, kk_ _ 39, kk_ _ 65, kk_ _ 3, kk_ _ 51, kk_ _ 1,
    kk_ _ 189, kk_ _ 75, kk_ _ 13, kk_ _ 9, kk_ _ 9, kk_ _ 11, kk_ _ 63, kk_ _ 15, kk_ _ 1,
    kk_ _ 3, kk_ _ 75, kk_ _ 7, kk_ _ 33, kk_ _ 345, kk_ _ 29]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C22651 : ∀ n : ℕ, 22651 ≤ n → n ≤ 23150 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 39, kk_ _ 15, kk_ _ 13, kk_ _ 21, kk_ _ 9, kk_ _ 89, kk_ _ 27, kk_ _ 117, kk_ _ 29,
    kk_ _ 27, kk_ _ 105, kk_ _ 5, kk_ _ 33, kk_ _ 39, kk_ _ 11, kk_ _ 39, kk_ _ 15, kk_ _ 35,
    kk_ _ 9, kk_ _ 51, kk_ _ 49, kk_ _ 3, kk_ _ 45, kk_ _ 1, kk_ _ 9, kk_ _ 81, kk_ _ 5, kk_ _ 15,
    kk_ _ 9, kk_ _ 11, kk_ _ 15, kk_ _ 63, kk_ _ 25, kk_ _ 9, kk_ _ 21, kk_ _ 5, kk_ _ 3, kk_ _ 57,
    kk_ _ 11, kk_ _ 9, kk_ _ 189, kk_ _ 7, kk_ _ 15, kk_ _ 39, kk_ _ 1, kk_ _ 45, kk_ _ 177,
    kk_ _ 5, kk_ _ 21, kk_ _ 33, kk_ _ 25, kk_ _ 15, kk_ _ 105, kk_ _ 19, kk_ _ 9, kk_ _ 21,
    kk_ _ 13, kk_ _ 45, kk_ _ 195, kk_ _ 91, kk_ _ 45, kk_ _ 33, kk_ _ 7, kk_ _ 9, kk_ _ 3,
    kk_ _ 5, kk_ _ 33, kk_ _ 135, kk_ _ 19, kk_ _ 21, kk_ _ 15, kk_ _ 17, kk_ _ 57, kk_ _ 231,
    kk_ _ 17, kk_ _ 15, kk_ _ 237, kk_ _ 55, kk_ _ 69, kk_ _ 111, kk_ _ 5, kk_ _ 3, kk_ _ 147,
    kk_ _ 35, kk_ _ 33, kk_ _ 39, kk_ _ 37, kk_ _ 75, kk_ _ 189, kk_ _ 23, kk_ _ 21, kk_ _ 27,
    kk_ _ 25, kk_ _ 21, kk_ _ 123, kk_ _ 35, kk_ _ 27, kk_ _ 147, kk_ _ 169, kk_ _ 111, kk_ _ 69,
    kk_ _ 47, kk_ _ 3, kk_ _ 159, kk_ _ 1, kk_ _ 9, kk_ _ 57, kk_ _ 5, kk_ _ 9, kk_ _ 93, kk_ _ 65,
    kk_ _ 3, kk_ _ 135, kk_ _ 95, kk_ _ 21, kk_ _ 261, kk_ _ 23, kk_ _ 15, kk_ _ 105, kk_ _ 31,
    kk_ _ 15, kk_ _ 117, kk_ _ 25, kk_ _ 39, kk_ _ 93, kk_ _ 41, kk_ _ 3, kk_ _ 123, kk_ _ 55,
    kk_ _ 33, kk_ _ 51, kk_ _ 7, kk_ _ 45, kk_ _ 111, kk_ _ 43, kk_ _ 15, kk_ _ 117, kk_ _ 67,
    kk_ _ 75, kk_ _ 123, kk_ _ 11, kk_ _ 27, kk_ _ 75, kk_ _ 79, kk_ _ 3, kk_ _ 21, kk_ _ 67,
    kk_ _ 75, kk_ _ 249, kk_ _ 13, kk_ _ 9, kk_ _ 177, kk_ _ 55, kk_ _ 15, kk_ _ 99, kk_ _ 1,
    kk_ _ 57, kk_ _ 45, kk_ _ 5, kk_ _ 33, kk_ _ 195, kk_ _ 37, kk_ _ 105, kk_ _ 15, kk_ _ 37,
    kk_ _ 21, kk_ _ 243, kk_ _ 25, kk_ _ 15, kk_ _ 27, kk_ _ 19, kk_ _ 33, kk_ _ 33, kk_ _ 5,
    kk_ _ 27, kk_ _ 9, kk_ _ 67, kk_ _ 33, kk_ _ 45, kk_ _ 7, kk_ _ 9, kk_ _ 3, kk_ _ 5, kk_ _ 45,
    kk_ _ 9, kk_ _ 5, kk_ _ 3, kk_ _ 15, kk_ _ 1, kk_ _ 9, kk_ _ 21, kk_ _ 5, kk_ _ 63, kk_ _ 21,
    kk_ _ 1, kk_ _ 15, kk_ _ 15, kk_ _ 7, kk_ _ 9, kk_ _ 9, kk_ _ 11, kk_ _ 27, kk_ _ 3, kk_ _ 1,
    kk_ _ 3, kk_ _ 9, kk_ _ 7, kk_ _ 93, kk_ _ 75, kk_ _ 11, kk_ _ 9, kk_ _ 57, kk_ _ 5, kk_ _ 21,
    kk_ _ 51, kk_ _ 61, kk_ _ 3, kk_ _ 45, kk_ _ 29, kk_ _ 9, kk_ _ 39, kk_ _ 23, kk_ _ 93,
    kk_ _ 45, kk_ _ 43, kk_ _ 15, kk_ _ 63, kk_ _ 25, kk_ _ 9, kk_ _ 57, kk_ _ 31, kk_ _ 75,
    kk_ _ 57, kk_ _ 55, kk_ _ 39, kk_ _ 51, kk_ _ 7, kk_ _ 63, kk_ _ 69, kk_ _ 13, kk_ _ 69,
    kk_ _ 63, kk_ _ 37, kk_ _ 21, kk_ _ 69, kk_ _ 25, kk_ _ 45, kk_ _ 105, kk_ _ 49, kk_ _ 51]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C23151 : ∀ n : ℕ, 23151 ≤ n → n ≤ 23650 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 21, kk_ _ 55, kk_ _ 135, kk_ _ 15, kk_ _ 29, kk_ _ 135, kk_ _ 33, kk_ _ 7,
    kk_ _ 111, kk_ _ 3, kk_ _ 29, kk_ _ 15, kk_ _ 33, kk_ _ 11, kk_ _ 21, kk_ _ 15, kk_ _ 17,
    kk_ _ 105, kk_ _ 15, kk_ _ 103, kk_ _ 105, kk_ _ 177, kk_ _ 7, kk_ _ 81, kk_ _ 3, kk_ _ 1,
    kk_ _ 87, kk_ _ 3, kk_ _ 19, kk_ _ 111, kk_ _ 15, kk_ _ 13, kk_ _ 117, kk_ _ 9, kk_ _ 31,
    kk_ _ 105, kk_ _ 27, kk_ _ 25, kk_ _ 69, kk_ _ 21, kk_ _ 59, kk_ _ 45, kk_ _ 33, kk_ _ 41,
    kk_ _ 39, kk_ _ 69, kk_ _ 35, kk_ _ 45, kk_ _ 21, kk_ _ 41, kk_ _ 165, kk_ _ 57, kk_ _ 55,
    kk_ _ 69, kk_ _ 9, kk_ _ 35, kk_ _ 63, kk_ _ 207, kk_ _ 59, kk_ _ 69, kk_ _ 21, kk_ _ 5,
    kk_ _ 255, kk_ _ 219, kk_ _ 11, kk_ _ 165, kk_ _ 87, kk_ _ 7, kk_ _ 9, kk_ _ 21, kk_ _ 1,
    kk_ _ 3, kk_ _ 243, kk_ _ 29, kk_ _ 21, kk_ _ 9, kk_ _ 7, kk_ _ 15, kk_ _ 165, kk_ _ 17,
    kk_ _ 15, kk_ _ 117, kk_ _ 5, kk_ _ 21, kk_ _ 51, kk_ _ 11, kk_ _ 3, kk_ _ 183, kk_ _ 119,
    kk_ _ 3, kk_ _ 39, kk_ _ 23, kk_ _ 3, kk_ _ 135, kk_ _ 29, kk_ _ 15, kk_ _ 213, kk_ _ 25,
    kk_ _ 9, kk_ _ 81, kk_ _ 19, kk_ _ 15, kk_ _ 153, kk_ _ 89, kk_ _ 39, kk_ _ 69, kk_ _ 7,
    kk_ _ 33, kk_ _ 141, kk_ _ 1, kk_ _ 45, kk_ _ 123, kk_ _ 55, kk_ _ 21, kk_ _ 129, kk_ _ 49,
    kk_ _ 15, kk_ _ 177, kk_ _ 109, kk_ _ 57, kk_ _ 81, kk_ _ 23, kk_ _ 63, kk_ _ 195, kk_ _ 31,
    kk_ _ 45, kk_ _ 93, kk_ _ 67, kk_ _ 9, kk_ _ 99, kk_ _ 85, kk_ _ 45, kk_ _ 123, kk_ _ 79,
    kk_ _ 129, kk_ _ 51, kk_ _ 7, kk_ _ 105, kk_ _ 135, kk_ _ 109, kk_ _ 15, kk_ _ 63, kk_ _ 37,
    kk_ _ 21, kk_ _ 69, kk_ _ 115, kk_ _ 87, kk_ _ 135, kk_ _ 49, kk_ _ 81, kk_ _ 21, kk_ _ 55,
    kk_ _ 177, kk_ _ 165, kk_ _ 13, kk_ _ 105, kk_ _ 33, kk_ _ 7, kk_ _ 69, kk_ _ 39, kk_ _ 25,
    kk_ _ 57, kk_ _ 105, kk_ _ 19, kk_ _ 81, kk_ _ 111, kk_ _ 25, kk_ _ 117, kk_ _ 279, kk_ _ 59,
    kk_ _ 45, kk_ _ 63, kk_ _ 65, kk_ _ 39, kk_ _ 129, kk_ _ 29, kk_ _ 45, kk_ _ 33, kk_ _ 49,
    kk_ _ 51, kk_ _ 81, kk_ _ 17, kk_ _ 117, kk_ _ 21, kk_ _ 11, kk_ _ 105, kk_ _ 15, kk_ _ 67,
    kk_ _ 81, kk_ _ 33, kk_ _ 35, kk_ _ 3, kk_ _ 27, kk_ _ 1, kk_ _ 9, kk_ _ 231, kk_ _ 5,
    kk_ _ 15, kk_ _ 9, kk_ _ 11, kk_ _ 15, kk_ _ 45, kk_ _ 7, kk_ _ 9, kk_ _ 3, kk_ _ 1, kk_ _ 3,
    kk_ _ 27, kk_ _ 31, kk_ _ 33, kk_ _ 9, kk_ _ 7, kk_ _ 27, kk_ _ 15, kk_ _ 13, kk_ _ 21,
    kk_ _ 45, kk_ _ 23, kk_ _ 21, kk_ _ 9, kk_ _ 11, kk_ _ 33, kk_ _ 3, kk_ _ 5, kk_ _ 33,
    kk_ _ 21, kk_ _ 5, kk_ _ 3, kk_ _ 15, kk_ _ 17, kk_ _ 51, kk_ _ 15, kk_ _ 7, kk_ _ 9, kk_ _ 57,
    kk_ _ 41, kk_ _ 63, kk_ _ 3, kk_ _ 1, kk_ _ 3, kk_ _ 39, kk_ _ 35, kk_ _ 27, kk_ _ 39,
    kk_ _ 31, kk_ _ 105, kk_ _ 45, kk_ _ 17, kk_ _ 15, kk_ _ 21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C23651 : ∀ n : ℕ, 23651 ≤ n → n ≤ 24150 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 19, kk_ _ 87, kk_ _ 33, kk_ _ 29, kk_ _ 27, kk_ _ 81, kk_ _ 55, kk_ _ 3, kk_ _ 75,
    kk_ _ 1, kk_ _ 69, kk_ _ 3, kk_ _ 13, kk_ _ 9, kk_ _ 9, kk_ _ 5, kk_ _ 57, kk_ _ 57, kk_ _ 1,
    kk_ _ 57, kk_ _ 69, kk_ _ 25, kk_ _ 93, kk_ _ 21, kk_ _ 67, kk_ _ 39, kk_ _ 15, kk_ _ 35,
    kk_ _ 39, kk_ _ 33, kk_ _ 35, kk_ _ 27, kk_ _ 27, kk_ _ 29, kk_ _ 33, kk_ _ 45, kk_ _ 37,
    kk_ _ 63, kk_ _ 39, kk_ _ 11, kk_ _ 69, kk_ _ 135, kk_ _ 17, kk_ _ 51, kk_ _ 21, kk_ _ 1,
    kk_ _ 3, kk_ _ 27, kk_ _ 5, kk_ _ 3, kk_ _ 9, kk_ _ 7, kk_ _ 123, kk_ _ 15, kk_ _ 7, kk_ _ 195,
    kk_ _ 3, kk_ _ 23, kk_ _ 21, kk_ _ 3, kk_ _ 29, kk_ _ 27, kk_ _ 57, kk_ _ 11, kk_ _ 33,
    kk_ _ 105, kk_ _ 17, kk_ _ 33, kk_ _ 45, kk_ _ 23, kk_ _ 39, kk_ _ 33, kk_ _ 23, kk_ _ 111,
    kk_ _ 27, kk_ _ 29, kk_ _ 15, kk_ _ 63, kk_ _ 19, kk_ _ 9, kk_ _ 45, kk_ _ 13, kk_ _ 3,
    kk_ _ 51, kk_ _ 7, kk_ _ 9, kk_ _ 63, kk_ _ 7, kk_ _ 81, kk_ _ 3, kk_ _ 1, kk_ _ 45, kk_ _ 63,
    kk_ _ 19, kk_ _ 39, kk_ _ 15, kk_ _ 13, kk_ _ 27, kk_ _ 21, kk_ _ 19, kk_ _ 21, kk_ _ 165,
    kk_ _ 23, kk_ _ 171, kk_ _ 27, kk_ _ 31, kk_ _ 45, kk_ _ 33, kk_ _ 11, kk_ _ 39, kk_ _ 15,
    kk_ _ 5, kk_ _ 3, kk_ _ 9, kk_ _ 7, kk_ _ 141, kk_ _ 15, kk_ _ 7, kk_ _ 69, kk_ _ 3, kk_ _ 19,
    kk_ _ 15, kk_ _ 3, kk_ _ 11, kk_ _ 81, kk_ _ 9, kk_ _ 5, kk_ _ 75, kk_ _ 9, kk_ _ 1, kk_ _ 81,
    kk_ _ 3, kk_ _ 85, kk_ _ 39, kk_ _ 9, kk_ _ 35, kk_ _ 105, kk_ _ 93, kk_ _ 29, kk_ _ 51,
    kk_ _ 39, kk_ _ 23, kk_ _ 57, kk_ _ 39, kk_ _ 31, kk_ _ 129, kk_ _ 27, kk_ _ 35, kk_ _ 75,
    kk_ _ 21, kk_ _ 41, kk_ _ 75, kk_ _ 45, kk_ _ 49, kk_ _ 147, kk_ _ 45, kk_ _ 7, kk_ _ 57,
    kk_ _ 39, kk_ _ 53, kk_ _ 99, kk_ _ 3, kk_ _ 5, kk_ _ 99, kk_ _ 63, kk_ _ 11, kk_ _ 153,
    kk_ _ 15, kk_ _ 31, kk_ _ 33, kk_ _ 15, kk_ _ 13, kk_ _ 87, kk_ _ 21, kk_ _ 7, kk_ _ 21,
    kk_ _ 3, kk_ _ 13, kk_ _ 15, kk_ _ 9, kk_ _ 11, kk_ _ 57, kk_ _ 45, kk_ _ 11, kk_ _ 63,
    kk_ _ 21, kk_ _ 5, kk_ _ 3, kk_ _ 21, kk_ _ 53, kk_ _ 39, kk_ _ 15, kk_ _ 7, kk_ _ 45,
    kk_ _ 21, kk_ _ 19, kk_ _ 63, kk_ _ 3, kk_ _ 29, kk_ _ 21, kk_ _ 9, kk_ _ 53, kk_ _ 27,
    kk_ _ 39, kk_ _ 11, kk_ _ 189, kk_ _ 45, kk_ _ 5, kk_ _ 39, kk_ _ 21, kk_ _ 11, kk_ _ 3,
    kk_ _ 15, kk_ _ 29, kk_ _ 3, kk_ _ 21, kk_ _ 7, kk_ _ 93, kk_ _ 45, kk_ _ 7, kk_ _ 15, kk_ _ 3,
    kk_ _ 13, kk_ _ 15, kk_ _ 3, kk_ _ 5, kk_ _ 33, kk_ _ 3, kk_ _ 1, kk_ _ 3, kk_ _ 9, kk_ _ 7,
    kk_ _ 87, kk_ _ 15, kk_ _ 13, kk_ _ 15, kk_ _ 27, kk_ _ 43, kk_ _ 51, kk_ _ 21, kk_ _ 19,
    kk_ _ 63, kk_ _ 15, kk_ _ 31, kk_ _ 57, kk_ _ 9, kk_ _ 7, kk_ _ 33, kk_ _ 99, kk_ _ 29]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C24151 : ∀ n : ℕ, 24151 ≤ n → n ≤ 24650 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 45, kk_ _ 93, kk_ _ 23, kk_ _ 21, kk_ _ 9, kk_ _ 41, kk_ _ 87, kk_ _ 15, kk_ _ 35,
    kk_ _ 33, kk_ _ 51, kk_ _ 5, kk_ _ 63, kk_ _ 45, kk_ _ 1, kk_ _ 69, kk_ _ 63, kk_ _ 17,
    kk_ _ 9, kk_ _ 39, kk_ _ 11, kk_ _ 57, kk_ _ 27, kk_ _ 175, kk_ _ 3, kk_ _ 21, kk_ _ 25,
    kk_ _ 123, kk_ _ 39, kk_ _ 13, kk_ _ 105, kk_ _ 33, kk_ _ 13, kk_ _ 21, kk_ _ 117, kk_ _ 25,
    kk_ _ 27, kk_ _ 3, kk_ _ 131, kk_ _ 51, kk_ _ 141, kk_ _ 5, kk_ _ 123, kk_ _ 9, kk_ _ 11,
    kk_ _ 39, kk_ _ 93, kk_ _ 113, kk_ _ 69, kk_ _ 129, kk_ _ 29, kk_ _ 75, kk_ _ 123, kk_ _ 79,
    kk_ _ 21, kk_ _ 111, kk_ _ 17, kk_ _ 15, kk_ _ 171, kk_ _ 47, kk_ _ 135, kk_ _ 105, kk_ _ 53,
    kk_ _ 39, kk_ _ 57, kk_ _ 35, kk_ _ 33, kk_ _ 105, kk_ _ 41, kk_ _ 39, kk_ _ 45, kk_ _ 43,
    kk_ _ 117, kk_ _ 75, kk_ _ 71, kk_ _ 105, kk_ _ 75, kk_ _ 67, kk_ _ 105, kk_ _ 63, kk_ _ 61,
    kk_ _ 237, kk_ _ 165, kk_ _ 89, kk_ _ 39, kk_ _ 99, kk_ _ 95, kk_ _ 45, kk_ _ 219, kk_ _ 49,
    kk_ _ 81, kk_ _ 87, kk_ _ 55, kk_ _ 21, kk_ _ 159, kk_ _ 139, kk_ _ 15, kk_ _ 123, kk_ _ 11,
    kk_ _ 21, kk_ _ 129, kk_ _ 17, kk_ _ 117, kk_ _ 21, kk_ _ 31, kk_ _ 45, kk_ _ 27, kk_ _ 7,
    kk_ _ 39, kk_ _ 147, kk_ _ 1, kk_ _ 45, kk_ _ 3, kk_ _ 41, kk_ _ 63, kk_ _ 9, kk_ _ 55,
    kk_ _ 27, kk_ _ 51, kk_ _ 17, kk_ _ 21, kk_ _ 297, kk_ _ 17, kk_ _ 195, kk_ _ 21, kk_ _ 11,
    kk_ _ 123, kk_ _ 15, kk_ _ 35, kk_ _ 3, kk_ _ 279, kk_ _ 7, kk_ _ 3, kk_ _ 81, kk_ _ 1,
    kk_ _ 51, kk_ _ 45, kk_ _ 13, kk_ _ 15, kk_ _ 9, kk_ _ 11, kk_ _ 75, kk_ _ 45, kk_ _ 31,
    kk_ _ 33, kk_ _ 105, kk_ _ 25, kk_ _ 27, kk_ _ 69, kk_ _ 31, kk_ _ 81, kk_ _ 15, kk_ _ 13,
    kk_ _ 15, kk_ _ 21, kk_ _ 19, kk_ _ 45, kk_ _ 243, kk_ _ 49, kk_ _ 57, kk_ _ 99, kk_ _ 35,
    kk_ _ 33, kk_ _ 39, kk_ _ 37, kk_ _ 69, kk_ _ 15, kk_ _ 13, kk_ _ 45, kk_ _ 9, kk_ _ 79,
    kk_ _ 165, kk_ _ 75, kk_ _ 29, kk_ _ 27, kk_ _ 129, kk_ _ 5, kk_ _ 87, kk_ _ 9, kk_ _ 37,
    kk_ _ 39, kk_ _ 33, kk_ _ 17, kk_ _ 9, kk_ _ 51, kk_ _ 5, kk_ _ 153, kk_ _ 45, kk_ _ 19,
    kk_ _ 3, kk_ _ 15, kk_ _ 17, kk_ _ 123, kk_ _ 159, kk_ _ 7, kk_ _ 9, kk_ _ 27, kk_ _ 47,
    kk_ _ 75, kk_ _ 81, kk_ _ 19, kk_ _ 195, kk_ _ 75, kk_ _ 119, kk_ _ 33, kk_ _ 171, kk_ _ 47,
    kk_ _ 57, kk_ _ 129, kk_ _ 23, kk_ _ 21, kk_ _ 57, kk_ _ 95, kk_ _ 45, kk_ _ 111, kk_ _ 11,
    kk_ _ 75, kk_ _ 105, kk_ _ 71, kk_ _ 81, kk_ _ 171, kk_ _ 77, kk_ _ 63, kk_ _ 99, kk_ _ 83,
    kk_ _ 9, kk_ _ 87, kk_ _ 187, kk_ _ 15, kk_ _ 171, kk_ _ 19, kk_ _ 63, kk_ _ 117, kk_ _ 91,
    kk_ _ 147, kk_ _ 75, kk_ _ 53, kk_ _ 33, kk_ _ 81, kk_ _ 79, kk_ _ 39, kk_ _ 63, kk_ _ 127,
    kk_ _ 45, kk_ _ 69, kk_ _ 49, kk_ _ 33, kk_ _ 147, kk_ _ 101, kk_ _ 27]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C24651 : ∀ n : ℕ, 24651 ≤ n → n ≤ 25150 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 81, kk_ _ 23, kk_ _ 297, kk_ _ 141, kk_ _ 37, kk_ _ 189, kk_ _ 33, kk_ _ 43,
    kk_ _ 9, kk_ _ 39, kk_ _ 61, kk_ _ 3, kk_ _ 105, kk_ _ 19, kk_ _ 3, kk_ _ 51, kk_ _ 7,
    kk_ _ 63, kk_ _ 171, kk_ _ 7, kk_ _ 159, kk_ _ 3, kk_ _ 13, kk_ _ 225, kk_ _ 9, kk_ _ 31,
    kk_ _ 45, kk_ _ 75, kk_ _ 25, kk_ _ 39, kk_ _ 21, kk_ _ 163, kk_ _ 33, kk_ _ 171, kk_ _ 29,
    kk_ _ 45, kk_ _ 153, kk_ _ 55, kk_ _ 195, kk_ _ 33, kk_ _ 35, kk_ _ 75, kk_ _ 27, kk_ _ 29,
    kk_ _ 69, kk_ _ 51, kk_ _ 133, kk_ _ 63, kk_ _ 15, kk_ _ 17, kk_ _ 69, kk_ _ 45, kk_ _ 7,
    kk_ _ 9, kk_ _ 129, kk_ _ 79, kk_ _ 87, kk_ _ 33, kk_ _ 91, kk_ _ 147, kk_ _ 9, kk_ _ 7,
    kk_ _ 525, kk_ _ 15, kk_ _ 13, kk_ _ 171, kk_ _ 75, kk_ _ 23, kk_ _ 21, kk_ _ 9, kk_ _ 29,
    kk_ _ 27, kk_ _ 3, kk_ _ 49, kk_ _ 51, kk_ _ 39, kk_ _ 5, kk_ _ 147, kk_ _ 99, kk_ _ 11,
    kk_ _ 141, kk_ _ 33, kk_ _ 35, kk_ _ 135, kk_ _ 21, kk_ _ 29, kk_ _ 147, kk_ _ 33, kk_ _ 19,
    kk_ _ 21, kk_ _ 135, kk_ _ 13, kk_ _ 15, kk_ _ 39, kk_ _ 19, kk_ _ 75, kk_ _ 3, kk_ _ 5,
    kk_ _ 165, kk_ _ 9, kk_ _ 71, kk_ _ 177, kk_ _ 63, kk_ _ 49, kk_ _ 93, kk_ _ 15, kk_ _ 13,
    kk_ _ 57, kk_ _ 9, kk_ _ 19, kk_ _ 51, kk_ _ 15, kk_ _ 67, kk_ _ 111, kk_ _ 39, kk_ _ 35,
    kk_ _ 33, kk_ _ 93, kk_ _ 29, kk_ _ 81, kk_ _ 15, kk_ _ 73, kk_ _ 75, kk_ _ 9, kk_ _ 23,
    kk_ _ 51, kk_ _ 15, kk_ _ 17, kk_ _ 399, kk_ _ 33, kk_ _ 5, kk_ _ 63, kk_ _ 27, kk_ _ 1,
    kk_ _ 3, kk_ _ 45, kk_ _ 47, kk_ _ 105, kk_ _ 39, kk_ _ 13, kk_ _ 81, kk_ _ 45, kk_ _ 17,
    kk_ _ 15, kk_ _ 93, kk_ _ 25, kk_ _ 27, kk_ _ 87, kk_ _ 5, kk_ _ 27, kk_ _ 105, kk_ _ 35,
    kk_ _ 33, kk_ _ 99, kk_ _ 7, kk_ _ 9, kk_ _ 123, kk_ _ 13, kk_ _ 45, kk_ _ 63, kk_ _ 5,
    kk_ _ 3, kk_ _ 57, kk_ _ 1, kk_ _ 9, kk_ _ 75, kk_ _ 5, kk_ _ 135, kk_ _ 45, kk_ _ 23,
    kk_ _ 21, kk_ _ 117, kk_ _ 17, kk_ _ 75, kk_ _ 33, kk_ _ 31, kk_ _ 27, kk_ _ 27, kk_ _ 29,
    kk_ _ 21, kk_ _ 45, kk_ _ 43, kk_ _ 333, kk_ _ 39, kk_ _ 53, kk_ _ 9, kk_ _ 147, kk_ _ 47,
    kk_ _ 219, kk_ _ 87, kk_ _ 1, kk_ _ 3, kk_ _ 117, kk_ _ 49, kk_ _ 87, kk_ _ 75, kk_ _ 13,
    kk_ _ 75, kk_ _ 69, kk_ _ 37, kk_ _ 21, kk_ _ 135, kk_ _ 113, kk_ _ 69, kk_ _ 27, kk_ _ 25,
    kk_ _ 33, kk_ _ 87, kk_ _ 79, kk_ _ 57, kk_ _ 15, kk_ _ 37, kk_ _ 45, kk_ _ 111, kk_ _ 7,
    kk_ _ 45, kk_ _ 27, kk_ _ 97, kk_ _ 75, kk_ _ 57, kk_ _ 5, kk_ _ 273, kk_ _ 207, kk_ _ 65,
    kk_ _ 27, kk_ _ 15, kk_ _ 7, kk_ _ 285, kk_ _ 75, kk_ _ 37, kk_ _ 15, kk_ _ 3, kk_ _ 5,
    kk_ _ 45, kk_ _ 33, kk_ _ 5, kk_ _ 3, kk_ _ 93, kk_ _ 41, kk_ _ 33, kk_ _ 15, kk_ _ 13,
    kk_ _ 165, kk_ _ 51, kk_ _ 13, kk_ _ 21, kk_ _ 27, kk_ _ 25, kk_ _ 21, kk_ _ 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C25151 : ∀ n : ℕ, 25151 ≤ n → n ≤ 25650 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 31, kk_ _ 237, kk_ _ 267, kk_ _ 5, kk_ _ 87, kk_ _ 9, kk_ _ 175, kk_ _ 3, kk_ _ 15,
    kk_ _ 1, kk_ _ 75, kk_ _ 63, kk_ _ 7, kk_ _ 51, kk_ _ 9, kk_ _ 55, kk_ _ 63, kk_ _ 3, kk_ _ 41,
    kk_ _ 63, kk_ _ 45, kk_ _ 25, kk_ _ 33, kk_ _ 45, kk_ _ 29, kk_ _ 105, kk_ _ 15, kk_ _ 23,
    kk_ _ 39, kk_ _ 27, kk_ _ 41, kk_ _ 87, kk_ _ 27, kk_ _ 29, kk_ _ 123, kk_ _ 39, kk_ _ 5,
    kk_ _ 213, kk_ _ 9, kk_ _ 77, kk_ _ 69, kk_ _ 87, kk_ _ 7, kk_ _ 9, kk_ _ 3, kk_ _ 5,
    kk_ _ 123, kk_ _ 57, kk_ _ 5, kk_ _ 3, kk_ _ 9, kk_ _ 7, kk_ _ 87, kk_ _ 279, kk_ _ 41,
    kk_ _ 339, kk_ _ 45, kk_ _ 37, kk_ _ 39, kk_ _ 33, kk_ _ 29, kk_ _ 27, kk_ _ 33, kk_ _ 25,
    kk_ _ 27, kk_ _ 21, kk_ _ 23, kk_ _ 57, kk_ _ 51, kk_ _ 53, kk_ _ 165, kk_ _ 177, kk_ _ 43,
    kk_ _ 45, kk_ _ 39, kk_ _ 1, kk_ _ 3, kk_ _ 3, kk_ _ 1, kk_ _ 57, kk_ _ 9, kk_ _ 7, kk_ _ 147,
    kk_ _ 129, kk_ _ 19, kk_ _ 21, kk_ _ 15, kk_ _ 17, kk_ _ 21, kk_ _ 9, kk_ _ 11, kk_ _ 33,
    kk_ _ 75, kk_ _ 29, kk_ _ 33, kk_ _ 81, kk_ _ 5, kk_ _ 3, kk_ _ 9, kk_ _ 7, kk_ _ 105,
    kk_ _ 93, kk_ _ 17, kk_ _ 9, kk_ _ 51, kk_ _ 5, kk_ _ 237, kk_ _ 45, kk_ _ 215, kk_ _ 3,
    kk_ _ 51, kk_ _ 17, kk_ _ 33, kk_ _ 69, kk_ _ 31, kk_ _ 9, kk_ _ 27, kk_ _ 37, kk_ _ 21,
    kk_ _ 33, kk_ _ 19, kk_ _ 45, kk_ _ 57, kk_ _ 25, kk_ _ 9, kk_ _ 45, kk_ _ 65, kk_ _ 33,
    kk_ _ 171, kk_ _ 1, kk_ _ 45, kk_ _ 57, kk_ _ 7, kk_ _ 45, kk_ _ 117, kk_ _ 31, kk_ _ 15,
    kk_ _ 183, kk_ _ 19, kk_ _ 39, kk_ _ 21, kk_ _ 23, kk_ _ 27, kk_ _ 15, kk_ _ 17, kk_ _ 99,
    kk_ _ 135, kk_ _ 7, kk_ _ 9, kk_ _ 3, kk_ _ 5, kk_ _ 15, kk_ _ 147, kk_ _ 5, kk_ _ 3, kk_ _ 9,
    kk_ _ 7, kk_ _ 3, kk_ _ 111, kk_ _ 1, kk_ _ 105, kk_ _ 63, kk_ _ 65, kk_ _ 105, kk_ _ 57,
    kk_ _ 59, kk_ _ 93, kk_ _ 75, kk_ _ 35, kk_ _ 33, kk_ _ 45, kk_ _ 47, kk_ _ 27, kk_ _ 141,
    kk_ _ 37, kk_ _ 39, kk_ _ 33, kk_ _ 35, kk_ _ 69, kk_ _ 99, kk_ _ 49, kk_ _ 75, kk_ _ 45,
    kk_ _ 61, kk_ _ 57, kk_ _ 99, kk_ _ 53, kk_ _ 57, kk_ _ 75, kk_ _ 7, kk_ _ 9, kk_ _ 87,
    kk_ _ 65, kk_ _ 129, kk_ _ 69, kk_ _ 19, kk_ _ 135, kk_ _ 75, kk_ _ 85, kk_ _ 27, kk_ _ 81,
    kk_ _ 85, kk_ _ 33, kk_ _ 21, kk_ _ 19, kk_ _ 21, kk_ _ 93, kk_ _ 43, kk_ _ 99, kk_ _ 9,
    kk_ _ 11, kk_ _ 105, kk_ _ 165, kk_ _ 1, kk_ _ 3, kk_ _ 21, kk_ _ 5, kk_ _ 3, kk_ _ 51,
    kk_ _ 11, kk_ _ 9, kk_ _ 15, kk_ _ 7, kk_ _ 75, kk_ _ 21, kk_ _ 1, kk_ _ 63, kk_ _ 3, kk_ _ 25,
    kk_ _ 33, kk_ _ 9, kk_ _ 25, kk_ _ 27, kk_ _ 15, kk_ _ 19, kk_ _ 21, kk_ _ 15, kk_ _ 17,
    kk_ _ 39, kk_ _ 9, kk_ _ 11, kk_ _ 33, kk_ _ 3, kk_ _ 5, kk_ _ 39, kk_ _ 105, kk_ _ 23,
    kk_ _ 57, kk_ _ 9, kk_ _ 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C25651 : ∀ n : ℕ, 25651 ≤ n → n ≤ 26150 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 51, kk_ _ 93, kk_ _ 17, kk_ _ 15, kk_ _ 57, kk_ _ 5, kk_ _ 225, kk_ _ 27, kk_ _ 11,
    kk_ _ 3, kk_ _ 69, kk_ _ 73, kk_ _ 3, kk_ _ 39, kk_ _ 13, kk_ _ 81, kk_ _ 63, kk_ _ 7,
    kk_ _ 15, kk_ _ 51, kk_ _ 25, kk_ _ 105, kk_ _ 63, kk_ _ 5, kk_ _ 33, kk_ _ 45, kk_ _ 37,
    kk_ _ 27, kk_ _ 51, kk_ _ 7, kk_ _ 129, kk_ _ 57, kk_ _ 43, kk_ _ 15, kk_ _ 27, kk_ _ 19,
    kk_ _ 123, kk_ _ 33, kk_ _ 35, kk_ _ 63, kk_ _ 15, kk_ _ 67, kk_ _ 57, kk_ _ 21, kk_ _ 7,
    kk_ _ 99, kk_ _ 3, kk_ _ 13, kk_ _ 15, kk_ _ 9, kk_ _ 11, kk_ _ 87, kk_ _ 15, kk_ _ 41,
    kk_ _ 81, kk_ _ 105, kk_ _ 85, kk_ _ 33, kk_ _ 51, kk_ _ 23, kk_ _ 69, kk_ _ 27, kk_ _ 17,
    kk_ _ 15, kk_ _ 21, kk_ _ 11, kk_ _ 105, kk_ _ 15, kk_ _ 85, kk_ _ 57, kk_ _ 75, kk_ _ 47,
    kk_ _ 3, kk_ _ 51, kk_ _ 1, kk_ _ 39, kk_ _ 45, kk_ _ 13, kk_ _ 105, kk_ _ 9, kk_ _ 119,
    kk_ _ 357, kk_ _ 57, kk_ _ 55, kk_ _ 21, kk_ _ 51, kk_ _ 23, kk_ _ 63, kk_ _ 111, kk_ _ 11,
    kk_ _ 99, kk_ _ 15, kk_ _ 37, kk_ _ 75, kk_ _ 93, kk_ _ 71, kk_ _ 3, kk_ _ 27, kk_ _ 1,
    kk_ _ 147, kk_ _ 51, kk_ _ 13, kk_ _ 57, kk_ _ 9, kk_ _ 13, kk_ _ 69, kk_ _ 105, kk_ _ 47,
    kk_ _ 21, kk_ _ 3, kk_ _ 31, kk_ _ 297, kk_ _ 27, kk_ _ 11, kk_ _ 33, kk_ _ 135, kk_ _ 35,
    kk_ _ 45, kk_ _ 15, kk_ _ 23, kk_ _ 51, kk_ _ 45, kk_ _ 7, kk_ _ 99, kk_ _ 33, kk_ _ 29,
    kk_ _ 15, kk_ _ 33, kk_ _ 5, kk_ _ 21, kk_ _ 39, kk_ _ 25, kk_ _ 3, kk_ _ 15, kk_ _ 31,
    kk_ _ 9, kk_ _ 57, kk_ _ 7, kk_ _ 15, kk_ _ 111, kk_ _ 1, kk_ _ 87, kk_ _ 3, kk_ _ 5,
    kk_ _ 237, kk_ _ 9, kk_ _ 25, kk_ _ 57, kk_ _ 81, kk_ _ 19, kk_ _ 159, kk_ _ 15, kk_ _ 13,
    kk_ _ 39, kk_ _ 9, kk_ _ 19, kk_ _ 33, kk_ _ 15, kk_ _ 29, kk_ _ 27, kk_ _ 69, kk_ _ 23,
    kk_ _ 45, kk_ _ 39, kk_ _ 37, kk_ _ 39, kk_ _ 15, kk_ _ 17, kk_ _ 189, kk_ _ 9, kk_ _ 11,
    kk_ _ 105, kk_ _ 45, kk_ _ 1, kk_ _ 3, kk_ _ 51, kk_ _ 115, kk_ _ 93, kk_ _ 9, kk_ _ 7,
    kk_ _ 9, kk_ _ 15, kk_ _ 13, kk_ _ 171, kk_ _ 21, kk_ _ 19, kk_ _ 225, kk_ _ 27, kk_ _ 25,
    kk_ _ 111, kk_ _ 51, kk_ _ 65, kk_ _ 105, kk_ _ 69, kk_ _ 43, kk_ _ 99, kk_ _ 63, kk_ _ 65,
    kk_ _ 51, kk_ _ 33, kk_ _ 31, kk_ _ 57, kk_ _ 27, kk_ _ 41, kk_ _ 39, kk_ _ 21, kk_ _ 35,
    kk_ _ 45, kk_ _ 15, kk_ _ 29, kk_ _ 69, kk_ _ 33, kk_ _ 23, kk_ _ 75, kk_ _ 27, kk_ _ 29,
    kk_ _ 87, kk_ _ 33, kk_ _ 89, kk_ _ 87, kk_ _ 111, kk_ _ 77, kk_ _ 75, kk_ _ 15, kk_ _ 71,
    kk_ _ 81, kk_ _ 105, kk_ _ 7, kk_ _ 189, kk_ _ 3, kk_ _ 1, kk_ _ 183, kk_ _ 3, kk_ _ 35,
    kk_ _ 21, kk_ _ 39, kk_ _ 17, kk_ _ 15, kk_ _ 75, kk_ _ 11, kk_ _ 21, kk_ _ 27, kk_ _ 17,
    kk_ _ 39, kk_ _ 21, kk_ _ 29, kk_ _ 33, kk_ _ 63, kk_ _ 29, kk_ _ 39]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C26151 : ∀ n : ℕ, 26151 ≤ n → n ≤ 26650 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 99, kk_ _ 35, kk_ _ 15, kk_ _ 45, kk_ _ 49, kk_ _ 9, kk_ _ 45, kk_ _ 5, kk_ _ 15,
    kk_ _ 57, kk_ _ 11, kk_ _ 3, kk_ _ 195, kk_ _ 25, kk_ _ 3, kk_ _ 21, kk_ _ 43, kk_ _ 3,
    kk_ _ 75, kk_ _ 13, kk_ _ 195, kk_ _ 33, kk_ _ 7, kk_ _ 99, kk_ _ 93, kk_ _ 25, kk_ _ 33,
    kk_ _ 3, kk_ _ 19, kk_ _ 27, kk_ _ 51, kk_ _ 37, kk_ _ 33, kk_ _ 9, kk_ _ 17, kk_ _ 39,
    kk_ _ 183, kk_ _ 23, kk_ _ 39, kk_ _ 21, kk_ _ 5, kk_ _ 63, kk_ _ 27, kk_ _ 11, kk_ _ 57,
    kk_ _ 129, kk_ _ 7, kk_ _ 63, kk_ _ 45, kk_ _ 1, kk_ _ 15, kk_ _ 93, kk_ _ 5, kk_ _ 9,
    kk_ _ 33, kk_ _ 1, kk_ _ 3, kk_ _ 105, kk_ _ 41, kk_ _ 87, kk_ _ 21, kk_ _ 23, kk_ _ 123,
    kk_ _ 15, kk_ _ 13, kk_ _ 15, kk_ _ 33, kk_ _ 23, kk_ _ 21, kk_ _ 27, kk_ _ 25, kk_ _ 27,
    kk_ _ 135, kk_ _ 49, kk_ _ 39, kk_ _ 195, kk_ _ 43, kk_ _ 117, kk_ _ 99, kk_ _ 47, kk_ _ 45,
    kk_ _ 333, kk_ _ 23, kk_ _ 21, kk_ _ 27, kk_ _ 25, kk_ _ 15, kk_ _ 123, kk_ _ 11, kk_ _ 9,
    kk_ _ 15, kk_ _ 13, kk_ _ 87, kk_ _ 111, kk_ _ 31, kk_ _ 45, kk_ _ 27, kk_ _ 25, kk_ _ 9,
    kk_ _ 57, kk_ _ 5, kk_ _ 33, kk_ _ 93, kk_ _ 41, kk_ _ 39, kk_ _ 45, kk_ _ 7, kk_ _ 27,
    kk_ _ 315, kk_ _ 23, kk_ _ 15, kk_ _ 57, kk_ _ 55, kk_ _ 21, kk_ _ 117, kk_ _ 11, kk_ _ 75,
    kk_ _ 93, kk_ _ 49, kk_ _ 3, kk_ _ 45, kk_ _ 23, kk_ _ 3, kk_ _ 51, kk_ _ 7, kk_ _ 15,
    kk_ _ 33, kk_ _ 155, kk_ _ 9, kk_ _ 39, kk_ _ 5, kk_ _ 75, kk_ _ 123, kk_ _ 19, kk_ _ 3,
    kk_ _ 15, kk_ _ 7, kk_ _ 33, kk_ _ 21, kk_ _ 7, kk_ _ 165, kk_ _ 3, kk_ _ 13, kk_ _ 21,
    kk_ _ 9, kk_ _ 55, kk_ _ 45, kk_ _ 195, kk_ _ 11, kk_ _ 51, kk_ _ 45, kk_ _ 5, kk_ _ 33,
    kk_ _ 21, kk_ _ 29, kk_ _ 39, kk_ _ 15, kk_ _ 35, kk_ _ 45, kk_ _ 177, kk_ _ 41, kk_ _ 15,
    kk_ _ 225, kk_ _ 19, kk_ _ 21, kk_ _ 75, kk_ _ 5, kk_ _ 27, kk_ _ 9, kk_ _ 11, kk_ _ 69,
    kk_ _ 45, kk_ _ 17, kk_ _ 75, kk_ _ 183, kk_ _ 71, kk_ _ 87, kk_ _ 135, kk_ _ 49, kk_ _ 51,
    kk_ _ 219, kk_ _ 25, kk_ _ 57, kk_ _ 21, kk_ _ 19, kk_ _ 105, kk_ _ 117, kk_ _ 13, kk_ _ 69,
    kk_ _ 183, kk_ _ 95, kk_ _ 135, kk_ _ 105, kk_ _ 59, kk_ _ 51, kk_ _ 105, kk_ _ 47, kk_ _ 45,
    kk_ _ 9, kk_ _ 11, kk_ _ 39, kk_ _ 147, kk_ _ 17, kk_ _ 69, kk_ _ 81, kk_ _ 65, kk_ _ 63,
    kk_ _ 117, kk_ _ 29, kk_ _ 57, kk_ _ 75, kk_ _ 17, kk_ _ 15, kk_ _ 261, kk_ _ 67, kk_ _ 9,
    kk_ _ 147, kk_ _ 47, kk_ _ 99, kk_ _ 51, kk_ _ 35, kk_ _ 3, kk_ _ 117, kk_ _ 85, kk_ _ 27,
    kk_ _ 45, kk_ _ 43, kk_ _ 93, kk_ _ 129, kk_ _ 37, kk_ _ 15, kk_ _ 117, kk_ _ 25, kk_ _ 105,
    kk_ _ 63, kk_ _ 25, kk_ _ 63, kk_ _ 87, kk_ _ 55, kk_ _ 3, kk_ _ 201, kk_ _ 7, kk_ _ 45,
    kk_ _ 99, kk_ _ 7, kk_ _ 45, kk_ _ 3, kk_ _ 55, kk_ _ 21, kk_ _ 171]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C26651 : ∀ n : ℕ, 26651 ≤ n → n ≤ 27150 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 61, kk_ _ 27, kk_ _ 177, kk_ _ 11, kk_ _ 27, kk_ _ 21, kk_ _ 17, kk_ _ 33,
    kk_ _ 171, kk_ _ 23, kk_ _ 39, kk_ _ 27, kk_ _ 7, kk_ _ 9, kk_ _ 33, kk_ _ 1, kk_ _ 3,
    kk_ _ 45, kk_ _ 5, kk_ _ 3, kk_ _ 9, kk_ _ 7, kk_ _ 3, kk_ _ 15, kk_ _ 1, kk_ _ 9, kk_ _ 255,
    kk_ _ 5, kk_ _ 9, kk_ _ 27, kk_ _ 1, kk_ _ 3, kk_ _ 15, kk_ _ 5, kk_ _ 3, kk_ _ 9, kk_ _ 7,
    kk_ _ 3, kk_ _ 231, kk_ _ 1, kk_ _ 45, kk_ _ 3, kk_ _ 23, kk_ _ 21, kk_ _ 93, kk_ _ 41,
    kk_ _ 15, kk_ _ 207, kk_ _ 11, kk_ _ 27, kk_ _ 69, kk_ _ 23, kk_ _ 27, kk_ _ 75, kk_ _ 23,
    kk_ _ 39, kk_ _ 117, kk_ _ 35, kk_ _ 9, kk_ _ 69, kk_ _ 41, kk_ _ 75, kk_ _ 45, kk_ _ 55,
    kk_ _ 3, kk_ _ 51, kk_ _ 55, kk_ _ 27, kk_ _ 51, kk_ _ 31, kk_ _ 9, kk_ _ 153, kk_ _ 37,
    kk_ _ 15, kk_ _ 63, kk_ _ 19, kk_ _ 45, kk_ _ 75, kk_ _ 25, kk_ _ 51, kk_ _ 81, kk_ _ 77,
    kk_ _ 33, kk_ _ 135, kk_ _ 19, kk_ _ 39, kk_ _ 123, kk_ _ 13, kk_ _ 51, kk_ _ 9, kk_ _ 31,
    kk_ _ 57, kk_ _ 3, kk_ _ 25, kk_ _ 39, kk_ _ 21, kk_ _ 5, kk_ _ 33, kk_ _ 15, kk_ _ 11,
    kk_ _ 39, kk_ _ 207, kk_ _ 7, kk_ _ 45, kk_ _ 21, kk_ _ 1, kk_ _ 15, kk_ _ 27, kk_ _ 35,
    kk_ _ 9, kk_ _ 9, kk_ _ 53, kk_ _ 15, kk_ _ 15, kk_ _ 1, kk_ _ 21, kk_ _ 63, kk_ _ 5, kk_ _ 39,
    kk_ _ 57, kk_ _ 1, kk_ _ 33, kk_ _ 57, kk_ _ 5, kk_ _ 21, kk_ _ 165, kk_ _ 23, kk_ _ 15,
    kk_ _ 45, kk_ _ 17, kk_ _ 9, kk_ _ 33, kk_ _ 35, kk_ _ 69, kk_ _ 27, kk_ _ 29, kk_ _ 3,
    kk_ _ 33, kk_ _ 25, kk_ _ 51, kk_ _ 99, kk_ _ 13, kk_ _ 15, kk_ _ 105, kk_ _ 13, kk_ _ 39,
    kk_ _ 123, kk_ _ 65, kk_ _ 45, kk_ _ 3, kk_ _ 1, kk_ _ 27, kk_ _ 3, kk_ _ 109, kk_ _ 33,
    kk_ _ 69, kk_ _ 17, kk_ _ 15, kk_ _ 75, kk_ _ 11, kk_ _ 21, kk_ _ 93, kk_ _ 17, kk_ _ 99,
    kk_ _ 87, kk_ _ 29, kk_ _ 3, kk_ _ 105, kk_ _ 29, kk_ _ 3, kk_ _ 39, kk_ _ 67, kk_ _ 15,
    kk_ _ 45, kk_ _ 73, kk_ _ 9, kk_ _ 57, kk_ _ 25, kk_ _ 231, kk_ _ 51, kk_ _ 19, kk_ _ 3,
    kk_ _ 57, kk_ _ 25, kk_ _ 39, kk_ _ 69, kk_ _ 7, kk_ _ 33, kk_ _ 75, kk_ _ 13, kk_ _ 45,
    kk_ _ 75, kk_ _ 25, kk_ _ 21, kk_ _ 87, kk_ _ 25, kk_ _ 33, kk_ _ 15, kk_ _ 55, kk_ _ 57,
    kk_ _ 9, kk_ _ 23, kk_ _ 135, kk_ _ 15, kk_ _ 1, kk_ _ 45, kk_ _ 3, kk_ _ 7, kk_ _ 9, kk_ _ 3,
    kk_ _ 5, kk_ _ 123, kk_ _ 15, kk_ _ 119, kk_ _ 63, kk_ _ 9, kk_ _ 7, kk_ _ 93, kk_ _ 15,
    kk_ _ 13, kk_ _ 15, kk_ _ 33, kk_ _ 115, kk_ _ 81, kk_ _ 9, kk_ _ 25, kk_ _ 87, kk_ _ 3,
    kk_ _ 1, kk_ _ 33, kk_ _ 159, kk_ _ 83, kk_ _ 123, kk_ _ 9, kk_ _ 59, kk_ _ 309, kk_ _ 243,
    kk_ _ 17, kk_ _ 51, kk_ _ 237, kk_ _ 59, kk_ _ 57, kk_ _ 75, kk_ _ 121, kk_ _ 159, kk_ _ 69,
    kk_ _ 35, kk_ _ 135, kk_ _ 105, kk_ _ 41]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C27151 : ∀ n : ℕ, 27151 ≤ n → n ≤ 27650 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 45, kk_ _ 87, kk_ _ 83, kk_ _ 81, kk_ _ 51, kk_ _ 35, kk_ _ 243, kk_ _ 75,
    kk_ _ 91, kk_ _ 27, kk_ _ 69, kk_ _ 65, kk_ _ 255, kk_ _ 75, kk_ _ 73, kk_ _ 255, kk_ _ 57,
    kk_ _ 95, kk_ _ 9, kk_ _ 63, kk_ _ 49, kk_ _ 3, kk_ _ 87, kk_ _ 55, kk_ _ 207, kk_ _ 75,
    kk_ _ 7, kk_ _ 225, kk_ _ 249, kk_ _ 31, kk_ _ 69, kk_ _ 123, kk_ _ 25, kk_ _ 21, kk_ _ 117,
    kk_ _ 31, kk_ _ 207, kk_ _ 15, kk_ _ 31, kk_ _ 51, kk_ _ 21, kk_ _ 37, kk_ _ 45, kk_ _ 129,
    kk_ _ 1, kk_ _ 165, kk_ _ 33, kk_ _ 7, kk_ _ 51, kk_ _ 9, kk_ _ 109, kk_ _ 75, kk_ _ 3,
    kk_ _ 19, kk_ _ 21, kk_ _ 9, kk_ _ 73, kk_ _ 273, kk_ _ 9, kk_ _ 11, kk_ _ 165, kk_ _ 3,
    kk_ _ 5, kk_ _ 171, kk_ _ 3, kk_ _ 1, kk_ _ 45, kk_ _ 75, kk_ _ 11, kk_ _ 9, kk_ _ 165,
    kk_ _ 35, kk_ _ 153, kk_ _ 39, kk_ _ 29, kk_ _ 105, kk_ _ 33, kk_ _ 23, kk_ _ 129, kk_ _ 27,
    kk_ _ 115, kk_ _ 15, kk_ _ 45, kk_ _ 19, kk_ _ 129, kk_ _ 39, kk_ _ 43, kk_ _ 183, kk_ _ 69,
    kk_ _ 31, kk_ _ 315, kk_ _ 63, kk_ _ 95, kk_ _ 99, kk_ _ 57, kk_ _ 65, kk_ _ 63, kk_ _ 63,
    kk_ _ 19, kk_ _ 159, kk_ _ 15, kk_ _ 55, kk_ _ 75, kk_ _ 99, kk_ _ 77, kk_ _ 165, kk_ _ 3,
    kk_ _ 83, kk_ _ 39, kk_ _ 87, kk_ _ 35, kk_ _ 75, kk_ _ 105, kk_ _ 49, kk_ _ 51, kk_ _ 15,
    kk_ _ 23, kk_ _ 195, kk_ _ 21, kk_ _ 91, kk_ _ 375, kk_ _ 33, kk_ _ 35, kk_ _ 219, kk_ _ 129,
    kk_ _ 5, kk_ _ 75, kk_ _ 123, kk_ _ 1, kk_ _ 129, kk_ _ 15, kk_ _ 17, kk_ _ 135, kk_ _ 9,
    kk_ _ 11, kk_ _ 15, kk_ _ 57, kk_ _ 155, kk_ _ 21, kk_ _ 153, kk_ _ 5, kk_ _ 3, kk_ _ 195,
    kk_ _ 11, kk_ _ 9, kk_ _ 15, kk_ _ 13, kk_ _ 165, kk_ _ 39, kk_ _ 89, kk_ _ 375, kk_ _ 27,
    kk_ _ 25, kk_ _ 21, kk_ _ 123, kk_ _ 25, kk_ _ 15, kk_ _ 207, kk_ _ 11, kk_ _ 39, kk_ _ 15,
    kk_ _ 65, kk_ _ 177, kk_ _ 51, kk_ _ 1, kk_ _ 45, kk_ _ 3, kk_ _ 55, kk_ _ 39, kk_ _ 93,
    kk_ _ 35, kk_ _ 15, kk_ _ 87, kk_ _ 11, kk_ _ 51, kk_ _ 231, kk_ _ 23, kk_ _ 75, kk_ _ 21,
    kk_ _ 29, kk_ _ 105, kk_ _ 27, kk_ _ 35, kk_ _ 9, kk_ _ 63, kk_ _ 95, kk_ _ 15, kk_ _ 165,
    kk_ _ 1, kk_ _ 21, kk_ _ 51, kk_ _ 5, kk_ _ 207, kk_ _ 201, kk_ _ 1, kk_ _ 105, kk_ _ 87,
    kk_ _ 5, kk_ _ 69, kk_ _ 123, kk_ _ 65, kk_ _ 27, kk_ _ 27, kk_ _ 131, kk_ _ 21, kk_ _ 21,
    kk_ _ 83, kk_ _ 15, kk_ _ 171, kk_ _ 41, kk_ _ 45, kk_ _ 117, kk_ _ 35, kk_ _ 39, kk_ _ 51,
    kk_ _ 1, kk_ _ 33, kk_ _ 45, kk_ _ 59, kk_ _ 63, kk_ _ 105, kk_ _ 53, kk_ _ 15, kk_ _ 141,
    kk_ _ 17, kk_ _ 51, kk_ _ 147, kk_ _ 25, kk_ _ 81, kk_ _ 81, kk_ _ 61, kk_ _ 3, kk_ _ 75,
    kk_ _ 35, kk_ _ 69, kk_ _ 141, kk_ _ 7, kk_ _ 75, kk_ _ 45, kk_ _ 103, kk_ _ 15, kk_ _ 105,
    kk_ _ 53, kk_ _ 99, kk_ _ 57, kk_ _ 11, kk_ _ 93, kk_ _ 105, kk_ _ 119, kk_ _ 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C27651 : ∀ n : ℕ, 27651 ≤ n → n ≤ 28150 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 21, kk_ _ 37, kk_ _ 45, kk_ _ 75, kk_ _ 13, kk_ _ 81, kk_ _ 33, kk_ _ 35, kk_ _ 21,
    kk_ _ 129, kk_ _ 19, kk_ _ 27, kk_ _ 147, kk_ _ 61, kk_ _ 63, kk_ _ 9, kk_ _ 53, kk_ _ 105,
    kk_ _ 105, kk_ _ 1, kk_ _ 45, kk_ _ 3, kk_ _ 5, kk_ _ 45, kk_ _ 117, kk_ _ 49, kk_ _ 87,
    kk_ _ 33, kk_ _ 35, kk_ _ 57, kk_ _ 21, kk_ _ 23, kk_ _ 27, kk_ _ 21, kk_ _ 19, kk_ _ 21,
    kk_ _ 27, kk_ _ 25, kk_ _ 39, kk_ _ 33, kk_ _ 31, kk_ _ 33, kk_ _ 3, kk_ _ 1, kk_ _ 3, kk_ _ 9,
    kk_ _ 5, kk_ _ 3, kk_ _ 15, kk_ _ 1, kk_ _ 15, kk_ _ 63, kk_ _ 7, kk_ _ 9, kk_ _ 63, kk_ _ 11,
    kk_ _ 15, kk_ _ 27, kk_ _ 5, kk_ _ 3, kk_ _ 21, kk_ _ 25, kk_ _ 3, kk_ _ 15, kk_ _ 13, kk_ _ 9,
    kk_ _ 33, kk_ _ 7, kk_ _ 15, kk_ _ 27, kk_ _ 1, kk_ _ 15, kk_ _ 3, kk_ _ 5, kk_ _ 9, kk_ _ 321,
    kk_ _ 5, kk_ _ 3, kk_ _ 9, kk_ _ 7, kk_ _ 39, kk_ _ 183, kk_ _ 7, kk_ _ 9, kk_ _ 3, kk_ _ 5,
    kk_ _ 123, kk_ _ 75, kk_ _ 19, kk_ _ 21, kk_ _ 15, kk_ _ 17, kk_ _ 57, kk_ _ 45, kk_ _ 61,
    kk_ _ 51, kk_ _ 153, kk_ _ 37, kk_ _ 45, kk_ _ 33, kk_ _ 49, kk_ _ 63, kk_ _ 63, kk_ _ 35,
    kk_ _ 33, kk_ _ 39, kk_ _ 37, kk_ _ 75, kk_ _ 51, kk_ _ 23, kk_ _ 21, kk_ _ 27, kk_ _ 25,
    kk_ _ 69, kk_ _ 63, kk_ _ 35, kk_ _ 33, kk_ _ 195, kk_ _ 5, kk_ _ 63, kk_ _ 9, kk_ _ 47,
    kk_ _ 45, kk_ _ 99, kk_ _ 17, kk_ _ 51, kk_ _ 57, kk_ _ 13, kk_ _ 255, kk_ _ 9, kk_ _ 29,
    kk_ _ 87, kk_ _ 153, kk_ _ 1, kk_ _ 27, kk_ _ 21, kk_ _ 23, kk_ _ 75, kk_ _ 129, kk_ _ 11,
    kk_ _ 15, kk_ _ 33, kk_ _ 17, kk_ _ 45, kk_ _ 21, kk_ _ 1, kk_ _ 3, kk_ _ 123, kk_ _ 5,
    kk_ _ 3, kk_ _ 9, kk_ _ 7, kk_ _ 63, kk_ _ 39, kk_ _ 7, kk_ _ 21, kk_ _ 3, kk_ _ 65, kk_ _ 15,
    kk_ _ 27, kk_ _ 11, kk_ _ 27, kk_ _ 75, kk_ _ 131, kk_ _ 39, kk_ _ 15, kk_ _ 17, kk_ _ 33,
    kk_ _ 69, kk_ _ 7, kk_ _ 9, kk_ _ 33, kk_ _ 35, kk_ _ 231, kk_ _ 57, kk_ _ 49, kk_ _ 177,
    kk_ _ 45, kk_ _ 11, kk_ _ 9, kk_ _ 15, kk_ _ 13, kk_ _ 15, kk_ _ 51, kk_ _ 37, kk_ _ 75,
    kk_ _ 27, kk_ _ 25, kk_ _ 81, kk_ _ 69, kk_ _ 49, kk_ _ 117, kk_ _ 75, kk_ _ 19, kk_ _ 57,
    kk_ _ 15, kk_ _ 13, kk_ _ 63, kk_ _ 21, kk_ _ 19, kk_ _ 99, kk_ _ 3, kk_ _ 25, kk_ _ 39,
    kk_ _ 9, kk_ _ 35, kk_ _ 33, kk_ _ 15, kk_ _ 41, kk_ _ 39, kk_ _ 15, kk_ _ 23, kk_ _ 75,
    kk_ _ 9, kk_ _ 29, kk_ _ 81, kk_ _ 3, kk_ _ 125, kk_ _ 141, kk_ _ 9, kk_ _ 5, kk_ _ 315,
    kk_ _ 15, kk_ _ 1, kk_ _ 81, kk_ _ 21, kk_ _ 5, kk_ _ 75, kk_ _ 111, kk_ _ 1, kk_ _ 165,
    kk_ _ 87, kk_ _ 7, kk_ _ 165, kk_ _ 63, kk_ _ 41, kk_ _ 27, kk_ _ 57, kk_ _ 101, kk_ _ 21,
    kk_ _ 51, kk_ _ 47, kk_ _ 27, kk_ _ 81, kk_ _ 41, kk_ _ 141, kk_ _ 57, kk_ _ 35, kk_ _ 129,
    kk_ _ 51]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C28151 : ∀ n : ℕ, 28151 ≤ n → n ≤ 28650 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 29, kk_ _ 57, kk_ _ 45, kk_ _ 61, kk_ _ 51, kk_ _ 39, kk_ _ 55, kk_ _ 15,
    kk_ _ 111, kk_ _ 59, kk_ _ 9, kk_ _ 105, kk_ _ 25, kk_ _ 225, kk_ _ 99, kk_ _ 1, kk_ _ 165,
    kk_ _ 225, kk_ _ 89, kk_ _ 39, kk_ _ 9, kk_ _ 83, kk_ _ 15, kk_ _ 99, kk_ _ 19, kk_ _ 105,
    kk_ _ 93, kk_ _ 5, kk_ _ 99, kk_ _ 9, kk_ _ 181, kk_ _ 63, kk_ _ 93, kk_ _ 131, kk_ _ 9,
    kk_ _ 165, kk_ _ 5, kk_ _ 63, kk_ _ 159, kk_ _ 47, kk_ _ 51, kk_ _ 153, kk_ _ 53, kk_ _ 255,
    kk_ _ 39, kk_ _ 41, kk_ _ 33, kk_ _ 63, kk_ _ 29, kk_ _ 39, kk_ _ 141, kk_ _ 25, kk_ _ 27,
    kk_ _ 39, kk_ _ 49, kk_ _ 231, kk_ _ 45, kk_ _ 83, kk_ _ 39, kk_ _ 159, kk_ _ 121, kk_ _ 45,
    kk_ _ 75, kk_ _ 1, kk_ _ 3, kk_ _ 195, kk_ _ 5, kk_ _ 3, kk_ _ 9, kk_ _ 7, kk_ _ 15, kk_ _ 15,
    kk_ _ 13, kk_ _ 9, kk_ _ 177, kk_ _ 5, kk_ _ 15, kk_ _ 87, kk_ _ 1, kk_ _ 99, kk_ _ 201,
    kk_ _ 5, kk_ _ 33, kk_ _ 195, kk_ _ 31, kk_ _ 111, kk_ _ 27, kk_ _ 107, kk_ _ 21, kk_ _ 21,
    kk_ _ 55, kk_ _ 15, kk_ _ 57, kk_ _ 49, kk_ _ 63, kk_ _ 45, kk_ _ 65, kk_ _ 57, kk_ _ 39,
    kk_ _ 1, kk_ _ 141, kk_ _ 57, kk_ _ 37, kk_ _ 51, kk_ _ 51, kk_ _ 85, kk_ _ 45, kk_ _ 147,
    kk_ _ 19, kk_ _ 63, kk_ _ 21, kk_ _ 55, kk_ _ 27, kk_ _ 69, kk_ _ 29, kk_ _ 435, kk_ _ 165,
    kk_ _ 77, kk_ _ 105, kk_ _ 3, kk_ _ 41, kk_ _ 45, kk_ _ 117, kk_ _ 5, kk_ _ 93, kk_ _ 9,
    kk_ _ 95, kk_ _ 3, kk_ _ 21, kk_ _ 1, kk_ _ 105, kk_ _ 63, kk_ _ 13, kk_ _ 15, kk_ _ 9,
    kk_ _ 11, kk_ _ 15, kk_ _ 147, kk_ _ 19, kk_ _ 111, kk_ _ 45, kk_ _ 5, kk_ _ 3, kk_ _ 9,
    kk_ _ 7, kk_ _ 165, kk_ _ 33, kk_ _ 17, kk_ _ 15, kk_ _ 63, kk_ _ 41, kk_ _ 45, kk_ _ 147,
    kk_ _ 19, kk_ _ 57, kk_ _ 15, kk_ _ 35, kk_ _ 27, kk_ _ 81, kk_ _ 7, kk_ _ 69, kk_ _ 63,
    kk_ _ 37, kk_ _ 15, kk_ _ 33, kk_ _ 35, kk_ _ 75, kk_ _ 93, kk_ _ 11, kk_ _ 27, kk_ _ 45,
    kk_ _ 47, kk_ _ 3, kk_ _ 51, kk_ _ 37, kk_ _ 39, kk_ _ 75, kk_ _ 7, kk_ _ 9, kk_ _ 63,
    kk_ _ 35, kk_ _ 105, kk_ _ 87, kk_ _ 19, kk_ _ 21, kk_ _ 75, kk_ _ 25, kk_ _ 33, kk_ _ 51,
    kk_ _ 17, kk_ _ 15, kk_ _ 57, kk_ _ 23, kk_ _ 21, kk_ _ 63, kk_ _ 5, kk_ _ 3, kk_ _ 33,
    kk_ _ 1, kk_ _ 9, kk_ _ 39, kk_ _ 5, kk_ _ 15, kk_ _ 21, kk_ _ 11, kk_ _ 45, kk_ _ 15, kk_ _ 7,
    kk_ _ 51, kk_ _ 21, kk_ _ 1, kk_ _ 33, kk_ _ 3, kk_ _ 19, kk_ _ 39, kk_ _ 9, kk_ _ 13,
    kk_ _ 45, kk_ _ 9, kk_ _ 17, kk_ _ 51, kk_ _ 3, kk_ _ 23, kk_ _ 51, kk_ _ 3, kk_ _ 5, kk_ _ 45,
    kk_ _ 15, kk_ _ 11, kk_ _ 39, kk_ _ 9, kk_ _ 7, kk_ _ 45, kk_ _ 39, kk_ _ 1, kk_ _ 75, kk_ _ 3,
    kk_ _ 5, kk_ _ 21, kk_ _ 27, kk_ _ 11, kk_ _ 15, kk_ _ 33, kk_ _ 11, kk_ _ 9, kk_ _ 15,
    kk_ _ 13, kk_ _ 3, kk_ _ 21, kk_ _ 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C28651 : ∀ n : ℕ, 28651 ≤ n → n ≤ 29150 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 9, kk_ _ 33, kk_ _ 7, kk_ _ 39, kk_ _ 3, kk_ _ 1, kk_ _ 33, kk_ _ 3, kk_ _ 19,
    kk_ _ 27, kk_ _ 15, kk_ _ 13, kk_ _ 27, kk_ _ 9, kk_ _ 17, kk_ _ 21, kk_ _ 27, kk_ _ 17,
    kk_ _ 129, kk_ _ 21, kk_ _ 5, kk_ _ 123, kk_ _ 27, kk_ _ 55, kk_ _ 3, kk_ _ 105, kk_ _ 7,
    kk_ _ 45, kk_ _ 21, kk_ _ 13, kk_ _ 81, kk_ _ 45, kk_ _ 13, kk_ _ 75, kk_ _ 9, kk_ _ 91,
    kk_ _ 27, kk_ _ 3, kk_ _ 25, kk_ _ 87, kk_ _ 21, kk_ _ 37, kk_ _ 165, kk_ _ 15, kk_ _ 11,
    kk_ _ 279, kk_ _ 15, kk_ _ 43, kk_ _ 45, kk_ _ 21, kk_ _ 1, kk_ _ 105, kk_ _ 3, kk_ _ 35,
    kk_ _ 57, kk_ _ 9, kk_ _ 53, kk_ _ 105, kk_ _ 39, kk_ _ 19, kk_ _ 21, kk_ _ 15, kk_ _ 17,
    kk_ _ 81, kk_ _ 9, kk_ _ 11, kk_ _ 33, kk_ _ 27, kk_ _ 29, kk_ _ 159, kk_ _ 21, kk_ _ 23,
    kk_ _ 153, kk_ _ 9, kk_ _ 7, kk_ _ 99, kk_ _ 33, kk_ _ 53, kk_ _ 201, kk_ _ 3, kk_ _ 5,
    kk_ _ 165, kk_ _ 27, kk_ _ 25, kk_ _ 159, kk_ _ 15, kk_ _ 35, kk_ _ 33, kk_ _ 15, kk_ _ 13,
    kk_ _ 39, kk_ _ 45, kk_ _ 23, kk_ _ 21, kk_ _ 3, kk_ _ 25, kk_ _ 27, kk_ _ 33, kk_ _ 11,
    kk_ _ 99, kk_ _ 15, kk_ _ 17, kk_ _ 105, kk_ _ 21, kk_ _ 67, kk_ _ 159, kk_ _ 57, kk_ _ 95,
    kk_ _ 165, kk_ _ 57, kk_ _ 29, kk_ _ 255, kk_ _ 33, kk_ _ 71, kk_ _ 21, kk_ _ 39, kk_ _ 17,
    kk_ _ 15, kk_ _ 21, kk_ _ 11, kk_ _ 141, kk_ _ 15, kk_ _ 25, kk_ _ 81, kk_ _ 21, kk_ _ 31,
    kk_ _ 45, kk_ _ 27, kk_ _ 41, kk_ _ 39, kk_ _ 105, kk_ _ 13, kk_ _ 45, kk_ _ 9, kk_ _ 41,
    kk_ _ 105, kk_ _ 3, kk_ _ 83, kk_ _ 135, kk_ _ 3, kk_ _ 89, kk_ _ 75, kk_ _ 123, kk_ _ 11,
    kk_ _ 39, kk_ _ 75, kk_ _ 17, kk_ _ 75, kk_ _ 69, kk_ _ 29, kk_ _ 81, kk_ _ 147, kk_ _ 23,
    kk_ _ 165, kk_ _ 117, kk_ _ 61, kk_ _ 15, kk_ _ 57, kk_ _ 41, kk_ _ 9, kk_ _ 45, kk_ _ 47,
    kk_ _ 225, kk_ _ 45, kk_ _ 47, kk_ _ 81, kk_ _ 75, kk_ _ 37, kk_ _ 39, kk_ _ 69, kk_ _ 31,
    kk_ _ 15, kk_ _ 63, kk_ _ 19, kk_ _ 21, kk_ _ 75, kk_ _ 55, kk_ _ 27, kk_ _ 129, kk_ _ 49,
    kk_ _ 51, kk_ _ 87, kk_ _ 7, kk_ _ 9, kk_ _ 3, kk_ _ 1, kk_ _ 3, kk_ _ 105, kk_ _ 5, kk_ _ 3,
    kk_ _ 99, kk_ _ 25, kk_ _ 27, kk_ _ 21, kk_ _ 19, kk_ _ 21, kk_ _ 123, kk_ _ 13, kk_ _ 15,
    kk_ _ 27, kk_ _ 25, kk_ _ 75, kk_ _ 123, kk_ _ 79, kk_ _ 243, kk_ _ 39, kk_ _ 37, kk_ _ 57,
    kk_ _ 9, kk_ _ 7, kk_ _ 51, kk_ _ 57, kk_ _ 53, kk_ _ 45, kk_ _ 21, kk_ _ 19, kk_ _ 63,
    kk_ _ 165, kk_ _ 65, kk_ _ 57, kk_ _ 75, kk_ _ 35, kk_ _ 33, kk_ _ 39, kk_ _ 23, kk_ _ 141,
    kk_ _ 27, kk_ _ 47, kk_ _ 45, kk_ _ 177, kk_ _ 11, kk_ _ 87, kk_ _ 15, kk_ _ 55, kk_ _ 87,
    kk_ _ 45, kk_ _ 23, kk_ _ 3, kk_ _ 51, kk_ _ 1, kk_ _ 69, kk_ _ 3, kk_ _ 73, kk_ _ 9, kk_ _ 39,
    kk_ _ 5, kk_ _ 183, kk_ _ 45, kk_ _ 19, kk_ _ 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C29151 : ∀ n : ℕ, 29151 ≤ n → n ≤ 29650 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 15, kk_ _ 25, kk_ _ 147, kk_ _ 21, kk_ _ 7, kk_ _ 39, kk_ _ 27, kk_ _ 13, kk_ _ 39,
    kk_ _ 3, kk_ _ 19, kk_ _ 27, kk_ _ 3, kk_ _ 31, kk_ _ 27, kk_ _ 9, kk_ _ 17, kk_ _ 57,
    kk_ _ 21, kk_ _ 11, kk_ _ 39, kk_ _ 15, kk_ _ 5, kk_ _ 45, kk_ _ 9, kk_ _ 29, kk_ _ 3,
    kk_ _ 15, kk_ _ 1, kk_ _ 87, kk_ _ 39, kk_ _ 7, kk_ _ 15, kk_ _ 51, kk_ _ 11, kk_ _ 21,
    kk_ _ 45, kk_ _ 5, kk_ _ 75, kk_ _ 21, kk_ _ 11, kk_ _ 105, kk_ _ 15, kk_ _ 31, kk_ _ 87,
    kk_ _ 69, kk_ _ 43, kk_ _ 93, kk_ _ 39, kk_ _ 19, kk_ _ 45, kk_ _ 33, kk_ _ 13, kk_ _ 105,
    kk_ _ 9, kk_ _ 41, kk_ _ 33, kk_ _ 45, kk_ _ 59, kk_ _ 27, kk_ _ 171, kk_ _ 23, kk_ _ 123,
    kk_ _ 9, kk_ _ 59, kk_ _ 51, kk_ _ 63, kk_ _ 17, kk_ _ 45, kk_ _ 21, kk_ _ 5, kk_ _ 93,
    kk_ _ 87, kk_ _ 29, kk_ _ 3, kk_ _ 81, kk_ _ 7, kk_ _ 105, kk_ _ 39, kk_ _ 23, kk_ _ 15,
    kk_ _ 123, kk_ _ 47, kk_ _ 15, kk_ _ 69, kk_ _ 11, kk_ _ 177, kk_ _ 57, kk_ _ 59, kk_ _ 3,
    kk_ _ 111, kk_ _ 65, kk_ _ 3, kk_ _ 51, kk_ _ 7, kk_ _ 45, kk_ _ 57, kk_ _ 43, kk_ _ 15,
    kk_ _ 39, kk_ _ 49, kk_ _ 57, kk_ _ 45, kk_ _ 25, kk_ _ 27, kk_ _ 75, kk_ _ 25, kk_ _ 33,
    kk_ _ 21, kk_ _ 31, kk_ _ 39, kk_ _ 27, kk_ _ 13, kk_ _ 45, kk_ _ 93, kk_ _ 19, kk_ _ 45,
    kk_ _ 3, kk_ _ 1, kk_ _ 63, kk_ _ 9, kk_ _ 5, kk_ _ 33, kk_ _ 129, kk_ _ 1, kk_ _ 99,
    kk_ _ 183, kk_ _ 5, kk_ _ 21, kk_ _ 27, kk_ _ 11, kk_ _ 15, kk_ _ 27, kk_ _ 19, kk_ _ 9,
    kk_ _ 21, kk_ _ 13, kk_ _ 3, kk_ _ 45, kk_ _ 7, kk_ _ 21, kk_ _ 147, kk_ _ 7, kk_ _ 15,
    kk_ _ 3, kk_ _ 31, kk_ _ 57, kk_ _ 135, kk_ _ 5, kk_ _ 51, kk_ _ 231, kk_ _ 115, kk_ _ 27,
    kk_ _ 15, kk_ _ 23, kk_ _ 39, kk_ _ 63, kk_ _ 65, kk_ _ 15, kk_ _ 159, kk_ _ 29, kk_ _ 63,
    kk_ _ 93, kk_ _ 5, kk_ _ 51, kk_ _ 45, kk_ _ 47, kk_ _ 87, kk_ _ 99, kk_ _ 37, kk_ _ 9,
    kk_ _ 93, kk_ _ 73, kk_ _ 69, kk_ _ 27, kk_ _ 29, kk_ _ 165, kk_ _ 63, kk_ _ 65, kk_ _ 27,
    kk_ _ 69, kk_ _ 13, kk_ _ 15, kk_ _ 81, kk_ _ 47, kk_ _ 111, kk_ _ 87, kk_ _ 43, kk_ _ 45,
    kk_ _ 57, kk_ _ 5, kk_ _ 3, kk_ _ 63, kk_ _ 95, kk_ _ 129, kk_ _ 69, kk_ _ 43, kk_ _ 117,
    kk_ _ 21, kk_ _ 19, kk_ _ 15, kk_ _ 27, kk_ _ 25, kk_ _ 75, kk_ _ 123, kk_ _ 25, kk_ _ 153,
    kk_ _ 297, kk_ _ 1, kk_ _ 3, kk_ _ 99, kk_ _ 7, kk_ _ 93, kk_ _ 9, kk_ _ 7, kk_ _ 51, kk_ _ 3,
    kk_ _ 13, kk_ _ 135, kk_ _ 9, kk_ _ 19, kk_ _ 165, kk_ _ 15, kk_ _ 31, kk_ _ 33, kk_ _ 159,
    kk_ _ 37, kk_ _ 153, kk_ _ 21, kk_ _ 23, kk_ _ 111, kk_ _ 15, kk_ _ 17, kk_ _ 45, kk_ _ 9,
    kk_ _ 11, kk_ _ 93, kk_ _ 15, kk_ _ 41, kk_ _ 93, kk_ _ 51, kk_ _ 35, kk_ _ 105, kk_ _ 165,
    kk_ _ 29, kk_ _ 75, kk_ _ 117, kk_ _ 17, kk_ _ 15, kk_ _ 21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C29651 : ∀ n : ℕ, 29651 ≤ n → n ≤ 30000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 11, kk_ _ 87, kk_ _ 15, kk_ _ 25, kk_ _ 93, kk_ _ 21, kk_ _ 53, kk_ _ 3, kk_ _ 195,
    kk_ _ 1, kk_ _ 249, kk_ _ 87, kk_ _ 7, kk_ _ 45, kk_ _ 81, kk_ _ 41, kk_ _ 153, kk_ _ 75,
    kk_ _ 101, kk_ _ 27, kk_ _ 111, kk_ _ 23, kk_ _ 27, kk_ _ 261, kk_ _ 17, kk_ _ 39, kk_ _ 177,
    kk_ _ 35, kk_ _ 45, kk_ _ 123, kk_ _ 29, kk_ _ 45, kk_ _ 45, kk_ _ 35, kk_ _ 3, kk_ _ 39,
    kk_ _ 95, kk_ _ 63, kk_ _ 255, kk_ _ 59, kk_ _ 9, kk_ _ 147, kk_ _ 53, kk_ _ 15, kk_ _ 111,
    kk_ _ 19, kk_ _ 75, kk_ _ 105, kk_ _ 85, kk_ _ 9, kk_ _ 81, kk_ _ 83, kk_ _ 3, kk_ _ 75,
    kk_ _ 1, kk_ _ 309, kk_ _ 153, kk_ _ 97, kk_ _ 51, kk_ _ 189, kk_ _ 31, kk_ _ 15, kk_ _ 105,
    kk_ _ 25, kk_ _ 39, kk_ _ 21, kk_ _ 67, kk_ _ 33, kk_ _ 159, kk_ _ 29, kk_ _ 75, kk_ _ 123,
    kk_ _ 7, kk_ _ 39, kk_ _ 117, kk_ _ 49, kk_ _ 15, kk_ _ 45, kk_ _ 55, kk_ _ 57, kk_ _ 51,
    kk_ _ 53, kk_ _ 57, kk_ _ 15, kk_ _ 17, kk_ _ 99, kk_ _ 387, kk_ _ 7, kk_ _ 9, kk_ _ 159,
    kk_ _ 115, kk_ _ 45, kk_ _ 153, kk_ _ 35, kk_ _ 81, kk_ _ 9, kk_ _ 7, kk_ _ 27, kk_ _ 15,
    kk_ _ 13, kk_ _ 15, kk_ _ 93, kk_ _ 23, kk_ _ 21, kk_ _ 57, kk_ _ 11, kk_ _ 147, kk_ _ 15,
    kk_ _ 5, kk_ _ 3, kk_ _ 9, kk_ _ 7, kk_ _ 3, kk_ _ 291, kk_ _ 1, kk_ _ 45, kk_ _ 33, kk_ _ 35,
    kk_ _ 171, kk_ _ 27, kk_ _ 25, kk_ _ 27, kk_ _ 63, kk_ _ 19, kk_ _ 21, kk_ _ 231, kk_ _ 23,
    kk_ _ 153, kk_ _ 75, kk_ _ 37, kk_ _ 159, kk_ _ 33, kk_ _ 43, kk_ _ 129, kk_ _ 39, kk_ _ 5,
    kk_ _ 3, kk_ _ 63, kk_ _ 55, kk_ _ 141, kk_ _ 15, kk_ _ 13, kk_ _ 177, kk_ _ 21, kk_ _ 19,
    kk_ _ 69, kk_ _ 315, kk_ _ 65, kk_ _ 81, kk_ _ 33, kk_ _ 31, kk_ _ 75, kk_ _ 153, kk_ _ 31,
    kk_ _ 87, kk_ _ 129, kk_ _ 47, kk_ _ 45, kk_ _ 21, kk_ _ 43, kk_ _ 99, kk_ _ 15, kk_ _ 95,
    kk_ _ 51, kk_ _ 33, kk_ _ 65, kk_ _ 63, kk_ _ 3, kk_ _ 41, kk_ _ 69, kk_ _ 111, kk_ _ 35,
    kk_ _ 75, kk_ _ 15, kk_ _ 11]

end OMA.Sol_oeis_a047949_R2_H2_R1_H2_R1_H1

open OMA.Sol_oeis_a047949_R2_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a047949_R2_H2_R1_H2_R1.H1 := by
  intro n h1 h2 x0 x1
  by_cases c20151 : n ≤ 20650
  · exact C20151 n (by omega) c20151 x0 x1
  by_cases c20651 : n ≤ 21150
  · exact C20651 n (by omega) c20651 x0 x1
  by_cases c21151 : n ≤ 21650
  · exact C21151 n (by omega) c21151 x0 x1
  by_cases c21651 : n ≤ 22150
  · exact C21651 n (by omega) c21651 x0 x1
  by_cases c22151 : n ≤ 22650
  · exact C22151 n (by omega) c22151 x0 x1
  by_cases c22651 : n ≤ 23150
  · exact C22651 n (by omega) c22651 x0 x1
  by_cases c23151 : n ≤ 23650
  · exact C23151 n (by omega) c23151 x0 x1
  by_cases c23651 : n ≤ 24150
  · exact C23651 n (by omega) c23651 x0 x1
  by_cases c24151 : n ≤ 24650
  · exact C24151 n (by omega) c24151 x0 x1
  by_cases c24651 : n ≤ 25150
  · exact C24651 n (by omega) c24651 x0 x1
  by_cases c25151 : n ≤ 25650
  · exact C25151 n (by omega) c25151 x0 x1
  by_cases c25651 : n ≤ 26150
  · exact C25651 n (by omega) c25651 x0 x1
  by_cases c26151 : n ≤ 26650
  · exact C26151 n (by omega) c26151 x0 x1
  by_cases c26651 : n ≤ 27150
  · exact C26651 n (by omega) c26651 x0 x1
  by_cases c27151 : n ≤ 27650
  · exact C27151 n (by omega) c27151 x0 x1
  by_cases c27651 : n ≤ 28150
  · exact C27651 n (by omega) c27651 x0 x1
  by_cases c28151 : n ≤ 28650
  · exact C28151 n (by omega) c28151 x0 x1
  by_cases c28651 : n ≤ 29150
  · exact C28651 n (by omega) c28651 x0 x1
  by_cases c29151 : n ≤ 29650
  · exact C29151 n (by omega) c29151 x0 x1
  exact C29651 n (by omega) h2 x0 x1
