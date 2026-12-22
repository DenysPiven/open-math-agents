import OMAReductions.R_OeisA229969_conjecture_4_R2_H1_R1
import Mathlib

open  OMA.R_OeisA229969_conjecture_4_R2_H1_R1 in
theorem OMA.k (n y : ℕ) (h : 0 < y ∧ y < n - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (n - 3 - y) - 1).Prime ∧ (6 * y * (n - 3 - y) + 1).Prime := by refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) :
    ∃ y : ℕ, 0 < y ∧ y < n - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (n - 3 - y) - 1).Prime ∧ (6 * y * (n - 3 - y) + 1).Prime := ⟨y, h⟩


namespace OMA.Sol_OeisA229969_conjecture_4_R2_H1_R1_H2


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C801 : ∀ n : ℕ, 801 ≤ n → n ≤ 1300 → n % 5 ≠ 3 → 
    ∃ y : ℕ, 0 < y ∧ y < n - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (n - 3 - y) - 1).Prime ∧ (6 * y * (n - 3 - y) + 1).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | exact absurd x0 (by decide) | skip
  exacts [OMA.k _ 30, OMA.k _ 1, OMA.k _ 1, OMA.k _ 5, OMA.k _ 15, OMA.k _ 14, OMA.k _ 21,
    OMA.k _ 20, OMA.k _ 20, OMA.k _ 8, OMA.k _ 5, OMA.k _ 2, OMA.k _ 90, OMA.k _ 90, OMA.k _ 2,
    OMA.k _ 18, OMA.k _ 15, OMA.k _ 5, OMA.k _ 21, OMA.k _ 68, OMA.k _ 1, OMA.k _ 176, OMA.k _ 14,
    OMA.k _ 53, OMA.k _ 41, OMA.k _ 1, OMA.k _ 21, OMA.k _ 14, OMA.k _ 23, OMA.k _ 14, OMA.k _ 1,
    OMA.k _ 33, OMA.k _ 1, OMA.k _ 15, OMA.k _ 2, OMA.k _ 20, OMA.k _ 2, OMA.k _ 3, OMA.k _ 29,
    OMA.k _ 2, OMA.k _ 36, OMA.k _ 14, OMA.k _ 1, OMA.k _ 5, OMA.k _ 6, OMA.k _ 5, OMA.k _ 65,
    OMA.k _ 29, OMA.k _ 2, OMA.k _ 8, OMA.k _ 11, OMA.k _ 18, OMA.k _ 2, OMA.k _ 18, OMA.k _ 99,
    OMA.k _ 8, OMA.k _ 35, OMA.k _ 9, OMA.k _ 2, OMA.k _ 3, OMA.k _ 1, OMA.k _ 6, OMA.k _ 6,
    OMA.k _ 2, OMA.k _ 6, OMA.k _ 21, OMA.k _ 1, OMA.k _ 75, OMA.k _ 86, OMA.k _ 56, OMA.k _ 30,
    OMA.k _ 95, OMA.k _ 15, OMA.k _ 30, OMA.k _ 21, OMA.k _ 23, OMA.k _ 20, OMA.k _ 96, OMA.k _ 5,
    OMA.k _ 30, OMA.k _ 20, OMA.k _ 15, OMA.k _ 5, OMA.k _ 29, OMA.k _ 23, OMA.k _ 1, OMA.k _ 20,
    OMA.k _ 2, OMA.k _ 1, OMA.k _ 119, OMA.k _ 56, OMA.k _ 3, OMA.k _ 5, OMA.k _ 1, OMA.k _ 140,
    OMA.k _ 3, OMA.k _ 1, OMA.k _ 21, OMA.k _ 1, OMA.k _ 29, OMA.k _ 5, OMA.k _ 9, OMA.k _ 90,
    OMA.k _ 3, OMA.k _ 3, OMA.k _ 18, OMA.k _ 9, OMA.k _ 2, OMA.k _ 2, OMA.k _ 11, OMA.k _ 15,
    OMA.k _ 48, OMA.k _ 3, OMA.k _ 6, OMA.k _ 1, OMA.k _ 3, OMA.k _ 1, OMA.k _ 1, OMA.k _ 20,
    OMA.k _ 114, OMA.k _ 2, OMA.k _ 3, OMA.k _ 56, OMA.k _ 5, OMA.k _ 23, OMA.k _ 6, OMA.k _ 21,
    OMA.k _ 89, OMA.k _ 1, OMA.k _ 3, OMA.k _ 20, OMA.k _ 14, OMA.k _ 18, OMA.k _ 50, OMA.k _ 11,
    OMA.k _ 44, OMA.k _ 20, OMA.k _ 3, OMA.k _ 21, OMA.k _ 8, OMA.k _ 221, OMA.k _ 6, OMA.k _ 1,
    OMA.k _ 2, OMA.k _ 120, OMA.k _ 1, OMA.k _ 1, OMA.k _ 9, OMA.k _ 11, OMA.k _ 3, OMA.k _ 6,
    OMA.k _ 114, OMA.k _ 2, OMA.k _ 3, OMA.k _ 36, OMA.k _ 113, OMA.k _ 6, OMA.k _ 3, OMA.k _ 51,
    OMA.k _ 2, OMA.k _ 3, OMA.k _ 75, OMA.k _ 5, OMA.k _ 8, OMA.k _ 21, OMA.k _ 8, OMA.k _ 35,
    OMA.k _ 393, OMA.k _ 2, OMA.k _ 6, OMA.k _ 2, OMA.k _ 23, OMA.k _ 15, OMA.k _ 5, OMA.k _ 1,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 3, OMA.k _ 131, OMA.k _ 2, OMA.k _ 1, OMA.k _ 135, OMA.k _ 9,
    OMA.k _ 14, OMA.k _ 6, OMA.k _ 11, OMA.k _ 6, OMA.k _ 3, OMA.k _ 3, OMA.k _ 1, OMA.k _ 26,
    OMA.k _ 8, OMA.k _ 23, OMA.k _ 9, OMA.k _ 5, OMA.k _ 14, OMA.k _ 11, OMA.k _ 29, OMA.k _ 1,
    OMA.k _ 2, OMA.k _ 8, OMA.k _ 5, OMA.k _ 1, OMA.k _ 153, OMA.k _ 2, OMA.k _ 3, OMA.k _ 21,
    OMA.k _ 33, OMA.k _ 53, OMA.k _ 44, OMA.k _ 1, OMA.k _ 8, OMA.k _ 3, OMA.k _ 5, OMA.k _ 30,
    OMA.k _ 20, OMA.k _ 11, OMA.k _ 11, OMA.k _ 9, OMA.k _ 119, OMA.k _ 35, OMA.k _ 6, OMA.k _ 1,
    OMA.k _ 495, OMA.k _ 5, OMA.k _ 11, OMA.k _ 11, OMA.k _ 3, OMA.k _ 18, OMA.k _ 5, OMA.k _ 2,
    OMA.k _ 119, OMA.k _ 33, OMA.k _ 86, OMA.k _ 20, OMA.k _ 5, OMA.k _ 1, OMA.k _ 65, OMA.k _ 1,
    OMA.k _ 15, OMA.k _ 50, OMA.k _ 11, OMA.k _ 69, OMA.k _ 5, OMA.k _ 5, OMA.k _ 5, OMA.k _ 11,
    OMA.k _ 14, OMA.k _ 3, OMA.k _ 11, OMA.k _ 1, OMA.k _ 3, OMA.k _ 35, OMA.k _ 8, OMA.k _ 1,
    OMA.k _ 8, OMA.k _ 1, OMA.k _ 68, OMA.k _ 51, OMA.k _ 9, OMA.k _ 15, OMA.k _ 14, OMA.k _ 15,
    OMA.k _ 3, OMA.k _ 1, OMA.k _ 6, OMA.k _ 1, OMA.k _ 5, OMA.k _ 1, OMA.k _ 3, OMA.k _ 51,
    OMA.k _ 50, OMA.k _ 11, OMA.k _ 1, OMA.k _ 39, OMA.k _ 2, OMA.k _ 2, OMA.k _ 18, OMA.k _ 1,
    OMA.k _ 5, OMA.k _ 18, OMA.k _ 9, OMA.k _ 20, OMA.k _ 78, OMA.k _ 155, OMA.k _ 3, OMA.k _ 36,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 1, OMA.k _ 1, OMA.k _ 18, OMA.k _ 2, OMA.k _ 3, OMA.k _ 6,
    OMA.k _ 8, OMA.k _ 96, OMA.k _ 74, OMA.k _ 56, OMA.k _ 20, OMA.k _ 3, OMA.k _ 15, OMA.k _ 14,
    OMA.k _ 29, OMA.k _ 30, OMA.k _ 8, OMA.k _ 5, OMA.k _ 54, OMA.k _ 23, OMA.k _ 6, OMA.k _ 11,
    OMA.k _ 29, OMA.k _ 105, OMA.k _ 1, OMA.k _ 14, OMA.k _ 48, OMA.k _ 20, OMA.k _ 39, OMA.k _ 5,
    OMA.k _ 3, OMA.k _ 21, OMA.k _ 23, OMA.k _ 2, OMA.k _ 33, OMA.k _ 1, OMA.k _ 21, OMA.k _ 2,
    OMA.k _ 18, OMA.k _ 18, OMA.k _ 36, OMA.k _ 14, OMA.k _ 8, OMA.k _ 51, OMA.k _ 11, OMA.k _ 119,
    OMA.k _ 69, OMA.k _ 2, OMA.k _ 1, OMA.k _ 2, OMA.k _ 30, OMA.k _ 1, OMA.k _ 8, OMA.k _ 1,
    OMA.k _ 30, OMA.k _ 15, OMA.k _ 6, OMA.k _ 5, OMA.k _ 18, OMA.k _ 15, OMA.k _ 3, OMA.k _ 5,
    OMA.k _ 29, OMA.k _ 56, OMA.k _ 5, OMA.k _ 2, OMA.k _ 29, OMA.k _ 6, OMA.k _ 1, OMA.k _ 261,
    OMA.k _ 8, OMA.k _ 35, OMA.k _ 1, OMA.k _ 39, OMA.k _ 3, OMA.k _ 11, OMA.k _ 11, OMA.k _ 36,
    OMA.k _ 3, OMA.k _ 5, OMA.k _ 1, OMA.k _ 1, OMA.k _ 125, OMA.k _ 20, OMA.k _ 3, OMA.k _ 1,
    OMA.k _ 9, OMA.k _ 30, OMA.k _ 51, OMA.k _ 15, OMA.k _ 18, OMA.k _ 3, OMA.k _ 18, OMA.k _ 2,
    OMA.k _ 69, OMA.k _ 20, OMA.k _ 15, OMA.k _ 21, OMA.k _ 2, OMA.k _ 3, OMA.k _ 3, OMA.k _ 29,
    OMA.k _ 5, OMA.k _ 23, OMA.k _ 11, OMA.k _ 26, OMA.k _ 3, OMA.k _ 15, OMA.k _ 1, OMA.k _ 6,
    OMA.k _ 3]

end OMA.Sol_OeisA229969_conjecture_4_R2_H1_R1_H2

open OMA.Sol_OeisA229969_conjecture_4_R2_H1_R1_H2 in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_4_R2_H1_R1.H2 := by
  intro n h1 h2 x0
  exact C801 n (by omega) h2 x0
