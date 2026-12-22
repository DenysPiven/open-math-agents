import OMAReductions.R_OeisA229969_conjecture_4_R2_H2_R1
import Mathlib

open  OMA.R_OeisA229969_conjecture_4_R2_H2_R1 in
theorem OMA.k (n y : ℕ) (h : 0 < y ∧ y < n - 6 ∧ (2 * y + 1).Prime ∧ (12 * y * (n - 6 - y) - 1).Prime ∧ (12 * y * (n - 6 - y) + 1).Prime := by refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) :
    ∃ y : ℕ, 0 < y ∧ y < n - 6 ∧ (2 * y + 1).Prime ∧ (12 * y * (n - 6 - y) - 1).Prime ∧ (12 * y * (n - 6 - y) + 1).Prime := ⟨y, h⟩


namespace OMA.Sol_OeisA229969_conjecture_4_R2_H2_R1_H2


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C801 : ∀ n : ℕ, 801 ≤ n → n ≤ 1300 → n % 5 = 3 → 
    ∃ y : ℕ, 0 < y ∧ y < n - 6 ∧ (2 * y + 1).Prime ∧ (12 * y * (n - 6 - y) - 1).Prime ∧ (12 * y * (n - 6 - y) + 1).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | exact absurd x0 (by decide) | skip
  exacts [OMA.k _ 2, OMA.k _ 125, OMA.k _ 5, OMA.k _ 200, OMA.k _ 6, OMA.k _ 30, OMA.k _ 81,
    OMA.k _ 6, OMA.k _ 5, OMA.k _ 1, OMA.k _ 116, OMA.k _ 26, OMA.k _ 1, OMA.k _ 1, OMA.k _ 5,
    OMA.k _ 26, OMA.k _ 26, OMA.k _ 15, OMA.k _ 30, OMA.k _ 36, OMA.k _ 6, OMA.k _ 2, OMA.k _ 56,
    OMA.k _ 2, OMA.k _ 35, OMA.k _ 26, OMA.k _ 30, OMA.k _ 1, OMA.k _ 26, OMA.k _ 41, OMA.k _ 1,
    OMA.k _ 6, OMA.k _ 26, OMA.k _ 2, OMA.k _ 6, OMA.k _ 35, OMA.k _ 116, OMA.k _ 21, OMA.k _ 1,
    OMA.k _ 5, OMA.k _ 56, OMA.k _ 6, OMA.k _ 1, OMA.k _ 20, OMA.k _ 95, OMA.k _ 1, OMA.k _ 26,
    OMA.k _ 191, OMA.k _ 11, OMA.k _ 165, OMA.k _ 11, OMA.k _ 1, OMA.k _ 165, OMA.k _ 5,
    OMA.k _ 105, OMA.k _ 26, OMA.k _ 2, OMA.k _ 26, OMA.k _ 5, OMA.k _ 6, OMA.k _ 5, OMA.k _ 35,
    OMA.k _ 51, OMA.k _ 6, OMA.k _ 90, OMA.k _ 2, OMA.k _ 146, OMA.k _ 41, OMA.k _ 2, OMA.k _ 1,
    OMA.k _ 2, OMA.k _ 5, OMA.k _ 120, OMA.k _ 1, OMA.k _ 65, OMA.k _ 50, OMA.k _ 11, OMA.k _ 5,
    OMA.k _ 5, OMA.k _ 11, OMA.k _ 326, OMA.k _ 6, OMA.k _ 15, OMA.k _ 15, OMA.k _ 1, OMA.k _ 146,
    OMA.k _ 2, OMA.k _ 251, OMA.k _ 20, OMA.k _ 2, OMA.k _ 2, OMA.k _ 270, OMA.k _ 6, OMA.k _ 86,
    OMA.k _ 21, OMA.k _ 6, OMA.k _ 51, OMA.k _ 21, OMA.k _ 2, OMA.k _ 21]

end OMA.Sol_OeisA229969_conjecture_4_R2_H2_R1_H2

open OMA.Sol_OeisA229969_conjecture_4_R2_H2_R1_H2 in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_4_R2_H2_R1.H2 := by
  intro n h1 h2 x0
  exact C801 n (by omega) h2 x0
