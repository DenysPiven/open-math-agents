import OMAReductions.R_OeisA229969_conjecture_4_R2_H2_R1
import Mathlib

open  OMA.R_OeisA229969_conjecture_4_R2_H2_R1 in
theorem OMA.k (n y : ℕ) (h : 0 < y ∧ y < n - 6 ∧ (2 * y + 1).Prime ∧ (12 * y * (n - 6 - y) - 1).Prime ∧ (12 * y * (n - 6 - y) + 1).Prime := by refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) :
    ∃ y : ℕ, 0 < y ∧ y < n - 6 ∧ (2 * y + 1).Prime ∧ (12 * y * (n - 6 - y) - 1).Prime ∧ (12 * y * (n - 6 - y) + 1).Prime := ⟨y, h⟩


namespace OMA.Sol_OeisA229969_conjecture_4_R2_H2_R1_H3


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1301 : ∀ n : ℕ, 1301 ≤ n → n ≤ 1800 → n % 5 = 3 → 
    ∃ y : ℕ, 0 < y ∧ y < n - 6 ∧ (2 * y + 1).Prime ∧ (12 * y * (n - 6 - y) - 1).Prime ∧ (12 * y * (n - 6 - y) + 1).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | exact absurd x0 (by decide) | skip
  exacts [OMA.k _ 2, OMA.k _ 81, OMA.k _ 2, OMA.k _ 1, OMA.k _ 30, OMA.k _ 21, OMA.k _ 105,
    OMA.k _ 1, OMA.k _ 210, OMA.k _ 405, OMA.k _ 65, OMA.k _ 11, OMA.k _ 15, OMA.k _ 306,
    OMA.k _ 50, OMA.k _ 1, OMA.k _ 6, OMA.k _ 120, OMA.k _ 1, OMA.k _ 1, OMA.k _ 6, OMA.k _ 2,
    OMA.k _ 11, OMA.k _ 56, OMA.k _ 140, OMA.k _ 96, OMA.k _ 26, OMA.k _ 5, OMA.k _ 105, OMA.k _ 1,
    OMA.k _ 51, OMA.k _ 35, OMA.k _ 5, OMA.k _ 11, OMA.k _ 5, OMA.k _ 2, OMA.k _ 35, OMA.k _ 111,
    OMA.k _ 15, OMA.k _ 95, OMA.k _ 5, OMA.k _ 5, OMA.k _ 245, OMA.k _ 1, OMA.k _ 6, OMA.k _ 1,
    OMA.k _ 1, OMA.k _ 15, OMA.k _ 221, OMA.k _ 5, OMA.k _ 11, OMA.k _ 2, OMA.k _ 141, OMA.k _ 95,
    OMA.k _ 50, OMA.k _ 320, OMA.k _ 1, OMA.k _ 81, OMA.k _ 21, OMA.k _ 15, OMA.k _ 21, OMA.k _ 1,
    OMA.k _ 20, OMA.k _ 81, OMA.k _ 15, OMA.k _ 20, OMA.k _ 330, OMA.k _ 125, OMA.k _ 2,
    OMA.k _ 315, OMA.k _ 1, OMA.k _ 21, OMA.k _ 96, OMA.k _ 2, OMA.k _ 1, OMA.k _ 36, OMA.k _ 140,
    OMA.k _ 65, OMA.k _ 1, OMA.k _ 56, OMA.k _ 281, OMA.k _ 20, OMA.k _ 15, OMA.k _ 56,
    OMA.k _ 215, OMA.k _ 6, OMA.k _ 26, OMA.k _ 1, OMA.k _ 35, OMA.k _ 2, OMA.k _ 41, OMA.k _ 1,
    OMA.k _ 21, OMA.k _ 51, OMA.k _ 1, OMA.k _ 20, OMA.k _ 5, OMA.k _ 5, OMA.k _ 2, OMA.k _ 1]

end OMA.Sol_OeisA229969_conjecture_4_R2_H2_R1_H3

open OMA.Sol_OeisA229969_conjecture_4_R2_H2_R1_H3 in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_4_R2_H2_R1.H3 := by
  intro n h1 h2 x0
  exact C1301 n (by omega) h2 x0
