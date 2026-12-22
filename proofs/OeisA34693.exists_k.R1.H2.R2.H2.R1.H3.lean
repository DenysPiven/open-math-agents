import OMAReductions.R_OeisA34693_exists_k_R1_H2_R2_H2_R1

namespace OMA.Sol_OeisA34693_exists_k_R1_H2_R2_H2_R1_H3

theorem kk_ (n k : ℕ) (h : k < 4 * n ∧ (4 * n * k + 1).Prime := by refine ⟨by norm_num, by norm_num⟩) :
    ∃ k < 4 * n, (4 * n * k + 1).Prime := ⟨k, h⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2501 : ∀ n : ℕ, 2501 ≤ n → n ≤ 3000 → ∃ k < 4 * n, (4 * n * k + 1).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [kk_ _ 3, kk_ _ 1, kk_ _ 25, kk_ _ 12, kk_ _ 5, kk_ _ 9, kk_ _ 6, kk_ _ 3, kk_ _ 1,
    kk_ _ 11, kk_ _ 2, kk_ _ 4, kk_ _ 5, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 4, kk_ _ 6,
    kk_ _ 2, kk_ _ 3, kk_ _ 2, kk_ _ 1, kk_ _ 13, kk_ _ 2, kk_ _ 3, kk_ _ 4, kk_ _ 8, kk_ _ 2,
    kk_ _ 7, kk_ _ 2, kk_ _ 9, kk_ _ 1, kk_ _ 11, kk_ _ 1, kk_ _ 4, kk_ _ 2, kk_ _ 4, kk_ _ 3,
    kk_ _ 6, kk_ _ 3, kk_ _ 1, kk_ _ 3, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 6, kk_ _ 1, kk_ _ 2,
    kk_ _ 4, kk_ _ 7, kk_ _ 9, kk_ _ 3, kk_ _ 3, kk_ _ 2, kk_ _ 4, kk_ _ 7, kk_ _ 3, kk_ _ 6,
    kk_ _ 4, kk_ _ 8, kk_ _ 4, kk_ _ 1, kk_ _ 15, kk_ _ 2, kk_ _ 4, kk_ _ 5, kk_ _ 1, kk_ _ 3,
    kk_ _ 3, kk_ _ 3, kk_ _ 1, kk_ _ 5, kk_ _ 2, kk_ _ 1, kk_ _ 5, kk_ _ 4, kk_ _ 1, kk_ _ 3,
    kk_ _ 1, kk_ _ 7, kk_ _ 14, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 9, kk_ _ 9, kk_ _ 1,
    kk_ _ 3, kk_ _ 8, kk_ _ 1, kk_ _ 6, kk_ _ 2, kk_ _ 4, kk_ _ 3, kk_ _ 5, kk_ _ 3, kk_ _ 3,
    kk_ _ 6, kk_ _ 2, kk_ _ 12, kk_ _ 3, kk_ _ 3, kk_ _ 4, kk_ _ 2, kk_ _ 1, kk_ _ 1, kk_ _ 2,
    kk_ _ 3, kk_ _ 3, kk_ _ 2, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 2, kk_ _ 7, kk_ _ 5, kk_ _ 1,
    kk_ _ 7, kk_ _ 8, kk_ _ 4, kk_ _ 3, kk_ _ 3, kk_ _ 1, kk_ _ 3, kk_ _ 2, kk_ _ 1, kk_ _ 6,
    kk_ _ 12, kk_ _ 3, kk_ _ 1, kk_ _ 9, kk_ _ 10, kk_ _ 6, kk_ _ 2, kk_ _ 4, kk_ _ 3, kk_ _ 6,
    kk_ _ 2, kk_ _ 4, kk_ _ 6, kk_ _ 5, kk_ _ 3, kk_ _ 3, kk_ _ 2, kk_ _ 1, kk_ _ 8, kk_ _ 1,
    kk_ _ 1, kk_ _ 12, kk_ _ 4, kk_ _ 1, kk_ _ 3, kk_ _ 5, kk_ _ 3, kk_ _ 14, kk_ _ 5, kk_ _ 7,
    kk_ _ 5, kk_ _ 4, kk_ _ 15, kk_ _ 3, kk_ _ 1, kk_ _ 3, kk_ _ 8, kk_ _ 9, kk_ _ 4, kk_ _ 3,
    kk_ _ 5, kk_ _ 4, kk_ _ 2, kk_ _ 3, kk_ _ 3, kk_ _ 2, kk_ _ 7, kk_ _ 1, kk_ _ 11, kk_ _ 2,
    kk_ _ 7, kk_ _ 3, kk_ _ 1, kk_ _ 1, kk_ _ 5, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 1, kk_ _ 15,
    kk_ _ 2, kk_ _ 2, kk_ _ 6, kk_ _ 5, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 3, kk_ _ 8,
    kk_ _ 2, kk_ _ 3, kk_ _ 2, kk_ _ 13, kk_ _ 10, kk_ _ 5, kk_ _ 2, kk_ _ 4, kk_ _ 3, kk_ _ 1,
    kk_ _ 9, kk_ _ 3, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 4, kk_ _ 2, kk_ _ 5, kk_ _ 6,
    kk_ _ 5, kk_ _ 3, kk_ _ 1, kk_ _ 6, kk_ _ 10, kk_ _ 9, kk_ _ 3, kk_ _ 1, kk_ _ 4, kk_ _ 3,
    kk_ _ 2, kk_ _ 9, kk_ _ 11, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 6, kk_ _ 1,
    kk_ _ 6, kk_ _ 2, kk_ _ 2, kk_ _ 1, kk_ _ 5, kk_ _ 2, kk_ _ 10, kk_ _ 2, kk_ _ 1, kk_ _ 10,
    kk_ _ 5, kk_ _ 3, kk_ _ 16, kk_ _ 3, kk_ _ 3, kk_ _ 7, kk_ _ 3, kk_ _ 6, kk_ _ 4, kk_ _ 2,
    kk_ _ 5, kk_ _ 9, kk_ _ 15, kk_ _ 9, kk_ _ 1, kk_ _ 3, kk_ _ 2, kk_ _ 1, kk_ _ 14, kk_ _ 2,
    kk_ _ 9, kk_ _ 32, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 4, kk_ _ 5, kk_ _ 1, kk_ _ 1,
    kk_ _ 6, kk_ _ 4, kk_ _ 9, kk_ _ 5, kk_ _ 2, kk_ _ 6, kk_ _ 5, kk_ _ 1, kk_ _ 3, kk_ _ 3,
    kk_ _ 1, kk_ _ 3, kk_ _ 11, kk_ _ 1, kk_ _ 1, kk_ _ 5, kk_ _ 2, kk_ _ 4, kk_ _ 3, kk_ _ 1,
    kk_ _ 3, kk_ _ 2, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 2, kk_ _ 7, kk_ _ 6, kk_ _ 9, kk_ _ 7,
    kk_ _ 2, kk_ _ 9, kk_ _ 6, kk_ _ 3, kk_ _ 1, kk_ _ 1, kk_ _ 9, kk_ _ 7, kk_ _ 1, kk_ _ 3,
    kk_ _ 4, kk_ _ 4, kk_ _ 15, kk_ _ 10, kk_ _ 3, kk_ _ 5, kk_ _ 9, kk_ _ 4, kk_ _ 3, kk_ _ 1,
    kk_ _ 1, kk_ _ 9, kk_ _ 1, kk_ _ 3, kk_ _ 5, kk_ _ 4, kk_ _ 3, kk_ _ 2, kk_ _ 1, kk_ _ 7,
    kk_ _ 2, kk_ _ 5, kk_ _ 1, kk_ _ 8, kk_ _ 3, kk_ _ 3, kk_ _ 2, kk_ _ 2, kk_ _ 1, kk_ _ 12,
    kk_ _ 7, kk_ _ 3, kk_ _ 2, kk_ _ 6, kk_ _ 10, kk_ _ 3, kk_ _ 3, kk_ _ 7, kk_ _ 3, kk_ _ 1,
    kk_ _ 13, kk_ _ 5, kk_ _ 5, kk_ _ 6, kk_ _ 3, kk_ _ 2, kk_ _ 9, kk_ _ 2, kk_ _ 19, kk_ _ 3,
    kk_ _ 2, kk_ _ 8, kk_ _ 1, kk_ _ 20, kk_ _ 1, kk_ _ 3, kk_ _ 3, kk_ _ 2, kk_ _ 3, kk_ _ 3,
    kk_ _ 2, kk_ _ 7, kk_ _ 2, kk_ _ 6, kk_ _ 10, kk_ _ 2, kk_ _ 7, kk_ _ 1, kk_ _ 6, kk_ _ 5,
    kk_ _ 10, kk_ _ 3, kk_ _ 4, kk_ _ 9, kk_ _ 3, kk_ _ 5, kk_ _ 4, kk_ _ 36, kk_ _ 1, kk_ _ 1,
    kk_ _ 2, kk_ _ 2, kk_ _ 9, kk_ _ 5, kk_ _ 1, kk_ _ 1, kk_ _ 8, kk_ _ 12, kk_ _ 1, kk_ _ 8,
    kk_ _ 9, kk_ _ 7, kk_ _ 2, kk_ _ 9, kk_ _ 1, kk_ _ 2, kk_ _ 5, kk_ _ 6, kk_ _ 8, kk_ _ 1,
    kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 4, kk_ _ 3, kk_ _ 1, kk_ _ 4, kk_ _ 2, kk_ _ 11, kk_ _ 1,
    kk_ _ 5, kk_ _ 9, kk_ _ 10, kk_ _ 5, kk_ _ 2, kk_ _ 3, kk_ _ 12, kk_ _ 2, kk_ _ 3, kk_ _ 6,
    kk_ _ 3, kk_ _ 4, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 6, kk_ _ 2,
    kk_ _ 1, kk_ _ 2, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 4, kk_ _ 5, kk_ _ 1, kk_ _ 3,
    kk_ _ 3, kk_ _ 2, kk_ _ 6, kk_ _ 9, kk_ _ 3, kk_ _ 4, kk_ _ 3, kk_ _ 5, kk_ _ 3, kk_ _ 2,
    kk_ _ 2, kk_ _ 9, kk_ _ 5, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 8, kk_ _ 1, kk_ _ 5, kk_ _ 2,
    kk_ _ 4, kk_ _ 5, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 4, kk_ _ 17, kk_ _ 1, kk_ _ 3,
    kk_ _ 6, kk_ _ 2, kk_ _ 1, kk_ _ 15, kk_ _ 7, kk_ _ 1, kk_ _ 5, kk_ _ 2, kk_ _ 3, kk_ _ 2,
    kk_ _ 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3001 : ∀ n : ℕ, 3001 ≤ n → n ≤ 3500 → ∃ k < 4 * n, (4 * n * k + 1).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [kk_ _ 3, kk_ _ 5, kk_ _ 3, kk_ _ 15, kk_ _ 3, kk_ _ 2, kk_ _ 6, kk_ _ 3, kk_ _ 1,
    kk_ _ 1, kk_ _ 8, kk_ _ 1, kk_ _ 6, kk_ _ 2, kk_ _ 2, kk_ _ 7, kk_ _ 2, kk_ _ 1, kk_ _ 3,
    kk_ _ 3, kk_ _ 2, kk_ _ 4, kk_ _ 3, kk_ _ 1, kk_ _ 1, kk_ _ 3, kk_ _ 1, kk_ _ 1, kk_ _ 11,
    kk_ _ 4, kk_ _ 3, kk_ _ 17, kk_ _ 5, kk_ _ 6, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 3, kk_ _ 1,
    kk_ _ 1, kk_ _ 2, kk_ _ 2, kk_ _ 10, kk_ _ 3, kk_ _ 3, kk_ _ 13, kk_ _ 14, kk_ _ 5, kk_ _ 1,
    kk_ _ 5, kk_ _ 4, kk_ _ 9, kk_ _ 3, kk_ _ 7, kk_ _ 10, kk_ _ 5, kk_ _ 5, kk_ _ 3, kk_ _ 2,
    kk_ _ 1, kk_ _ 15, kk_ _ 9, kk_ _ 1, kk_ _ 7, kk_ _ 3, kk_ _ 3, kk_ _ 1, kk_ _ 15, kk_ _ 1,
    kk_ _ 1, kk_ _ 9, kk_ _ 1, kk_ _ 3, kk_ _ 2, kk_ _ 1, kk_ _ 3, kk_ _ 6, kk_ _ 5, kk_ _ 6,
    kk_ _ 8, kk_ _ 3, kk_ _ 1, kk_ _ 3, kk_ _ 5, kk_ _ 3, kk_ _ 15, kk_ _ 2, kk_ _ 3, kk_ _ 5,
    kk_ _ 6, kk_ _ 18, kk_ _ 6, kk_ _ 1, kk_ _ 1, kk_ _ 8, kk_ _ 4, kk_ _ 9, kk_ _ 5, kk_ _ 2,
    kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 1, kk_ _ 5, kk_ _ 1, kk_ _ 3, kk_ _ 5, kk_ _ 1, kk_ _ 1,
    kk_ _ 3, kk_ _ 2, kk_ _ 12, kk_ _ 3, kk_ _ 1, kk_ _ 6, kk_ _ 8, kk_ _ 7, kk_ _ 1, kk_ _ 2,
    kk_ _ 3, kk_ _ 4, kk_ _ 2, kk_ _ 9, kk_ _ 1, kk_ _ 3, kk_ _ 13, kk_ _ 4, kk_ _ 3, kk_ _ 1,
    kk_ _ 3, kk_ _ 3, kk_ _ 2, kk_ _ 4, kk_ _ 2, kk_ _ 1, kk_ _ 3, kk_ _ 2, kk_ _ 1, kk_ _ 6,
    kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 3, kk_ _ 1, kk_ _ 4, kk_ _ 2, kk_ _ 1, kk_ _ 6, kk_ _ 5,
    kk_ _ 1, kk_ _ 3, kk_ _ 21, kk_ _ 1, kk_ _ 18, kk_ _ 3, kk_ _ 4, kk_ _ 4, kk_ _ 3, kk_ _ 1,
    kk_ _ 1, kk_ _ 9, kk_ _ 4, kk_ _ 1, kk_ _ 5, kk_ _ 2, kk_ _ 3, kk_ _ 9, kk_ _ 5, kk_ _ 10,
    kk_ _ 6, kk_ _ 3, kk_ _ 1, kk_ _ 8, kk_ _ 1, kk_ _ 18, kk_ _ 2, kk_ _ 4, kk_ _ 1, kk_ _ 3,
    kk_ _ 1, kk_ _ 7, kk_ _ 2, kk_ _ 3, kk_ _ 7, kk_ _ 6, kk_ _ 7, kk_ _ 4, kk_ _ 5, kk_ _ 1,
    kk_ _ 3, kk_ _ 14, kk_ _ 2, kk_ _ 3, kk_ _ 3, kk_ _ 1, kk_ _ 4, kk_ _ 2, kk_ _ 3, kk_ _ 6,
    kk_ _ 2, kk_ _ 2, kk_ _ 1, kk_ _ 6, kk_ _ 2, kk_ _ 1, kk_ _ 8, kk_ _ 1, kk_ _ 4, kk_ _ 2,
    kk_ _ 1, kk_ _ 7, kk_ _ 17, kk_ _ 1, kk_ _ 3, kk_ _ 5, kk_ _ 3, kk_ _ 4, kk_ _ 9, kk_ _ 3,
    kk_ _ 4, kk_ _ 3, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 2, kk_ _ 3, kk_ _ 12, kk_ _ 3, kk_ _ 1,
    kk_ _ 2, kk_ _ 2, kk_ _ 4, kk_ _ 5, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 6, kk_ _ 1, kk_ _ 2,
    kk_ _ 6, kk_ _ 7, kk_ _ 14, kk_ _ 1, kk_ _ 7, kk_ _ 5, kk_ _ 2, kk_ _ 6, kk_ _ 3, kk_ _ 6,
    kk_ _ 1, kk_ _ 8, kk_ _ 1, kk_ _ 9, kk_ _ 11, kk_ _ 2, kk_ _ 10, kk_ _ 5, kk_ _ 1, kk_ _ 1,
    kk_ _ 6, kk_ _ 3, kk_ _ 1, kk_ _ 3, kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 10, kk_ _ 3, kk_ _ 2,
    kk_ _ 2, kk_ _ 9, kk_ _ 2, kk_ _ 1, kk_ _ 6, kk_ _ 3, kk_ _ 2, kk_ _ 1, kk_ _ 14, kk_ _ 5,
    kk_ _ 1, kk_ _ 2, kk_ _ 11, kk_ _ 3, kk_ _ 3, kk_ _ 4, kk_ _ 7, kk_ _ 2, kk_ _ 4, kk_ _ 10,
    kk_ _ 2, kk_ _ 10, kk_ _ 4, kk_ _ 9, kk_ _ 1, kk_ _ 3, kk_ _ 5, kk_ _ 7, kk_ _ 4, kk_ _ 2,
    kk_ _ 6, kk_ _ 4, kk_ _ 2, kk_ _ 6, kk_ _ 1, kk_ _ 8, kk_ _ 2, kk_ _ 1, kk_ _ 5, kk_ _ 3,
    kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 19, kk_ _ 2, kk_ _ 5, kk_ _ 7, kk_ _ 6, kk_ _ 4, kk_ _ 3,
    kk_ _ 2, kk_ _ 8, kk_ _ 12, kk_ _ 3, kk_ _ 1, kk_ _ 3, kk_ _ 8, kk_ _ 1, kk_ _ 1, kk_ _ 2,
    kk_ _ 2, kk_ _ 10, kk_ _ 9, kk_ _ 8, kk_ _ 1, kk_ _ 2, kk_ _ 4, kk_ _ 10, kk_ _ 24, kk_ _ 2,
    kk_ _ 4, kk_ _ 2, kk_ _ 2, kk_ _ 6, kk_ _ 3, kk_ _ 1, kk_ _ 3, kk_ _ 2, kk_ _ 3, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 4, kk_ _ 3, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 5, kk_ _ 9, kk_ _ 5,
    kk_ _ 1, kk_ _ 4, kk_ _ 12, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 4, kk_ _ 1, kk_ _ 6, kk_ _ 1,
    kk_ _ 9, kk_ _ 5, kk_ _ 6, kk_ _ 6, kk_ _ 2, kk_ _ 4, kk_ _ 7, kk_ _ 2, kk_ _ 1, kk_ _ 6,
    kk_ _ 5, kk_ _ 8, kk_ _ 10, kk_ _ 3, kk_ _ 1, kk_ _ 7, kk_ _ 12, kk_ _ 4, kk_ _ 1, kk_ _ 15,
    kk_ _ 5, kk_ _ 3, kk_ _ 6, kk_ _ 9, kk_ _ 1, kk_ _ 5, kk_ _ 7, kk_ _ 15, kk_ _ 5, kk_ _ 1,
    kk_ _ 3, kk_ _ 3, kk_ _ 5, kk_ _ 1, kk_ _ 3, kk_ _ 2, kk_ _ 4, kk_ _ 5, kk_ _ 1, kk_ _ 6,
    kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 5, kk_ _ 5, kk_ _ 7, kk_ _ 2, kk_ _ 1, kk_ _ 3, kk_ _ 12,
    kk_ _ 1, kk_ _ 7, kk_ _ 6, kk_ _ 1, kk_ _ 1, kk_ _ 5, kk_ _ 2, kk_ _ 1, kk_ _ 11, kk_ _ 3,
    kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 6, kk_ _ 18, kk_ _ 2, kk_ _ 3, kk_ _ 9, kk_ _ 3, kk_ _ 1,
    kk_ _ 3, kk_ _ 2, kk_ _ 4, kk_ _ 6, kk_ _ 5, kk_ _ 1, kk_ _ 8, kk_ _ 1, kk_ _ 16, kk_ _ 3,
    kk_ _ 4, kk_ _ 3, kk_ _ 2, kk_ _ 4, kk_ _ 15, kk_ _ 15, kk_ _ 7, kk_ _ 1, kk_ _ 9, kk_ _ 2,
    kk_ _ 1, kk_ _ 2, kk_ _ 2, kk_ _ 9, kk_ _ 6, kk_ _ 4, kk_ _ 3, kk_ _ 2, kk_ _ 1, kk_ _ 1,
    kk_ _ 3, kk_ _ 10, kk_ _ 12, kk_ _ 9, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 2, kk_ _ 1, kk_ _ 6,
    kk_ _ 1, kk_ _ 4, kk_ _ 9, kk_ _ 1, kk_ _ 3, kk_ _ 6, kk_ _ 7, kk_ _ 4, kk_ _ 5, kk_ _ 6,
    kk_ _ 6, kk_ _ 3, kk_ _ 7, kk_ _ 4, kk_ _ 2, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 9, kk_ _ 1,
    kk_ _ 2]

end OMA.Sol_OeisA34693_exists_k_R1_H2_R2_H2_R1_H3

open OMA.Sol_OeisA34693_exists_k_R1_H2_R2_H2_R1_H3 in
theorem OMA.solution : OMA.R_OeisA34693_exists_k_R1_H2_R2_H2_R1.H3 := by
  intro n h1 h2
  by_cases c2501 : n ≤ 3000
  · exact C2501 n (by omega) c2501
  exact C3001 n (by omega) h2
