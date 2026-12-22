import OMAReductions.R_OeisA234809_conjecture_R1_H2_R2_H1_R1

namespace OMA.Sol_OeisA234809_conjecture_R1_H2_R2_H1_R1_H2

theorem kk_ (n m : ℕ) (h : 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) :
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := ⟨m, h⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10001 : ∀ n : ℕ, 10001 ≤ n → n ≤ 10500 → Even n → 
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [kk_ _ 15, kk_ _ 32, kk_ _ 17, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5,
    kk_ _ 6, kk_ _ 8, kk_ _ 8, kk_ _ 27, kk_ _ 11, kk_ _ 11, kk_ _ 12, kk_ _ 53, kk_ _ 15, kk_ _ 1,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5, kk_ _ 6, kk_ _ 8, kk_ _ 8, kk_ _ 42, kk_ _ 11,
    kk_ _ 11, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 57, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8,
    kk_ _ 5, kk_ _ 6, kk_ _ 11, kk_ _ 8, kk_ _ 15, kk_ _ 20, kk_ _ 11, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 33,
    kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 18, kk_ _ 1,
    kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 12, kk_ _ 5, kk_ _ 6, kk_ _ 15, kk_ _ 8, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 21,
    kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 27, kk_ _ 5, kk_ _ 6, kk_ _ 48, kk_ _ 8,
    kk_ _ 15, kk_ _ 33, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 12, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 5, kk_ _ 5, kk_ _ 6, kk_ _ 8, kk_ _ 8, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 12, kk_ _ 5,
    kk_ _ 6, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 27, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 5, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 15, kk_ _ 5, kk_ _ 6, kk_ _ 12, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 11, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 17, kk_ _ 5,
    kk_ _ 6, kk_ _ 20, kk_ _ 8, kk_ _ 15, kk_ _ 26, kk_ _ 11, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 15,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 5, kk_ _ 6, kk_ _ 11, kk_ _ 8, kk_ _ 42, kk_ _ 38,
    kk_ _ 11, kk_ _ 12, kk_ _ 17, kk_ _ 18, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 6, kk_ _ 5, kk_ _ 6, kk_ _ 45, kk_ _ 8, kk_ _ 11, kk_ _ 12, kk_ _ 1, kk_ _ 2, kk_ _ 1,
    kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 5, kk_ _ 6, kk_ _ 12, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 11, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 18, kk_ _ 5, kk_ _ 6,
    kk_ _ 1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10501 : ∀ n : ℕ, 10501 ≤ n → n ≤ 11000 → Even n → 
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 11, kk_ _ 5, kk_ _ 6, kk_ _ 20, kk_ _ 8, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5,
    kk_ _ 5, kk_ _ 6, kk_ _ 8, kk_ _ 8, kk_ _ 18, kk_ _ 11, kk_ _ 11, kk_ _ 12, kk_ _ 35, kk_ _ 15,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 18, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 5, kk_ _ 6,
    kk_ _ 11, kk_ _ 8, kk_ _ 27, kk_ _ 50, kk_ _ 11, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 15, kk_ _ 1,
    kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 12, kk_ _ 5, kk_ _ 6, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 5, kk_ _ 6,
    kk_ _ 12, kk_ _ 8, kk_ _ 11, kk_ _ 12, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6,
    kk_ _ 5, kk_ _ 6, kk_ _ 21, kk_ _ 8, kk_ _ 11, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5,
    kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 12, kk_ _ 5, kk_ _ 6, kk_ _ 12, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 11, kk_ _ 5, kk_ _ 6, kk_ _ 17, kk_ _ 8, kk_ _ 21, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 20,
    kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 18, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 5,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 18, kk_ _ 5, kk_ _ 6, kk_ _ 12, kk_ _ 8, kk_ _ 18, kk_ _ 15,
    kk_ _ 11, kk_ _ 12, kk_ _ 18, kk_ _ 68, kk_ _ 15, kk_ _ 21, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 32, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 5, kk_ _ 6,
    kk_ _ 11, kk_ _ 8, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5,
    kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 17, kk_ _ 5,
    kk_ _ 6, kk_ _ 17, kk_ _ 8, kk_ _ 12, kk_ _ 20, kk_ _ 11, kk_ _ 12, kk_ _ 26, kk_ _ 17,
    kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 27,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 5, kk_ _ 6, kk_ _ 11, kk_ _ 8, kk_ _ 1, kk_ _ 2,
    kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2,
    kk_ _ 3, kk_ _ 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C11001 : ∀ n : ℕ, 11001 ≤ n → n ≤ 11500 → Even n → 
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 12, kk_ _ 5, kk_ _ 6, kk_ _ 12, kk_ _ 8,
    kk_ _ 17, kk_ _ 15, kk_ _ 11, kk_ _ 12, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 21, kk_ _ 5, kk_ _ 6,
    kk_ _ 27, kk_ _ 8, kk_ _ 21, kk_ _ 27, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 26, kk_ _ 5, kk_ _ 1,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5,
    kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 15, kk_ _ 5, kk_ _ 6, kk_ _ 12, kk_ _ 8, kk_ _ 12, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 1,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 11,
    kk_ _ 5, kk_ _ 6, kk_ _ 26, kk_ _ 8, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 20, kk_ _ 5,
    kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 5, kk_ _ 6, kk_ _ 15, kk_ _ 8, kk_ _ 11, kk_ _ 12, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 17, kk_ _ 5, kk_ _ 6, kk_ _ 17, kk_ _ 8, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 12, kk_ _ 5, kk_ _ 6, kk_ _ 15, kk_ _ 8, kk_ _ 17, kk_ _ 18, kk_ _ 11, kk_ _ 12,
    kk_ _ 21, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2,
    kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 5,
    kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 17, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8,
    kk_ _ 5, kk_ _ 6, kk_ _ 11, kk_ _ 8, kk_ _ 15, kk_ _ 35, kk_ _ 11, kk_ _ 1, kk_ _ 1, kk_ _ 2,
    kk_ _ 3, kk_ _ 5, kk_ _ 5, kk_ _ 6, kk_ _ 8, kk_ _ 8, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 12,
    kk_ _ 5, kk_ _ 6, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 11, kk_ _ 5, kk_ _ 1, kk_ _ 2,
    kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 12, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 18, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 57, kk_ _ 5, kk_ _ 6, kk_ _ 27,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 5,
    kk_ _ 6, kk_ _ 12, kk_ _ 8, kk_ _ 11, kk_ _ 12, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 6, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 1, kk_ _ 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C11501 : ∀ n : ℕ, 11501 ≤ n → n ≤ 12000 → Even n → 
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 11, kk_ _ 5, kk_ _ 6, kk_ _ 17, kk_ _ 8,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 12, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 5, kk_ _ 6,
    kk_ _ 11, kk_ _ 8, kk_ _ 21, kk_ _ 32, kk_ _ 11, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5,
    kk_ _ 5, kk_ _ 6, kk_ _ 8, kk_ _ 8, kk_ _ 21, kk_ _ 11, kk_ _ 11, kk_ _ 12, kk_ _ 53, kk_ _ 15,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 18, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 5, kk_ _ 6, kk_ _ 12, kk_ _ 8, kk_ _ 11, kk_ _ 12, kk_ _ 1,
    kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 12, kk_ _ 5, kk_ _ 6, kk_ _ 15, kk_ _ 8, kk_ _ 15, kk_ _ 18, kk_ _ 11, kk_ _ 12, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 57, kk_ _ 5, kk_ _ 6, kk_ _ 27, kk_ _ 8, kk_ _ 21, kk_ _ 42, kk_ _ 1,
    kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 5,
    kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5, kk_ _ 6, kk_ _ 8, kk_ _ 8, kk_ _ 1,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 11,
    kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 17, kk_ _ 5, kk_ _ 6, kk_ _ 20, kk_ _ 8,
    kk_ _ 15, kk_ _ 32, kk_ _ 11, kk_ _ 12, kk_ _ 26, kk_ _ 20, kk_ _ 15, kk_ _ 38, kk_ _ 17,
    kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 27,
    kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2,
    kk_ _ 3, kk_ _ 21, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 1, kk_ _ 2,
    kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 5, kk_ _ 6, kk_ _ 11, kk_ _ 8, kk_ _ 12,
    kk_ _ 26, kk_ _ 11, kk_ _ 12, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 5,
    kk_ _ 6, kk_ _ 21, kk_ _ 8, kk_ _ 11, kk_ _ 12, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 32, kk_ _ 5,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 15,
    kk_ _ 5, kk_ _ 6, kk_ _ 18, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2,
    kk_ _ 3, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2,
    kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 17, kk_ _ 5, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 5, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 12, kk_ _ 5,
    kk_ _ 6, kk_ _ 15]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C12001 : ∀ n : ℕ, 12001 ≤ n → n ≤ 12500 → Even n → 
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [kk_ _ 8, kk_ _ 12, kk_ _ 18, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6,
    kk_ _ 5, kk_ _ 6, kk_ _ 27, kk_ _ 8, kk_ _ 11, kk_ _ 12, kk_ _ 11, kk_ _ 12, kk_ _ 15, kk_ _ 1,
    kk_ _ 2, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 5,
    kk_ _ 6, kk_ _ 11, kk_ _ 8, kk_ _ 12, kk_ _ 41, kk_ _ 11, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 5, kk_ _ 5, kk_ _ 6, kk_ _ 8, kk_ _ 8, kk_ _ 21, kk_ _ 11, kk_ _ 11, kk_ _ 12, kk_ _ 1,
    kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 15, kk_ _ 5, kk_ _ 6, kk_ _ 12, kk_ _ 8, kk_ _ 12, kk_ _ 15,
    kk_ _ 11, kk_ _ 12, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 42, kk_ _ 1,
    kk_ _ 2, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5, kk_ _ 6, kk_ _ 8, kk_ _ 8,
    kk_ _ 12, kk_ _ 11, kk_ _ 11, kk_ _ 12, kk_ _ 20, kk_ _ 15, kk_ _ 15, kk_ _ 17, kk_ _ 17,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 27, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 8, kk_ _ 5, kk_ _ 6, kk_ _ 11, kk_ _ 8, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 12, kk_ _ 5,
    kk_ _ 6, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5, kk_ _ 1, kk_ _ 1, kk_ _ 2,
    kk_ _ 3, kk_ _ 5, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 12,
    kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8,
    kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 20, kk_ _ 5, kk_ _ 6, kk_ _ 17, kk_ _ 8,
    kk_ _ 15, kk_ _ 20, kk_ _ 11, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 18,
    kk_ _ 5, kk_ _ 6, kk_ _ 21, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 5,
    kk_ _ 6, kk_ _ 42, kk_ _ 8, kk_ _ 11, kk_ _ 12, kk_ _ 11, kk_ _ 12, kk_ _ 15, kk_ _ 1, kk_ _ 2,
    kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 11, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2,
    kk_ _ 3, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 5, kk_ _ 6, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 26, kk_ _ 5, kk_ _ 6, kk_ _ 17, kk_ _ 8, kk_ _ 1, kk_ _ 2,
    kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 1, kk_ _ 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C12501 : ∀ n : ℕ, 12501 ≤ n → n ≤ 13000 → Even n → 
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 12, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 11, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 12, kk_ _ 5, kk_ _ 6,
    kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 11, kk_ _ 5, kk_ _ 6, kk_ _ 20, kk_ _ 8, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 12, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 35, kk_ _ 5,
    kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 20, kk_ _ 5, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 5, kk_ _ 6, kk_ _ 11, kk_ _ 8, kk_ _ 12, kk_ _ 1,
    kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 15, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 21,
    kk_ _ 5, kk_ _ 6, kk_ _ 33, kk_ _ 8, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 42, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 11, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 12, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 5, kk_ _ 6, kk_ _ 11, kk_ _ 8, kk_ _ 18,
    kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 5, kk_ _ 6, kk_ _ 18, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 41, kk_ _ 5, kk_ _ 6, kk_ _ 17, kk_ _ 8,
    kk_ _ 12, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 38, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 18,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 18, kk_ _ 5,
    kk_ _ 6, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 5,
    kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 20, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 20, kk_ _ 5, kk_ _ 6, kk_ _ 38, kk_ _ 8, kk_ _ 15, kk_ _ 26, kk_ _ 11, kk_ _ 12,
    kk_ _ 35, kk_ _ 20, kk_ _ 15, kk_ _ 32, kk_ _ 17, kk_ _ 18, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2,
    kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 27, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 5, kk_ _ 6, kk_ _ 15,
    kk_ _ 8, kk_ _ 11, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 15, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2,
    kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 57, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2,
    kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 5, kk_ _ 6, kk_ _ 12,
    kk_ _ 8, kk_ _ 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C13001 : ∀ n : ℕ, 13001 ≤ n → n ≤ 13500 → Even n → 
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5, kk_ _ 6,
    kk_ _ 8, kk_ _ 8, kk_ _ 12, kk_ _ 11, kk_ _ 11, kk_ _ 12, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2,
    kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 12, kk_ _ 5, kk_ _ 6,
    kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 11, kk_ _ 5, kk_ _ 6, kk_ _ 17, kk_ _ 8, kk_ _ 57,
    kk_ _ 17, kk_ _ 11, kk_ _ 12, kk_ _ 20, kk_ _ 21, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1,
    kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 12, kk_ _ 5, kk_ _ 6,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 18, kk_ _ 5, kk_ _ 6, kk_ _ 21,
    kk_ _ 8, kk_ _ 12, kk_ _ 27, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 1,
    kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2,
    kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 5, kk_ _ 6, kk_ _ 12,
    kk_ _ 8, kk_ _ 11, kk_ _ 12, kk_ _ 11, kk_ _ 12, kk_ _ 15, kk_ _ 26, kk_ _ 15, kk_ _ 1,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 27, kk_ _ 5,
    kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 5,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 42, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 5, kk_ _ 6,
    kk_ _ 11, kk_ _ 8, kk_ _ 18, kk_ _ 35, kk_ _ 11, kk_ _ 12, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 32, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 6, kk_ _ 5, kk_ _ 6, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5, kk_ _ 6, kk_ _ 8, kk_ _ 8, kk_ _ 15, kk_ _ 11,
    kk_ _ 11, kk_ _ 12, kk_ _ 17, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 18, kk_ _ 5, kk_ _ 6,
    kk_ _ 21, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 11, kk_ _ 5, kk_ _ 6, kk_ _ 32, kk_ _ 8, kk_ _ 1,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1,
    kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 5, kk_ _ 6, kk_ _ 12, kk_ _ 8, kk_ _ 11,
    kk_ _ 12, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 26, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 18, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 27, kk_ _ 5, kk_ _ 6,
    kk_ _ 1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C13501 : ∀ n : ℕ, 13501 ≤ n → n ≤ 14000 → Even n → 
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [kk_ _ 2, kk_ _ 3, kk_ _ 15, kk_ _ 5, kk_ _ 6, kk_ _ 18, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 11, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 27, kk_ _ 5, kk_ _ 6, kk_ _ 12, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 11, kk_ _ 5, kk_ _ 6, kk_ _ 26, kk_ _ 8, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 12, kk_ _ 5, kk_ _ 6, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 11, kk_ _ 5, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 87, kk_ _ 5, kk_ _ 6, kk_ _ 12, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 26, kk_ _ 5, kk_ _ 6, kk_ _ 17, kk_ _ 8, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 11, kk_ _ 5, kk_ _ 6, kk_ _ 17, kk_ _ 8, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 12, kk_ _ 5,
    kk_ _ 6, kk_ _ 15, kk_ _ 8, kk_ _ 17, kk_ _ 18, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 32, kk_ _ 5,
    kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5,
    kk_ _ 5, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 5,
    kk_ _ 6, kk_ _ 11, kk_ _ 8, kk_ _ 12, kk_ _ 20, kk_ _ 11, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1,
    kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 5, kk_ _ 6, kk_ _ 27, kk_ _ 8,
    kk_ _ 11, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 5,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 42, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 5, kk_ _ 6,
    kk_ _ 11, kk_ _ 8, kk_ _ 18, kk_ _ 32, kk_ _ 11, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5,
    kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 21, kk_ _ 5, kk_ _ 6, kk_ _ 12, kk_ _ 8, kk_ _ 15,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 18, kk_ _ 5, kk_ _ 6, kk_ _ 21, kk_ _ 1, kk_ _ 2, kk_ _ 1,
    kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 5, kk_ _ 6, kk_ _ 12, kk_ _ 8,
    kk_ _ 11, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 21, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 5, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 5, kk_ _ 5, kk_ _ 6, kk_ _ 8, kk_ _ 8, kk_ _ 15, kk_ _ 11, kk_ _ 11, kk_ _ 12, kk_ _ 26,
    kk_ _ 15, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 5, kk_ _ 6,
    kk_ _ 87, kk_ _ 8, kk_ _ 11, kk_ _ 12, kk_ _ 11, kk_ _ 12, kk_ _ 15, kk_ _ 32, kk_ _ 15,
    kk_ _ 1, kk_ _ 1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C14001 : ∀ n : ℕ, 14001 ≤ n → n ≤ 14500 → Even n → 
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5,
    kk_ _ 6, kk_ _ 8, kk_ _ 8, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6,
    kk_ _ 5, kk_ _ 6, kk_ _ 18, kk_ _ 8, kk_ _ 11, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2,
    kk_ _ 3, kk_ _ 18, kk_ _ 5, kk_ _ 6, kk_ _ 21, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 11, kk_ _ 5,
    kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 5, kk_ _ 6, kk_ _ 15,
    kk_ _ 8, kk_ _ 11, kk_ _ 12, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 17, kk_ _ 5, kk_ _ 6, kk_ _ 17,
    kk_ _ 8, kk_ _ 21, kk_ _ 20, kk_ _ 11, kk_ _ 12, kk_ _ 26, kk_ _ 26, kk_ _ 15, kk_ _ 26,
    kk_ _ 17, kk_ _ 18, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 12, kk_ _ 5, kk_ _ 6, kk_ _ 12, kk_ _ 1, kk_ _ 2, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 5, kk_ _ 6, kk_ _ 21, kk_ _ 8, kk_ _ 11, kk_ _ 12, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 26, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 21, kk_ _ 5, kk_ _ 6,
    kk_ _ 12, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 11, kk_ _ 5, kk_ _ 6, kk_ _ 38, kk_ _ 8, kk_ _ 21,
    kk_ _ 17, kk_ _ 11, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5,
    kk_ _ 5, kk_ _ 6, kk_ _ 8, kk_ _ 8, kk_ _ 48, kk_ _ 11, kk_ _ 11, kk_ _ 12, kk_ _ 17, kk_ _ 15,
    kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 20, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 26, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 15, kk_ _ 5, kk_ _ 6, kk_ _ 12, kk_ _ 8,
    kk_ _ 20, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 5, kk_ _ 6,
    kk_ _ 45, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 17, kk_ _ 5, kk_ _ 6,
    kk_ _ 17, kk_ _ 8, kk_ _ 12, kk_ _ 20, kk_ _ 11, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 15, kk_ _ 5,
    kk_ _ 6, kk_ _ 18, kk_ _ 8, kk_ _ 20, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5,
    kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6,
    kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 11, kk_ _ 5, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5,
    kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 11, kk_ _ 5, kk_ _ 6, kk_ _ 26, kk_ _ 8, kk_ _ 15,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 20, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 18, kk_ _ 5,
    kk_ _ 6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C14501 : ∀ n : ℕ, 14501 ≤ n → n ≤ 15000 → Even n → 
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [kk_ _ 12, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 11, kk_ _ 5, kk_ _ 6, kk_ _ 35, kk_ _ 8,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 12, kk_ _ 5, kk_ _ 6, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1,
    kk_ _ 2, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5, kk_ _ 6, kk_ _ 8, kk_ _ 8,
    kk_ _ 12, kk_ _ 11, kk_ _ 11, kk_ _ 12, kk_ _ 20, kk_ _ 15, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 5, kk_ _ 5, kk_ _ 6, kk_ _ 8, kk_ _ 8, kk_ _ 27, kk_ _ 11, kk_ _ 11, kk_ _ 12, kk_ _ 35,
    kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 27, kk_ _ 5, kk_ _ 6, kk_ _ 12, kk_ _ 1, kk_ _ 2, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 12, kk_ _ 5,
    kk_ _ 6, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 11, kk_ _ 5, kk_ _ 6, kk_ _ 20, kk_ _ 8,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 12, kk_ _ 5, kk_ _ 6, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 87, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1,
    kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6,
    kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 5, kk_ _ 6, kk_ _ 15, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 11, kk_ _ 5, kk_ _ 6, kk_ _ 20, kk_ _ 8, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 12, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6,
    kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 12, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8,
    kk_ _ 5, kk_ _ 6, kk_ _ 11, kk_ _ 8, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 18, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 18, kk_ _ 5, kk_ _ 6, kk_ _ 12, kk_ _ 8, kk_ _ 12, kk_ _ 15, kk_ _ 11,
    kk_ _ 12, kk_ _ 18, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 20, kk_ _ 5,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 12, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 18, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 15, kk_ _ 5,
    kk_ _ 6, kk_ _ 18, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 11, kk_ _ 5, kk_ _ 6, kk_ _ 20, kk_ _ 8,
    kk_ _ 27]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C15001 : ∀ n : ℕ, 15001 ≤ n → n ≤ 15500 → Even n → 
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [kk_ _ 17, kk_ _ 11, kk_ _ 12, kk_ _ 20, kk_ _ 21, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 5, kk_ _ 6, kk_ _ 42, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 11,
    kk_ _ 5, kk_ _ 6, kk_ _ 38, kk_ _ 8, kk_ _ 18, kk_ _ 17, kk_ _ 11, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8,
    kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 12, kk_ _ 5, kk_ _ 6,
    kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 11, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 18, kk_ _ 5,
    kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 15, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 21, kk_ _ 5, kk_ _ 6, kk_ _ 33, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 17, kk_ _ 5, kk_ _ 6, kk_ _ 20, kk_ _ 8, kk_ _ 12, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 26, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 12, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 5, kk_ _ 6, kk_ _ 11, kk_ _ 8, kk_ _ 21,
    kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 5, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 20, kk_ _ 5, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5,
    kk_ _ 5, kk_ _ 6, kk_ _ 8, kk_ _ 8, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 35, kk_ _ 5,
    kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8,
    kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 18, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 15, kk_ _ 5, kk_ _ 6, kk_ _ 18, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 11, kk_ _ 5, kk_ _ 6,
    kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8,
    kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 15, kk_ _ 5, kk_ _ 6, kk_ _ 18, kk_ _ 8, kk_ _ 12, kk_ _ 21, kk_ _ 1, kk_ _ 2, kk_ _ 1,
    kk_ _ 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C15501 : ∀ n : ℕ, 15501 ≤ n → n ≤ 16000 → Even n → 
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [kk_ _ 3, kk_ _ 6, kk_ _ 5, kk_ _ 6, kk_ _ 42, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 11,
    kk_ _ 5, kk_ _ 6, kk_ _ 26, kk_ _ 8, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 12, kk_ _ 5, kk_ _ 6,
    kk_ _ 15, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 11, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 33,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 8, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 18, kk_ _ 5,
    kk_ _ 6, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5, kk_ _ 6, kk_ _ 8, kk_ _ 8,
    kk_ _ 21, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 17, kk_ _ 5, kk_ _ 6,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 38, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 15, kk_ _ 5,
    kk_ _ 6, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5,
    kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6,
    kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 5, kk_ _ 6, kk_ _ 15, kk_ _ 8,
    kk_ _ 11, kk_ _ 12, kk_ _ 11, kk_ _ 12, kk_ _ 15, kk_ _ 20, kk_ _ 15, kk_ _ 18, kk_ _ 17,
    kk_ _ 18, kk_ _ 21, kk_ _ 20, kk_ _ 21, kk_ _ 33, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 1, kk_ _ 2,
    kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 12,
    kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2,
    kk_ _ 3, kk_ _ 21, kk_ _ 5, kk_ _ 6, kk_ _ 27, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 15,
    kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 11, kk_ _ 5, kk_ _ 6, kk_ _ 17,
    kk_ _ 8, kk_ _ 12, kk_ _ 17, kk_ _ 11, kk_ _ 12, kk_ _ 20, kk_ _ 17, kk_ _ 15, kk_ _ 26,
    kk_ _ 17, kk_ _ 18, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 32, kk_ _ 5, kk_ _ 6, kk_ _ 32, kk_ _ 8,
    kk_ _ 27, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 1, kk_ _ 2, kk_ _ 3,
    kk_ _ 5, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 1, kk_ _ 2, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 6, kk_ _ 5, kk_ _ 6,
    kk_ _ 12, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 11, kk_ _ 5, kk_ _ 6, kk_ _ 32, kk_ _ 8, kk_ _ 18,
    kk_ _ 17, kk_ _ 11, kk_ _ 1, kk_ _ 2, kk_ _ 3, kk_ _ 15, kk_ _ 5, kk_ _ 6, kk_ _ 1, kk_ _ 1,
    kk_ _ 2, kk_ _ 3, kk_ _ 5, kk_ _ 5, kk_ _ 6, kk_ _ 8, kk_ _ 8, kk_ _ 27, kk_ _ 1, kk_ _ 2,
    kk_ _ 3, kk_ _ 20, kk_ _ 5]

end OMA.Sol_OeisA234809_conjecture_R1_H2_R2_H1_R1_H2

open OMA.Sol_OeisA234809_conjecture_R1_H2_R2_H1_R1_H2 in
theorem OMA.solution : OMA.R_OeisA234809_conjecture_R1_H2_R2_H1_R1.H2 := by
  intro n h1 h2 x0
  by_cases c10001 : n ≤ 10500
  · exact C10001 n (by omega) c10001 x0
  by_cases c10501 : n ≤ 11000
  · exact C10501 n (by omega) c10501 x0
  by_cases c11001 : n ≤ 11500
  · exact C11001 n (by omega) c11001 x0
  by_cases c11501 : n ≤ 12000
  · exact C11501 n (by omega) c11501 x0
  by_cases c12001 : n ≤ 12500
  · exact C12001 n (by omega) c12001 x0
  by_cases c12501 : n ≤ 13000
  · exact C12501 n (by omega) c12501 x0
  by_cases c13001 : n ≤ 13500
  · exact C13001 n (by omega) c13001 x0
  by_cases c13501 : n ≤ 14000
  · exact C13501 n (by omega) c13501 x0
  by_cases c14001 : n ≤ 14500
  · exact C14001 n (by omega) c14001 x0
  by_cases c14501 : n ≤ 15000
  · exact C14501 n (by omega) c14501 x0
  by_cases c15001 : n ≤ 15500
  · exact C15001 n (by omega) c15001 x0
  exact C15501 n (by omega) h2 x0
