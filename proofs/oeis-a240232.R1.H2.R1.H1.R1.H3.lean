import OMAReductions.R_oeis_a240232_R1_H2_R1_H1_R1

namespace OMA.Sol_oeis_a240232_R1_H2_R1_H1_R1_H3

theorem kk_ (p a : ℕ) (h : 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by refine ⟨by norm_num, by norm_num, by norm_num⟩) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := ⟨a, h⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6001 : ∀ p : ℕ, 6001 ≤ p → p ≤ 6500 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [kk_ _ 18, kk_ _ 6, kk_ _ 36, kk_ _ 16, kk_ _ 42, kk_ _ 30, kk_ _ 30, kk_ _ 10, kk_ _ 88,
    kk_ _ 84, kk_ _ 126, kk_ _ 12, kk_ _ 36, kk_ _ 18, kk_ _ 54, kk_ _ 48, kk_ _ 22, kk_ _ 60,
    kk_ _ 6, kk_ _ 30, kk_ _ 6, kk_ _ 6, kk_ _ 6, kk_ _ 24, kk_ _ 132, kk_ _ 30, kk_ _ 30,
    kk_ _ 72, kk_ _ 52, kk_ _ 126, kk_ _ 10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6501 : ∀ p : ℕ, 6501 ≤ p → p ≤ 7000 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [kk_ _ 180, kk_ _ 22, kk_ _ 10, kk_ _ 90, kk_ _ 30, kk_ _ 120, kk_ _ 22, kk_ _ 6,
    kk_ _ 30, kk_ _ 6, kk_ _ 12, kk_ _ 60, kk_ _ 52, kk_ _ 28, kk_ _ 42, kk_ _ 66, kk_ _ 166,
    kk_ _ 34, kk_ _ 40, kk_ _ 78, kk_ _ 30, kk_ _ 12, kk_ _ 48, kk_ _ 30, kk_ _ 22, kk_ _ 6,
    kk_ _ 6, kk_ _ 4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7001 : ∀ p : ℕ, 7001 ≤ p → p ≤ 7500 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [kk_ _ 120, kk_ _ 66, kk_ _ 22, kk_ _ 40, kk_ _ 12, kk_ _ 336, kk_ _ 48, kk_ _ 16,
    kk_ _ 18, kk_ _ 24, kk_ _ 78, kk_ _ 60, kk_ _ 54, kk_ _ 24, kk_ _ 22, kk_ _ 30, kk_ _ 16,
    kk_ _ 108, kk_ _ 42, kk_ _ 18, kk_ _ 16, kk_ _ 18, kk_ _ 42, kk_ _ 10, kk_ _ 6, kk_ _ 10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7501 : ∀ p : ℕ, 7501 ≤ p → p ≤ 8000 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [kk_ _ 24, kk_ _ 12, kk_ _ 12, kk_ _ 6, kk_ _ 10, kk_ _ 16, kk_ _ 4, kk_ _ 66, kk_ _ 138,
    kk_ _ 286, kk_ _ 42, kk_ _ 18, kk_ _ 30, kk_ _ 6, kk_ _ 6, kk_ _ 136, kk_ _ 6, kk_ _ 66,
    kk_ _ 28, kk_ _ 24, kk_ _ 6, kk_ _ 48, kk_ _ 36, kk_ _ 24, kk_ _ 34, kk_ _ 132, kk_ _ 6,
    kk_ _ 4, kk_ _ 12, kk_ _ 60, kk_ _ 18]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8001 : ∀ p : ℕ, 8001 ≤ p → p ≤ 8500 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [kk_ _ 102, kk_ _ 22, kk_ _ 6, kk_ _ 42, kk_ _ 6, kk_ _ 12, kk_ _ 24, kk_ _ 60, kk_ _ 102,
    kk_ _ 150, kk_ _ 12, kk_ _ 66, kk_ _ 30, kk_ _ 6, kk_ _ 22, kk_ _ 18, kk_ _ 84, kk_ _ 66,
    kk_ _ 12, kk_ _ 40, kk_ _ 16, kk_ _ 18, kk_ _ 12, kk_ _ 148, kk_ _ 18, kk_ _ 40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8501 : ∀ p : ℕ, 8501 ≤ p → p ≤ 9000 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [kk_ _ 360, kk_ _ 30, kk_ _ 120, kk_ _ 6, kk_ _ 54, kk_ _ 16, kk_ _ 12, kk_ _ 18,
    kk_ _ 78, kk_ _ 6, kk_ _ 78, kk_ _ 4, kk_ _ 60, kk_ _ 18, kk_ _ 138, kk_ _ 28, kk_ _ 4,
    kk_ _ 96, kk_ _ 66, kk_ _ 76, kk_ _ 46, kk_ _ 24, kk_ _ 18, kk_ _ 276, kk_ _ 48, kk_ _ 22,
    kk_ _ 18, kk_ _ 10, kk_ _ 42]

end OMA.Sol_oeis_a240232_R1_H2_R1_H1_R1_H3

open OMA.Sol_oeis_a240232_R1_H2_R1_H1_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a240232_R1_H2_R1_H1_R1.H3 := by
  intro p h1 h2 x0 x1
  by_cases c6001 : p ≤ 6500
  · exact C6001 p (by omega) c6001 x0 x1
  by_cases c6501 : p ≤ 7000
  · exact C6501 p (by omega) c6501 x0 x1
  by_cases c7001 : p ≤ 7500
  · exact C7001 p (by omega) c7001 x0 x1
  by_cases c7501 : p ≤ 8000
  · exact C7501 p (by omega) c7501 x0 x1
  by_cases c8001 : p ≤ 8500
  · exact C8001 p (by omega) c8001 x0 x1
  exact C8501 p (by omega) h2 x0 x1
