import OMAReductions.R_oeis_a240232_R1_H2_R1_H1_R1

namespace OMA.Sol_oeis_a240232_R1_H2_R1_H1_R1_H1

theorem kk_ (p a : ℕ) (h : 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by refine ⟨by norm_num, by norm_num, by norm_num⟩) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := ⟨a, h⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C301 : ∀ p : ℕ, 301 ≤ p → p ≤ 800 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [kk_ _ 36, kk_ _ 30, kk_ _ 16, kk_ _ 10, kk_ _ 6, kk_ _ 6, kk_ _ 30, kk_ _ 12, kk_ _ 30,
    kk_ _ 10, kk_ _ 10, kk_ _ 24, kk_ _ 12, kk_ _ 10, kk_ _ 30, kk_ _ 12, kk_ _ 66, kk_ _ 6,
    kk_ _ 6, kk_ _ 78, kk_ _ 10, kk_ _ 48, kk_ _ 16, kk_ _ 18, kk_ _ 24, kk_ _ 6, kk_ _ 24,
    kk_ _ 90, kk_ _ 10, kk_ _ 42, kk_ _ 120, kk_ _ 10, kk_ _ 6, kk_ _ 4, kk_ _ 120, kk_ _ 18,
    kk_ _ 36, kk_ _ 12]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C801 : ∀ p : ℕ, 801 ≤ p → p ≤ 1300 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [kk_ _ 12, kk_ _ 6, kk_ _ 10, kk_ _ 10, kk_ _ 24, kk_ _ 10, kk_ _ 60, kk_ _ 42, kk_ _ 4,
    kk_ _ 6, kk_ _ 18, kk_ _ 6, kk_ _ 22, kk_ _ 10, kk_ _ 6, kk_ _ 40, kk_ _ 6, kk_ _ 12, kk_ _ 36,
    kk_ _ 22, kk_ _ 4, kk_ _ 54, kk_ _ 78, kk_ _ 6, kk_ _ 22, kk_ _ 34, kk_ _ 6, kk_ _ 90,
    kk_ _ 76, kk_ _ 4, kk_ _ 12, kk_ _ 30, kk_ _ 12, kk_ _ 78, kk_ _ 42, kk_ _ 12, kk_ _ 24]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1301 : ∀ p : ℕ, 1301 ≤ p → p ≤ 1800 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [kk_ _ 66, kk_ _ 160, kk_ _ 66, kk_ _ 54, kk_ _ 66, kk_ _ 18, kk_ _ 18, kk_ _ 54, kk_ _ 6,
    kk_ _ 30, kk_ _ 22, kk_ _ 30, kk_ _ 18, kk_ _ 18, kk_ _ 4, kk_ _ 6, kk_ _ 10, kk_ _ 84,
    kk_ _ 6, kk_ _ 60, kk_ _ 6, kk_ _ 52, kk_ _ 4, kk_ _ 24, kk_ _ 78, kk_ _ 126, kk_ _ 54,
    kk_ _ 6, kk_ _ 6, kk_ _ 10, kk_ _ 12]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1801 : ∀ p : ℕ, 1801 ≤ p → p ≤ 2300 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [kk_ _ 10, kk_ _ 40, kk_ _ 4, kk_ _ 30, kk_ _ 18, kk_ _ 30, kk_ _ 18, kk_ _ 40, kk_ _ 48,
    kk_ _ 24, kk_ _ 6, kk_ _ 30, kk_ _ 12, kk_ _ 10, kk_ _ 10, kk_ _ 12, kk_ _ 126, kk_ _ 42,
    kk_ _ 18, kk_ _ 12, kk_ _ 4, kk_ _ 270, kk_ _ 84, kk_ _ 76, kk_ _ 24, kk_ _ 16, kk_ _ 6,
    kk_ _ 18, kk_ _ 120, kk_ _ 30, kk_ _ 4, kk_ _ 12]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2301 : ∀ p : ℕ, 2301 ≤ p → p ≤ 2800 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [kk_ _ 30, kk_ _ 18, kk_ _ 6, kk_ _ 54, kk_ _ 4, kk_ _ 36, kk_ _ 88, kk_ _ 24, kk_ _ 114,
    kk_ _ 36, kk_ _ 6, kk_ _ 30, kk_ _ 54, kk_ _ 10, kk_ _ 30, kk_ _ 22, kk_ _ 24, kk_ _ 12,
    kk_ _ 4, kk_ _ 36, kk_ _ 24, kk_ _ 6, kk_ _ 6, kk_ _ 10, kk_ _ 6, kk_ _ 6, kk_ _ 60, kk_ _ 156,
    kk_ _ 28, kk_ _ 24, kk_ _ 84, kk_ _ 90, kk_ _ 6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2801 : ∀ p : ℕ, 2801 ≤ p → p ≤ 3000 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [kk_ _ 210, kk_ _ 28, kk_ _ 24, kk_ _ 40, kk_ _ 36, kk_ _ 12, kk_ _ 102, kk_ _ 40,
    kk_ _ 4, kk_ _ 42, kk_ _ 42]

end OMA.Sol_oeis_a240232_R1_H2_R1_H1_R1_H1

open OMA.Sol_oeis_a240232_R1_H2_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a240232_R1_H2_R1_H1_R1.H1 := by
  intro p h1 h2 x0 x1
  by_cases c301 : p ≤ 800
  · exact C301 p (by omega) c301 x0 x1
  by_cases c801 : p ≤ 1300
  · exact C801 p (by omega) c801 x0 x1
  by_cases c1301 : p ≤ 1800
  · exact C1301 p (by omega) c1301 x0 x1
  by_cases c1801 : p ≤ 2300
  · exact C1801 p (by omega) c1801 x0 x1
  by_cases c2301 : p ≤ 2800
  · exact C2301 p (by omega) c2301 x0 x1
  exact C2801 p (by omega) h2 x0 x1
