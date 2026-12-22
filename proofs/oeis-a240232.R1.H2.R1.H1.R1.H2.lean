import OMAReductions.R_oeis_a240232_R1_H2_R1_H1_R1

namespace OMA.Sol_oeis_a240232_R1_H2_R1_H1_R1_H2

theorem kk_ (p a : ℕ) (h : 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by refine ⟨by norm_num, by norm_num, by norm_num⟩) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := ⟨a, h⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3001 : ∀ p : ℕ, 3001 ≤ p → p ≤ 3500 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [kk_ _ 36, kk_ _ 12, kk_ _ 126, kk_ _ 18, kk_ _ 60, kk_ _ 30, kk_ _ 10, kk_ _ 46,
    kk_ _ 54, kk_ _ 12, kk_ _ 6, kk_ _ 42, kk_ _ 12, kk_ _ 36, kk_ _ 28, kk_ _ 48, kk_ _ 42,
    kk_ _ 30, kk_ _ 10, kk_ _ 30, kk_ _ 10, kk_ _ 18, kk_ _ 72, kk_ _ 48, kk_ _ 28, kk_ _ 12,
    kk_ _ 10, kk_ _ 66, kk_ _ 42]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3501 : ∀ p : ℕ, 3501 ≤ p → p ≤ 4000 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [kk_ _ 10, kk_ _ 12, kk_ _ 84, kk_ _ 16, kk_ _ 24, kk_ _ 36, kk_ _ 30, kk_ _ 30, kk_ _ 42,
    kk_ _ 6, kk_ _ 28, kk_ _ 24, kk_ _ 30, kk_ _ 96, kk_ _ 60, kk_ _ 6, kk_ _ 6, kk_ _ 52,
    kk_ _ 40, kk_ _ 6, kk_ _ 30, kk_ _ 18, kk_ _ 28, kk_ _ 12, kk_ _ 66, kk_ _ 22, kk_ _ 30,
    kk_ _ 18, kk_ _ 12]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4001 : ∀ p : ℕ, 4001 ≤ p → p ≤ 4500 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [kk_ _ 90, kk_ _ 6, kk_ _ 6, kk_ _ 42, kk_ _ 42, kk_ _ 18, kk_ _ 6, kk_ _ 10, kk_ _ 108,
    kk_ _ 24, kk_ _ 60, kk_ _ 34, kk_ _ 16, kk_ _ 24, kk_ _ 12, kk_ _ 96, kk_ _ 6, kk_ _ 36,
    kk_ _ 10, kk_ _ 132, kk_ _ 30, kk_ _ 12, kk_ _ 42, kk_ _ 66, kk_ _ 36, kk_ _ 24, kk_ _ 42,
    kk_ _ 36, kk_ _ 210, kk_ _ 6, kk_ _ 66, kk_ _ 30]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4501 : ∀ p : ℕ, 4501 ≤ p → p ≤ 5000 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [kk_ _ 6, kk_ _ 30, kk_ _ 72, kk_ _ 6, kk_ _ 40, kk_ _ 16, kk_ _ 6, kk_ _ 72, kk_ _ 34,
    kk_ _ 30, kk_ _ 210, kk_ _ 58, kk_ _ 54, kk_ _ 10, kk_ _ 96, kk_ _ 30, kk_ _ 76, kk_ _ 126,
    kk_ _ 106, kk_ _ 12, kk_ _ 42, kk_ _ 10, kk_ _ 34, kk_ _ 6, kk_ _ 12, kk_ _ 30, kk_ _ 36,
    kk_ _ 46]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5001 : ∀ p : ℕ, 5001 ≤ p → p ≤ 5500 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [kk_ _ 12, kk_ _ 66, kk_ _ 24, kk_ _ 66, kk_ _ 180, kk_ _ 34, kk_ _ 18, kk_ _ 228,
    kk_ _ 34, kk_ _ 22, kk_ _ 40, kk_ _ 24, kk_ _ 120, kk_ _ 6, kk_ _ 70, kk_ _ 6, kk_ _ 78,
    kk_ _ 18, kk_ _ 6, kk_ _ 126, kk_ _ 6, kk_ _ 84, kk_ _ 12, kk_ _ 36, kk_ _ 190, kk_ _ 24]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5501 : ∀ p : ℕ, 5501 ≤ p → p ≤ 6000 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (absurd x0; norm_num; done) | (absurd x1; decide; done) | skip
  exacts [kk_ _ 150, kk_ _ 6, kk_ _ 12, kk_ _ 22, kk_ _ 18, kk_ _ 60, kk_ _ 10, kk_ _ 4, kk_ _ 12,
    kk_ _ 42, kk_ _ 22, kk_ _ 24, kk_ _ 10, kk_ _ 222, kk_ _ 12, kk_ _ 60, kk_ _ 78, kk_ _ 96,
    kk_ _ 36, kk_ _ 6, kk_ _ 18, kk_ _ 40, kk_ _ 6, kk_ _ 28, kk_ _ 100, kk_ _ 84, kk_ _ 28,
    kk_ _ 66]

end OMA.Sol_oeis_a240232_R1_H2_R1_H1_R1_H2

open OMA.Sol_oeis_a240232_R1_H2_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a240232_R1_H2_R1_H1_R1.H2 := by
  intro p h1 h2 x0 x1
  by_cases c3001 : p ≤ 3500
  · exact C3001 p (by omega) c3001 x0 x1
  by_cases c3501 : p ≤ 4000
  · exact C3501 p (by omega) c3501 x0 x1
  by_cases c4001 : p ≤ 4500
  · exact C4001 p (by omega) c4001 x0 x1
  by_cases c4501 : p ≤ 5000
  · exact C4501 p (by omega) c4501 x0 x1
  by_cases c5001 : p ≤ 5500
  · exact C5001 p (by omega) c5001 x0 x1
  exact C5501 p (by omega) h2 x0 x1
