import OMAReductions.R_oeis_a047949_R2_H3_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a047949_R2_H3_R1_H2_R1_H2

theorem kk_ (n m : ℕ) (h : m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by refine ⟨by norm_num, by norm_num, by norm_num⟩) :
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := ⟨m, h⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C30001 : ∀ n : ℕ, 30001 ≤ n → n ≤ 30500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 12, kk_ _ 44, kk_ _ 84, kk_ _ 90, kk_ _ 20, kk_ _ 0, kk_ _ 0, kk_ _ 32, kk_ _ 96,
    kk_ _ 72, kk_ _ 8, kk_ _ 96, kk_ _ 66, kk_ _ 44, kk_ _ 0, kk_ _ 72, kk_ _ 86, kk_ _ 24,
    kk_ _ 54, kk_ _ 50, kk_ _ 30, kk_ _ 54, kk_ _ 124, kk_ _ 0, kk_ _ 60, kk_ _ 38, kk_ _ 6,
    kk_ _ 42, kk_ _ 46, kk_ _ 0, kk_ _ 48, kk_ _ 34, kk_ _ 6, kk_ _ 120, kk_ _ 22, kk_ _ 0,
    kk_ _ 60, kk_ _ 16, kk_ _ 354, kk_ _ 90, kk_ _ 10, kk_ _ 36, kk_ _ 96, kk_ _ 16, kk_ _ 0,
    kk_ _ 0, kk_ _ 4, kk_ _ 24, kk_ _ 0, kk_ _ 10, kk_ _ 12, kk_ _ 0, kk_ _ 8, kk_ _ 96, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 18, kk_ _ 20, kk_ _ 0, kk_ _ 12, kk_ _ 10, kk_ _ 12, kk_ _ 114,
    kk_ _ 10, kk_ _ 72, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 28, kk_ _ 54, kk_ _ 36, kk_ _ 14,
    kk_ _ 12, kk_ _ 18, kk_ _ 16, kk_ _ 42, kk_ _ 24, kk_ _ 22, kk_ _ 0, kk_ _ 24, kk_ _ 4,
    kk_ _ 30, kk_ _ 0, kk_ _ 10, kk_ _ 294, kk_ _ 6, kk_ _ 64, kk_ _ 18, kk_ _ 0, kk_ _ 14,
    kk_ _ 138, kk_ _ 0, kk_ _ 8, kk_ _ 78, kk_ _ 60, kk_ _ 8, kk_ _ 0, kk_ _ 12, kk_ _ 40, kk_ _ 0,
    kk_ _ 18, kk_ _ 4, kk_ _ 138, kk_ _ 0, kk_ _ 10, kk_ _ 54, kk_ _ 6, kk_ _ 22, kk_ _ 102,
    kk_ _ 0, kk_ _ 28, kk_ _ 66, kk_ _ 42, kk_ _ 28, kk_ _ 36, kk_ _ 24, kk_ _ 34, kk_ _ 102,
    kk_ _ 0, kk_ _ 104, kk_ _ 48, kk_ _ 6, kk_ _ 140, kk_ _ 90, kk_ _ 0, kk_ _ 14, kk_ _ 210,
    kk_ _ 0, kk_ _ 8, kk_ _ 60, kk_ _ 6, kk_ _ 26, kk_ _ 0, kk_ _ 0, kk_ _ 20, kk_ _ 72, kk_ _ 36,
    kk_ _ 68, kk_ _ 12, kk_ _ 24, kk_ _ 62, kk_ _ 420, kk_ _ 18, kk_ _ 22, kk_ _ 0, kk_ _ 24,
    kk_ _ 26, kk_ _ 210, kk_ _ 90, kk_ _ 10, kk_ _ 36, kk_ _ 0, kk_ _ 38, kk_ _ 198, kk_ _ 0,
    kk_ _ 8, kk_ _ 24, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 66, kk_ _ 14, kk_ _ 60, kk_ _ 60, kk_ _ 14,
    kk_ _ 12, kk_ _ 30, kk_ _ 128, kk_ _ 0, kk_ _ 24, kk_ _ 22, kk_ _ 0, kk_ _ 42, kk_ _ 38,
    kk_ _ 156, kk_ _ 36, kk_ _ 10, kk_ _ 90, kk_ _ 42, kk_ _ 40, kk_ _ 24, kk_ _ 0, kk_ _ 22,
    kk_ _ 78, kk_ _ 54, kk_ _ 28, kk_ _ 54, kk_ _ 12, kk_ _ 68, kk_ _ 114, kk_ _ 18, kk_ _ 40,
    kk_ _ 0, kk_ _ 0, kk_ _ 74, kk_ _ 54, kk_ _ 6, kk_ _ 32, kk_ _ 108, kk_ _ 0, kk_ _ 64,
    kk_ _ 60, kk_ _ 18, kk_ _ 20, kk_ _ 144, kk_ _ 12, kk_ _ 14, kk_ _ 30, kk_ _ 108, kk_ _ 116,
    kk_ _ 84, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 120, kk_ _ 32, kk_ _ 234, kk_ _ 120, kk_ _ 50,
    kk_ _ 54, kk_ _ 132, kk_ _ 20, kk_ _ 0, kk_ _ 180, kk_ _ 64, kk_ _ 252, kk_ _ 186, kk_ _ 10,
    kk_ _ 30, kk_ _ 96, kk_ _ 74, kk_ _ 0, kk_ _ 0, kk_ _ 22, kk_ _ 24, kk_ _ 84, kk_ _ 154,
    kk_ _ 12, kk_ _ 12, kk_ _ 14, kk_ _ 54, kk_ _ 174, kk_ _ 20, kk_ _ 0, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 30]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C30501 : ∀ n : ℕ, 30501 ≤ n → n ≤ 31000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 8, kk_ _ 6, kk_ _ 12, kk_ _ 10, kk_ _ 0, kk_ _ 18, kk_ _ 4, kk_ _ 24, kk_ _ 0,
    kk_ _ 10, kk_ _ 72, kk_ _ 6, kk_ _ 28, kk_ _ 30, kk_ _ 0, kk_ _ 22, kk_ _ 24, kk_ _ 18,
    kk_ _ 20, kk_ _ 0, kk_ _ 12, kk_ _ 14, kk_ _ 48, kk_ _ 30, kk_ _ 10, kk_ _ 42, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 32, kk_ _ 114, kk_ _ 12, kk_ _ 10, kk_ _ 102, kk_ _ 78,
    kk_ _ 20, kk_ _ 18, kk_ _ 0, kk_ _ 70, kk_ _ 90, kk_ _ 54, kk_ _ 8, kk_ _ 90, kk_ _ 60,
    kk_ _ 52, kk_ _ 0, kk_ _ 36, kk_ _ 40, kk_ _ 90, kk_ _ 42, kk_ _ 46, kk_ _ 66, kk_ _ 30,
    kk_ _ 52, kk_ _ 102, kk_ _ 36, kk_ _ 22, kk_ _ 60, kk_ _ 42, kk_ _ 28, kk_ _ 66, kk_ _ 72,
    kk_ _ 34, kk_ _ 180, kk_ _ 0, kk_ _ 56, kk_ _ 42, kk_ _ 0, kk_ _ 142, kk_ _ 48, kk_ _ 0,
    kk_ _ 52, kk_ _ 156, kk_ _ 0, kk_ _ 20, kk_ _ 60, kk_ _ 6, kk_ _ 14, kk_ _ 150, kk_ _ 0,
    kk_ _ 14, kk_ _ 108, kk_ _ 30, kk_ _ 8, kk_ _ 0, kk_ _ 24, kk_ _ 14, kk_ _ 0, kk_ _ 18,
    kk_ _ 32, kk_ _ 6, kk_ _ 42, kk_ _ 10, kk_ _ 0, kk_ _ 138, kk_ _ 4, kk_ _ 18, kk_ _ 0,
    kk_ _ 28, kk_ _ 12, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 48, kk_ _ 62, kk_ _ 0, kk_ _ 12, kk_ _ 10,
    kk_ _ 162, kk_ _ 60, kk_ _ 34, kk_ _ 48, kk_ _ 0, kk_ _ 52, kk_ _ 42, kk_ _ 30, kk_ _ 22,
    kk_ _ 66, kk_ _ 42, kk_ _ 98, kk_ _ 30, kk_ _ 18, kk_ _ 34, kk_ _ 60, kk_ _ 90, kk_ _ 50,
    kk_ _ 48, kk_ _ 0, kk_ _ 70, kk_ _ 48, kk_ _ 0, kk_ _ 8, kk_ _ 174, kk_ _ 12, kk_ _ 58,
    kk_ _ 0, kk_ _ 78, kk_ _ 4, kk_ _ 72, kk_ _ 0, kk_ _ 20, kk_ _ 96, kk_ _ 30, kk_ _ 62,
    kk_ _ 18, kk_ _ 36, kk_ _ 14, kk_ _ 84, kk_ _ 18, kk_ _ 28, kk_ _ 0, kk_ _ 24, kk_ _ 34,
    kk_ _ 0, kk_ _ 30, kk_ _ 4, kk_ _ 126, kk_ _ 0, kk_ _ 10, kk_ _ 18, kk_ _ 6, kk_ _ 16,
    kk_ _ 24, kk_ _ 0, kk_ _ 22, kk_ _ 60, kk_ _ 6, kk_ _ 34, kk_ _ 0, kk_ _ 0, kk_ _ 26, kk_ _ 6,
    kk_ _ 6, kk_ _ 10, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 54, kk_ _ 0, kk_ _ 8, kk_ _ 150, kk_ _ 6,
    kk_ _ 14, kk_ _ 0, kk_ _ 0, kk_ _ 20, kk_ _ 6, kk_ _ 60, kk_ _ 62, kk_ _ 0, kk_ _ 54, kk_ _ 26,
    kk_ _ 6, kk_ _ 48, kk_ _ 20, kk_ _ 0, kk_ _ 36, kk_ _ 44, kk_ _ 192, kk_ _ 30, kk_ _ 34,
    kk_ _ 36, kk_ _ 126, kk_ _ 28, kk_ _ 0, kk_ _ 150, kk_ _ 22, kk_ _ 24, kk_ _ 162, kk_ _ 10,
    kk_ _ 54, kk_ _ 108, kk_ _ 56, kk_ _ 48, kk_ _ 0, kk_ _ 80, kk_ _ 42, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 36, kk_ _ 0, kk_ _ 20, kk_ _ 60, kk_ _ 84, kk_ _ 20, kk_ _ 18,
    kk_ _ 90, kk_ _ 14, kk_ _ 54, kk_ _ 96, kk_ _ 100, kk_ _ 0, kk_ _ 210, kk_ _ 38, kk_ _ 0,
    kk_ _ 198, kk_ _ 32, kk_ _ 0, kk_ _ 48, kk_ _ 46, kk_ _ 150, kk_ _ 42, kk_ _ 154, kk_ _ 18,
    kk_ _ 66, kk_ _ 140]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C31001 : ∀ n : ℕ, 31001 ≤ n → n ≤ 31500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 18, kk_ _ 66, kk_ _ 28, kk_ _ 114, kk_ _ 60, kk_ _ 28, kk_ _ 0, kk_ _ 66, kk_ _ 34,
    kk_ _ 0, kk_ _ 162, kk_ _ 10, kk_ _ 54, kk_ _ 96, kk_ _ 10, kk_ _ 48, kk_ _ 0, kk_ _ 16,
    kk_ _ 54, kk_ _ 0, kk_ _ 22, kk_ _ 150, kk_ _ 6, kk_ _ 34, kk_ _ 30, kk_ _ 0, kk_ _ 70,
    kk_ _ 36, kk_ _ 6, kk_ _ 20, kk_ _ 78, kk_ _ 0, kk_ _ 14, kk_ _ 54, kk_ _ 0, kk_ _ 8,
    kk_ _ 180, kk_ _ 6, kk_ _ 14, kk_ _ 0, kk_ _ 0, kk_ _ 64, kk_ _ 6, kk_ _ 36, kk_ _ 50, kk_ _ 0,
    kk_ _ 30, kk_ _ 26, kk_ _ 84, kk_ _ 48, kk_ _ 20, kk_ _ 90, kk_ _ 42, kk_ _ 16, kk_ _ 30,
    kk_ _ 42, kk_ _ 34, kk_ _ 24, kk_ _ 36, kk_ _ 28, kk_ _ 0, kk_ _ 0, kk_ _ 34, kk_ _ 144,
    kk_ _ 48, kk_ _ 8, kk_ _ 114, kk_ _ 12, kk_ _ 14, kk_ _ 0, kk_ _ 18, kk_ _ 4, kk_ _ 6, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 36, kk_ _ 0, kk_ _ 22, kk_ _ 84, kk_ _ 12, kk_ _ 14,
    kk_ _ 78, kk_ _ 12, kk_ _ 20, kk_ _ 84, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 6,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 36, kk_ _ 50, kk_ _ 48, kk_ _ 18, kk_ _ 20, kk_ _ 54,
    kk_ _ 24, kk_ _ 28, kk_ _ 60, kk_ _ 24, kk_ _ 22, kk_ _ 36, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6,
    kk_ _ 4, kk_ _ 48, kk_ _ 0, kk_ _ 14, kk_ _ 12, kk_ _ 0, kk_ _ 8, kk_ _ 18, kk_ _ 6, kk_ _ 8,
    kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 66, kk_ _ 10, kk_ _ 0, kk_ _ 72, kk_ _ 4, kk_ _ 6,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 54, kk_ _ 44, kk_ _ 0, kk_ _ 42, kk_ _ 98, kk_ _ 24, kk_ _ 36,
    kk_ _ 20, kk_ _ 18, kk_ _ 42, kk_ _ 26, kk_ _ 24, kk_ _ 30, kk_ _ 22, kk_ _ 78, kk_ _ 54,
    kk_ _ 28, kk_ _ 0, kk_ _ 78, kk_ _ 80, kk_ _ 6, kk_ _ 78, kk_ _ 10, kk_ _ 0, kk_ _ 0, kk_ _ 4,
    kk_ _ 54, kk_ _ 0, kk_ _ 8, kk_ _ 60, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 18, kk_ _ 148, kk_ _ 36,
    kk_ _ 12, kk_ _ 10, kk_ _ 30, kk_ _ 162, kk_ _ 26, kk_ _ 36, kk_ _ 0, kk_ _ 32, kk_ _ 108,
    kk_ _ 30, kk_ _ 28, kk_ _ 30, kk_ _ 120, kk_ _ 118, kk_ _ 96, kk_ _ 18, kk_ _ 20, kk_ _ 0,
    kk_ _ 132, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 78,
    kk_ _ 68, kk_ _ 66, kk_ _ 72, kk_ _ 70, kk_ _ 72, kk_ _ 78, kk_ _ 56, kk_ _ 96, kk_ _ 60,
    kk_ _ 62, kk_ _ 162, kk_ _ 66, kk_ _ 88, kk_ _ 90, kk_ _ 102, kk_ _ 38, kk_ _ 36, kk_ _ 42,
    kk_ _ 40, kk_ _ 42, kk_ _ 48, kk_ _ 46, kk_ _ 66, kk_ _ 120, kk_ _ 62, kk_ _ 60, kk_ _ 60,
    kk_ _ 58, kk_ _ 60, kk_ _ 72, kk_ _ 70, kk_ _ 84, kk_ _ 78, kk_ _ 74, kk_ _ 0, kk_ _ 252,
    kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 96, kk_ _ 0, kk_ _ 22,
    kk_ _ 24, kk_ _ 18, kk_ _ 16, kk_ _ 18]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C31501 : ∀ n : ℕ, 31501 ≤ n → n ≤ 32000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 12, kk_ _ 14, kk_ _ 36, kk_ _ 120, kk_ _ 32, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 252, kk_ _ 10, kk_ _ 126, kk_ _ 48, kk_ _ 14, kk_ _ 12, kk_ _ 0, kk_ _ 154, kk_ _ 66,
    kk_ _ 6, kk_ _ 8, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 18, kk_ _ 172, kk_ _ 174, kk_ _ 12,
    kk_ _ 10, kk_ _ 42, kk_ _ 168, kk_ _ 20, kk_ _ 18, kk_ _ 0, kk_ _ 38, kk_ _ 30, kk_ _ 0,
    kk_ _ 8, kk_ _ 30, kk_ _ 48, kk_ _ 68, kk_ _ 0, kk_ _ 42, kk_ _ 14, kk_ _ 78, kk_ _ 258,
    kk_ _ 50, kk_ _ 12, kk_ _ 30, kk_ _ 58, kk_ _ 0, kk_ _ 60, kk_ _ 22, kk_ _ 0, kk_ _ 78,
    kk_ _ 38, kk_ _ 30, kk_ _ 42, kk_ _ 10, kk_ _ 102, kk_ _ 78, kk_ _ 40, kk_ _ 18, kk_ _ 0,
    kk_ _ 28, kk_ _ 90, kk_ _ 66, kk_ _ 8, kk_ _ 30, kk_ _ 252, kk_ _ 58, kk_ _ 0, kk_ _ 18,
    kk_ _ 20, kk_ _ 0, kk_ _ 78, kk_ _ 4, kk_ _ 12, kk_ _ 0, kk_ _ 92, kk_ _ 60, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 102, kk_ _ 28, kk_ _ 126, kk_ _ 12, kk_ _ 10, kk_ _ 72, kk_ _ 18, kk_ _ 16,
    kk_ _ 36, kk_ _ 0, kk_ _ 32, kk_ _ 108, kk_ _ 6, kk_ _ 28, kk_ _ 30, kk_ _ 0, kk_ _ 158,
    kk_ _ 96, kk_ _ 18, kk_ _ 20, kk_ _ 42, kk_ _ 12, kk_ _ 14, kk_ _ 132, kk_ _ 54, kk_ _ 32,
    kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 10, kk_ _ 66, kk_ _ 6, kk_ _ 14, kk_ _ 12,
    kk_ _ 0, kk_ _ 56, kk_ _ 24, kk_ _ 24, kk_ _ 20, kk_ _ 0, kk_ _ 96, kk_ _ 14, kk_ _ 36,
    kk_ _ 132, kk_ _ 10, kk_ _ 36, kk_ _ 108, kk_ _ 26, kk_ _ 0, kk_ _ 0, kk_ _ 44, kk_ _ 24,
    kk_ _ 114, kk_ _ 38, kk_ _ 12, kk_ _ 294, kk_ _ 14, kk_ _ 60, kk_ _ 60, kk_ _ 68, kk_ _ 0,
    kk_ _ 54, kk_ _ 76, kk_ _ 0, kk_ _ 72, kk_ _ 80, kk_ _ 12, kk_ _ 66, kk_ _ 38, kk_ _ 162,
    kk_ _ 150, kk_ _ 44, kk_ _ 0, kk_ _ 162, kk_ _ 28, kk_ _ 24, kk_ _ 138, kk_ _ 56, kk_ _ 30,
    kk_ _ 60, kk_ _ 16, kk_ _ 168, kk_ _ 306, kk_ _ 68, kk_ _ 42, kk_ _ 114, kk_ _ 28, kk_ _ 0,
    kk_ _ 0, kk_ _ 122, kk_ _ 6, kk_ _ 126, kk_ _ 106, kk_ _ 0, kk_ _ 12, kk_ _ 94, kk_ _ 18,
    kk_ _ 96, kk_ _ 22, kk_ _ 12, kk_ _ 0, kk_ _ 16, kk_ _ 30, kk_ _ 150, kk_ _ 82, kk_ _ 0,
    kk_ _ 144, kk_ _ 4, kk_ _ 120, kk_ _ 0, kk_ _ 164, kk_ _ 12, kk_ _ 354, kk_ _ 8, kk_ _ 102,
    kk_ _ 54, kk_ _ 58, kk_ _ 0, kk_ _ 168, kk_ _ 52, kk_ _ 96, kk_ _ 42, kk_ _ 146, kk_ _ 72,
    kk_ _ 198, kk_ _ 40, kk_ _ 66, kk_ _ 36, kk_ _ 80, kk_ _ 72, kk_ _ 210, kk_ _ 28, kk_ _ 54,
    kk_ _ 90, kk_ _ 50, kk_ _ 60, kk_ _ 174, kk_ _ 56, kk_ _ 42, kk_ _ 78, kk_ _ 104, kk_ _ 48,
    kk_ _ 0, kk_ _ 68, kk_ _ 102, kk_ _ 0, kk_ _ 8, kk_ _ 60, kk_ _ 12, kk_ _ 80, kk_ _ 0,
    kk_ _ 84, kk_ _ 4, kk_ _ 72, kk_ _ 0, kk_ _ 20, kk_ _ 78, kk_ _ 96, kk_ _ 130, kk_ _ 0,
    kk_ _ 36, kk_ _ 14, kk_ _ 6, kk_ _ 258]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C32001 : ∀ n : ℕ, 32001 ≤ n → n ≤ 32500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 28, kk_ _ 0, kk_ _ 24, kk_ _ 44, kk_ _ 0, kk_ _ 48, kk_ _ 50, kk_ _ 12, kk_ _ 60,
    kk_ _ 10, kk_ _ 30, kk_ _ 60, kk_ _ 34, kk_ _ 0, kk_ _ 0, kk_ _ 28, kk_ _ 24, kk_ _ 54,
    kk_ _ 46, kk_ _ 12, kk_ _ 78, kk_ _ 14, kk_ _ 18, kk_ _ 156, kk_ _ 20, kk_ _ 0, kk_ _ 24,
    kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 108, kk_ _ 10, kk_ _ 0, kk_ _ 12, kk_ _ 4,
    kk_ _ 24, kk_ _ 0, kk_ _ 10, kk_ _ 18, kk_ _ 0, kk_ _ 34, kk_ _ 30, kk_ _ 0, kk_ _ 8, kk_ _ 24,
    kk_ _ 138, kk_ _ 20, kk_ _ 0, kk_ _ 18, kk_ _ 14, kk_ _ 36, kk_ _ 126, kk_ _ 10, kk_ _ 48,
    kk_ _ 30, kk_ _ 26, kk_ _ 0, kk_ _ 0, kk_ _ 22, kk_ _ 60, kk_ _ 48, kk_ _ 64, kk_ _ 12,
    kk_ _ 12, kk_ _ 50, kk_ _ 78, kk_ _ 54, kk_ _ 20, kk_ _ 0, kk_ _ 0, kk_ _ 28, kk_ _ 90,
    kk_ _ 192, kk_ _ 8, kk_ _ 36, kk_ _ 36, kk_ _ 16, kk_ _ 0, kk_ _ 42, kk_ _ 20, kk_ _ 24,
    kk_ _ 24, kk_ _ 92, kk_ _ 12, kk_ _ 0, kk_ _ 16, kk_ _ 36, kk_ _ 120, kk_ _ 8, kk_ _ 0,
    kk_ _ 66, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 10, kk_ _ 126, kk_ _ 6, kk_ _ 58, kk_ _ 12, kk_ _ 0,
    kk_ _ 32, kk_ _ 90, kk_ _ 90, kk_ _ 22, kk_ _ 0, kk_ _ 42, kk_ _ 34, kk_ _ 78, kk_ _ 30,
    kk_ _ 10, kk_ _ 12, kk_ _ 24, kk_ _ 70, kk_ _ 72, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 120,
    kk_ _ 58, kk_ _ 54, kk_ _ 12, kk_ _ 10, kk_ _ 12, kk_ _ 0, kk_ _ 50, kk_ _ 42, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 60, kk_ _ 32, kk_ _ 30, kk_ _ 210, kk_ _ 38, kk_ _ 36, kk_ _ 24,
    kk_ _ 20, kk_ _ 18, kk_ _ 78, kk_ _ 26, kk_ _ 24, kk_ _ 36, kk_ _ 32, kk_ _ 30, kk_ _ 60,
    kk_ _ 58, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 48, kk_ _ 46, kk_ _ 0, kk_ _ 12, kk_ _ 10,
    kk_ _ 6, kk_ _ 60, kk_ _ 22, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 30, kk_ _ 10, kk_ _ 30,
    kk_ _ 36, kk_ _ 16, kk_ _ 30, kk_ _ 0, kk_ _ 16, kk_ _ 18, kk_ _ 6, kk_ _ 22, kk_ _ 30,
    kk_ _ 0, kk_ _ 14, kk_ _ 54, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 0, kk_ _ 0,
    kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 30, kk_ _ 16, kk_ _ 24, kk_ _ 12, kk_ _ 10,
    kk_ _ 30, kk_ _ 18, kk_ _ 16, kk_ _ 30, kk_ _ 0, kk_ _ 26, kk_ _ 24, kk_ _ 6, kk_ _ 32,
    kk_ _ 0, kk_ _ 0, kk_ _ 14, kk_ _ 6, kk_ _ 48, kk_ _ 8, kk_ _ 0, kk_ _ 54, kk_ _ 14, kk_ _ 0,
    kk_ _ 60, kk_ _ 10, kk_ _ 6, kk_ _ 60, kk_ _ 28, kk_ _ 0, kk_ _ 0, kk_ _ 22, kk_ _ 84,
    kk_ _ 48, kk_ _ 28, kk_ _ 84, kk_ _ 12, kk_ _ 34, kk_ _ 48, kk_ _ 18, kk_ _ 34, kk_ _ 42,
    kk_ _ 0, kk_ _ 28, kk_ _ 60, kk_ _ 6, kk_ _ 32, kk_ _ 54, kk_ _ 0, kk_ _ 52, kk_ _ 54, kk_ _ 6,
    kk_ _ 20, kk_ _ 48, kk_ _ 0, kk_ _ 14, kk_ _ 66, kk_ _ 0, kk_ _ 8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C32501 : ∀ n : ℕ, 32501 ≤ n → n ≤ 33000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 60, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 138, kk_ _ 20, kk_ _ 90, kk_ _ 18, kk_ _ 14,
    kk_ _ 12, kk_ _ 42, kk_ _ 56, kk_ _ 84, kk_ _ 36, kk_ _ 32, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 48, kk_ _ 38, kk_ _ 36, kk_ _ 42, kk_ _ 14, kk_ _ 12, kk_ _ 18, kk_ _ 16, kk_ _ 18,
    kk_ _ 54, kk_ _ 28, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 12,
    kk_ _ 44, kk_ _ 0, kk_ _ 138, kk_ _ 4, kk_ _ 24, kk_ _ 0, kk_ _ 20, kk_ _ 12, kk_ _ 60,
    kk_ _ 8, kk_ _ 24, kk_ _ 12, kk_ _ 32, kk_ _ 0, kk_ _ 42, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 34,
    kk_ _ 6, kk_ _ 30, kk_ _ 88, kk_ _ 0, kk_ _ 90, kk_ _ 22, kk_ _ 6, kk_ _ 18, kk_ _ 22, kk_ _ 0,
    kk_ _ 72, kk_ _ 16, kk_ _ 78, kk_ _ 72, kk_ _ 10, kk_ _ 42, kk_ _ 0, kk_ _ 38, kk_ _ 42,
    kk_ _ 0, kk_ _ 52, kk_ _ 36, kk_ _ 48, kk_ _ 52, kk_ _ 30, kk_ _ 54, kk_ _ 20, kk_ _ 48,
    kk_ _ 108, kk_ _ 20, kk_ _ 42, kk_ _ 30, kk_ _ 70, kk_ _ 102, kk_ _ 30, kk_ _ 32, kk_ _ 0,
    kk_ _ 198, kk_ _ 58, kk_ _ 0, kk_ _ 84, kk_ _ 10, kk_ _ 90, kk_ _ 48, kk_ _ 10, kk_ _ 12,
    kk_ _ 0, kk_ _ 62, kk_ _ 78, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 28, kk_ _ 120, kk_ _ 72,
    kk_ _ 74, kk_ _ 42, kk_ _ 18, kk_ _ 16, kk_ _ 48, kk_ _ 150, kk_ _ 32, kk_ _ 48, kk_ _ 36,
    kk_ _ 26, kk_ _ 54, kk_ _ 0, kk_ _ 32, kk_ _ 36, kk_ _ 42, kk_ _ 40, kk_ _ 42, kk_ _ 42,
    kk_ _ 70, kk_ _ 78, kk_ _ 120, kk_ _ 20, kk_ _ 0, kk_ _ 24, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 132, kk_ _ 16, kk_ _ 0, kk_ _ 12, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 0, kk_ _ 26, kk_ _ 24, kk_ _ 30, kk_ _ 22, kk_ _ 30, kk_ _ 18, kk_ _ 14, kk_ _ 210,
    kk_ _ 18, kk_ _ 20, kk_ _ 108, kk_ _ 114, kk_ _ 40, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 6,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 42, kk_ _ 64, kk_ _ 60, kk_ _ 18, kk_ _ 56, kk_ _ 54,
    kk_ _ 54, kk_ _ 28, kk_ _ 72, kk_ _ 24, kk_ _ 22, kk_ _ 66, kk_ _ 0, kk_ _ 38, kk_ _ 84,
    kk_ _ 36, kk_ _ 34, kk_ _ 78, kk_ _ 102, kk_ _ 50, kk_ _ 54, kk_ _ 0, kk_ _ 20, kk_ _ 48,
    kk_ _ 24, kk_ _ 62, kk_ _ 96, kk_ _ 12, kk_ _ 32, kk_ _ 120, kk_ _ 36, kk_ _ 64, kk_ _ 0,
    kk_ _ 0, kk_ _ 4, kk_ _ 72, kk_ _ 0, kk_ _ 50, kk_ _ 12, kk_ _ 90, kk_ _ 8, kk_ _ 96, kk_ _ 12,
    kk_ _ 62, kk_ _ 0, kk_ _ 48, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 26, kk_ _ 12, kk_ _ 36, kk_ _ 8,
    kk_ _ 18, kk_ _ 84, kk_ _ 14, kk_ _ 0, kk_ _ 90, kk_ _ 22, kk_ _ 6, kk_ _ 48, kk_ _ 26,
    kk_ _ 0, kk_ _ 0, kk_ _ 40, kk_ _ 18, kk_ _ 6, kk_ _ 8, kk_ _ 12, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 48, kk_ _ 8, kk_ _ 0, kk_ _ 54, kk_ _ 26, kk_ _ 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C33001 : ∀ n : ℕ, 33001 ≤ n → n ≤ 33500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 90, kk_ _ 10, kk_ _ 18, kk_ _ 66, kk_ _ 40, kk_ _ 12, kk_ _ 0, kk_ _ 22, kk_ _ 174,
    kk_ _ 132, kk_ _ 8, kk_ _ 0, kk_ _ 12, kk_ _ 44, kk_ _ 0, kk_ _ 18, kk_ _ 4, kk_ _ 36, kk_ _ 0,
    kk_ _ 10, kk_ _ 12, kk_ _ 6, kk_ _ 8, kk_ _ 24, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 18, kk_ _ 34,
    kk_ _ 60, kk_ _ 12, kk_ _ 10, kk_ _ 42, kk_ _ 84, kk_ _ 82, kk_ _ 0, kk_ _ 0, kk_ _ 38,
    kk_ _ 6, kk_ _ 168, kk_ _ 10, kk_ _ 0, kk_ _ 114, kk_ _ 4, kk_ _ 18, kk_ _ 0, kk_ _ 20,
    kk_ _ 12, kk_ _ 84, kk_ _ 8, kk_ _ 18, kk_ _ 120, kk_ _ 14, kk_ _ 0, kk_ _ 72, kk_ _ 38,
    kk_ _ 0, kk_ _ 66, kk_ _ 34, kk_ _ 0, kk_ _ 30, kk_ _ 100, kk_ _ 54, kk_ _ 54, kk_ _ 22,
    kk_ _ 18, kk_ _ 216, kk_ _ 16, kk_ _ 24, kk_ _ 252, kk_ _ 50, kk_ _ 36, kk_ _ 54, kk_ _ 34,
    kk_ _ 0, kk_ _ 0, kk_ _ 46, kk_ _ 6, kk_ _ 66, kk_ _ 40, kk_ _ 0, kk_ _ 126, kk_ _ 14,
    kk_ _ 144, kk_ _ 78, kk_ _ 10, kk_ _ 144, kk_ _ 24, kk_ _ 26, kk_ _ 0, kk_ _ 0, kk_ _ 64,
    kk_ _ 6, kk_ _ 36, kk_ _ 10, kk_ _ 0, kk_ _ 156, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 6, kk_ _ 4, kk_ _ 102, kk_ _ 0, kk_ _ 10, kk_ _ 96, kk_ _ 6, kk_ _ 28, kk_ _ 108,
    kk_ _ 0, kk_ _ 22, kk_ _ 120, kk_ _ 18, kk_ _ 70, kk_ _ 54, kk_ _ 12, kk_ _ 154, kk_ _ 48,
    kk_ _ 60, kk_ _ 44, kk_ _ 42, kk_ _ 0, kk_ _ 38, kk_ _ 60, kk_ _ 204, kk_ _ 32, kk_ _ 54,
    kk_ _ 168, kk_ _ 50, kk_ _ 84, kk_ _ 66, kk_ _ 20, kk_ _ 78, kk_ _ 60, kk_ _ 70, kk_ _ 72,
    kk_ _ 54, kk_ _ 32, kk_ _ 78, kk_ _ 60, kk_ _ 62, kk_ _ 0, kk_ _ 0, kk_ _ 68, kk_ _ 186,
    kk_ _ 6, kk_ _ 50, kk_ _ 12, kk_ _ 0, kk_ _ 14, kk_ _ 156, kk_ _ 84, kk_ _ 8, kk_ _ 0,
    kk_ _ 90, kk_ _ 14, kk_ _ 0, kk_ _ 30, kk_ _ 10, kk_ _ 6, kk_ _ 24, kk_ _ 16, kk_ _ 0, kk_ _ 0,
    kk_ _ 16, kk_ _ 18, kk_ _ 6, kk_ _ 8, kk_ _ 12, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 54, kk_ _ 46, kk_ _ 0, kk_ _ 30, kk_ _ 14, kk_ _ 12, kk_ _ 24, kk_ _ 22,
    kk_ _ 42, kk_ _ 30, kk_ _ 16, kk_ _ 0, kk_ _ 30, kk_ _ 22, kk_ _ 30, kk_ _ 42, kk_ _ 40,
    kk_ _ 72, kk_ _ 0, kk_ _ 16, kk_ _ 18, kk_ _ 6, kk_ _ 70, kk_ _ 198, kk_ _ 0, kk_ _ 52,
    kk_ _ 54, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 12, kk_ _ 40, kk_ _ 42, kk_ _ 72, kk_ _ 46,
    kk_ _ 78, kk_ _ 0, kk_ _ 100, kk_ _ 72, kk_ _ 24, kk_ _ 22, kk_ _ 24, kk_ _ 30, kk_ _ 28,
    kk_ _ 90, kk_ _ 42, kk_ _ 56, kk_ _ 72, kk_ _ 42, kk_ _ 26, kk_ _ 78, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 54, kk_ _ 0, kk_ _ 58, kk_ _ 60, kk_ _ 18, kk_ _ 16, kk_ _ 0,
    kk_ _ 12, kk_ _ 4, kk_ _ 132, kk_ _ 0, kk_ _ 32, kk_ _ 12, kk_ _ 0, kk_ _ 8, kk_ _ 36,
    kk_ _ 30]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C33501 : ∀ n : ℕ, 33501 ≤ n → n ≤ 34000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 32, kk_ _ 0, kk_ _ 96, kk_ _ 14, kk_ _ 132, kk_ _ 18, kk_ _ 20, kk_ _ 54, kk_ _ 30,
    kk_ _ 50, kk_ _ 0, kk_ _ 54, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 42, kk_ _ 44,
    kk_ _ 60, kk_ _ 48, kk_ _ 56, kk_ _ 24, kk_ _ 0, kk_ _ 20, kk_ _ 18, kk_ _ 24, kk_ _ 8,
    kk_ _ 24, kk_ _ 30, kk_ _ 28, kk_ _ 0, kk_ _ 36, kk_ _ 20, kk_ _ 0, kk_ _ 42, kk_ _ 4, kk_ _ 6,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 10, kk_ _ 6, kk_ _ 6,
    kk_ _ 16, kk_ _ 0, kk_ _ 0, kk_ _ 14, kk_ _ 18, kk_ _ 6, kk_ _ 8, kk_ _ 12, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 12, kk_ _ 10, kk_ _ 0, kk_ _ 138, kk_ _ 4, kk_ _ 6,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 96, kk_ _ 58, kk_ _ 0, kk_ _ 30, kk_ _ 28, kk_ _ 120,
    kk_ _ 66, kk_ _ 56, kk_ _ 90, kk_ _ 42, kk_ _ 16, kk_ _ 48, kk_ _ 54, kk_ _ 52, kk_ _ 42,
    kk_ _ 84, kk_ _ 28, kk_ _ 36, kk_ _ 0, kk_ _ 40, kk_ _ 66, kk_ _ 66, kk_ _ 64, kk_ _ 60,
    kk_ _ 12, kk_ _ 46, kk_ _ 54, kk_ _ 60, kk_ _ 52, kk_ _ 72, kk_ _ 0, kk_ _ 64, kk_ _ 60,
    kk_ _ 30, kk_ _ 98, kk_ _ 0, kk_ _ 36, kk_ _ 4, kk_ _ 72, kk_ _ 0, kk_ _ 44, kk_ _ 84,
    kk_ _ 24, kk_ _ 82, kk_ _ 18, kk_ _ 96, kk_ _ 14, kk_ _ 90, kk_ _ 0, kk_ _ 28, kk_ _ 30,
    kk_ _ 6, kk_ _ 26, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 42, kk_ _ 0, kk_ _ 8, kk_ _ 12, kk_ _ 6,
    kk_ _ 8, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 36, kk_ _ 20, kk_ _ 12, kk_ _ 30, kk_ _ 14,
    kk_ _ 12, kk_ _ 84, kk_ _ 20, kk_ _ 0, kk_ _ 36, kk_ _ 56, kk_ _ 0, kk_ _ 30, kk_ _ 10,
    kk_ _ 6, kk_ _ 66, kk_ _ 50, kk_ _ 0, kk_ _ 0, kk_ _ 16, kk_ _ 42, kk_ _ 114, kk_ _ 8,
    kk_ _ 30, kk_ _ 66, kk_ _ 68, kk_ _ 0, kk_ _ 0, kk_ _ 20, kk_ _ 24, kk_ _ 96, kk_ _ 26,
    kk_ _ 12, kk_ _ 30, kk_ _ 14, kk_ _ 18, kk_ _ 90, kk_ _ 22, kk_ _ 0, kk_ _ 84, kk_ _ 82,
    kk_ _ 0, kk_ _ 30, kk_ _ 10, kk_ _ 0, kk_ _ 96, kk_ _ 4, kk_ _ 42, kk_ _ 0, kk_ _ 16, kk_ _ 18,
    kk_ _ 120, kk_ _ 52, kk_ _ 30, kk_ _ 54, kk_ _ 56, kk_ _ 24, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 66, kk_ _ 26, kk_ _ 42, kk_ _ 30, kk_ _ 94, kk_ _ 114, kk_ _ 150, kk_ _ 52, kk_ _ 0,
    kk_ _ 24, kk_ _ 22, kk_ _ 6, kk_ _ 48, kk_ _ 10, kk_ _ 0, kk_ _ 36, kk_ _ 4, kk_ _ 102,
    kk_ _ 0, kk_ _ 106, kk_ _ 84, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 54, kk_ _ 22, kk_ _ 84,
    kk_ _ 12, kk_ _ 10, kk_ _ 204, kk_ _ 84, kk_ _ 100, kk_ _ 102, kk_ _ 0, kk_ _ 70, kk_ _ 54,
    kk_ _ 0, kk_ _ 28, kk_ _ 48, kk_ _ 84, kk_ _ 44, kk_ _ 54, kk_ _ 18, kk_ _ 50, kk_ _ 174,
    kk_ _ 48, kk_ _ 46, kk_ _ 138, kk_ _ 180, kk_ _ 26, kk_ _ 132, kk_ _ 0, kk_ _ 32]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C34001 : ∀ n : ℕ, 34001 ≤ n → n ≤ 34500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 60, kk_ _ 36, kk_ _ 142, kk_ _ 150, kk_ _ 48, kk_ _ 50, kk_ _ 204, kk_ _ 18,
    kk_ _ 106, kk_ _ 0, kk_ _ 150, kk_ _ 100, kk_ _ 6, kk_ _ 30, kk_ _ 10, kk_ _ 0, kk_ _ 0,
    kk_ _ 4, kk_ _ 174, kk_ _ 0, kk_ _ 100, kk_ _ 216, kk_ _ 12, kk_ _ 14, kk_ _ 108, kk_ _ 90,
    kk_ _ 130, kk_ _ 162, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 66, kk_ _ 194, kk_ _ 144, kk_ _ 72,
    kk_ _ 52, kk_ _ 54, kk_ _ 108, kk_ _ 46, kk_ _ 48, kk_ _ 42, kk_ _ 44, kk_ _ 174, kk_ _ 54,
    kk_ _ 58, kk_ _ 168, kk_ _ 36, kk_ _ 34, kk_ _ 156, kk_ _ 42, kk_ _ 40, kk_ _ 180, kk_ _ 66,
    kk_ _ 50, kk_ _ 48, kk_ _ 72, kk_ _ 146, kk_ _ 96, kk_ _ 150, kk_ _ 178, kk_ _ 90, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 100, kk_ _ 270, kk_ _ 6, kk_ _ 10, kk_ _ 78, kk_ _ 0,
    kk_ _ 14, kk_ _ 114, kk_ _ 0, kk_ _ 8, kk_ _ 132, kk_ _ 6, kk_ _ 28, kk_ _ 0, kk_ _ 0,
    kk_ _ 100, kk_ _ 240, kk_ _ 6, kk_ _ 44, kk_ _ 42, kk_ _ 0, kk_ _ 44, kk_ _ 144, kk_ _ 6,
    kk_ _ 32, kk_ _ 120, kk_ _ 0, kk_ _ 26, kk_ _ 30, kk_ _ 42, kk_ _ 20, kk_ _ 66, kk_ _ 36,
    kk_ _ 14, kk_ _ 138, kk_ _ 30, kk_ _ 56, kk_ _ 48, kk_ _ 24, kk_ _ 50, kk_ _ 0, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 48, kk_ _ 10, kk_ _ 96, kk_ _ 42, kk_ _ 56, kk_ _ 72, kk_ _ 0,
    kk_ _ 20, kk_ _ 18, kk_ _ 24, kk_ _ 22, kk_ _ 180, kk_ _ 30, kk_ _ 14, kk_ _ 36, kk_ _ 18,
    kk_ _ 68, kk_ _ 0, kk_ _ 42, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 48, kk_ _ 0, kk_ _ 58,
    kk_ _ 12, kk_ _ 0, kk_ _ 8, kk_ _ 24, kk_ _ 18, kk_ _ 20, kk_ _ 0, kk_ _ 12, kk_ _ 14,
    kk_ _ 30, kk_ _ 60, kk_ _ 10, kk_ _ 42, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 8, kk_ _ 6,
    kk_ _ 42, kk_ _ 8, kk_ _ 0, kk_ _ 12, kk_ _ 20, kk_ _ 0, kk_ _ 48, kk_ _ 4, kk_ _ 12, kk_ _ 0,
    kk_ _ 32, kk_ _ 30, kk_ _ 36, kk_ _ 16, kk_ _ 0, kk_ _ 12, kk_ _ 28, kk_ _ 24, kk_ _ 84,
    kk_ _ 20, kk_ _ 12, kk_ _ 0, kk_ _ 16, kk_ _ 102, kk_ _ 126, kk_ _ 8, kk_ _ 0, kk_ _ 66,
    kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 10, kk_ _ 114, kk_ _ 6, kk_ _ 26, kk_ _ 42, kk_ _ 0, kk_ _ 46,
    kk_ _ 18, kk_ _ 84, kk_ _ 122, kk_ _ 30, kk_ _ 90, kk_ _ 26, kk_ _ 60, kk_ _ 30, kk_ _ 20,
    kk_ _ 0, kk_ _ 24, kk_ _ 80, kk_ _ 48, kk_ _ 60, kk_ _ 44, kk_ _ 54, kk_ _ 66, kk_ _ 38,
    kk_ _ 0, kk_ _ 96, kk_ _ 4, kk_ _ 60, kk_ _ 0, kk_ _ 70, kk_ _ 66, kk_ _ 66, kk_ _ 34, kk_ _ 0,
    kk_ _ 60, kk_ _ 14, kk_ _ 24, kk_ _ 66, kk_ _ 20, kk_ _ 48, kk_ _ 84, kk_ _ 16, kk_ _ 0,
    kk_ _ 78, kk_ _ 22, kk_ _ 6, kk_ _ 36, kk_ _ 46, kk_ _ 0, kk_ _ 0, kk_ _ 70, kk_ _ 36, kk_ _ 6,
    kk_ _ 8, kk_ _ 168, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 60, kk_ _ 8, kk_ _ 6, kk_ _ 24, kk_ _ 14,
    kk_ _ 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C34501 : ∀ n : ℕ, 34501 ≤ n → n ≤ 35000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 0, kk_ _ 16, kk_ _ 6, kk_ _ 6, kk_ _ 10, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 96,
    kk_ _ 0, kk_ _ 22, kk_ _ 66, kk_ _ 12, kk_ _ 16, kk_ _ 60, kk_ _ 12, kk_ _ 50, kk_ _ 48,
    kk_ _ 0, kk_ _ 52, kk_ _ 42, kk_ _ 0, kk_ _ 44, kk_ _ 36, kk_ _ 0, kk_ _ 32, kk_ _ 54,
    kk_ _ 36, kk_ _ 46, kk_ _ 48, kk_ _ 42, kk_ _ 20, kk_ _ 66, kk_ _ 24, kk_ _ 20, kk_ _ 60,
    kk_ _ 30, kk_ _ 32, kk_ _ 90, kk_ _ 108, kk_ _ 32, kk_ _ 0, kk_ _ 66, kk_ _ 4, kk_ _ 0,
    kk_ _ 0, kk_ _ 10, kk_ _ 12, kk_ _ 6, kk_ _ 8, kk_ _ 12, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 138,
    kk_ _ 20, kk_ _ 0, kk_ _ 72, kk_ _ 14, kk_ _ 12, kk_ _ 30, kk_ _ 80, kk_ _ 42, kk_ _ 24,
    kk_ _ 22, kk_ _ 0, kk_ _ 96, kk_ _ 32, kk_ _ 30, kk_ _ 48, kk_ _ 10, kk_ _ 30, kk_ _ 42,
    kk_ _ 40, kk_ _ 0, kk_ _ 0, kk_ _ 40, kk_ _ 24, kk_ _ 186, kk_ _ 8, kk_ _ 12, kk_ _ 144,
    kk_ _ 14, kk_ _ 0, kk_ _ 18, kk_ _ 22, kk_ _ 0, kk_ _ 72, kk_ _ 10, kk_ _ 0, kk_ _ 78, kk_ _ 4,
    kk_ _ 18, kk_ _ 0, kk_ _ 40, kk_ _ 12, kk_ _ 0, kk_ _ 8, kk_ _ 24, kk_ _ 48, kk_ _ 28, kk_ _ 0,
    kk_ _ 54, kk_ _ 14, kk_ _ 30, kk_ _ 18, kk_ _ 26, kk_ _ 42, kk_ _ 30, kk_ _ 40, kk_ _ 0,
    kk_ _ 36, kk_ _ 4, kk_ _ 54, kk_ _ 0, kk_ _ 28, kk_ _ 30, kk_ _ 84, kk_ _ 44, kk_ _ 0,
    kk_ _ 198, kk_ _ 4, kk_ _ 96, kk_ _ 0, kk_ _ 10, kk_ _ 12, kk_ _ 6, kk_ _ 8, kk_ _ 0, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 78, kk_ _ 74, kk_ _ 12, kk_ _ 78, kk_ _ 34, kk_ _ 72, kk_ _ 30,
    kk_ _ 40, kk_ _ 0, kk_ _ 24, kk_ _ 22, kk_ _ 84, kk_ _ 30, kk_ _ 28, kk_ _ 54, kk_ _ 48,
    kk_ _ 50, kk_ _ 42, kk_ _ 42, kk_ _ 40, kk_ _ 42, kk_ _ 0, kk_ _ 62, kk_ _ 30, kk_ _ 6,
    kk_ _ 34, kk_ _ 54, kk_ _ 0, kk_ _ 62, kk_ _ 60, kk_ _ 18, kk_ _ 20, kk_ _ 48, kk_ _ 12,
    kk_ _ 14, kk_ _ 78, kk_ _ 144, kk_ _ 32, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 32,
    kk_ _ 96, kk_ _ 108, kk_ _ 14, kk_ _ 12, kk_ _ 102, kk_ _ 14, kk_ _ 18, kk_ _ 216, kk_ _ 28,
    kk_ _ 0, kk_ _ 24, kk_ _ 208, kk_ _ 0, kk_ _ 60, kk_ _ 32, kk_ _ 0, kk_ _ 78, kk_ _ 10,
    kk_ _ 210, kk_ _ 48, kk_ _ 46, kk_ _ 18, kk_ _ 0, kk_ _ 50, kk_ _ 18, kk_ _ 60, kk_ _ 8,
    kk_ _ 144, kk_ _ 150, kk_ _ 28, kk_ _ 0, kk_ _ 66, kk_ _ 46, kk_ _ 0, kk_ _ 102, kk_ _ 26,
    kk_ _ 144, kk_ _ 180, kk_ _ 10, kk_ _ 18, kk_ _ 90, kk_ _ 88, kk_ _ 24, kk_ _ 0, kk_ _ 22,
    kk_ _ 186, kk_ _ 138, kk_ _ 34, kk_ _ 0, kk_ _ 12, kk_ _ 70, kk_ _ 6, kk_ _ 150, kk_ _ 110,
    kk_ _ 0, kk_ _ 0, kk_ _ 16, kk_ _ 84, kk_ _ 120, kk_ _ 10, kk_ _ 54, kk_ _ 78, kk_ _ 106,
    kk_ _ 102, kk_ _ 0, kk_ _ 44, kk_ _ 66, kk_ _ 240, kk_ _ 70, kk_ _ 78, kk_ _ 30, kk_ _ 32,
    kk_ _ 84, kk_ _ 60]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C35001 : ∀ n : ℕ, 35001 ≤ n → n ≤ 35500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 52, kk_ _ 126, kk_ _ 246, kk_ _ 44, kk_ _ 60, kk_ _ 48, kk_ _ 94, kk_ _ 54,
    kk_ _ 36, kk_ _ 70, kk_ _ 60, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 222, kk_ _ 50, kk_ _ 84,
    kk_ _ 54, kk_ _ 14, kk_ _ 12, kk_ _ 18, kk_ _ 16, kk_ _ 84, kk_ _ 204, kk_ _ 68, kk_ _ 0,
    kk_ _ 0, kk_ _ 4, kk_ _ 96, kk_ _ 0, kk_ _ 8, kk_ _ 36, kk_ _ 42, kk_ _ 14, kk_ _ 0, kk_ _ 12,
    kk_ _ 154, kk_ _ 6, kk_ _ 180, kk_ _ 10, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 204, kk_ _ 0,
    kk_ _ 8, kk_ _ 24, kk_ _ 12, kk_ _ 14, kk_ _ 0, kk_ _ 48, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 294, kk_ _ 26, kk_ _ 0, kk_ _ 30, kk_ _ 32, kk_ _ 6, kk_ _ 102, kk_ _ 44,
    kk_ _ 0, kk_ _ 150, kk_ _ 16, kk_ _ 6, kk_ _ 84, kk_ _ 10, kk_ _ 0, kk_ _ 84, kk_ _ 4, kk_ _ 6,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 66, kk_ _ 134, kk_ _ 0, kk_ _ 432, kk_ _ 64, kk_ _ 6,
    kk_ _ 60, kk_ _ 52, kk_ _ 0, kk_ _ 84, kk_ _ 26, kk_ _ 24, kk_ _ 72, kk_ _ 40, kk_ _ 84,
    kk_ _ 36, kk_ _ 34, kk_ _ 78, kk_ _ 132, kk_ _ 34, kk_ _ 84, kk_ _ 114, kk_ _ 28, kk_ _ 0,
    kk_ _ 54, kk_ _ 46, kk_ _ 156, kk_ _ 102, kk_ _ 10, kk_ _ 54, kk_ _ 66, kk_ _ 64, kk_ _ 48,
    kk_ _ 0, kk_ _ 94, kk_ _ 54, kk_ _ 0, kk_ _ 28, kk_ _ 60, kk_ _ 84, kk_ _ 76, kk_ _ 126,
    kk_ _ 12, kk_ _ 40, kk_ _ 84, kk_ _ 156, kk_ _ 20, kk_ _ 78, kk_ _ 0, kk_ _ 26, kk_ _ 84,
    kk_ _ 0, kk_ _ 8, kk_ _ 102, kk_ _ 156, kk_ _ 14, kk_ _ 0, kk_ _ 12, kk_ _ 20, kk_ _ 6,
    kk_ _ 48, kk_ _ 50, kk_ _ 0, kk_ _ 0, kk_ _ 56, kk_ _ 6, kk_ _ 30, kk_ _ 22, kk_ _ 0,
    kk_ _ 144, kk_ _ 16, kk_ _ 30, kk_ _ 18, kk_ _ 10, kk_ _ 24, kk_ _ 48, kk_ _ 16, kk_ _ 18,
    kk_ _ 0, kk_ _ 196, kk_ _ 24, kk_ _ 0, kk_ _ 8, kk_ _ 42, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 72,
    kk_ _ 8, kk_ _ 6, kk_ _ 18, kk_ _ 26, kk_ _ 0, kk_ _ 60, kk_ _ 20, kk_ _ 18, kk_ _ 90,
    kk_ _ 32, kk_ _ 12, kk_ _ 0, kk_ _ 38, kk_ _ 66, kk_ _ 42, kk_ _ 160, kk_ _ 0, kk_ _ 42,
    kk_ _ 14, kk_ _ 78, kk_ _ 48, kk_ _ 20, kk_ _ 48, kk_ _ 24, kk_ _ 40, kk_ _ 0, kk_ _ 66,
    kk_ _ 22, kk_ _ 6, kk_ _ 72, kk_ _ 10, kk_ _ 0, kk_ _ 42, kk_ _ 4, kk_ _ 108, kk_ _ 0,
    kk_ _ 124, kk_ _ 42, kk_ _ 0, kk_ _ 28, kk_ _ 120, kk_ _ 6, kk_ _ 8, kk_ _ 90, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 24, kk_ _ 20, kk_ _ 102, kk_ _ 30, kk_ _ 14, kk_ _ 12, kk_ _ 0,
    kk_ _ 158, kk_ _ 102, kk_ _ 6, kk_ _ 64, kk_ _ 0, kk_ _ 0, kk_ _ 58, kk_ _ 90, kk_ _ 6,
    kk_ _ 34, kk_ _ 78, kk_ _ 0, kk_ _ 44, kk_ _ 42, kk_ _ 60, kk_ _ 22, kk_ _ 132, kk_ _ 36,
    kk_ _ 52, kk_ _ 30, kk_ _ 30, kk_ _ 62, kk_ _ 60, kk_ _ 24, kk_ _ 40, kk_ _ 42, kk_ _ 0,
    kk_ _ 44, kk_ _ 48, kk_ _ 36, kk_ _ 8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C35501 : ∀ n : ℕ, 35501 ≤ n → n ≤ 36000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 300, kk_ _ 66, kk_ _ 68, kk_ _ 0, kk_ _ 0, kk_ _ 20, kk_ _ 90, kk_ _ 6, kk_ _ 10,
    kk_ _ 12, kk_ _ 0, kk_ _ 14, kk_ _ 18, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 30, kk_ _ 32, kk_ _ 0, kk_ _ 24, kk_ _ 26, kk_ _ 42, kk_ _ 18, kk_ _ 16, kk_ _ 18,
    kk_ _ 36, kk_ _ 32, kk_ _ 30, kk_ _ 30, kk_ _ 28, kk_ _ 24, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 42, kk_ _ 40, kk_ _ 252, kk_ _ 12, kk_ _ 10, kk_ _ 12, kk_ _ 264, kk_ _ 82, kk_ _ 0,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 72, kk_ _ 70, kk_ _ 0, kk_ _ 12, kk_ _ 10, kk_ _ 162,
    kk_ _ 120, kk_ _ 190, kk_ _ 222, kk_ _ 0, kk_ _ 110, kk_ _ 258, kk_ _ 54, kk_ _ 52, kk_ _ 120,
    kk_ _ 102, kk_ _ 40, kk_ _ 96, kk_ _ 42, kk_ _ 34, kk_ _ 108, kk_ _ 222, kk_ _ 110, kk_ _ 102,
    kk_ _ 30, kk_ _ 80, kk_ _ 78, kk_ _ 144, kk_ _ 146, kk_ _ 114, kk_ _ 138, kk_ _ 68, kk_ _ 66,
    kk_ _ 132, kk_ _ 64, kk_ _ 78, kk_ _ 0, kk_ _ 56, kk_ _ 72, kk_ _ 0, kk_ _ 152, kk_ _ 78,
    kk_ _ 114, kk_ _ 68, kk_ _ 84, kk_ _ 120, kk_ _ 118, kk_ _ 186, kk_ _ 102, kk_ _ 100,
    kk_ _ 102, kk_ _ 30, kk_ _ 26, kk_ _ 132, kk_ _ 90, kk_ _ 38, kk_ _ 120, kk_ _ 96, kk_ _ 38,
    kk_ _ 114, kk_ _ 150, kk_ _ 50, kk_ _ 276, kk_ _ 198, kk_ _ 110, kk_ _ 0, kk_ _ 0, kk_ _ 130,
    kk_ _ 144, kk_ _ 60, kk_ _ 8, kk_ _ 12, kk_ _ 66, kk_ _ 14, kk_ _ 0, kk_ _ 228, kk_ _ 20,
    kk_ _ 0, kk_ _ 84, kk_ _ 80, kk_ _ 0, kk_ _ 90, kk_ _ 34, kk_ _ 6, kk_ _ 36, kk_ _ 40, kk_ _ 0,
    kk_ _ 96, kk_ _ 22, kk_ _ 24, kk_ _ 258, kk_ _ 22, kk_ _ 54, kk_ _ 54, kk_ _ 16, kk_ _ 42,
    kk_ _ 60, kk_ _ 46, kk_ _ 36, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 204, kk_ _ 0,
    kk_ _ 40, kk_ _ 66, kk_ _ 84, kk_ _ 14, kk_ _ 18, kk_ _ 18, kk_ _ 14, kk_ _ 54, kk_ _ 24,
    kk_ _ 70, kk_ _ 0, kk_ _ 30, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 10, kk_ _ 90, kk_ _ 6, kk_ _ 16,
    kk_ _ 48, kk_ _ 0, kk_ _ 16, kk_ _ 24, kk_ _ 6, kk_ _ 20, kk_ _ 90, kk_ _ 0, kk_ _ 14,
    kk_ _ 30, kk_ _ 0, kk_ _ 8, kk_ _ 120, kk_ _ 24, kk_ _ 46, kk_ _ 0, kk_ _ 18, kk_ _ 14,
    kk_ _ 48, kk_ _ 24, kk_ _ 10, kk_ _ 60, kk_ _ 30, kk_ _ 16, kk_ _ 0, kk_ _ 0, kk_ _ 22,
    kk_ _ 66, kk_ _ 6, kk_ _ 44, kk_ _ 108, kk_ _ 0, kk_ _ 50, kk_ _ 18, kk_ _ 6, kk_ _ 50,
    kk_ _ 42, kk_ _ 0, kk_ _ 26, kk_ _ 90, kk_ _ 78, kk_ _ 20, kk_ _ 0, kk_ _ 72, kk_ _ 14,
    kk_ _ 60, kk_ _ 42, kk_ _ 20, kk_ _ 48, kk_ _ 36, kk_ _ 50, kk_ _ 0, kk_ _ 30, kk_ _ 22,
    kk_ _ 6, kk_ _ 48, kk_ _ 38, kk_ _ 0, kk_ _ 42, kk_ _ 16, kk_ _ 0, kk_ _ 102, kk_ _ 4,
    kk_ _ 24, kk_ _ 0, kk_ _ 28, kk_ _ 12, kk_ _ 0, kk_ _ 8, kk_ _ 24, kk_ _ 78, kk_ _ 8, kk_ _ 0,
    kk_ _ 12, kk_ _ 14, kk_ _ 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C36001 : ∀ n : ℕ, 36001 ≤ n → n ≤ 36500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 150, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 42, kk_ _ 52, kk_ _ 60, kk_ _ 12, kk_ _ 10, kk_ _ 78, kk_ _ 120, kk_ _ 34, kk_ _ 72,
    kk_ _ 0, kk_ _ 22, kk_ _ 42, kk_ _ 30, kk_ _ 28, kk_ _ 36, kk_ _ 12, kk_ _ 58, kk_ _ 54,
    kk_ _ 18, kk_ _ 40, kk_ _ 48, kk_ _ 0, kk_ _ 46, kk_ _ 66, kk_ _ 0, kk_ _ 62, kk_ _ 60,
    kk_ _ 0, kk_ _ 8, kk_ _ 60, kk_ _ 18, kk_ _ 70, kk_ _ 0, kk_ _ 12, kk_ _ 20, kk_ _ 72,
    kk_ _ 18, kk_ _ 94, kk_ _ 12, kk_ _ 0, kk_ _ 32, kk_ _ 90, kk_ _ 6, kk_ _ 32, kk_ _ 0, kk_ _ 0,
    kk_ _ 50, kk_ _ 96, kk_ _ 102, kk_ _ 20, kk_ _ 12, kk_ _ 108, kk_ _ 14, kk_ _ 126, kk_ _ 60,
    kk_ _ 22, kk_ _ 0, kk_ _ 96, kk_ _ 26, kk_ _ 0, kk_ _ 78, kk_ _ 10, kk_ _ 126, kk_ _ 72,
    kk_ _ 40, kk_ _ 12, kk_ _ 0, kk_ _ 56, kk_ _ 138, kk_ _ 60, kk_ _ 28, kk_ _ 0, kk_ _ 54,
    kk_ _ 98, kk_ _ 84, kk_ _ 18, kk_ _ 20, kk_ _ 36, kk_ _ 66, kk_ _ 40, kk_ _ 72, kk_ _ 270,
    kk_ _ 46, kk_ _ 24, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 84, kk_ _ 34, kk_ _ 66, kk_ _ 330,
    kk_ _ 40, kk_ _ 66, kk_ _ 108, kk_ _ 56, kk_ _ 0, kk_ _ 102, kk_ _ 4, kk_ _ 54, kk_ _ 0,
    kk_ _ 10, kk_ _ 30, kk_ _ 6, kk_ _ 16, kk_ _ 36, kk_ _ 0, kk_ _ 122, kk_ _ 150, kk_ _ 6,
    kk_ _ 76, kk_ _ 30, kk_ _ 0, kk_ _ 26, kk_ _ 54, kk_ _ 30, kk_ _ 20, kk_ _ 0, kk_ _ 24,
    kk_ _ 14, kk_ _ 6, kk_ _ 18, kk_ _ 32, kk_ _ 0, kk_ _ 48, kk_ _ 26, kk_ _ 0, kk_ _ 42, kk_ _ 4,
    kk_ _ 24, kk_ _ 0, kk_ _ 28, kk_ _ 12, kk_ _ 174, kk_ _ 8, kk_ _ 96, kk_ _ 180, kk_ _ 22,
    kk_ _ 0, kk_ _ 18, kk_ _ 46, kk_ _ 0, kk_ _ 72, kk_ _ 4, kk_ _ 36, kk_ _ 0, kk_ _ 10, kk_ _ 42,
    kk_ _ 0, kk_ _ 38, kk_ _ 24, kk_ _ 0, kk_ _ 22, kk_ _ 30, kk_ _ 18, kk_ _ 14, kk_ _ 60,
    kk_ _ 12, kk_ _ 20, kk_ _ 144, kk_ _ 96, kk_ _ 130, kk_ _ 0, kk_ _ 0, kk_ _ 38, kk_ _ 6,
    kk_ _ 108, kk_ _ 32, kk_ _ 0, kk_ _ 78, kk_ _ 16, kk_ _ 108, kk_ _ 132, kk_ _ 10, kk_ _ 24,
    kk_ _ 90, kk_ _ 100, kk_ _ 18, kk_ _ 0, kk_ _ 76, kk_ _ 186, kk_ _ 72, kk_ _ 8, kk_ _ 0,
    kk_ _ 66, kk_ _ 46, kk_ _ 0, kk_ _ 78, kk_ _ 40, kk_ _ 102, kk_ _ 54, kk_ _ 58, kk_ _ 150,
    kk_ _ 30, kk_ _ 52, kk_ _ 66, kk_ _ 132, kk_ _ 22, kk_ _ 60, kk_ _ 42, kk_ _ 34, kk_ _ 78,
    kk_ _ 48, kk_ _ 34, kk_ _ 42, kk_ _ 114, kk_ _ 40, kk_ _ 42, kk_ _ 0, kk_ _ 62, kk_ _ 246,
    kk_ _ 120, kk_ _ 52, kk_ _ 54, kk_ _ 12, kk_ _ 94, kk_ _ 150, kk_ _ 0, kk_ _ 20, kk_ _ 72,
    kk_ _ 0, kk_ _ 8, kk_ _ 168, kk_ _ 6, kk_ _ 8, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 18,
    kk_ _ 20, kk_ _ 0, kk_ _ 12, kk_ _ 10, kk_ _ 12, kk_ _ 36, kk_ _ 38, kk_ _ 108, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 30]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C36501 : ∀ n : ℕ, 36501 ≤ n → n ≤ 37000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 22, kk_ _ 24, kk_ _ 36, kk_ _ 34, kk_ _ 42, kk_ _ 18, kk_ _ 16, kk_ _ 36, kk_ _ 24,
    kk_ _ 22, kk_ _ 42, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 52, kk_ _ 54, kk_ _ 6, kk_ _ 14,
    kk_ _ 12, kk_ _ 0, kk_ _ 16, kk_ _ 18, kk_ _ 24, kk_ _ 22, kk_ _ 0, kk_ _ 30, kk_ _ 4, kk_ _ 6,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 18, kk_ _ 0, kk_ _ 10, kk_ _ 12, kk_ _ 6,
    kk_ _ 8, kk_ _ 18, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 18, kk_ _ 8, kk_ _ 6, kk_ _ 12, kk_ _ 10,
    kk_ _ 0, kk_ _ 42, kk_ _ 4, kk_ _ 78, kk_ _ 0, kk_ _ 68, kk_ _ 60, kk_ _ 30, kk_ _ 28,
    kk_ _ 54, kk_ _ 78, kk_ _ 22, kk_ _ 60, kk_ _ 18, kk_ _ 44, kk_ _ 0, kk_ _ 60, kk_ _ 4,
    kk_ _ 36, kk_ _ 0, kk_ _ 32, kk_ _ 12, kk_ _ 0, kk_ _ 8, kk_ _ 120, kk_ _ 42, kk_ _ 88,
    kk_ _ 0, kk_ _ 84, kk_ _ 14, kk_ _ 108, kk_ _ 78, kk_ _ 20, kk_ _ 12, kk_ _ 24, kk_ _ 40,
    kk_ _ 0, kk_ _ 36, kk_ _ 22, kk_ _ 0, kk_ _ 42, kk_ _ 10, kk_ _ 0, kk_ _ 102, kk_ _ 4,
    kk_ _ 60, kk_ _ 0, kk_ _ 16, kk_ _ 18, kk_ _ 0, kk_ _ 22, kk_ _ 48, kk_ _ 6, kk_ _ 8, kk_ _ 54,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 42, kk_ _ 0, kk_ _ 26, kk_ _ 42, kk_ _ 120,
    kk_ _ 20, kk_ _ 18, kk_ _ 210, kk_ _ 14, kk_ _ 24, kk_ _ 0, kk_ _ 20, kk_ _ 66, kk_ _ 36,
    kk_ _ 34, kk_ _ 0, kk_ _ 30, kk_ _ 14, kk_ _ 6, kk_ _ 36, kk_ _ 20, kk_ _ 0, kk_ _ 24,
    kk_ _ 16, kk_ _ 0, kk_ _ 78, kk_ _ 10, kk_ _ 6, kk_ _ 138, kk_ _ 10, kk_ _ 0, kk_ _ 0, kk_ _ 4,
    kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 14, kk_ _ 36, kk_ _ 78, kk_ _ 8, kk_ _ 54,
    kk_ _ 66, kk_ _ 14, kk_ _ 0, kk_ _ 90, kk_ _ 20, kk_ _ 6, kk_ _ 30, kk_ _ 28, kk_ _ 0,
    kk_ _ 180, kk_ _ 32, kk_ _ 6, kk_ _ 42, kk_ _ 40, kk_ _ 0, kk_ _ 42, kk_ _ 50, kk_ _ 18,
    kk_ _ 60, kk_ _ 34, kk_ _ 12, kk_ _ 0, kk_ _ 28, kk_ _ 72, kk_ _ 60, kk_ _ 22, kk_ _ 0,
    kk_ _ 12, kk_ _ 40, kk_ _ 84, kk_ _ 78, kk_ _ 10, kk_ _ 60, kk_ _ 0, kk_ _ 26, kk_ _ 54,
    kk_ _ 0, kk_ _ 8, kk_ _ 48, kk_ _ 36, kk_ _ 14, kk_ _ 0, kk_ _ 12, kk_ _ 82, kk_ _ 6, kk_ _ 18,
    kk_ _ 26, kk_ _ 0, kk_ _ 0, kk_ _ 16, kk_ _ 18, kk_ _ 6, kk_ _ 10, kk_ _ 12, kk_ _ 0, kk_ _ 14,
    kk_ _ 30, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 10, kk_ _ 12,
    kk_ _ 6, kk_ _ 8, kk_ _ 108, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 30, kk_ _ 22, kk_ _ 66, kk_ _ 24,
    kk_ _ 56, kk_ _ 60, kk_ _ 18, kk_ _ 16, kk_ _ 132, kk_ _ 36, kk_ _ 50, kk_ _ 42, kk_ _ 0,
    kk_ _ 28, kk_ _ 120, kk_ _ 0, kk_ _ 38, kk_ _ 36, kk_ _ 12, kk_ _ 74, kk_ _ 60, kk_ _ 12,
    kk_ _ 20, kk_ _ 66, kk_ _ 0, kk_ _ 20]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C37001 : ∀ n : ℕ, 37001 ≤ n → n ≤ 37500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 180, kk_ _ 0, kk_ _ 8, kk_ _ 174, kk_ _ 12, kk_ _ 8, kk_ _ 0, kk_ _ 42, kk_ _ 4,
    kk_ _ 0, kk_ _ 0, kk_ _ 26, kk_ _ 192, kk_ _ 30, kk_ _ 10, kk_ _ 18, kk_ _ 54, kk_ _ 14,
    kk_ _ 24, kk_ _ 0, kk_ _ 20, kk_ _ 96, kk_ _ 42, kk_ _ 50, kk_ _ 0, kk_ _ 72, kk_ _ 4, kk_ _ 6,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 24, kk_ _ 52, kk_ _ 210, kk_ _ 48, kk_ _ 52, kk_ _ 24,
    kk_ _ 96, kk_ _ 20, kk_ _ 18, kk_ _ 42, kk_ _ 34, kk_ _ 138, kk_ _ 0, kk_ _ 28, kk_ _ 162,
    kk_ _ 96, kk_ _ 76, kk_ _ 0, kk_ _ 60, kk_ _ 80, kk_ _ 174, kk_ _ 18, kk_ _ 10, kk_ _ 90,
    kk_ _ 90, kk_ _ 26, kk_ _ 66, kk_ _ 0, kk_ _ 62, kk_ _ 60, kk_ _ 0, kk_ _ 64, kk_ _ 180,
    kk_ _ 42, kk_ _ 8, kk_ _ 84, kk_ _ 138, kk_ _ 80, kk_ _ 0, kk_ _ 18, kk_ _ 46, kk_ _ 132,
    kk_ _ 24, kk_ _ 10, kk_ _ 102, kk_ _ 36, kk_ _ 16, kk_ _ 60, kk_ _ 0, kk_ _ 38, kk_ _ 114,
    kk_ _ 6, kk_ _ 50, kk_ _ 30, kk_ _ 0, kk_ _ 50, kk_ _ 78, kk_ _ 180, kk_ _ 20, kk_ _ 0,
    kk_ _ 60, kk_ _ 4, kk_ _ 90, kk_ _ 0, kk_ _ 10, kk_ _ 144, kk_ _ 6, kk_ _ 26, kk_ _ 0, kk_ _ 0,
    kk_ _ 14, kk_ _ 108, kk_ _ 36, kk_ _ 8, kk_ _ 12, kk_ _ 96, kk_ _ 92, kk_ _ 0, kk_ _ 102,
    kk_ _ 22, kk_ _ 0, kk_ _ 138, kk_ _ 26, kk_ _ 48, kk_ _ 42, kk_ _ 10, kk_ _ 18, kk_ _ 36,
    kk_ _ 38, kk_ _ 222, kk_ _ 0, kk_ _ 28, kk_ _ 30, kk_ _ 60, kk_ _ 62, kk_ _ 0, kk_ _ 54,
    kk_ _ 56, kk_ _ 78, kk_ _ 60, kk_ _ 10, kk_ _ 12, kk_ _ 96, kk_ _ 52, kk_ _ 90, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 78, kk_ _ 28, kk_ _ 30, kk_ _ 84, kk_ _ 34, kk_ _ 72, kk_ _ 18,
    kk_ _ 16, kk_ _ 18, kk_ _ 24, kk_ _ 22, kk_ _ 78, kk_ _ 60, kk_ _ 32, kk_ _ 0, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 42, kk_ _ 0, kk_ _ 14, kk_ _ 12, kk_ _ 156, kk_ _ 8,
    kk_ _ 78, kk_ _ 24, kk_ _ 22, kk_ _ 0, kk_ _ 0, kk_ _ 20, kk_ _ 36, kk_ _ 24, kk_ _ 10,
    kk_ _ 12, kk_ _ 12, kk_ _ 16, kk_ _ 42, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 30,
    kk_ _ 0, kk_ _ 8, kk_ _ 36, kk_ _ 66, kk_ _ 20, kk_ _ 0, kk_ _ 42, kk_ _ 14, kk_ _ 24,
    kk_ _ 114, kk_ _ 20, kk_ _ 138, kk_ _ 30, kk_ _ 88, kk_ _ 0, kk_ _ 42, kk_ _ 22, kk_ _ 6,
    kk_ _ 36, kk_ _ 86, kk_ _ 0, kk_ _ 72, kk_ _ 34, kk_ _ 78, kk_ _ 144, kk_ _ 22, kk_ _ 42,
    kk_ _ 0, kk_ _ 16, kk_ _ 66, kk_ _ 60, kk_ _ 52, kk_ _ 96, kk_ _ 12, kk_ _ 74, kk_ _ 78,
    kk_ _ 0, kk_ _ 20, kk_ _ 48, kk_ _ 0, kk_ _ 40, kk_ _ 42, kk_ _ 30, kk_ _ 8, kk_ _ 60,
    kk_ _ 90, kk_ _ 100, kk_ _ 0, kk_ _ 18, kk_ _ 26, kk_ _ 60, kk_ _ 30, kk_ _ 10, kk_ _ 96,
    kk_ _ 30, kk_ _ 32, kk_ _ 168, kk_ _ 0, kk_ _ 22, kk_ _ 24, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6,
    kk_ _ 4, kk_ _ 90]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C37501 : ∀ n : ℕ, 37501 ≤ n → n ≤ 38000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 0, kk_ _ 14, kk_ _ 12, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 24, kk_ _ 14, kk_ _ 0,
    kk_ _ 18, kk_ _ 28, kk_ _ 6, kk_ _ 24, kk_ _ 10, kk_ _ 0, kk_ _ 30, kk_ _ 4, kk_ _ 72, kk_ _ 0,
    kk_ _ 10, kk_ _ 30, kk_ _ 6, kk_ _ 16, kk_ _ 0, kk_ _ 0, kk_ _ 22, kk_ _ 36, kk_ _ 6, kk_ _ 10,
    kk_ _ 12, kk_ _ 0, kk_ _ 16, kk_ _ 54, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 30,
    kk_ _ 0, kk_ _ 8, kk_ _ 36, kk_ _ 6, kk_ _ 20, kk_ _ 0, kk_ _ 0, kk_ _ 14, kk_ _ 24, kk_ _ 36,
    kk_ _ 8, kk_ _ 90, kk_ _ 30, kk_ _ 14, kk_ _ 0, kk_ _ 48, kk_ _ 22, kk_ _ 6, kk_ _ 42,
    kk_ _ 26, kk_ _ 0, kk_ _ 42, kk_ _ 34, kk_ _ 18, kk_ _ 36, kk_ _ 62, kk_ _ 12, kk_ _ 0,
    kk_ _ 28, kk_ _ 144, kk_ _ 60, kk_ _ 8, kk_ _ 0, kk_ _ 12, kk_ _ 100, kk_ _ 0, kk_ _ 162,
    kk_ _ 4, kk_ _ 36, kk_ _ 0, kk_ _ 40, kk_ _ 150, kk_ _ 0, kk_ _ 116, kk_ _ 24, kk_ _ 78,
    kk_ _ 22, kk_ _ 126, kk_ _ 18, kk_ _ 14, kk_ _ 132, kk_ _ 18, kk_ _ 34, kk_ _ 96, kk_ _ 30,
    kk_ _ 110, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 150, kk_ _ 0, kk_ _ 82, kk_ _ 96, kk_ _ 12,
    kk_ _ 74, kk_ _ 90, kk_ _ 120, kk_ _ 70, kk_ _ 66, kk_ _ 0, kk_ _ 28, kk_ _ 78, kk_ _ 24,
    kk_ _ 106, kk_ _ 84, kk_ _ 150, kk_ _ 68, kk_ _ 114, kk_ _ 78, kk_ _ 44, kk_ _ 132, kk_ _ 42,
    kk_ _ 110, kk_ _ 54, kk_ _ 0, kk_ _ 32, kk_ _ 60, kk_ _ 60, kk_ _ 56, kk_ _ 114, kk_ _ 102,
    kk_ _ 70, kk_ _ 144, kk_ _ 18, kk_ _ 104, kk_ _ 78, kk_ _ 108, kk_ _ 26, kk_ _ 132, kk_ _ 84,
    kk_ _ 32, kk_ _ 0, kk_ _ 0, kk_ _ 68, kk_ _ 180, kk_ _ 42, kk_ _ 8, kk_ _ 174, kk_ _ 102,
    kk_ _ 14, kk_ _ 0, kk_ _ 210, kk_ _ 86, kk_ _ 6, kk_ _ 24, kk_ _ 62, kk_ _ 0, kk_ _ 0,
    kk_ _ 16, kk_ _ 36, kk_ _ 228, kk_ _ 10, kk_ _ 24, kk_ _ 126, kk_ _ 44, kk_ _ 18, kk_ _ 0,
    kk_ _ 20, kk_ _ 36, kk_ _ 24, kk_ _ 8, kk_ _ 30, kk_ _ 144, kk_ _ 34, kk_ _ 0, kk_ _ 102,
    kk_ _ 20, kk_ _ 0, kk_ _ 24, kk_ _ 4, kk_ _ 12, kk_ _ 0, kk_ _ 16, kk_ _ 174, kk_ _ 84,
    kk_ _ 38, kk_ _ 0, kk_ _ 90, kk_ _ 4, kk_ _ 30, kk_ _ 0, kk_ _ 70, kk_ _ 84, kk_ _ 72,
    kk_ _ 76, kk_ _ 0, kk_ _ 60, kk_ _ 4, kk_ _ 96, kk_ _ 0, kk_ _ 52, kk_ _ 90, kk_ _ 90,
    kk_ _ 52, kk_ _ 0, kk_ _ 48, kk_ _ 40, kk_ _ 264, kk_ _ 36, kk_ _ 46, kk_ _ 48, kk_ _ 42,
    kk_ _ 34, kk_ _ 72, kk_ _ 30, kk_ _ 22, kk_ _ 60, kk_ _ 54, kk_ _ 28, kk_ _ 30, kk_ _ 108,
    kk_ _ 52, kk_ _ 54, kk_ _ 48, kk_ _ 40, kk_ _ 42, kk_ _ 0, kk_ _ 100, kk_ _ 84, kk_ _ 0,
    kk_ _ 8, kk_ _ 108, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 18, kk_ _ 20, kk_ _ 66, kk_ _ 12,
    kk_ _ 10, kk_ _ 12, kk_ _ 30, kk_ _ 86, kk_ _ 204, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 12]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C38001 : ∀ n : ℕ, 38001 ≤ n → n ≤ 38500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 10, kk_ _ 36, kk_ _ 42, kk_ _ 40, kk_ _ 210, kk_ _ 0, kk_ _ 26, kk_ _ 24, kk_ _ 30,
    kk_ _ 28, kk_ _ 132, kk_ _ 30, kk_ _ 14, kk_ _ 156, kk_ _ 18, kk_ _ 38, kk_ _ 36, kk_ _ 48,
    kk_ _ 46, kk_ _ 0, kk_ _ 78, kk_ _ 4, kk_ _ 138, kk_ _ 0, kk_ _ 152, kk_ _ 180, kk_ _ 0,
    kk_ _ 58, kk_ _ 204, kk_ _ 108, kk_ _ 8, kk_ _ 156, kk_ _ 18, kk_ _ 100, kk_ _ 0, kk_ _ 78,
    kk_ _ 76, kk_ _ 78, kk_ _ 90, kk_ _ 40, kk_ _ 192, kk_ _ 0, kk_ _ 92, kk_ _ 90, kk_ _ 78,
    kk_ _ 22, kk_ _ 96, kk_ _ 102, kk_ _ 86, kk_ _ 102, kk_ _ 18, kk_ _ 50, kk_ _ 114, kk_ _ 60,
    kk_ _ 40, kk_ _ 42, kk_ _ 0, kk_ _ 62, kk_ _ 120, kk_ _ 0, kk_ _ 68, kk_ _ 54, kk_ _ 42,
    kk_ _ 74, kk_ _ 60, kk_ _ 18, kk_ _ 20, kk_ _ 66, kk_ _ 144, kk_ _ 92, kk_ _ 252, kk_ _ 24,
    kk_ _ 32, kk_ _ 156, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 42, kk_ _ 44, kk_ _ 162, kk_ _ 78,
    kk_ _ 14, kk_ _ 12, kk_ _ 0, kk_ _ 20, kk_ _ 18, kk_ _ 24, kk_ _ 8, kk_ _ 0, kk_ _ 60,
    kk_ _ 170, kk_ _ 0, kk_ _ 102, kk_ _ 10, kk_ _ 0, kk_ _ 108, kk_ _ 4, kk_ _ 6, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 36, kk_ _ 56, kk_ _ 24, kk_ _ 90, kk_ _ 28, kk_ _ 24, kk_ _ 66,
    kk_ _ 20, kk_ _ 0, kk_ _ 108, kk_ _ 104, kk_ _ 6, kk_ _ 60, kk_ _ 10, kk_ _ 0, kk_ _ 66,
    kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 40, kk_ _ 60, kk_ _ 126, kk_ _ 70, kk_ _ 12, kk_ _ 198,
    kk_ _ 34, kk_ _ 18, kk_ _ 60, kk_ _ 22, kk_ _ 0, kk_ _ 24, kk_ _ 34, kk_ _ 6, kk_ _ 30,
    kk_ _ 10, kk_ _ 0, kk_ _ 156, kk_ _ 4, kk_ _ 42, kk_ _ 0, kk_ _ 44, kk_ _ 48, kk_ _ 0,
    kk_ _ 28, kk_ _ 30, kk_ _ 6, kk_ _ 8, kk_ _ 24, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 24, kk_ _ 20,
    kk_ _ 342, kk_ _ 258, kk_ _ 14, kk_ _ 12, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 0,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 36, kk_ _ 34, kk_ _ 12, kk_ _ 228, kk_ _ 104, kk_ _ 108,
    kk_ _ 30, kk_ _ 22, kk_ _ 0, kk_ _ 24, kk_ _ 22, kk_ _ 36, kk_ _ 72, kk_ _ 10, kk_ _ 30,
    kk_ _ 66, kk_ _ 64, kk_ _ 132, kk_ _ 0, kk_ _ 74, kk_ _ 72, kk_ _ 0, kk_ _ 52, kk_ _ 78,
    kk_ _ 66, kk_ _ 8, kk_ _ 60, kk_ _ 60, kk_ _ 40, kk_ _ 0, kk_ _ 66, kk_ _ 64, kk_ _ 48,
    kk_ _ 30, kk_ _ 164, kk_ _ 54, kk_ _ 360, kk_ _ 38, kk_ _ 90, kk_ _ 36, kk_ _ 38, kk_ _ 84,
    kk_ _ 42, kk_ _ 28, kk_ _ 30, kk_ _ 144, kk_ _ 34, kk_ _ 210, kk_ _ 0, kk_ _ 134, kk_ _ 108,
    kk_ _ 120, kk_ _ 8, kk_ _ 120, kk_ _ 114, kk_ _ 14, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 6, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 130, kk_ _ 138, kk_ _ 90, kk_ _ 92, kk_ _ 138,
    kk_ _ 96, kk_ _ 26, kk_ _ 24, kk_ _ 150, kk_ _ 20, kk_ _ 156, kk_ _ 108, kk_ _ 56, kk_ _ 162,
    kk_ _ 120, kk_ _ 100, kk_ _ 48, kk_ _ 180, kk_ _ 68]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C38501 : ∀ n : ℕ, 38501 ≤ n → n ≤ 39000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 0, kk_ _ 54, kk_ _ 52, kk_ _ 54, kk_ _ 48, kk_ _ 50, kk_ _ 54, kk_ _ 54, kk_ _ 86,
    kk_ _ 192, kk_ _ 72, kk_ _ 70, kk_ _ 78, kk_ _ 66, kk_ _ 28, kk_ _ 30, kk_ _ 204, kk_ _ 34,
    kk_ _ 186, kk_ _ 90, kk_ _ 88, kk_ _ 0, kk_ _ 84, kk_ _ 46, kk_ _ 90, kk_ _ 102, kk_ _ 100,
    kk_ _ 12, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 122, kk_ _ 30,
    kk_ _ 18, kk_ _ 16, kk_ _ 120, kk_ _ 12, kk_ _ 26, kk_ _ 18, kk_ _ 126, kk_ _ 20, kk_ _ 48,
    kk_ _ 0, kk_ _ 34, kk_ _ 54, kk_ _ 30, kk_ _ 8, kk_ _ 0, kk_ _ 48, kk_ _ 4, kk_ _ 0, kk_ _ 0,
    kk_ _ 56, kk_ _ 54, kk_ _ 60, kk_ _ 10, kk_ _ 18, kk_ _ 30, kk_ _ 14, kk_ _ 24, kk_ _ 0,
    kk_ _ 20, kk_ _ 66, kk_ _ 42, kk_ _ 34, kk_ _ 0, kk_ _ 12, kk_ _ 34, kk_ _ 6, kk_ _ 90,
    kk_ _ 20, kk_ _ 0, kk_ _ 0, kk_ _ 16, kk_ _ 54, kk_ _ 48, kk_ _ 8, kk_ _ 60, kk_ _ 12,
    kk_ _ 56, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 24, kk_ _ 0, kk_ _ 28, kk_ _ 12, kk_ _ 30, kk_ _ 8,
    kk_ _ 36, kk_ _ 18, kk_ _ 20, kk_ _ 0, kk_ _ 18, kk_ _ 26, kk_ _ 0, kk_ _ 48, kk_ _ 4, kk_ _ 6,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 8, kk_ _ 6, kk_ _ 48, kk_ _ 8, kk_ _ 0, kk_ _ 12,
    kk_ _ 20, kk_ _ 0, kk_ _ 18, kk_ _ 4, kk_ _ 12, kk_ _ 0, kk_ _ 10, kk_ _ 42, kk_ _ 6, kk_ _ 22,
    kk_ _ 0, kk_ _ 0, kk_ _ 40, kk_ _ 30, kk_ _ 48, kk_ _ 10, kk_ _ 108, kk_ _ 90, kk_ _ 40,
    kk_ _ 18, kk_ _ 0, kk_ _ 22, kk_ _ 102, kk_ _ 60, kk_ _ 8, kk_ _ 84, kk_ _ 12, kk_ _ 52,
    kk_ _ 0, kk_ _ 18, kk_ _ 4, kk_ _ 78, kk_ _ 0, kk_ _ 10, kk_ _ 66, kk_ _ 6, kk_ _ 52, kk_ _ 72,
    kk_ _ 0, kk_ _ 56, kk_ _ 60, kk_ _ 42, kk_ _ 28, kk_ _ 90, kk_ _ 24, kk_ _ 34, kk_ _ 72,
    kk_ _ 0, kk_ _ 94, kk_ _ 42, kk_ _ 6, kk_ _ 38, kk_ _ 102, kk_ _ 0, kk_ _ 32, kk_ _ 54,
    kk_ _ 0, kk_ _ 20, kk_ _ 60, kk_ _ 6, kk_ _ 14, kk_ _ 198, kk_ _ 0, kk_ _ 14, kk_ _ 186,
    kk_ _ 66, kk_ _ 8, kk_ _ 0, kk_ _ 60, kk_ _ 26, kk_ _ 0, kk_ _ 48, kk_ _ 20, kk_ _ 0, kk_ _ 42,
    kk_ _ 26, kk_ _ 12, kk_ _ 42, kk_ _ 50, kk_ _ 18, kk_ _ 36, kk_ _ 28, kk_ _ 0, kk_ _ 60,
    kk_ _ 22, kk_ _ 6, kk_ _ 60, kk_ _ 118, kk_ _ 0, kk_ _ 54, kk_ _ 16, kk_ _ 180, kk_ _ 60,
    kk_ _ 10, kk_ _ 132, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 8, kk_ _ 6, kk_ _ 90, kk_ _ 28,
    kk_ _ 0, kk_ _ 18, kk_ _ 16, kk_ _ 270, kk_ _ 18, kk_ _ 10, kk_ _ 78, kk_ _ 24, kk_ _ 28,
    kk_ _ 90, kk_ _ 0, kk_ _ 22, kk_ _ 36, kk_ _ 0, kk_ _ 58, kk_ _ 30, kk_ _ 6, kk_ _ 76,
    kk_ _ 78, kk_ _ 0, kk_ _ 20, kk_ _ 72, kk_ _ 0, kk_ _ 62, kk_ _ 60, kk_ _ 60, kk_ _ 8,
    kk_ _ 54, kk_ _ 30, kk_ _ 32, kk_ _ 0, kk_ _ 24, kk_ _ 26, kk_ _ 108]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C39001 : ∀ n : ℕ, 39001 ≤ n → n ≤ 39500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 42, kk_ _ 44, kk_ _ 84, kk_ _ 36, kk_ _ 32, kk_ _ 78, kk_ _ 90, kk_ _ 82, kk_ _ 24,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 54, kk_ _ 106, kk_ _ 162, kk_ _ 12, kk_ _ 10, kk_ _ 12,
    kk_ _ 60, kk_ _ 68, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 30, kk_ _ 28, kk_ _ 60, kk_ _ 78,
    kk_ _ 104, kk_ _ 168, kk_ _ 18, kk_ _ 16, kk_ _ 24, kk_ _ 90, kk_ _ 28, kk_ _ 48, kk_ _ 30,
    kk_ _ 28, kk_ _ 30, kk_ _ 0, kk_ _ 38, kk_ _ 36, kk_ _ 114, kk_ _ 46, kk_ _ 0, kk_ _ 12,
    kk_ _ 4, kk_ _ 222, kk_ _ 0, kk_ _ 20, kk_ _ 12, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 30, kk_ _ 8,
    kk_ _ 0, kk_ _ 18, kk_ _ 74, kk_ _ 0, kk_ _ 18, kk_ _ 10, kk_ _ 36, kk_ _ 30, kk_ _ 10,
    kk_ _ 108, kk_ _ 0, kk_ _ 22, kk_ _ 24, kk_ _ 0, kk_ _ 22, kk_ _ 96, kk_ _ 12, kk_ _ 14,
    kk_ _ 42, kk_ _ 12, kk_ _ 46, kk_ _ 36, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 26, kk_ _ 60,
    kk_ _ 12, kk_ _ 10, kk_ _ 54, kk_ _ 42, kk_ _ 14, kk_ _ 60, kk_ _ 0, kk_ _ 26, kk_ _ 24,
    kk_ _ 30, kk_ _ 28, kk_ _ 0, kk_ _ 36, kk_ _ 4, kk_ _ 36, kk_ _ 0, kk_ _ 38, kk_ _ 90,
    kk_ _ 24, kk_ _ 26, kk_ _ 0, kk_ _ 30, kk_ _ 4, kk_ _ 24, kk_ _ 0, kk_ _ 10, kk_ _ 12, kk_ _ 6,
    kk_ _ 8, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 80,
    kk_ _ 6, kk_ _ 66, kk_ _ 68, kk_ _ 0, kk_ _ 90, kk_ _ 38, kk_ _ 66, kk_ _ 42, kk_ _ 32,
    kk_ _ 30, kk_ _ 36, kk_ _ 26, kk_ _ 150, kk_ _ 30, kk_ _ 40, kk_ _ 42, kk_ _ 36, kk_ _ 38,
    kk_ _ 42, kk_ _ 84, kk_ _ 56, kk_ _ 36, kk_ _ 108, kk_ _ 50, kk_ _ 0, kk_ _ 78, kk_ _ 4,
    kk_ _ 60, kk_ _ 0, kk_ _ 10, kk_ _ 12, kk_ _ 6, kk_ _ 8, kk_ _ 60, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 78, kk_ _ 20, kk_ _ 0, kk_ _ 84, kk_ _ 14, kk_ _ 12, kk_ _ 168, kk_ _ 10, kk_ _ 84,
    kk_ _ 36, kk_ _ 100, kk_ _ 0, kk_ _ 0, kk_ _ 22, kk_ _ 24, kk_ _ 48, kk_ _ 8, kk_ _ 30,
    kk_ _ 12, kk_ _ 14, kk_ _ 0, kk_ _ 48, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0,
    kk_ _ 8, kk_ _ 6, kk_ _ 162, kk_ _ 38, kk_ _ 0, kk_ _ 12, kk_ _ 64, kk_ _ 30, kk_ _ 18,
    kk_ _ 26, kk_ _ 24, kk_ _ 0, kk_ _ 40, kk_ _ 18, kk_ _ 6, kk_ _ 34, kk_ _ 36, kk_ _ 0,
    kk_ _ 28, kk_ _ 30, kk_ _ 216, kk_ _ 34, kk_ _ 0, kk_ _ 78, kk_ _ 80, kk_ _ 84, kk_ _ 84,
    kk_ _ 10, kk_ _ 12, kk_ _ 66, kk_ _ 16, kk_ _ 66, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4,
    kk_ _ 132, kk_ _ 0, kk_ _ 56, kk_ _ 96, kk_ _ 84, kk_ _ 40, kk_ _ 0, kk_ _ 246, kk_ _ 46,
    kk_ _ 84, kk_ _ 30, kk_ _ 28, kk_ _ 30, kk_ _ 24, kk_ _ 26, kk_ _ 240, kk_ _ 30, kk_ _ 86,
    kk_ _ 24, kk_ _ 120, kk_ _ 80, kk_ _ 30, kk_ _ 126, kk_ _ 56, kk_ _ 54, kk_ _ 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C39501 : ∀ n : ℕ, 39501 ≤ n → n ≤ 40000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 94, kk_ _ 6, kk_ _ 150,
    kk_ _ 100, kk_ _ 0, kk_ _ 84, kk_ _ 16, kk_ _ 24, kk_ _ 78, kk_ _ 10, kk_ _ 30, kk_ _ 84,
    kk_ _ 26, kk_ _ 30, kk_ _ 0, kk_ _ 124, kk_ _ 24, kk_ _ 180, kk_ _ 110, kk_ _ 0, kk_ _ 54,
    kk_ _ 14, kk_ _ 6, kk_ _ 48, kk_ _ 20, kk_ _ 0, kk_ _ 54, kk_ _ 56, kk_ _ 0, kk_ _ 60,
    kk_ _ 130, kk_ _ 6, kk_ _ 126, kk_ _ 28, kk_ _ 0, kk_ _ 84, kk_ _ 22, kk_ _ 36, kk_ _ 78,
    kk_ _ 28, kk_ _ 30, kk_ _ 84, kk_ _ 34, kk_ _ 180, kk_ _ 102, kk_ _ 100, kk_ _ 54, kk_ _ 0,
    kk_ _ 58, kk_ _ 48, kk_ _ 6, kk_ _ 8, kk_ _ 54, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4,
    kk_ _ 120, kk_ _ 0, kk_ _ 26, kk_ _ 84, kk_ _ 30, kk_ _ 20, kk_ _ 18, kk_ _ 24, kk_ _ 14,
    kk_ _ 24, kk_ _ 18, kk_ _ 20, kk_ _ 210, kk_ _ 24, kk_ _ 76, kk_ _ 0, kk_ _ 42, kk_ _ 4,
    kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 114, kk_ _ 0, kk_ _ 22, kk_ _ 174,
    kk_ _ 18, kk_ _ 16, kk_ _ 30, kk_ _ 12, kk_ _ 26, kk_ _ 24, kk_ _ 30, kk_ _ 20, kk_ _ 78,
    kk_ _ 0, kk_ _ 74, kk_ _ 84, kk_ _ 0, kk_ _ 8, kk_ _ 144, kk_ _ 12, kk_ _ 110, kk_ _ 0,
    kk_ _ 12, kk_ _ 4, kk_ _ 54, kk_ _ 0, kk_ _ 20, kk_ _ 60, kk_ _ 0, kk_ _ 26, kk_ _ 216,
    kk_ _ 30, kk_ _ 8, kk_ _ 84, kk_ _ 138, kk_ _ 14, kk_ _ 0, kk_ _ 18, kk_ _ 26, kk_ _ 6,
    kk_ _ 90, kk_ _ 10, kk_ _ 0, kk_ _ 36, kk_ _ 4, kk_ _ 96, kk_ _ 0, kk_ _ 68, kk_ _ 54,
    kk_ _ 66, kk_ _ 44, kk_ _ 0, kk_ _ 48, kk_ _ 56, kk_ _ 6, kk_ _ 54, kk_ _ 10, kk_ _ 0,
    kk_ _ 84, kk_ _ 4, kk_ _ 174, kk_ _ 0, kk_ _ 40, kk_ _ 24, kk_ _ 36, kk_ _ 80, kk_ _ 18,
    kk_ _ 300, kk_ _ 14, kk_ _ 24, kk_ _ 84, kk_ _ 20, kk_ _ 0, kk_ _ 24, kk_ _ 4, kk_ _ 0,
    kk_ _ 0, kk_ _ 10, kk_ _ 6, kk_ _ 6, kk_ _ 10, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 18, kk_ _ 0,
    kk_ _ 8, kk_ _ 12, kk_ _ 24, kk_ _ 8, kk_ _ 0, kk_ _ 18, kk_ _ 22, kk_ _ 0, kk_ _ 18, kk_ _ 10,
    kk_ _ 0, kk_ _ 30, kk_ _ 4, kk_ _ 12, kk_ _ 0, kk_ _ 22, kk_ _ 90, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 12, kk_ _ 62, kk_ _ 36, kk_ _ 168, kk_ _ 40, kk_ _ 30, kk_ _ 0, kk_ _ 26, kk_ _ 48,
    kk_ _ 30, kk_ _ 62, kk_ _ 42, kk_ _ 66, kk_ _ 14, kk_ _ 54, kk_ _ 18, kk_ _ 58, kk_ _ 60,
    kk_ _ 84, kk_ _ 26, kk_ _ 0, kk_ _ 48, kk_ _ 4, kk_ _ 48, kk_ _ 0, kk_ _ 70, kk_ _ 12,
    kk_ _ 66, kk_ _ 8, kk_ _ 84, kk_ _ 150, kk_ _ 88, kk_ _ 0, kk_ _ 54, kk_ _ 56, kk_ _ 30,
    kk_ _ 78, kk_ _ 26, kk_ _ 186, kk_ _ 120, kk_ _ 40, kk_ _ 0, kk_ _ 36, kk_ _ 4, kk_ _ 6,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 102, kk_ _ 50, kk_ _ 0, kk_ _ 108, kk_ _ 106, kk_ _ 42,
    kk_ _ 96, kk_ _ 10]

end OMA.Sol_oeis_a047949_R2_H3_R1_H2_R1_H2

open OMA.Sol_oeis_a047949_R2_H3_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a047949_R2_H3_R1_H2_R1.H2 := by
  intro n h1 h2 x0 x1
  by_cases c30001 : n ≤ 30500
  · exact C30001 n (by omega) c30001 x0 x1
  by_cases c30501 : n ≤ 31000
  · exact C30501 n (by omega) c30501 x0 x1
  by_cases c31001 : n ≤ 31500
  · exact C31001 n (by omega) c31001 x0 x1
  by_cases c31501 : n ≤ 32000
  · exact C31501 n (by omega) c31501 x0 x1
  by_cases c32001 : n ≤ 32500
  · exact C32001 n (by omega) c32001 x0 x1
  by_cases c32501 : n ≤ 33000
  · exact C32501 n (by omega) c32501 x0 x1
  by_cases c33001 : n ≤ 33500
  · exact C33001 n (by omega) c33001 x0 x1
  by_cases c33501 : n ≤ 34000
  · exact C33501 n (by omega) c33501 x0 x1
  by_cases c34001 : n ≤ 34500
  · exact C34001 n (by omega) c34001 x0 x1
  by_cases c34501 : n ≤ 35000
  · exact C34501 n (by omega) c34501 x0 x1
  by_cases c35001 : n ≤ 35500
  · exact C35001 n (by omega) c35001 x0 x1
  by_cases c35501 : n ≤ 36000
  · exact C35501 n (by omega) c35501 x0 x1
  by_cases c36001 : n ≤ 36500
  · exact C36001 n (by omega) c36001 x0 x1
  by_cases c36501 : n ≤ 37000
  · exact C36501 n (by omega) c36501 x0 x1
  by_cases c37001 : n ≤ 37500
  · exact C37001 n (by omega) c37001 x0 x1
  by_cases c37501 : n ≤ 38000
  · exact C37501 n (by omega) c37501 x0 x1
  by_cases c38001 : n ≤ 38500
  · exact C38001 n (by omega) c38001 x0 x1
  by_cases c38501 : n ≤ 39000
  · exact C38501 n (by omega) c38501 x0 x1
  by_cases c39001 : n ≤ 39500
  · exact C39001 n (by omega) c39001 x0 x1
  exact C39501 n (by omega) h2 x0 x1
