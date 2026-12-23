import OMAReductions.R_oeis_a047949_R2_H3_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a047949_R2_H3_R1_H2_R1_H3

theorem kk_ (n m : ℕ) (h : m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by refine ⟨by norm_num, by norm_num, by norm_num⟩) :
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := ⟨m, h⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C40001 : ∀ n : ℕ, 40001 ≤ n → n ≤ 40500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 12, kk_ _ 120, kk_ _ 26, kk_ _ 24, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 78, kk_ _ 46,
    kk_ _ 132, kk_ _ 42, kk_ _ 14, kk_ _ 12, kk_ _ 126, kk_ _ 58, kk_ _ 0, kk_ _ 54, kk_ _ 4,
    kk_ _ 0, kk_ _ 0, kk_ _ 52, kk_ _ 384, kk_ _ 66, kk_ _ 16, kk_ _ 78, kk_ _ 12, kk_ _ 40,
    kk_ _ 72, kk_ _ 120, kk_ _ 28, kk_ _ 90, kk_ _ 0, kk_ _ 28, kk_ _ 84, kk_ _ 30, kk_ _ 40,
    kk_ _ 90, kk_ _ 12, kk_ _ 46, kk_ _ 48, kk_ _ 18, kk_ _ 44, kk_ _ 156, kk_ _ 0, kk_ _ 80,
    kk_ _ 60, kk_ _ 0, kk_ _ 32, kk_ _ 66, kk_ _ 0, kk_ _ 62, kk_ _ 66, kk_ _ 6, kk_ _ 20,
    kk_ _ 180, kk_ _ 0, kk_ _ 14, kk_ _ 78, kk_ _ 6, kk_ _ 8, kk_ _ 132, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 0, kk_ _ 20, kk_ _ 120, kk_ _ 42, kk_ _ 14, kk_ _ 12, kk_ _ 12, kk_ _ 20, kk_ _ 18,
    kk_ _ 84, kk_ _ 20, kk_ _ 0, kk_ _ 0, kk_ _ 202, kk_ _ 6, kk_ _ 30, kk_ _ 8, kk_ _ 0, kk_ _ 12,
    kk_ _ 74, kk_ _ 0, kk_ _ 18, kk_ _ 4, kk_ _ 186, kk_ _ 0, kk_ _ 10, kk_ _ 12, kk_ _ 6, kk_ _ 8,
    kk_ _ 156, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 18, kk_ _ 34, kk_ _ 162, kk_ _ 12, kk_ _ 10,
    kk_ _ 36, kk_ _ 30, kk_ _ 32, kk_ _ 42, kk_ _ 0, kk_ _ 22, kk_ _ 24, kk_ _ 132, kk_ _ 32,
    kk_ _ 30, kk_ _ 12, kk_ _ 14, kk_ _ 60, kk_ _ 0, kk_ _ 20, kk_ _ 42, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 114, kk_ _ 8, kk_ _ 6, kk_ _ 138, kk_ _ 38, kk_ _ 0, kk_ _ 102, kk_ _ 20, kk_ _ 18,
    kk_ _ 162, kk_ _ 26, kk_ _ 12, kk_ _ 90, kk_ _ 92, kk_ _ 18, kk_ _ 84, kk_ _ 82, kk_ _ 0,
    kk_ _ 150, kk_ _ 152, kk_ _ 0, kk_ _ 72, kk_ _ 56, kk_ _ 0, kk_ _ 60, kk_ _ 130, kk_ _ 132,
    kk_ _ 60, kk_ _ 58, kk_ _ 60, kk_ _ 126, kk_ _ 52, kk_ _ 54, kk_ _ 78, kk_ _ 118, kk_ _ 30,
    kk_ _ 192, kk_ _ 34, kk_ _ 42, kk_ _ 108, kk_ _ 34, kk_ _ 36, kk_ _ 96, kk_ _ 98, kk_ _ 162,
    kk_ _ 96, kk_ _ 52, kk_ _ 96, kk_ _ 252, kk_ _ 88, kk_ _ 0, kk_ _ 114, kk_ _ 4, kk_ _ 180,
    kk_ _ 0, kk_ _ 70, kk_ _ 72, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 234, kk_ _ 22, kk_ _ 126,
    kk_ _ 18, kk_ _ 88, kk_ _ 120, kk_ _ 144, kk_ _ 94, kk_ _ 408, kk_ _ 150, kk_ _ 40, kk_ _ 42,
    kk_ _ 0, kk_ _ 38, kk_ _ 102, kk_ _ 36, kk_ _ 34, kk_ _ 36, kk_ _ 210, kk_ _ 58, kk_ _ 126,
    kk_ _ 18, kk_ _ 20, kk_ _ 120, kk_ _ 60, kk_ _ 70, kk_ _ 72, kk_ _ 66, kk_ _ 68, kk_ _ 78,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 48, kk_ _ 50, kk_ _ 198, kk_ _ 18,
    kk_ _ 16, kk_ _ 84, kk_ _ 24, kk_ _ 22, kk_ _ 108, kk_ _ 30, kk_ _ 28, kk_ _ 30, kk_ _ 0,
    kk_ _ 32, kk_ _ 30, kk_ _ 6, kk_ _ 40, kk_ _ 108, kk_ _ 0, kk_ _ 14, kk_ _ 222, kk_ _ 6,
    kk_ _ 8, kk_ _ 48, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 18, kk_ _ 8, kk_ _ 0, kk_ _ 12, kk_ _ 10,
    kk_ _ 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C40501 : ∀ n : ℕ, 40501 ≤ n → n ≤ 41000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 18, kk_ _ 4, kk_ _ 72, kk_ _ 0, kk_ _ 10, kk_ _ 18, kk_ _ 6, kk_ _ 16, kk_ _ 234,
    kk_ _ 0, kk_ _ 22, kk_ _ 36, kk_ _ 6, kk_ _ 56, kk_ _ 0, kk_ _ 0, kk_ _ 26, kk_ _ 42, kk_ _ 6,
    kk_ _ 20, kk_ _ 42, kk_ _ 0, kk_ _ 14, kk_ _ 204, kk_ _ 42, kk_ _ 8, kk_ _ 24, kk_ _ 36,
    kk_ _ 26, kk_ _ 0, kk_ _ 30, kk_ _ 20, kk_ _ 72, kk_ _ 24, kk_ _ 40, kk_ _ 12, kk_ _ 54,
    kk_ _ 16, kk_ _ 0, kk_ _ 48, kk_ _ 158, kk_ _ 0, kk_ _ 42, kk_ _ 4, kk_ _ 162, kk_ _ 0,
    kk_ _ 16, kk_ _ 102, kk_ _ 0, kk_ _ 40, kk_ _ 108, kk_ _ 6, kk_ _ 22, kk_ _ 30, kk_ _ 0,
    kk_ _ 28, kk_ _ 84, kk_ _ 24, kk_ _ 20, kk_ _ 90, kk_ _ 78, kk_ _ 14, kk_ _ 126, kk_ _ 0,
    kk_ _ 70, kk_ _ 132, kk_ _ 6, kk_ _ 58, kk_ _ 0, kk_ _ 0, kk_ _ 58, kk_ _ 66, kk_ _ 48,
    kk_ _ 50, kk_ _ 90, kk_ _ 42, kk_ _ 44, kk_ _ 96, kk_ _ 114, kk_ _ 50, kk_ _ 78, kk_ _ 36,
    kk_ _ 28, kk_ _ 30, kk_ _ 30, kk_ _ 80, kk_ _ 36, kk_ _ 84, kk_ _ 86, kk_ _ 150, kk_ _ 90,
    kk_ _ 56, kk_ _ 102, kk_ _ 180, kk_ _ 50, kk_ _ 132, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0,
    kk_ _ 8, kk_ _ 6, kk_ _ 66, kk_ _ 80, kk_ _ 0, kk_ _ 102, kk_ _ 74, kk_ _ 132, kk_ _ 186,
    kk_ _ 20, kk_ _ 162, kk_ _ 96, kk_ _ 26, kk_ _ 234, kk_ _ 30, kk_ _ 32, kk_ _ 96, kk_ _ 36,
    kk_ _ 110, kk_ _ 0, kk_ _ 198, kk_ _ 44, kk_ _ 6, kk_ _ 54, kk_ _ 10, kk_ _ 0, kk_ _ 60,
    kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 18, kk_ _ 0, kk_ _ 14,
    kk_ _ 12, kk_ _ 150, kk_ _ 8, kk_ _ 42, kk_ _ 84, kk_ _ 34, kk_ _ 0, kk_ _ 30, kk_ _ 28,
    kk_ _ 30, kk_ _ 24, kk_ _ 26, kk_ _ 48, kk_ _ 0, kk_ _ 16, kk_ _ 18, kk_ _ 6, kk_ _ 38,
    kk_ _ 72, kk_ _ 0, kk_ _ 14, kk_ _ 30, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 24, kk_ _ 14, kk_ _ 0,
    kk_ _ 18, kk_ _ 14, kk_ _ 6, kk_ _ 66, kk_ _ 10, kk_ _ 0, kk_ _ 24, kk_ _ 4, kk_ _ 0, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 42, kk_ _ 10, kk_ _ 222, kk_ _ 42, kk_ _ 16, kk_ _ 18, kk_ _ 0,
    kk_ _ 28, kk_ _ 312, kk_ _ 6, kk_ _ 8, kk_ _ 180, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 18,
    kk_ _ 40, kk_ _ 60, kk_ _ 12, kk_ _ 10, kk_ _ 54, kk_ _ 0, kk_ _ 50, kk_ _ 48, kk_ _ 0,
    kk_ _ 22, kk_ _ 54, kk_ _ 30, kk_ _ 28, kk_ _ 60, kk_ _ 12, kk_ _ 76, kk_ _ 132, kk_ _ 18,
    kk_ _ 26, kk_ _ 216, kk_ _ 0, kk_ _ 32, kk_ _ 108, kk_ _ 0, kk_ _ 38, kk_ _ 114, kk_ _ 0,
    kk_ _ 8, kk_ _ 96, kk_ _ 48, kk_ _ 14, kk_ _ 0, kk_ _ 72, kk_ _ 20, kk_ _ 6, kk_ _ 54,
    kk_ _ 80, kk_ _ 0, kk_ _ 30, kk_ _ 82, kk_ _ 6, kk_ _ 42, kk_ _ 22, kk_ _ 0, kk_ _ 36,
    kk_ _ 16, kk_ _ 138, kk_ _ 42, kk_ _ 10, kk_ _ 132, kk_ _ 60, kk_ _ 28, kk_ _ 150, kk_ _ 0,
    kk_ _ 22, kk_ _ 144, kk_ _ 132]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C41001 : ∀ n : ℕ, 41001 ≤ n → n ≤ 41500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 148, kk_ _ 54, kk_ _ 12, kk_ _ 74, kk_ _ 48, kk_ _ 0, kk_ _ 64, kk_ _ 42, kk_ _ 0,
    kk_ _ 58, kk_ _ 60, kk_ _ 0, kk_ _ 14, kk_ _ 54, kk_ _ 18, kk_ _ 8, kk_ _ 84, kk_ _ 12,
    kk_ _ 14, kk_ _ 0, kk_ _ 102, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 60, kk_ _ 62,
    kk_ _ 0, kk_ _ 120, kk_ _ 88, kk_ _ 114, kk_ _ 48, kk_ _ 10, kk_ _ 12, kk_ _ 60, kk_ _ 140,
    kk_ _ 102, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 60, kk_ _ 28, kk_ _ 30, kk_ _ 42, kk_ _ 40,
    kk_ _ 120, kk_ _ 18, kk_ _ 16, kk_ _ 18, kk_ _ 78, kk_ _ 46, kk_ _ 252, kk_ _ 96, kk_ _ 32,
    kk_ _ 30, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 42, kk_ _ 40, kk_ _ 66, kk_ _ 78, kk_ _ 14,
    kk_ _ 12, kk_ _ 0, kk_ _ 16, kk_ _ 54, kk_ _ 6, kk_ _ 22, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 30,
    kk_ _ 0, kk_ _ 10, kk_ _ 36, kk_ _ 6, kk_ _ 26, kk_ _ 18, kk_ _ 0, kk_ _ 14, kk_ _ 24,
    kk_ _ 36, kk_ _ 8, kk_ _ 30, kk_ _ 30, kk_ _ 14, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 36,
    kk_ _ 26, kk_ _ 0, kk_ _ 12, kk_ _ 10, kk_ _ 6, kk_ _ 36, kk_ _ 22, kk_ _ 0, kk_ _ 0, kk_ _ 16,
    kk_ _ 6, kk_ _ 48, kk_ _ 10, kk_ _ 0, kk_ _ 12, kk_ _ 4, kk_ _ 138, kk_ _ 0, kk_ _ 10,
    kk_ _ 108, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 8, kk_ _ 6, kk_ _ 18, kk_ _ 28, kk_ _ 0,
    kk_ _ 12, kk_ _ 16, kk_ _ 108, kk_ _ 18, kk_ _ 10, kk_ _ 78, kk_ _ 0, kk_ _ 82, kk_ _ 72,
    kk_ _ 0, kk_ _ 34, kk_ _ 66, kk_ _ 0, kk_ _ 28, kk_ _ 60, kk_ _ 6, kk_ _ 56, kk_ _ 78, kk_ _ 0,
    kk_ _ 50, kk_ _ 72, kk_ _ 54, kk_ _ 62, kk_ _ 60, kk_ _ 150, kk_ _ 38, kk_ _ 54, kk_ _ 0,
    kk_ _ 32, kk_ _ 246, kk_ _ 36, kk_ _ 26, kk_ _ 78, kk_ _ 30, kk_ _ 44, kk_ _ 72, kk_ _ 96,
    kk_ _ 38, kk_ _ 78, kk_ _ 66, kk_ _ 26, kk_ _ 84, kk_ _ 60, kk_ _ 50, kk_ _ 0, kk_ _ 54,
    kk_ _ 4, kk_ _ 258, kk_ _ 0, kk_ _ 44, kk_ _ 12, kk_ _ 66, kk_ _ 8, kk_ _ 0, kk_ _ 90,
    kk_ _ 56, kk_ _ 0, kk_ _ 132, kk_ _ 20, kk_ _ 150, kk_ _ 24, kk_ _ 86, kk_ _ 12, kk_ _ 72,
    kk_ _ 16, kk_ _ 24, kk_ _ 36, kk_ _ 200, kk_ _ 0, kk_ _ 84, kk_ _ 4, kk_ _ 0, kk_ _ 0,
    kk_ _ 122, kk_ _ 6, kk_ _ 96, kk_ _ 16, kk_ _ 0, kk_ _ 12, kk_ _ 104, kk_ _ 6, kk_ _ 186,
    kk_ _ 58, kk_ _ 0, kk_ _ 0, kk_ _ 28, kk_ _ 36, kk_ _ 120, kk_ _ 22, kk_ _ 90, kk_ _ 168,
    kk_ _ 16, kk_ _ 78, kk_ _ 90, kk_ _ 20, kk_ _ 78, kk_ _ 156, kk_ _ 28, kk_ _ 108, kk_ _ 0,
    kk_ _ 34, kk_ _ 60, kk_ _ 168, kk_ _ 40, kk_ _ 0, kk_ _ 12, kk_ _ 194, kk_ _ 48, kk_ _ 18,
    kk_ _ 50, kk_ _ 54, kk_ _ 0, kk_ _ 70, kk_ _ 72, kk_ _ 6, kk_ _ 32, kk_ _ 66, kk_ _ 0,
    kk_ _ 38, kk_ _ 30, kk_ _ 6, kk_ _ 20, kk_ _ 90, kk_ _ 0, kk_ _ 14, kk_ _ 84, kk_ _ 240,
    kk_ _ 8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C41501 : ∀ n : ℕ, 41501 ≤ n → n ≤ 42000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 48, kk_ _ 36, kk_ _ 14, kk_ _ 0, kk_ _ 30, kk_ _ 32, kk_ _ 0, kk_ _ 24, kk_ _ 4,
    kk_ _ 0, kk_ _ 0, kk_ _ 16, kk_ _ 18, kk_ _ 84, kk_ _ 10, kk_ _ 12, kk_ _ 276, kk_ _ 14,
    kk_ _ 84, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 66, kk_ _ 56, kk_ _ 0, kk_ _ 60, kk_ _ 40, kk_ _ 42,
    kk_ _ 36, kk_ _ 20, kk_ _ 18, kk_ _ 84, kk_ _ 44, kk_ _ 54, kk_ _ 48, kk_ _ 22, kk_ _ 24,
    kk_ _ 36, kk_ _ 34, kk_ _ 0, kk_ _ 60, kk_ _ 34, kk_ _ 36, kk_ _ 174, kk_ _ 70, kk_ _ 12,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 60, kk_ _ 8, kk_ _ 0, kk_ _ 12, kk_ _ 4, kk_ _ 0, kk_ _ 0,
    kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 324, kk_ _ 16, kk_ _ 0, kk_ _ 12, kk_ _ 10,
    kk_ _ 36, kk_ _ 24, kk_ _ 10, kk_ _ 12, kk_ _ 0, kk_ _ 16, kk_ _ 24, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 6, kk_ _ 4, kk_ _ 30, kk_ _ 0, kk_ _ 20, kk_ _ 66, kk_ _ 54, kk_ _ 20, kk_ _ 0,
    kk_ _ 180, kk_ _ 14, kk_ _ 6, kk_ _ 60, kk_ _ 58, kk_ _ 0, kk_ _ 36, kk_ _ 34, kk_ _ 0,
    kk_ _ 30, kk_ _ 70, kk_ _ 66, kk_ _ 156, kk_ _ 80, kk_ _ 30, kk_ _ 60, kk_ _ 16, kk_ _ 24,
    kk_ _ 186, kk_ _ 28, kk_ _ 60, kk_ _ 96, kk_ _ 46, kk_ _ 96, kk_ _ 0, kk_ _ 40, kk_ _ 36,
    kk_ _ 84, kk_ _ 86, kk_ _ 0, kk_ _ 120, kk_ _ 4, kk_ _ 66, kk_ _ 0, kk_ _ 20, kk_ _ 60,
    kk_ _ 150, kk_ _ 16, kk_ _ 66, kk_ _ 12, kk_ _ 92, kk_ _ 24, kk_ _ 96, kk_ _ 20, kk_ _ 0,
    kk_ _ 0, kk_ _ 116, kk_ _ 6, kk_ _ 120, kk_ _ 8, kk_ _ 0, kk_ _ 36, kk_ _ 38, kk_ _ 0,
    kk_ _ 132, kk_ _ 20, kk_ _ 96, kk_ _ 24, kk_ _ 26, kk_ _ 12, kk_ _ 72, kk_ _ 16, kk_ _ 18,
    kk_ _ 150, kk_ _ 80, kk_ _ 0, kk_ _ 84, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 78,
    kk_ _ 46, kk_ _ 60, kk_ _ 162, kk_ _ 64, kk_ _ 24, kk_ _ 66, kk_ _ 20, kk_ _ 18, kk_ _ 114,
    kk_ _ 58, kk_ _ 60, kk_ _ 102, kk_ _ 70, kk_ _ 0, kk_ _ 108, kk_ _ 4, kk_ _ 0, kk_ _ 0,
    kk_ _ 10, kk_ _ 42, kk_ _ 6, kk_ _ 82, kk_ _ 18, kk_ _ 0, kk_ _ 14, kk_ _ 90, kk_ _ 18,
    kk_ _ 8, kk_ _ 24, kk_ _ 12, kk_ _ 26, kk_ _ 0, kk_ _ 30, kk_ _ 4, kk_ _ 42, kk_ _ 0, kk_ _ 38,
    kk_ _ 12, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 12, kk_ _ 52, kk_ _ 0, kk_ _ 42, kk_ _ 4, kk_ _ 60,
    kk_ _ 0, kk_ _ 34, kk_ _ 12, kk_ _ 24, kk_ _ 8, kk_ _ 78, kk_ _ 30, kk_ _ 22, kk_ _ 0,
    kk_ _ 18, kk_ _ 28, kk_ _ 36, kk_ _ 24, kk_ _ 10, kk_ _ 42, kk_ _ 0, kk_ _ 16, kk_ _ 144,
    kk_ _ 0, kk_ _ 8, kk_ _ 48, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 8, kk_ _ 6, kk_ _ 18,
    kk_ _ 14, kk_ _ 0, kk_ _ 12, kk_ _ 26, kk_ _ 6, kk_ _ 36, kk_ _ 20, kk_ _ 0, kk_ _ 0, kk_ _ 28,
    kk_ _ 30, kk_ _ 30, kk_ _ 8, kk_ _ 24, kk_ _ 48, kk_ _ 16, kk_ _ 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C42001 : ∀ n : ℕ, 42001 ≤ n → n ≤ 42500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 18, kk_ _ 20, kk_ _ 78, kk_ _ 54, kk_ _ 10, kk_ _ 12, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 114, kk_ _ 44, kk_ _ 60, kk_ _ 12, kk_ _ 10, kk_ _ 36,
    kk_ _ 24, kk_ _ 22, kk_ _ 42, kk_ _ 0, kk_ _ 26, kk_ _ 24, kk_ _ 90, kk_ _ 32, kk_ _ 30,
    kk_ _ 102, kk_ _ 14, kk_ _ 42, kk_ _ 0, kk_ _ 20, kk_ _ 66, kk_ _ 6, kk_ _ 70, kk_ _ 0,
    kk_ _ 0, kk_ _ 14, kk_ _ 6, kk_ _ 60, kk_ _ 8, kk_ _ 0, kk_ _ 72, kk_ _ 14, kk_ _ 0, kk_ _ 48,
    kk_ _ 76, kk_ _ 6, kk_ _ 84, kk_ _ 80, kk_ _ 0, kk_ _ 84, kk_ _ 34, kk_ _ 24, kk_ _ 48,
    kk_ _ 28, kk_ _ 96, kk_ _ 42, kk_ _ 104, kk_ _ 102, kk_ _ 48, kk_ _ 34, kk_ _ 54, kk_ _ 54,
    kk_ _ 28, kk_ _ 0, kk_ _ 60, kk_ _ 4, kk_ _ 120, kk_ _ 0, kk_ _ 40, kk_ _ 54, kk_ _ 162,
    kk_ _ 46, kk_ _ 48, kk_ _ 132, kk_ _ 70, kk_ _ 24, kk_ _ 0, kk_ _ 20, kk_ _ 60, kk_ _ 6,
    kk_ _ 92, kk_ _ 240, kk_ _ 0, kk_ _ 110, kk_ _ 84, kk_ _ 6, kk_ _ 20, kk_ _ 0, kk_ _ 0,
    kk_ _ 4, kk_ _ 54, kk_ _ 0, kk_ _ 8, kk_ _ 90, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 138, kk_ _ 8,
    kk_ _ 6, kk_ _ 18, kk_ _ 14, kk_ _ 0, kk_ _ 72, kk_ _ 26, kk_ _ 6, kk_ _ 156, kk_ _ 38,
    kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 168, kk_ _ 8, kk_ _ 6, kk_ _ 48, kk_ _ 44, kk_ _ 0,
    kk_ _ 168, kk_ _ 50, kk_ _ 36, kk_ _ 60, kk_ _ 110, kk_ _ 30, kk_ _ 30, kk_ _ 28, kk_ _ 0,
    kk_ _ 72, kk_ _ 22, kk_ _ 36, kk_ _ 42, kk_ _ 40, kk_ _ 12, kk_ _ 78, kk_ _ 34, kk_ _ 18,
    kk_ _ 54, kk_ _ 52, kk_ _ 0, kk_ _ 0, kk_ _ 46, kk_ _ 6, kk_ _ 102, kk_ _ 8, kk_ _ 0, kk_ _ 12,
    kk_ _ 40, kk_ _ 0, kk_ _ 78, kk_ _ 4, kk_ _ 204, kk_ _ 0, kk_ _ 28, kk_ _ 12, kk_ _ 90,
    kk_ _ 8, kk_ _ 90, kk_ _ 12, kk_ _ 28, kk_ _ 0, kk_ _ 132, kk_ _ 4, kk_ _ 30, kk_ _ 0,
    kk_ _ 26, kk_ _ 108, kk_ _ 0, kk_ _ 40, kk_ _ 18, kk_ _ 6, kk_ _ 14, kk_ _ 90, kk_ _ 0,
    kk_ _ 28, kk_ _ 54, kk_ _ 18, kk_ _ 34, kk_ _ 0, kk_ _ 12, kk_ _ 40, kk_ _ 42, kk_ _ 30,
    kk_ _ 10, kk_ _ 72, kk_ _ 0, kk_ _ 16, kk_ _ 84, kk_ _ 0, kk_ _ 22, kk_ _ 24, kk_ _ 6,
    kk_ _ 50, kk_ _ 168, kk_ _ 0, kk_ _ 14, kk_ _ 72, kk_ _ 0, kk_ _ 8, kk_ _ 42, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 0, kk_ _ 32, kk_ _ 54, kk_ _ 18, kk_ _ 20, kk_ _ 138, kk_ _ 12, kk_ _ 14,
    kk_ _ 18, kk_ _ 24, kk_ _ 22, kk_ _ 138, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 48, kk_ _ 32,
    kk_ _ 0, kk_ _ 12, kk_ _ 4, kk_ _ 12, kk_ _ 0, kk_ _ 10, kk_ _ 12, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 18, kk_ _ 20, kk_ _ 0, kk_ _ 12, kk_ _ 10, kk_ _ 12, kk_ _ 18,
    kk_ _ 16, kk_ _ 24, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 36, kk_ _ 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C42501 : ∀ n : ℕ, 42501 ≤ n → n ≤ 43000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 68, kk_ _ 30, kk_ _ 72, kk_ _ 50, kk_ _ 0, kk_ _ 60, kk_ _ 56, kk_ _ 42, kk_ _ 54,
    kk_ _ 52, kk_ _ 12, kk_ _ 66, kk_ _ 52, kk_ _ 84, kk_ _ 42, kk_ _ 40, kk_ _ 0, kk_ _ 36,
    kk_ _ 74, kk_ _ 30, kk_ _ 108, kk_ _ 34, kk_ _ 12, kk_ _ 96, kk_ _ 40, kk_ _ 18, kk_ _ 90,
    kk_ _ 22, kk_ _ 0, kk_ _ 108, kk_ _ 28, kk_ _ 6, kk_ _ 78, kk_ _ 10, kk_ _ 0, kk_ _ 0, kk_ _ 4,
    kk_ _ 66, kk_ _ 0, kk_ _ 10, kk_ _ 108, kk_ _ 6, kk_ _ 98, kk_ _ 54, kk_ _ 0, kk_ _ 20,
    kk_ _ 84, kk_ _ 108, kk_ _ 106, kk_ _ 42, kk_ _ 102, kk_ _ 46, kk_ _ 36, kk_ _ 36, kk_ _ 32,
    kk_ _ 0, kk_ _ 36, kk_ _ 26, kk_ _ 60, kk_ _ 30, kk_ _ 88, kk_ _ 54, kk_ _ 126, kk_ _ 16,
    kk_ _ 60, kk_ _ 198, kk_ _ 44, kk_ _ 66, kk_ _ 60, kk_ _ 28, kk_ _ 0, kk_ _ 0, kk_ _ 4,
    kk_ _ 36, kk_ _ 0, kk_ _ 142, kk_ _ 84, kk_ _ 12, kk_ _ 46, kk_ _ 18, kk_ _ 90, kk_ _ 14,
    kk_ _ 24, kk_ _ 0, kk_ _ 20, kk_ _ 30, kk_ _ 24, kk_ _ 8, kk_ _ 0, kk_ _ 30, kk_ _ 38, kk_ _ 0,
    kk_ _ 18, kk_ _ 10, kk_ _ 0, kk_ _ 102, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0,
    kk_ _ 4, kk_ _ 30, kk_ _ 0, kk_ _ 8, kk_ _ 24, kk_ _ 12, kk_ _ 20, kk_ _ 0, kk_ _ 72, kk_ _ 4,
    kk_ _ 42, kk_ _ 0, kk_ _ 172, kk_ _ 12, kk_ _ 234, kk_ _ 8, kk_ _ 0, kk_ _ 12, kk_ _ 32,
    kk_ _ 0, kk_ _ 42, kk_ _ 4, kk_ _ 48, kk_ _ 0, kk_ _ 34, kk_ _ 12, kk_ _ 30, kk_ _ 8, kk_ _ 60,
    kk_ _ 66, kk_ _ 22, kk_ _ 0, kk_ _ 18, kk_ _ 68, kk_ _ 0, kk_ _ 66, kk_ _ 10, kk_ _ 42,
    kk_ _ 72, kk_ _ 10, kk_ _ 12, kk_ _ 0, kk_ _ 52, kk_ _ 48, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 102, kk_ _ 28, kk_ _ 36, kk_ _ 54, kk_ _ 14, kk_ _ 12, kk_ _ 18, kk_ _ 16, kk_ _ 48,
    kk_ _ 24, kk_ _ 22, kk_ _ 0, kk_ _ 30, kk_ _ 4, kk_ _ 126, kk_ _ 0, kk_ _ 10, kk_ _ 66,
    kk_ _ 6, kk_ _ 16, kk_ _ 0, kk_ _ 0, kk_ _ 56, kk_ _ 78, kk_ _ 6, kk_ _ 10, kk_ _ 12, kk_ _ 0,
    kk_ _ 68, kk_ _ 156, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 36, kk_ _ 70, kk_ _ 30, kk_ _ 30,
    kk_ _ 80, kk_ _ 54, kk_ _ 24, kk_ _ 20, kk_ _ 18, kk_ _ 54, kk_ _ 44, kk_ _ 66, kk_ _ 48,
    kk_ _ 32, kk_ _ 30, kk_ _ 42, kk_ _ 56, kk_ _ 0, kk_ _ 0, kk_ _ 40, kk_ _ 84, kk_ _ 54,
    kk_ _ 70, kk_ _ 12, kk_ _ 54, kk_ _ 14, kk_ _ 96, kk_ _ 18, kk_ _ 22, kk_ _ 0, kk_ _ 138,
    kk_ _ 26, kk_ _ 0, kk_ _ 30, kk_ _ 4, kk_ _ 114, kk_ _ 0, kk_ _ 40, kk_ _ 12, kk_ _ 0, kk_ _ 8,
    kk_ _ 204, kk_ _ 12, kk_ _ 28, kk_ _ 0, kk_ _ 12, kk_ _ 4, kk_ _ 30, kk_ _ 0, kk_ _ 26,
    kk_ _ 102, kk_ _ 0, kk_ _ 68, kk_ _ 18, kk_ _ 6, kk_ _ 14, kk_ _ 156, kk_ _ 0, kk_ _ 38,
    kk_ _ 30, kk_ _ 18, kk_ _ 26, kk_ _ 0, kk_ _ 12, kk_ _ 26, kk_ _ 42, kk_ _ 54, kk_ _ 20]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C43001 : ∀ n : ℕ, 43001 ≤ n → n ≤ 43500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 12, kk_ _ 0, kk_ _ 44, kk_ _ 144, kk_ _ 42, kk_ _ 8, kk_ _ 0, kk_ _ 36, kk_ _ 50,
    kk_ _ 0, kk_ _ 42, kk_ _ 44, kk_ _ 12, kk_ _ 24, kk_ _ 130, kk_ _ 18, kk_ _ 30, kk_ _ 16,
    kk_ _ 0, kk_ _ 78, kk_ _ 22, kk_ _ 6, kk_ _ 144, kk_ _ 86, kk_ _ 0, kk_ _ 0, kk_ _ 40,
    kk_ _ 216, kk_ _ 6, kk_ _ 8, kk_ _ 42, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 90, kk_ _ 22, kk_ _ 60,
    kk_ _ 114, kk_ _ 26, kk_ _ 240, kk_ _ 78, kk_ _ 20, kk_ _ 18, kk_ _ 120, kk_ _ 70, kk_ _ 42,
    kk_ _ 0, kk_ _ 82, kk_ _ 174, kk_ _ 138, kk_ _ 50, kk_ _ 0, kk_ _ 12, kk_ _ 44, kk_ _ 42,
    kk_ _ 48, kk_ _ 20, kk_ _ 216, kk_ _ 0, kk_ _ 70, kk_ _ 102, kk_ _ 420, kk_ _ 8, kk_ _ 24,
    kk_ _ 78, kk_ _ 28, kk_ _ 0, kk_ _ 42, kk_ _ 70, kk_ _ 318, kk_ _ 48, kk_ _ 80, kk_ _ 78,
    kk_ _ 30, kk_ _ 112, kk_ _ 0, kk_ _ 36, kk_ _ 4, kk_ _ 234, kk_ _ 0, kk_ _ 28, kk_ _ 60,
    kk_ _ 72, kk_ _ 34, kk_ _ 102, kk_ _ 120, kk_ _ 110, kk_ _ 108, kk_ _ 0, kk_ _ 28, kk_ _ 132,
    kk_ _ 6, kk_ _ 52, kk_ _ 36, kk_ _ 0, kk_ _ 32, kk_ _ 90, kk_ _ 6, kk_ _ 64, kk_ _ 132,
    kk_ _ 0, kk_ _ 110, kk_ _ 186, kk_ _ 0, kk_ _ 190, kk_ _ 60, kk_ _ 24, kk_ _ 8, kk_ _ 66,
    kk_ _ 18, kk_ _ 62, kk_ _ 0, kk_ _ 36, kk_ _ 94, kk_ _ 162, kk_ _ 30, kk_ _ 166, kk_ _ 84,
    kk_ _ 0, kk_ _ 32, kk_ _ 90, kk_ _ 300, kk_ _ 38, kk_ _ 24, kk_ _ 12, kk_ _ 62, kk_ _ 30,
    kk_ _ 66, kk_ _ 34, kk_ _ 192, kk_ _ 0, kk_ _ 56, kk_ _ 132, kk_ _ 174, kk_ _ 62, kk_ _ 0,
    kk_ _ 270, kk_ _ 38, kk_ _ 6, kk_ _ 42, kk_ _ 10, kk_ _ 0, kk_ _ 126, kk_ _ 4, kk_ _ 138,
    kk_ _ 0, kk_ _ 104, kk_ _ 24, kk_ _ 246, kk_ _ 92, kk_ _ 18, kk_ _ 96, kk_ _ 14, kk_ _ 24,
    kk_ _ 102, kk_ _ 20, kk_ _ 0, kk_ _ 126, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 134, kk_ _ 6,
    kk_ _ 264, kk_ _ 68, kk_ _ 0, kk_ _ 240, kk_ _ 64, kk_ _ 54, kk_ _ 102, kk_ _ 50, kk_ _ 60,
    kk_ _ 54, kk_ _ 56, kk_ _ 78, kk_ _ 60, kk_ _ 146, kk_ _ 36, kk_ _ 240, kk_ _ 38, kk_ _ 30,
    kk_ _ 246, kk_ _ 34, kk_ _ 36, kk_ _ 210, kk_ _ 40, kk_ _ 54, kk_ _ 168, kk_ _ 64, kk_ _ 48,
    kk_ _ 60, kk_ _ 160, kk_ _ 66, kk_ _ 186, kk_ _ 68, kk_ _ 0, kk_ _ 186, kk_ _ 4, kk_ _ 0,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 18, kk_ _ 0, kk_ _ 14, kk_ _ 12, kk_ _ 126,
    kk_ _ 8, kk_ _ 30, kk_ _ 186, kk_ _ 26, kk_ _ 0, kk_ _ 168, kk_ _ 20, kk_ _ 420, kk_ _ 144,
    kk_ _ 106, kk_ _ 12, kk_ _ 0, kk_ _ 44, kk_ _ 42, kk_ _ 126, kk_ _ 8, kk_ _ 0, kk_ _ 216,
    kk_ _ 44, kk_ _ 0, kk_ _ 138, kk_ _ 20, kk_ _ 36, kk_ _ 144, kk_ _ 76, kk_ _ 12, kk_ _ 72,
    kk_ _ 70, kk_ _ 24, kk_ _ 66, kk_ _ 38, kk_ _ 0, kk_ _ 276, kk_ _ 58, kk_ _ 0, kk_ _ 90,
    kk_ _ 50, kk_ _ 6, kk_ _ 84, kk_ _ 46, kk_ _ 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C43501 : ∀ n : ℕ, 43501 ≤ n → n ≤ 44000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 90, kk_ _ 76, kk_ _ 102, kk_ _ 66, kk_ _ 68, kk_ _ 30, kk_ _ 114, kk_ _ 28,
    kk_ _ 0, kk_ _ 78, kk_ _ 22, kk_ _ 126, kk_ _ 84, kk_ _ 46, kk_ _ 12, kk_ _ 120, kk_ _ 46,
    kk_ _ 78, kk_ _ 96, kk_ _ 40, kk_ _ 0, kk_ _ 0, kk_ _ 28, kk_ _ 30, kk_ _ 228, kk_ _ 100,
    kk_ _ 54, kk_ _ 114, kk_ _ 16, kk_ _ 18, kk_ _ 18, kk_ _ 46, kk_ _ 48, kk_ _ 24, kk_ _ 28,
    kk_ _ 90, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 130, kk_ _ 66, kk_ _ 6, kk_ _ 10, kk_ _ 72,
    kk_ _ 0, kk_ _ 14, kk_ _ 18, kk_ _ 0, kk_ _ 8, kk_ _ 60, kk_ _ 6, kk_ _ 8, kk_ _ 0, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 18, kk_ _ 10, kk_ _ 42, kk_ _ 12, kk_ _ 10, kk_ _ 168, kk_ _ 0,
    kk_ _ 20, kk_ _ 18, kk_ _ 0, kk_ _ 26, kk_ _ 24, kk_ _ 12, kk_ _ 8, kk_ _ 144, kk_ _ 66,
    kk_ _ 14, kk_ _ 0, kk_ _ 0, kk_ _ 136, kk_ _ 6, kk_ _ 60, kk_ _ 10, kk_ _ 0, kk_ _ 54, kk_ _ 4,
    kk_ _ 54, kk_ _ 0, kk_ _ 20, kk_ _ 216, kk_ _ 42, kk_ _ 44, kk_ _ 102, kk_ _ 30, kk_ _ 34,
    kk_ _ 36, kk_ _ 90, kk_ _ 28, kk_ _ 0, kk_ _ 24, kk_ _ 26, kk_ _ 84, kk_ _ 90, kk_ _ 10,
    kk_ _ 90, kk_ _ 54, kk_ _ 46, kk_ _ 252, kk_ _ 0, kk_ _ 64, kk_ _ 66, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 54, kk_ _ 34, kk_ _ 66, kk_ _ 60, kk_ _ 62, kk_ _ 120, kk_ _ 18, kk_ _ 16,
    kk_ _ 48, kk_ _ 150, kk_ _ 110, kk_ _ 168, kk_ _ 30, kk_ _ 28, kk_ _ 30, kk_ _ 0, kk_ _ 34,
    kk_ _ 36, kk_ _ 0, kk_ _ 40, kk_ _ 150, kk_ _ 12, kk_ _ 14, kk_ _ 120, kk_ _ 12, kk_ _ 14,
    kk_ _ 114, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 6, kk_ _ 4, kk_ _ 192, kk_ _ 0, kk_ _ 50, kk_ _ 84, kk_ _ 156, kk_ _ 160, kk_ _ 150,
    kk_ _ 54, kk_ _ 38, kk_ _ 36, kk_ _ 150, kk_ _ 32, kk_ _ 30, kk_ _ 42, kk_ _ 26, kk_ _ 168,
    kk_ _ 120, kk_ _ 56, kk_ _ 54, kk_ _ 54, kk_ _ 50, kk_ _ 48, kk_ _ 90, kk_ _ 44, kk_ _ 66,
    kk_ _ 138, kk_ _ 62, kk_ _ 0, kk_ _ 78, kk_ _ 56, kk_ _ 138, kk_ _ 72, kk_ _ 70, kk_ _ 78,
    kk_ _ 0, kk_ _ 82, kk_ _ 18, kk_ _ 90, kk_ _ 86, kk_ _ 84, kk_ _ 12, kk_ _ 80, kk_ _ 30,
    kk_ _ 84, kk_ _ 86, kk_ _ 0, kk_ _ 0, kk_ _ 40, kk_ _ 102, kk_ _ 120, kk_ _ 98, kk_ _ 12,
    kk_ _ 114, kk_ _ 38, kk_ _ 54, kk_ _ 42, kk_ _ 22, kk_ _ 0, kk_ _ 48, kk_ _ 26, kk_ _ 270,
    kk_ _ 30, kk_ _ 10, kk_ _ 36, kk_ _ 36, kk_ _ 40, kk_ _ 42, kk_ _ 0, kk_ _ 82, kk_ _ 24,
    kk_ _ 48, kk_ _ 28, kk_ _ 0, kk_ _ 144, kk_ _ 4, kk_ _ 162, kk_ _ 0, kk_ _ 10, kk_ _ 42,
    kk_ _ 6, kk_ _ 68, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 12,
    kk_ _ 14, kk_ _ 18, kk_ _ 48, kk_ _ 14, kk_ _ 12, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 24,
    kk_ _ 22, kk_ _ 0, kk_ _ 30]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C44001 : ∀ n : ℕ, 44001 ≤ n → n ≤ 44500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 28, kk_ _ 354, kk_ _ 36, kk_ _ 10, kk_ _ 12, kk_ _ 42, kk_ _ 16, kk_ _ 72, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 10, kk_ _ 90, kk_ _ 6, kk_ _ 16,
    kk_ _ 48, kk_ _ 0, kk_ _ 16, kk_ _ 84, kk_ _ 6, kk_ _ 22, kk_ _ 60, kk_ _ 0, kk_ _ 34,
    kk_ _ 30, kk_ _ 0, kk_ _ 40, kk_ _ 66, kk_ _ 6, kk_ _ 104, kk_ _ 42, kk_ _ 0, kk_ _ 14,
    kk_ _ 48, kk_ _ 24, kk_ _ 8, kk_ _ 90, kk_ _ 96, kk_ _ 26, kk_ _ 0, kk_ _ 0, kk_ _ 20,
    kk_ _ 66, kk_ _ 6, kk_ _ 26, kk_ _ 12, kk_ _ 0, kk_ _ 16, kk_ _ 18, kk_ _ 156, kk_ _ 20,
    kk_ _ 0, kk_ _ 144, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 0,
    kk_ _ 0, kk_ _ 46, kk_ _ 24, kk_ _ 66, kk_ _ 20, kk_ _ 18, kk_ _ 114, kk_ _ 14, kk_ _ 24,
    kk_ _ 30, kk_ _ 20, kk_ _ 126, kk_ _ 24, kk_ _ 46, kk_ _ 0, kk_ _ 42, kk_ _ 40, kk_ _ 6,
    kk_ _ 36, kk_ _ 10, kk_ _ 0, kk_ _ 84, kk_ _ 4, kk_ _ 90, kk_ _ 0, kk_ _ 22, kk_ _ 24,
    kk_ _ 84, kk_ _ 16, kk_ _ 0, kk_ _ 12, kk_ _ 14, kk_ _ 6, kk_ _ 66, kk_ _ 68, kk_ _ 0, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 180, kk_ _ 10, kk_ _ 54, kk_ _ 156, kk_ _ 46, kk_ _ 30, kk_ _ 0,
    kk_ _ 34, kk_ _ 24, kk_ _ 156, kk_ _ 28, kk_ _ 42, kk_ _ 30, kk_ _ 14, kk_ _ 30, kk_ _ 18,
    kk_ _ 38, kk_ _ 36, kk_ _ 24, kk_ _ 26, kk_ _ 0, kk_ _ 30, kk_ _ 4, kk_ _ 96, kk_ _ 0,
    kk_ _ 10, kk_ _ 12, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4,
    kk_ _ 0, kk_ _ 0, kk_ _ 10, kk_ _ 96, kk_ _ 6, kk_ _ 68, kk_ _ 90, kk_ _ 0, kk_ _ 88,
    kk_ _ 186, kk_ _ 198, kk_ _ 80, kk_ _ 54, kk_ _ 84, kk_ _ 44, kk_ _ 42, kk_ _ 180, kk_ _ 44,
    kk_ _ 36, kk_ _ 54, kk_ _ 38, kk_ _ 132, kk_ _ 60, kk_ _ 32, kk_ _ 54, kk_ _ 60, kk_ _ 50,
    kk_ _ 84, kk_ _ 54, kk_ _ 44, kk_ _ 168, kk_ _ 48, kk_ _ 74, kk_ _ 72, kk_ _ 144, kk_ _ 68,
    kk_ _ 0, kk_ _ 96, kk_ _ 62, kk_ _ 0, kk_ _ 90, kk_ _ 10, kk_ _ 90, kk_ _ 84, kk_ _ 16,
    kk_ _ 12, kk_ _ 0, kk_ _ 16, kk_ _ 108, kk_ _ 6, kk_ _ 112, kk_ _ 0, kk_ _ 0, kk_ _ 4,
    kk_ _ 30, kk_ _ 0, kk_ _ 110, kk_ _ 114, kk_ _ 102, kk_ _ 104, kk_ _ 18, kk_ _ 132, kk_ _ 14,
    kk_ _ 48, kk_ _ 126, kk_ _ 128, kk_ _ 132, kk_ _ 120, kk_ _ 34, kk_ _ 0, kk_ _ 30, kk_ _ 32,
    kk_ _ 156, kk_ _ 162, kk_ _ 56, kk_ _ 72, kk_ _ 60, kk_ _ 16, kk_ _ 18, kk_ _ 54, kk_ _ 58,
    kk_ _ 60, kk_ _ 54, kk_ _ 56, kk_ _ 90, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 162, kk_ _ 40,
    kk_ _ 42, kk_ _ 72, kk_ _ 74, kk_ _ 84, kk_ _ 96, kk_ _ 80, kk_ _ 270, kk_ _ 24, kk_ _ 22,
    kk_ _ 24, kk_ _ 108, kk_ _ 98, kk_ _ 0, kk_ _ 102, kk_ _ 4, kk_ _ 132, kk_ _ 0, kk_ _ 40,
    kk_ _ 12, kk_ _ 0, kk_ _ 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C44501 : ∀ n : ℕ, 44501 ≤ n → n ≤ 45000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 0, kk_ _ 114, kk_ _ 14, kk_ _ 0, kk_ _ 138, kk_ _ 20, kk_ _ 6, kk_ _ 18, kk_ _ 16,
    kk_ _ 0, kk_ _ 252, kk_ _ 26, kk_ _ 6, kk_ _ 36, kk_ _ 112, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 48, kk_ _ 8, kk_ _ 0, kk_ _ 96, kk_ _ 16, kk_ _ 0, kk_ _ 258, kk_ _ 10, kk_ _ 24,
    kk_ _ 60, kk_ _ 28, kk_ _ 18, kk_ _ 0, kk_ _ 22, kk_ _ 66, kk_ _ 72, kk_ _ 8, kk_ _ 156,
    kk_ _ 12, kk_ _ 40, kk_ _ 0, kk_ _ 192, kk_ _ 4, kk_ _ 36, kk_ _ 0, kk_ _ 52, kk_ _ 42,
    kk_ _ 30, kk_ _ 46, kk_ _ 54, kk_ _ 102, kk_ _ 22, kk_ _ 54, kk_ _ 18, kk_ _ 44, kk_ _ 78,
    kk_ _ 162, kk_ _ 34, kk_ _ 36, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 8, kk_ _ 6, kk_ _ 12,
    kk_ _ 10, kk_ _ 0, kk_ _ 12, kk_ _ 4, kk_ _ 18, kk_ _ 0, kk_ _ 56, kk_ _ 12, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 30, kk_ _ 32, kk_ _ 0, kk_ _ 42, kk_ _ 38, kk_ _ 114, kk_ _ 18, kk_ _ 16,
    kk_ _ 18, kk_ _ 30, kk_ _ 26, kk_ _ 24, kk_ _ 294, kk_ _ 22, kk_ _ 30, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 198, kk_ _ 8, kk_ _ 6, kk_ _ 78, kk_ _ 14, kk_ _ 0, kk_ _ 0, kk_ _ 70, kk_ _ 6,
    kk_ _ 66, kk_ _ 62, kk_ _ 0, kk_ _ 96, kk_ _ 14, kk_ _ 60, kk_ _ 78, kk_ _ 20, kk_ _ 66,
    kk_ _ 84, kk_ _ 26, kk_ _ 0, kk_ _ 108, kk_ _ 76, kk_ _ 6, kk_ _ 36, kk_ _ 38, kk_ _ 0,
    kk_ _ 96, kk_ _ 44, kk_ _ 6, kk_ _ 48, kk_ _ 22, kk_ _ 0, kk_ _ 54, kk_ _ 16, kk_ _ 18,
    kk_ _ 78, kk_ _ 10, kk_ _ 12, kk_ _ 84, kk_ _ 28, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 138, kk_ _ 8, kk_ _ 6, kk_ _ 12, kk_ _ 10, kk_ _ 0, kk_ _ 18, kk_ _ 4, kk_ _ 24, kk_ _ 0,
    kk_ _ 10, kk_ _ 252, kk_ _ 6, kk_ _ 34, kk_ _ 36, kk_ _ 0, kk_ _ 40, kk_ _ 114, kk_ _ 168,
    kk_ _ 76, kk_ _ 0, kk_ _ 138, kk_ _ 70, kk_ _ 54, kk_ _ 126, kk_ _ 10, kk_ _ 12, kk_ _ 60,
    kk_ _ 16, kk_ _ 126, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 30, kk_ _ 0, kk_ _ 14,
    kk_ _ 12, kk_ _ 60, kk_ _ 8, kk_ _ 18, kk_ _ 24, kk_ _ 14, kk_ _ 0, kk_ _ 18, kk_ _ 82,
    kk_ _ 6, kk_ _ 78, kk_ _ 10, kk_ _ 0, kk_ _ 72, kk_ _ 4, kk_ _ 42, kk_ _ 0, kk_ _ 38, kk_ _ 48,
    kk_ _ 0, kk_ _ 44, kk_ _ 30, kk_ _ 60, kk_ _ 8, kk_ _ 24, kk_ _ 12, kk_ _ 20, kk_ _ 0,
    kk_ _ 60, kk_ _ 4, kk_ _ 48, kk_ _ 0, kk_ _ 40, kk_ _ 42, kk_ _ 30, kk_ _ 38, kk_ _ 0,
    kk_ _ 42, kk_ _ 22, kk_ _ 6, kk_ _ 18, kk_ _ 50, kk_ _ 0, kk_ _ 240, kk_ _ 16, kk_ _ 18,
    kk_ _ 60, kk_ _ 10, kk_ _ 12, kk_ _ 0, kk_ _ 16, kk_ _ 30, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6,
    kk_ _ 4, kk_ _ 150, kk_ _ 0, kk_ _ 10, kk_ _ 12, kk_ _ 6, kk_ _ 8, kk_ _ 72, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 18, kk_ _ 140, kk_ _ 84, kk_ _ 12, kk_ _ 10, kk_ _ 120]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C45001 : ∀ n : ℕ, 45001 ≤ n → n ≤ 45500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 318, kk_ _ 50, kk_ _ 78, kk_ _ 0, kk_ _ 122, kk_ _ 72, kk_ _ 0, kk_ _ 62,
    kk_ _ 174, kk_ _ 102, kk_ _ 62, kk_ _ 60, kk_ _ 378, kk_ _ 56, kk_ _ 90, kk_ _ 258, kk_ _ 20,
    kk_ _ 48, kk_ _ 24, kk_ _ 80, kk_ _ 78, kk_ _ 84, kk_ _ 32, kk_ _ 84, kk_ _ 78, kk_ _ 68,
    kk_ _ 0, kk_ _ 72, kk_ _ 4, kk_ _ 72, kk_ _ 0, kk_ _ 56, kk_ _ 12, kk_ _ 54, kk_ _ 8,
    kk_ _ 108, kk_ _ 66, kk_ _ 62, kk_ _ 0, kk_ _ 228, kk_ _ 98, kk_ _ 0, kk_ _ 234, kk_ _ 34,
    kk_ _ 102, kk_ _ 30, kk_ _ 86, kk_ _ 42, kk_ _ 84, kk_ _ 22, kk_ _ 18, kk_ _ 144, kk_ _ 22,
    kk_ _ 24, kk_ _ 138, kk_ _ 28, kk_ _ 150, kk_ _ 132, kk_ _ 64, kk_ _ 0, kk_ _ 0, kk_ _ 4,
    kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 20, kk_ _ 90,
    kk_ _ 162, kk_ _ 86, kk_ _ 12, kk_ _ 30, kk_ _ 26, kk_ _ 24, kk_ _ 150, kk_ _ 20, kk_ _ 0,
    kk_ _ 156, kk_ _ 26, kk_ _ 30, kk_ _ 372, kk_ _ 10, kk_ _ 90, kk_ _ 114, kk_ _ 56, kk_ _ 0,
    kk_ _ 0, kk_ _ 64, kk_ _ 6, kk_ _ 60, kk_ _ 8, kk_ _ 0, kk_ _ 54, kk_ _ 64, kk_ _ 0, kk_ _ 60,
    kk_ _ 62, kk_ _ 126, kk_ _ 84, kk_ _ 26, kk_ _ 72, kk_ _ 150, kk_ _ 34, kk_ _ 18, kk_ _ 90,
    kk_ _ 28, kk_ _ 42, kk_ _ 84, kk_ _ 34, kk_ _ 36, kk_ _ 90, kk_ _ 50, kk_ _ 0, kk_ _ 54,
    kk_ _ 56, kk_ _ 42, kk_ _ 102, kk_ _ 46, kk_ _ 48, kk_ _ 0, kk_ _ 58, kk_ _ 90, kk_ _ 6,
    kk_ _ 8, kk_ _ 24, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 138, kk_ _ 70, kk_ _ 72, kk_ _ 90,
    kk_ _ 154, kk_ _ 42, kk_ _ 30, kk_ _ 82, kk_ _ 0, kk_ _ 24, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 48, kk_ _ 64, kk_ _ 18, kk_ _ 42, kk_ _ 14, kk_ _ 12, kk_ _ 0, kk_ _ 20,
    kk_ _ 18, kk_ _ 6, kk_ _ 22, kk_ _ 0, kk_ _ 0, kk_ _ 40, kk_ _ 6, kk_ _ 18, kk_ _ 10, kk_ _ 0,
    kk_ _ 12, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 16, kk_ _ 30, kk_ _ 12,
    kk_ _ 10, kk_ _ 24, kk_ _ 48, kk_ _ 20, kk_ _ 18, kk_ _ 0, kk_ _ 26, kk_ _ 24, kk_ _ 60,
    kk_ _ 8, kk_ _ 42, kk_ _ 30, kk_ _ 14, kk_ _ 0, kk_ _ 60, kk_ _ 52, kk_ _ 6, kk_ _ 42,
    kk_ _ 26, kk_ _ 0, kk_ _ 48, kk_ _ 104, kk_ _ 18, kk_ _ 36, kk_ _ 82, kk_ _ 12, kk_ _ 0,
    kk_ _ 28, kk_ _ 90, kk_ _ 72, kk_ _ 22, kk_ _ 0, kk_ _ 12, kk_ _ 74, kk_ _ 78, kk_ _ 18,
    kk_ _ 10, kk_ _ 108, kk_ _ 0, kk_ _ 52, kk_ _ 102, kk_ _ 0, kk_ _ 46, kk_ _ 60, kk_ _ 0,
    kk_ _ 100, kk_ _ 54, kk_ _ 108, kk_ _ 34, kk_ _ 108, kk_ _ 90, kk_ _ 50, kk_ _ 42, kk_ _ 24,
    kk_ _ 32, kk_ _ 72, kk_ _ 60, kk_ _ 26, kk_ _ 90, kk_ _ 162, kk_ _ 32, kk_ _ 60, kk_ _ 48,
    kk_ _ 64, kk_ _ 90, kk_ _ 0, kk_ _ 50, kk_ _ 72, kk_ _ 54, kk_ _ 8, kk_ _ 0, kk_ _ 60,
    kk_ _ 62, kk_ _ 0, kk_ _ 192]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C45501 : ∀ n : ℕ, 45501 ≤ n → n ≤ 46000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 68, kk_ _ 0, kk_ _ 162, kk_ _ 16, kk_ _ 132, kk_ _ 30, kk_ _ 10, kk_ _ 18,
    kk_ _ 36, kk_ _ 22, kk_ _ 258, kk_ _ 0, kk_ _ 28, kk_ _ 30, kk_ _ 102, kk_ _ 128, kk_ _ 0,
    kk_ _ 54, kk_ _ 4, kk_ _ 48, kk_ _ 0, kk_ _ 10, kk_ _ 12, kk_ _ 6, kk_ _ 8, kk_ _ 18, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 132, kk_ _ 8, kk_ _ 6, kk_ _ 24, kk_ _ 64, kk_ _ 0, kk_ _ 18, kk_ _ 16,
    kk_ _ 84, kk_ _ 36, kk_ _ 10, kk_ _ 78, kk_ _ 30, kk_ _ 28, kk_ _ 0, kk_ _ 0, kk_ _ 22,
    kk_ _ 6, kk_ _ 72, kk_ _ 44, kk_ _ 0, kk_ _ 12, kk_ _ 70, kk_ _ 36, kk_ _ 66, kk_ _ 22,
    kk_ _ 222, kk_ _ 0, kk_ _ 16, kk_ _ 60, kk_ _ 78, kk_ _ 52, kk_ _ 36, kk_ _ 72, kk_ _ 14,
    kk_ _ 30, kk_ _ 0, kk_ _ 34, kk_ _ 102, kk_ _ 114, kk_ _ 52, kk_ _ 0, kk_ _ 30, kk_ _ 14,
    kk_ _ 60, kk_ _ 18, kk_ _ 128, kk_ _ 54, kk_ _ 42, kk_ _ 16, kk_ _ 0, kk_ _ 30, kk_ _ 4,
    kk_ _ 162, kk_ _ 0, kk_ _ 28, kk_ _ 282, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 12, kk_ _ 82,
    kk_ _ 24, kk_ _ 12, kk_ _ 10, kk_ _ 48, kk_ _ 0, kk_ _ 124, kk_ _ 126, kk_ _ 0, kk_ _ 8,
    kk_ _ 132, kk_ _ 114, kk_ _ 32, kk_ _ 0, kk_ _ 42, kk_ _ 52, kk_ _ 54, kk_ _ 42, kk_ _ 20,
    kk_ _ 60, kk_ _ 30, kk_ _ 56, kk_ _ 138, kk_ _ 30, kk_ _ 22, kk_ _ 90, kk_ _ 120, kk_ _ 28,
    kk_ _ 0, kk_ _ 312, kk_ _ 82, kk_ _ 36, kk_ _ 72, kk_ _ 10, kk_ _ 72, kk_ _ 0, kk_ _ 80,
    kk_ _ 78, kk_ _ 0, kk_ _ 8, kk_ _ 102, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 72, kk_ _ 8, kk_ _ 6,
    kk_ _ 78, kk_ _ 40, kk_ _ 0, kk_ _ 168, kk_ _ 86, kk_ _ 48, kk_ _ 30, kk_ _ 32, kk_ _ 258,
    kk_ _ 30, kk_ _ 28, kk_ _ 30, kk_ _ 42, kk_ _ 22, kk_ _ 24, kk_ _ 48, kk_ _ 56, kk_ _ 150,
    kk_ _ 138, kk_ _ 50, kk_ _ 48, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 12,
    kk_ _ 10, kk_ _ 0, kk_ _ 18, kk_ _ 4, kk_ _ 132, kk_ _ 0, kk_ _ 10, kk_ _ 18, kk_ _ 6,
    kk_ _ 172, kk_ _ 18, kk_ _ 0, kk_ _ 14, kk_ _ 30, kk_ _ 162, kk_ _ 8, kk_ _ 0, kk_ _ 114,
    kk_ _ 26, kk_ _ 0, kk_ _ 108, kk_ _ 20, kk_ _ 12, kk_ _ 264, kk_ _ 100, kk_ _ 12, kk_ _ 60,
    kk_ _ 58, kk_ _ 0, kk_ _ 132, kk_ _ 58, kk_ _ 0, kk_ _ 54, kk_ _ 56, kk_ _ 72, kk_ _ 48,
    kk_ _ 40, kk_ _ 84, kk_ _ 144, kk_ _ 40, kk_ _ 42, kk_ _ 240, kk_ _ 28, kk_ _ 54, kk_ _ 102,
    kk_ _ 28, kk_ _ 30, kk_ _ 102, kk_ _ 94, kk_ _ 42, kk_ _ 90, kk_ _ 46, kk_ _ 114, kk_ _ 84,
    kk_ _ 112, kk_ _ 48, kk_ _ 0, kk_ _ 76, kk_ _ 114, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 138,
    kk_ _ 14, kk_ _ 0, kk_ _ 18, kk_ _ 110, kk_ _ 6, kk_ _ 126, kk_ _ 10, kk_ _ 0, kk_ _ 120,
    kk_ _ 4, kk_ _ 84, kk_ _ 0, kk_ _ 112, kk_ _ 90, kk_ _ 36, kk_ _ 34, kk_ _ 0, kk_ _ 150,
    kk_ _ 34, kk_ _ 108, kk_ _ 54, kk_ _ 28]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C46001 : ∀ n : ℕ, 46001 ≤ n → n ≤ 46500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 48, kk_ _ 24, kk_ _ 16, kk_ _ 54, kk_ _ 252, kk_ _ 40, kk_ _ 60, kk_ _ 36,
    kk_ _ 74, kk_ _ 30, kk_ _ 0, kk_ _ 70, kk_ _ 36, kk_ _ 0, kk_ _ 70, kk_ _ 42, kk_ _ 276,
    kk_ _ 14, kk_ _ 66, kk_ _ 12, kk_ _ 20, kk_ _ 90, kk_ _ 96, kk_ _ 26, kk_ _ 0, kk_ _ 0,
    kk_ _ 94, kk_ _ 6, kk_ _ 36, kk_ _ 32, kk_ _ 0, kk_ _ 36, kk_ _ 38, kk_ _ 6, kk_ _ 312,
    kk_ _ 20, kk_ _ 0, kk_ _ 24, kk_ _ 16, kk_ _ 108, kk_ _ 60, kk_ _ 10, kk_ _ 96, kk_ _ 60,
    kk_ _ 110, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 78, kk_ _ 34,
    kk_ _ 120, kk_ _ 60, kk_ _ 20, kk_ _ 66, kk_ _ 24, kk_ _ 28, kk_ _ 60, kk_ _ 24, kk_ _ 22,
    kk_ _ 54, kk_ _ 108, kk_ _ 40, kk_ _ 0, kk_ _ 36, kk_ _ 4, kk_ _ 48, kk_ _ 0, kk_ _ 10,
    kk_ _ 42, kk_ _ 0, kk_ _ 50, kk_ _ 48, kk_ _ 0, kk_ _ 64, kk_ _ 24, kk_ _ 12, kk_ _ 20,
    kk_ _ 174, kk_ _ 18, kk_ _ 14, kk_ _ 180, kk_ _ 0, kk_ _ 26, kk_ _ 126, kk_ _ 6, kk_ _ 8,
    kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 48, kk_ _ 8, kk_ _ 6, kk_ _ 24, kk_ _ 64, kk_ _ 0,
    kk_ _ 18, kk_ _ 16, kk_ _ 24, kk_ _ 54, kk_ _ 10, kk_ _ 138, kk_ _ 60, kk_ _ 112, kk_ _ 84,
    kk_ _ 0, kk_ _ 40, kk_ _ 234, kk_ _ 54, kk_ _ 44, kk_ _ 0, kk_ _ 48, kk_ _ 4, kk_ _ 36,
    kk_ _ 0, kk_ _ 40, kk_ _ 60, kk_ _ 264, kk_ _ 16, kk_ _ 60, kk_ _ 12, kk_ _ 22, kk_ _ 54,
    kk_ _ 18, kk_ _ 70, kk_ _ 78, kk_ _ 0, kk_ _ 44, kk_ _ 36, kk_ _ 6, kk_ _ 32, kk_ _ 0, kk_ _ 0,
    kk_ _ 4, kk_ _ 174, kk_ _ 0, kk_ _ 20, kk_ _ 54, kk_ _ 24, kk_ _ 14, kk_ _ 18, kk_ _ 18,
    kk_ _ 14, kk_ _ 162, kk_ _ 114, kk_ _ 28, kk_ _ 0, kk_ _ 24, kk_ _ 4, kk_ _ 0, kk_ _ 0,
    kk_ _ 38, kk_ _ 126, kk_ _ 36, kk_ _ 10, kk_ _ 18, kk_ _ 60, kk_ _ 14, kk_ _ 24, kk_ _ 0,
    kk_ _ 20, kk_ _ 228, kk_ _ 114, kk_ _ 64, kk_ _ 0, kk_ _ 12, kk_ _ 40, kk_ _ 6, kk_ _ 36,
    kk_ _ 110, kk_ _ 0, kk_ _ 0, kk_ _ 46, kk_ _ 84, kk_ _ 84, kk_ _ 22, kk_ _ 90, kk_ _ 36,
    kk_ _ 16, kk_ _ 234, kk_ _ 42, kk_ _ 70, kk_ _ 66, kk_ _ 24, kk_ _ 70, kk_ _ 72, kk_ _ 0,
    kk_ _ 56, kk_ _ 114, kk_ _ 60, kk_ _ 52, kk_ _ 120, kk_ _ 84, kk_ _ 44, kk_ _ 60, kk_ _ 0,
    kk_ _ 50, kk_ _ 54, kk_ _ 6, kk_ _ 70, kk_ _ 102, kk_ _ 0, kk_ _ 64, kk_ _ 108, kk_ _ 90,
    kk_ _ 20, kk_ _ 222, kk_ _ 24, kk_ _ 14, kk_ _ 324, kk_ _ 18, kk_ _ 20, kk_ _ 126, kk_ _ 36,
    kk_ _ 86, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 54, kk_ _ 16,
    kk_ _ 0, kk_ _ 12, kk_ _ 10, kk_ _ 126, kk_ _ 24, kk_ _ 10, kk_ _ 30, kk_ _ 0, kk_ _ 16,
    kk_ _ 24, kk_ _ 0, kk_ _ 28, kk_ _ 30, kk_ _ 6, kk_ _ 14, kk_ _ 36, kk_ _ 0, kk_ _ 20,
    kk_ _ 156, kk_ _ 54, kk_ _ 26, kk_ _ 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C46501 : ∀ n : ℕ, 46501 ≤ n → n ≤ 47000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 90, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 36, kk_ _ 8, kk_ _ 6,
    kk_ _ 30, kk_ _ 70, kk_ _ 0, kk_ _ 48, kk_ _ 116, kk_ _ 30, kk_ _ 42, kk_ _ 26, kk_ _ 24,
    kk_ _ 30, kk_ _ 28, kk_ _ 18, kk_ _ 96, kk_ _ 22, kk_ _ 96, kk_ _ 0, kk_ _ 40, kk_ _ 96,
    kk_ _ 78, kk_ _ 34, kk_ _ 0, kk_ _ 12, kk_ _ 4, kk_ _ 54, kk_ _ 0, kk_ _ 20, kk_ _ 48, kk_ _ 0,
    kk_ _ 16, kk_ _ 66, kk_ _ 12, kk_ _ 8, kk_ _ 60, kk_ _ 78, kk_ _ 14, kk_ _ 0, kk_ _ 0,
    kk_ _ 26, kk_ _ 6, kk_ _ 90, kk_ _ 40, kk_ _ 0, kk_ _ 30, kk_ _ 14, kk_ _ 84, kk_ _ 138,
    kk_ _ 22, kk_ _ 90, kk_ _ 24, kk_ _ 16, kk_ _ 0, kk_ _ 150, kk_ _ 56, kk_ _ 24, kk_ _ 36,
    kk_ _ 10, kk_ _ 12, kk_ _ 0, kk_ _ 44, kk_ _ 114, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 78,
    kk_ _ 56, kk_ _ 0, kk_ _ 12, kk_ _ 10, kk_ _ 36, kk_ _ 24, kk_ _ 20, kk_ _ 18, kk_ _ 0,
    kk_ _ 16, kk_ _ 24, kk_ _ 78, kk_ _ 8, kk_ _ 30, kk_ _ 12, kk_ _ 14, kk_ _ 0, kk_ _ 0, kk_ _ 4,
    kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 30, kk_ _ 8, kk_ _ 6, kk_ _ 108, kk_ _ 22, kk_ _ 0,
    kk_ _ 18, kk_ _ 16, kk_ _ 18, kk_ _ 120, kk_ _ 10, kk_ _ 12, kk_ _ 30, kk_ _ 28, kk_ _ 30,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 42, kk_ _ 40, kk_ _ 84, kk_ _ 12, kk_ _ 10, kk_ _ 12,
    kk_ _ 78, kk_ _ 64, kk_ _ 66, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 66, kk_ _ 52, kk_ _ 0, kk_ _ 12,
    kk_ _ 10, kk_ _ 6, kk_ _ 42, kk_ _ 40, kk_ _ 0, kk_ _ 0, kk_ _ 46, kk_ _ 126, kk_ _ 30,
    kk_ _ 28, kk_ _ 30, kk_ _ 36, kk_ _ 34, kk_ _ 30, kk_ _ 18, kk_ _ 20, kk_ _ 24, kk_ _ 24,
    kk_ _ 70, kk_ _ 30, kk_ _ 30, kk_ _ 116, kk_ _ 48, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4,
    kk_ _ 0, kk_ _ 0, kk_ _ 10, kk_ _ 6, kk_ _ 6, kk_ _ 260, kk_ _ 0, kk_ _ 0, kk_ _ 86, kk_ _ 18,
    kk_ _ 30, kk_ _ 22, kk_ _ 12, kk_ _ 24, kk_ _ 16, kk_ _ 30, kk_ _ 18, kk_ _ 82, kk_ _ 0,
    kk_ _ 264, kk_ _ 4, kk_ _ 30, kk_ _ 0, kk_ _ 56, kk_ _ 12, kk_ _ 0, kk_ _ 8, kk_ _ 18,
    kk_ _ 186, kk_ _ 14, kk_ _ 0, kk_ _ 240, kk_ _ 20, kk_ _ 6, kk_ _ 252, kk_ _ 70, kk_ _ 0,
    kk_ _ 168, kk_ _ 26, kk_ _ 6, kk_ _ 36, kk_ _ 142, kk_ _ 0, kk_ _ 156, kk_ _ 28, kk_ _ 90,
    kk_ _ 48, kk_ _ 22, kk_ _ 84, kk_ _ 144, kk_ _ 16, kk_ _ 0, kk_ _ 198, kk_ _ 34, kk_ _ 72,
    kk_ _ 66, kk_ _ 28, kk_ _ 120, kk_ _ 0, kk_ _ 58, kk_ _ 60, kk_ _ 78, kk_ _ 52, kk_ _ 54,
    kk_ _ 12, kk_ _ 46, kk_ _ 48, kk_ _ 90, kk_ _ 64, kk_ _ 102, kk_ _ 0, kk_ _ 58, kk_ _ 132,
    kk_ _ 30, kk_ _ 32, kk_ _ 90, kk_ _ 150, kk_ _ 70, kk_ _ 84, kk_ _ 18, kk_ _ 20, kk_ _ 78,
    kk_ _ 162, kk_ _ 154, kk_ _ 66, kk_ _ 30, kk_ _ 70, kk_ _ 102, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 42]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C47001 : ∀ n : ℕ, 47001 ≤ n → n ≤ 47500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 148, kk_ _ 84, kk_ _ 12, kk_ _ 10, kk_ _ 120, kk_ _ 150, kk_ _ 80, kk_ _ 96,
    kk_ _ 0, kk_ _ 22, kk_ _ 102, kk_ _ 384, kk_ _ 32, kk_ _ 30, kk_ _ 12, kk_ _ 98, kk_ _ 114,
    kk_ _ 102, kk_ _ 20, kk_ _ 150, kk_ _ 0, kk_ _ 50, kk_ _ 48, kk_ _ 90, kk_ _ 8, kk_ _ 0,
    kk_ _ 96, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 68, kk_ _ 66, kk_ _ 72, kk_ _ 26, kk_ _ 18,
    kk_ _ 78, kk_ _ 14, kk_ _ 18, kk_ _ 60, kk_ _ 82, kk_ _ 30, kk_ _ 66, kk_ _ 26, kk_ _ 0,
    kk_ _ 30, kk_ _ 32, kk_ _ 0, kk_ _ 54, kk_ _ 40, kk_ _ 12, kk_ _ 42, kk_ _ 16, kk_ _ 18,
    kk_ _ 114, kk_ _ 52, kk_ _ 0, kk_ _ 156, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 168, kk_ _ 16, kk_ _ 0, kk_ _ 12, kk_ _ 4, kk_ _ 12, kk_ _ 0, kk_ _ 10, kk_ _ 48,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 100, kk_ _ 156, kk_ _ 6, kk_ _ 64, kk_ _ 30, kk_ _ 0,
    kk_ _ 26, kk_ _ 42, kk_ _ 126, kk_ _ 20, kk_ _ 270, kk_ _ 114, kk_ _ 14, kk_ _ 30, kk_ _ 42,
    kk_ _ 70, kk_ _ 54, kk_ _ 36, kk_ _ 50, kk_ _ 0, kk_ _ 30, kk_ _ 44, kk_ _ 84, kk_ _ 54,
    kk_ _ 38, kk_ _ 78, kk_ _ 66, kk_ _ 16, kk_ _ 0, kk_ _ 60, kk_ _ 68, kk_ _ 24, kk_ _ 54,
    kk_ _ 70, kk_ _ 90, kk_ _ 0, kk_ _ 74, kk_ _ 78, kk_ _ 66, kk_ _ 8, kk_ _ 108, kk_ _ 84,
    kk_ _ 74, kk_ _ 0, kk_ _ 78, kk_ _ 52, kk_ _ 36, kk_ _ 24, kk_ _ 40, kk_ _ 60, kk_ _ 0,
    kk_ _ 16, kk_ _ 48, kk_ _ 36, kk_ _ 38, kk_ _ 450, kk_ _ 126, kk_ _ 14, kk_ _ 30, kk_ _ 0,
    kk_ _ 82, kk_ _ 36, kk_ _ 114, kk_ _ 26, kk_ _ 0, kk_ _ 12, kk_ _ 4, kk_ _ 78, kk_ _ 0,
    kk_ _ 20, kk_ _ 12, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 282, kk_ _ 8, kk_ _ 0, kk_ _ 12, kk_ _ 10,
    kk_ _ 0, kk_ _ 42, kk_ _ 4, kk_ _ 36, kk_ _ 0, kk_ _ 32, kk_ _ 18, kk_ _ 30, kk_ _ 28,
    kk_ _ 24, kk_ _ 60, kk_ _ 22, kk_ _ 30, kk_ _ 18, kk_ _ 44, kk_ _ 0, kk_ _ 48, kk_ _ 46,
    kk_ _ 6, kk_ _ 60, kk_ _ 32, kk_ _ 0, kk_ _ 0, kk_ _ 52, kk_ _ 6, kk_ _ 72, kk_ _ 58, kk_ _ 0,
    kk_ _ 204, kk_ _ 14, kk_ _ 18, kk_ _ 18, kk_ _ 34, kk_ _ 12, kk_ _ 156, kk_ _ 28, kk_ _ 0,
    kk_ _ 114, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 28, kk_ _ 114, kk_ _ 102, kk_ _ 10, kk_ _ 18,
    kk_ _ 132, kk_ _ 14, kk_ _ 54, kk_ _ 0, kk_ _ 22, kk_ _ 30, kk_ _ 6, kk_ _ 26, kk_ _ 0,
    kk_ _ 0, kk_ _ 70, kk_ _ 36, kk_ _ 6, kk_ _ 64, kk_ _ 12, kk_ _ 0, kk_ _ 26, kk_ _ 72,
    kk_ _ 84, kk_ _ 20, kk_ _ 0, kk_ _ 54, kk_ _ 14, kk_ _ 60, kk_ _ 42, kk_ _ 62, kk_ _ 90,
    kk_ _ 36, kk_ _ 40, kk_ _ 0, kk_ _ 30, kk_ _ 44, kk_ _ 48, kk_ _ 60, kk_ _ 28, kk_ _ 30,
    kk_ _ 54, kk_ _ 16, kk_ _ 36, kk_ _ 48, kk_ _ 40, kk_ _ 24, kk_ _ 78, kk_ _ 46, kk_ _ 102,
    kk_ _ 0, kk_ _ 34, kk_ _ 114, kk_ _ 0, kk_ _ 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C47501 : ∀ n : ℕ, 47501 ≤ n → n ≤ 48000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 0, kk_ _ 96, kk_ _ 8, kk_ _ 0, kk_ _ 12, kk_ _ 10, kk_ _ 0, kk_ _ 18, kk_ _ 4,
    kk_ _ 138, kk_ _ 0, kk_ _ 10, kk_ _ 18, kk_ _ 0, kk_ _ 70, kk_ _ 150, kk_ _ 0, kk_ _ 8,
    kk_ _ 120, kk_ _ 42, kk_ _ 28, kk_ _ 0, kk_ _ 18, kk_ _ 34, kk_ _ 42, kk_ _ 18, kk_ _ 10,
    kk_ _ 54, kk_ _ 24, kk_ _ 32, kk_ _ 48, kk_ _ 0, kk_ _ 44, kk_ _ 24, kk_ _ 0, kk_ _ 28,
    kk_ _ 66, kk_ _ 6, kk_ _ 14, kk_ _ 78, kk_ _ 0, kk_ _ 40, kk_ _ 72, kk_ _ 66, kk_ _ 20,
    kk_ _ 0, kk_ _ 30, kk_ _ 4, kk_ _ 84, kk_ _ 0, kk_ _ 38, kk_ _ 96, kk_ _ 24, kk_ _ 16, kk_ _ 0,
    kk_ _ 12, kk_ _ 44, kk_ _ 24, kk_ _ 36, kk_ _ 10, kk_ _ 78, kk_ _ 0, kk_ _ 34, kk_ _ 84,
    kk_ _ 0, kk_ _ 8, kk_ _ 24, kk_ _ 66, kk_ _ 74, kk_ _ 0, kk_ _ 12, kk_ _ 14, kk_ _ 36,
    kk_ _ 66, kk_ _ 10, kk_ _ 60, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 38, kk_ _ 54, kk_ _ 36,
    kk_ _ 14, kk_ _ 12, kk_ _ 42, kk_ _ 44, kk_ _ 36, kk_ _ 24, kk_ _ 20, kk_ _ 0, kk_ _ 30,
    kk_ _ 26, kk_ _ 30, kk_ _ 90, kk_ _ 10, kk_ _ 84, kk_ _ 42, kk_ _ 16, kk_ _ 0, kk_ _ 0,
    kk_ _ 74, kk_ _ 6, kk_ _ 6, kk_ _ 8, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 18, kk_ _ 20,
    kk_ _ 84, kk_ _ 12, kk_ _ 10, kk_ _ 12, kk_ _ 78, kk_ _ 74, kk_ _ 228, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 0, kk_ _ 32, kk_ _ 30, kk_ _ 48, kk_ _ 40, kk_ _ 54, kk_ _ 42, kk_ _ 20,
    kk_ _ 18, kk_ _ 18, kk_ _ 46, kk_ _ 54, kk_ _ 24, kk_ _ 28, kk_ _ 72, kk_ _ 36, kk_ _ 32,
    kk_ _ 0, kk_ _ 0, kk_ _ 38, kk_ _ 240, kk_ _ 6, kk_ _ 10, kk_ _ 48, kk_ _ 0, kk_ _ 14,
    kk_ _ 138, kk_ _ 0, kk_ _ 8, kk_ _ 102, kk_ _ 6, kk_ _ 14, kk_ _ 0, kk_ _ 0, kk_ _ 32, kk_ _ 6,
    kk_ _ 102, kk_ _ 20, kk_ _ 0, kk_ _ 252, kk_ _ 14, kk_ _ 18, kk_ _ 30, kk_ _ 52, kk_ _ 12,
    kk_ _ 24, kk_ _ 98, kk_ _ 0, kk_ _ 30, kk_ _ 62, kk_ _ 0, kk_ _ 36, kk_ _ 10, kk_ _ 132,
    kk_ _ 60, kk_ _ 16, kk_ _ 48, kk_ _ 0, kk_ _ 22, kk_ _ 42, kk_ _ 6, kk_ _ 46, kk_ _ 150,
    kk_ _ 0, kk_ _ 62, kk_ _ 30, kk_ _ 6, kk_ _ 34, kk_ _ 60, kk_ _ 0, kk_ _ 64, kk_ _ 48,
    kk_ _ 30, kk_ _ 80, kk_ _ 48, kk_ _ 24, kk_ _ 38, kk_ _ 54, kk_ _ 18, kk_ _ 32, kk_ _ 0,
    kk_ _ 168, kk_ _ 4, kk_ _ 72, kk_ _ 0, kk_ _ 56, kk_ _ 108, kk_ _ 0, kk_ _ 50, kk_ _ 18,
    kk_ _ 54, kk_ _ 8, kk_ _ 24, kk_ _ 18, kk_ _ 20, kk_ _ 0, kk_ _ 138, kk_ _ 26, kk_ _ 0,
    kk_ _ 132, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 96, kk_ _ 8, kk_ _ 6, kk_ _ 90,
    kk_ _ 118, kk_ _ 0, kk_ _ 84, kk_ _ 50, kk_ _ 0, kk_ _ 102, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 66, kk_ _ 38, kk_ _ 36, kk_ _ 120, kk_ _ 58, kk_ _ 24, kk_ _ 78, kk_ _ 20,
    kk_ _ 18]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C48001 : ∀ n : ℕ, 48001 ≤ n → n ≤ 48500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 90, kk_ _ 26, kk_ _ 24, kk_ _ 150, kk_ _ 40, kk_ _ 108, kk_ _ 36, kk_ _ 34,
    kk_ _ 0, kk_ _ 72, kk_ _ 52, kk_ _ 0, kk_ _ 48, kk_ _ 46, kk_ _ 0, kk_ _ 162, kk_ _ 16,
    kk_ _ 84, kk_ _ 120, kk_ _ 10, kk_ _ 78, kk_ _ 66, kk_ _ 28, kk_ _ 84, kk_ _ 0, kk_ _ 22,
    kk_ _ 246, kk_ _ 108, kk_ _ 34, kk_ _ 120, kk_ _ 12, kk_ _ 46, kk_ _ 114, kk_ _ 90, kk_ _ 40,
    kk_ _ 48, kk_ _ 0, kk_ _ 46, kk_ _ 54, kk_ _ 0, kk_ _ 112, kk_ _ 114, kk_ _ 6, kk_ _ 70,
    kk_ _ 108, kk_ _ 0, kk_ _ 64, kk_ _ 126, kk_ _ 24, kk_ _ 20, kk_ _ 78, kk_ _ 54, kk_ _ 14,
    kk_ _ 90, kk_ _ 0, kk_ _ 20, kk_ _ 84, kk_ _ 6, kk_ _ 154, kk_ _ 0, kk_ _ 0, kk_ _ 74, kk_ _ 6,
    kk_ _ 36, kk_ _ 50, kk_ _ 0, kk_ _ 24, kk_ _ 44, kk_ _ 174, kk_ _ 18, kk_ _ 22, kk_ _ 210,
    kk_ _ 168, kk_ _ 16, kk_ _ 30, kk_ _ 42, kk_ _ 34, kk_ _ 24, kk_ _ 0, kk_ _ 28, kk_ _ 138,
    kk_ _ 0, kk_ _ 56, kk_ _ 144, kk_ _ 78, kk_ _ 8, kk_ _ 210, kk_ _ 12, kk_ _ 20, kk_ _ 0,
    kk_ _ 90, kk_ _ 4, kk_ _ 54, kk_ _ 0, kk_ _ 32, kk_ _ 162, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 282, kk_ _ 38, kk_ _ 180, kk_ _ 42, kk_ _ 14, kk_ _ 12, kk_ _ 48, kk_ _ 26, kk_ _ 84,
    kk_ _ 30, kk_ _ 40, kk_ _ 0, kk_ _ 36, kk_ _ 46, kk_ _ 210, kk_ _ 42, kk_ _ 68, kk_ _ 204,
    kk_ _ 78, kk_ _ 44, kk_ _ 0, kk_ _ 168, kk_ _ 4, kk_ _ 66, kk_ _ 0, kk_ _ 10, kk_ _ 30,
    kk_ _ 6, kk_ _ 16, kk_ _ 126, kk_ _ 0, kk_ _ 152, kk_ _ 144, kk_ _ 6, kk_ _ 46, kk_ _ 30,
    kk_ _ 0, kk_ _ 26, kk_ _ 36, kk_ _ 120, kk_ _ 20, kk_ _ 0, kk_ _ 126, kk_ _ 14, kk_ _ 66,
    kk_ _ 198, kk_ _ 20, kk_ _ 114, kk_ _ 102, kk_ _ 16, kk_ _ 0, kk_ _ 108, kk_ _ 106, kk_ _ 6,
    kk_ _ 216, kk_ _ 28, kk_ _ 0, kk_ _ 0, kk_ _ 56, kk_ _ 36, kk_ _ 162, kk_ _ 50, kk_ _ 84,
    kk_ _ 12, kk_ _ 14, kk_ _ 108, kk_ _ 210, kk_ _ 20, kk_ _ 36, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 180, kk_ _ 8, kk_ _ 6, kk_ _ 192, kk_ _ 112, kk_ _ 0, kk_ _ 42, kk_ _ 170, kk_ _ 48,
    kk_ _ 48, kk_ _ 50, kk_ _ 84, kk_ _ 30, kk_ _ 28, kk_ _ 0, kk_ _ 36, kk_ _ 22, kk_ _ 6,
    kk_ _ 108, kk_ _ 28, kk_ _ 0, kk_ _ 138, kk_ _ 50, kk_ _ 18, kk_ _ 132, kk_ _ 56, kk_ _ 12,
    kk_ _ 0, kk_ _ 88, kk_ _ 48, kk_ _ 6, kk_ _ 8, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 156,
    kk_ _ 20, kk_ _ 78, kk_ _ 150, kk_ _ 14, kk_ _ 12, kk_ _ 114, kk_ _ 20, kk_ _ 18, kk_ _ 186,
    kk_ _ 28, kk_ _ 0, kk_ _ 42, kk_ _ 32, kk_ _ 6, kk_ _ 36, kk_ _ 34, kk_ _ 0, kk_ _ 138,
    kk_ _ 44, kk_ _ 18, kk_ _ 294, kk_ _ 22, kk_ _ 12, kk_ _ 0, kk_ _ 16, kk_ _ 30, kk_ _ 72,
    kk_ _ 8, kk_ _ 0, kk_ _ 12, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 30, kk_ _ 32, kk_ _ 0, kk_ _ 90]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C48501 : ∀ n : ℕ, 48501 ≤ n → n ≤ 49000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 22, kk_ _ 24, kk_ _ 18, kk_ _ 16, kk_ _ 18, kk_ _ 30, kk_ _ 26, kk_ _ 18, kk_ _ 54,
    kk_ _ 22, kk_ _ 42, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 42, kk_ _ 8, kk_ _ 0, kk_ _ 54, kk_ _ 4,
    kk_ _ 0, kk_ _ 0, kk_ _ 20, kk_ _ 18, kk_ _ 24, kk_ _ 22, kk_ _ 12, kk_ _ 66, kk_ _ 16,
    kk_ _ 66, kk_ _ 222, kk_ _ 28, kk_ _ 0, kk_ _ 24, kk_ _ 4, kk_ _ 42, kk_ _ 0, kk_ _ 46,
    kk_ _ 36, kk_ _ 96, kk_ _ 40, kk_ _ 42, kk_ _ 96, kk_ _ 62, kk_ _ 24, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 24, kk_ _ 26, kk_ _ 162, kk_ _ 60, kk_ _ 70, kk_ _ 42, kk_ _ 66, kk_ _ 38,
    kk_ _ 0, kk_ _ 204, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 36, kk_ _ 34, kk_ _ 18,
    kk_ _ 42, kk_ _ 14, kk_ _ 12, kk_ _ 96, kk_ _ 112, kk_ _ 168, kk_ _ 156, kk_ _ 34, kk_ _ 0,
    kk_ _ 0, kk_ _ 28, kk_ _ 114, kk_ _ 6, kk_ _ 94, kk_ _ 120, kk_ _ 0, kk_ _ 14, kk_ _ 102,
    kk_ _ 6, kk_ _ 8, kk_ _ 60, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 70, kk_ _ 186, kk_ _ 66,
    kk_ _ 64, kk_ _ 42, kk_ _ 42, kk_ _ 74, kk_ _ 72, kk_ _ 36, kk_ _ 52, kk_ _ 78, kk_ _ 30,
    kk_ _ 26, kk_ _ 60, kk_ _ 48, kk_ _ 50, kk_ _ 66, kk_ _ 36, kk_ _ 40, kk_ _ 42, kk_ _ 60,
    kk_ _ 44, kk_ _ 132, kk_ _ 54, kk_ _ 50, kk_ _ 0, kk_ _ 0, kk_ _ 74, kk_ _ 210, kk_ _ 60,
    kk_ _ 10, kk_ _ 66, kk_ _ 12, kk_ _ 14, kk_ _ 18, kk_ _ 0, kk_ _ 104, kk_ _ 24, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 84, kk_ _ 14, kk_ _ 0, kk_ _ 12, kk_ _ 10, kk_ _ 6, kk_ _ 24, kk_ _ 10,
    kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 24, kk_ _ 0, kk_ _ 10, kk_ _ 30, kk_ _ 6, kk_ _ 14, kk_ _ 150,
    kk_ _ 0, kk_ _ 20, kk_ _ 240, kk_ _ 18, kk_ _ 40, kk_ _ 0, kk_ _ 12, kk_ _ 4, kk_ _ 6, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 44, kk_ _ 204, kk_ _ 30, kk_ _ 52, kk_ _ 24, kk_ _ 12,
    kk_ _ 20, kk_ _ 18, kk_ _ 18, kk_ _ 26, kk_ _ 24, kk_ _ 0, kk_ _ 40, kk_ _ 258, kk_ _ 6,
    kk_ _ 34, kk_ _ 0, kk_ _ 0, kk_ _ 128, kk_ _ 6, kk_ _ 6, kk_ _ 80, kk_ _ 0, kk_ _ 0, kk_ _ 16,
    kk_ _ 114, kk_ _ 6, kk_ _ 10, kk_ _ 72, kk_ _ 0, kk_ _ 62, kk_ _ 66, kk_ _ 0, kk_ _ 82,
    kk_ _ 126, kk_ _ 12, kk_ _ 50, kk_ _ 90, kk_ _ 102, kk_ _ 44, kk_ _ 48, kk_ _ 0, kk_ _ 38,
    kk_ _ 42, kk_ _ 90, kk_ _ 32, kk_ _ 186, kk_ _ 72, kk_ _ 32, kk_ _ 66, kk_ _ 66, kk_ _ 20,
    kk_ _ 60, kk_ _ 42, kk_ _ 76, kk_ _ 168, kk_ _ 54, kk_ _ 50, kk_ _ 162, kk_ _ 60, kk_ _ 74,
    kk_ _ 0, kk_ _ 42, kk_ _ 68, kk_ _ 0, kk_ _ 48, kk_ _ 74, kk_ _ 150, kk_ _ 72, kk_ _ 10,
    kk_ _ 144, kk_ _ 150, kk_ _ 22, kk_ _ 18, kk_ _ 0, kk_ _ 28, kk_ _ 216, kk_ _ 90, kk_ _ 8,
    kk_ _ 36, kk_ _ 96, kk_ _ 116, kk_ _ 0, kk_ _ 0, kk_ _ 40, kk_ _ 42, kk_ _ 6, kk_ _ 10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C49001 : ∀ n : ℕ, 49001 ≤ n → n ≤ 49500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 192, kk_ _ 0, kk_ _ 14, kk_ _ 150, kk_ _ 0, kk_ _ 8, kk_ _ 24, kk_ _ 42, kk_ _ 14,
    kk_ _ 0, kk_ _ 12, kk_ _ 14, kk_ _ 6, kk_ _ 54, kk_ _ 40, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 30, kk_ _ 68, kk_ _ 0, kk_ _ 12, kk_ _ 10, kk_ _ 60, kk_ _ 18, kk_ _ 16, kk_ _ 66,
    kk_ _ 0, kk_ _ 22, kk_ _ 42, kk_ _ 6, kk_ _ 56, kk_ _ 36, kk_ _ 0, kk_ _ 38, kk_ _ 30, kk_ _ 6,
    kk_ _ 40, kk_ _ 42, kk_ _ 0, kk_ _ 26, kk_ _ 54, kk_ _ 30, kk_ _ 20, kk_ _ 48, kk_ _ 24,
    kk_ _ 14, kk_ _ 60, kk_ _ 18, kk_ _ 20, kk_ _ 0, kk_ _ 72, kk_ _ 50, kk_ _ 0, kk_ _ 222,
    kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 44, kk_ _ 84, kk_ _ 48, kk_ _ 8,
    kk_ _ 24, kk_ _ 66, kk_ _ 20, kk_ _ 0, kk_ _ 60, kk_ _ 26, kk_ _ 24, kk_ _ 24, kk_ _ 28,
    kk_ _ 42, kk_ _ 144, kk_ _ 16, kk_ _ 0, kk_ _ 42, kk_ _ 38, kk_ _ 6, kk_ _ 42, kk_ _ 10,
    kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 18, kk_ _ 0, kk_ _ 22, kk_ _ 12, kk_ _ 114, kk_ _ 8, kk_ _ 66,
    kk_ _ 12, kk_ _ 20, kk_ _ 0, kk_ _ 138, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 6, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 156, kk_ _ 8, kk_ _ 6, kk_ _ 42, kk_ _ 112, kk_ _ 0, kk_ _ 54,
    kk_ _ 26, kk_ _ 468, kk_ _ 30, kk_ _ 64, kk_ _ 42, kk_ _ 60, kk_ _ 38, kk_ _ 210, kk_ _ 36,
    kk_ _ 34, kk_ _ 144, kk_ _ 48, kk_ _ 28, kk_ _ 0, kk_ _ 78, kk_ _ 4, kk_ _ 48, kk_ _ 0,
    kk_ _ 70, kk_ _ 12, kk_ _ 66, kk_ _ 8, kk_ _ 60, kk_ _ 66, kk_ _ 22, kk_ _ 0, kk_ _ 0,
    kk_ _ 58, kk_ _ 84, kk_ _ 78, kk_ _ 10, kk_ _ 78, kk_ _ 120, kk_ _ 14, kk_ _ 72, kk_ _ 0,
    kk_ _ 92, kk_ _ 90, kk_ _ 126, kk_ _ 26, kk_ _ 0, kk_ _ 30, kk_ _ 58, kk_ _ 120, kk_ _ 18,
    kk_ _ 94, kk_ _ 12, kk_ _ 42, kk_ _ 16, kk_ _ 126, kk_ _ 66, kk_ _ 122, kk_ _ 0, kk_ _ 0,
    kk_ _ 4, kk_ _ 30, kk_ _ 0, kk_ _ 88, kk_ _ 66, kk_ _ 48, kk_ _ 16, kk_ _ 18, kk_ _ 12,
    kk_ _ 14, kk_ _ 78, kk_ _ 60, kk_ _ 52, kk_ _ 30, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 38,
    kk_ _ 150, kk_ _ 36, kk_ _ 14, kk_ _ 12, kk_ _ 12, kk_ _ 50, kk_ _ 78, kk_ _ 24, kk_ _ 20,
    kk_ _ 0, kk_ _ 0, kk_ _ 56, kk_ _ 66, kk_ _ 30, kk_ _ 8, kk_ _ 96, kk_ _ 12, kk_ _ 44, kk_ _ 0,
    kk_ _ 0, kk_ _ 4, kk_ _ 48, kk_ _ 0, kk_ _ 10, kk_ _ 12, kk_ _ 6, kk_ _ 8, kk_ _ 36, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 24, kk_ _ 26, kk_ _ 108, kk_ _ 108, kk_ _ 34, kk_ _ 36, kk_ _ 30,
    kk_ _ 32, kk_ _ 0, kk_ _ 24, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 72, kk_ _ 56,
    kk_ _ 60, kk_ _ 60, kk_ _ 56, kk_ _ 24, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 54, kk_ _ 52,
    kk_ _ 36, kk_ _ 60, kk_ _ 32, kk_ _ 30, kk_ _ 36, kk_ _ 34, kk_ _ 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C49501 : ∀ n : ℕ, 49501 ≤ n → n ≤ 50000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 132, kk_ _ 26, kk_ _ 24, kk_ _ 30, kk_ _ 28, kk_ _ 12, kk_ _ 36, kk_ _ 16,
    kk_ _ 150, kk_ _ 108, kk_ _ 92, kk_ _ 0, kk_ _ 108, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 4,
    kk_ _ 12, kk_ _ 0, kk_ _ 8, kk_ _ 18, kk_ _ 6, kk_ _ 14, kk_ _ 0, kk_ _ 0, kk_ _ 52, kk_ _ 6,
    kk_ _ 78, kk_ _ 76, kk_ _ 0, kk_ _ 102, kk_ _ 34, kk_ _ 102, kk_ _ 30, kk_ _ 70, kk_ _ 42,
    kk_ _ 24, kk_ _ 28, kk_ _ 210, kk_ _ 48, kk_ _ 22, kk_ _ 84, kk_ _ 48, kk_ _ 40, kk_ _ 108,
    kk_ _ 42, kk_ _ 34, kk_ _ 72, kk_ _ 0, kk_ _ 40, kk_ _ 138, kk_ _ 0, kk_ _ 8, kk_ _ 60,
    kk_ _ 60, kk_ _ 52, kk_ _ 0, kk_ _ 12, kk_ _ 80, kk_ _ 120, kk_ _ 18, kk_ _ 10, kk_ _ 102,
    kk_ _ 0, kk_ _ 82, kk_ _ 108, kk_ _ 0, kk_ _ 32, kk_ _ 90, kk_ _ 0, kk_ _ 28, kk_ _ 84,
    kk_ _ 18, kk_ _ 20, kk_ _ 90, kk_ _ 12, kk_ _ 14, kk_ _ 42, kk_ _ 24, kk_ _ 128, kk_ _ 162,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 68, kk_ _ 114, kk_ _ 6, kk_ _ 50, kk_ _ 132, kk_ _ 0,
    kk_ _ 14, kk_ _ 72, kk_ _ 24, kk_ _ 8, kk_ _ 132, kk_ _ 54, kk_ _ 32, kk_ _ 0, kk_ _ 102,
    kk_ _ 38, kk_ _ 36, kk_ _ 36, kk_ _ 40, kk_ _ 162, kk_ _ 0, kk_ _ 44, kk_ _ 156, kk_ _ 84,
    kk_ _ 8, kk_ _ 198, kk_ _ 60, kk_ _ 14, kk_ _ 0, kk_ _ 18, kk_ _ 92, kk_ _ 6, kk_ _ 54,
    kk_ _ 10, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 78, kk_ _ 0, kk_ _ 8, kk_ _ 192, kk_ _ 90, kk_ _ 28,
    kk_ _ 0, kk_ _ 48, kk_ _ 22, kk_ _ 24, kk_ _ 18, kk_ _ 20, kk_ _ 42, kk_ _ 30, kk_ _ 16,
    kk_ _ 36, kk_ _ 30, kk_ _ 22, kk_ _ 42, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 52,
    kk_ _ 126, kk_ _ 6, kk_ _ 10, kk_ _ 12, kk_ _ 0, kk_ _ 20, kk_ _ 18, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 30, kk_ _ 8, kk_ _ 6, kk_ _ 12, kk_ _ 10, kk_ _ 0, kk_ _ 18, kk_ _ 4, kk_ _ 42, kk_ _ 0,
    kk_ _ 10, kk_ _ 108, kk_ _ 6, kk_ _ 32, kk_ _ 30, kk_ _ 0, kk_ _ 98, kk_ _ 24, kk_ _ 42,
    kk_ _ 20, kk_ _ 0, kk_ _ 66, kk_ _ 14, kk_ _ 132, kk_ _ 30, kk_ _ 56, kk_ _ 12, kk_ _ 24,
    kk_ _ 58, kk_ _ 0, kk_ _ 66, kk_ _ 44, kk_ _ 0, kk_ _ 48, kk_ _ 10, kk_ _ 60, kk_ _ 42,
    kk_ _ 34, kk_ _ 102, kk_ _ 0, kk_ _ 50, kk_ _ 24, kk_ _ 96, kk_ _ 22, kk_ _ 90, kk_ _ 96,
    kk_ _ 14, kk_ _ 30, kk_ _ 18, kk_ _ 80, kk_ _ 156, kk_ _ 24, kk_ _ 26, kk_ _ 0, kk_ _ 0,
    kk_ _ 4, kk_ _ 168, kk_ _ 0, kk_ _ 8, kk_ _ 12, kk_ _ 6, kk_ _ 8, kk_ _ 0, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 54, kk_ _ 10, kk_ _ 72, kk_ _ 150, kk_ _ 100, kk_ _ 36, kk_ _ 0, kk_ _ 32,
    kk_ _ 90, kk_ _ 36, kk_ _ 26, kk_ _ 24, kk_ _ 30, kk_ _ 28, kk_ _ 96, kk_ _ 18, kk_ _ 56,
    kk_ _ 42, kk_ _ 42, kk_ _ 40, kk_ _ 48, kk_ _ 60, kk_ _ 32, kk_ _ 0, kk_ _ 0, kk_ _ 4,
    kk_ _ 54, kk_ _ 0]

end OMA.Sol_oeis_a047949_R2_H3_R1_H2_R1_H3

open OMA.Sol_oeis_a047949_R2_H3_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a047949_R2_H3_R1_H2_R1.H3 := by
  intro n h1 h2 x0 x1
  by_cases c40001 : n ≤ 40500
  · exact C40001 n (by omega) c40001 x0 x1
  by_cases c40501 : n ≤ 41000
  · exact C40501 n (by omega) c40501 x0 x1
  by_cases c41001 : n ≤ 41500
  · exact C41001 n (by omega) c41001 x0 x1
  by_cases c41501 : n ≤ 42000
  · exact C41501 n (by omega) c41501 x0 x1
  by_cases c42001 : n ≤ 42500
  · exact C42001 n (by omega) c42001 x0 x1
  by_cases c42501 : n ≤ 43000
  · exact C42501 n (by omega) c42501 x0 x1
  by_cases c43001 : n ≤ 43500
  · exact C43001 n (by omega) c43001 x0 x1
  by_cases c43501 : n ≤ 44000
  · exact C43501 n (by omega) c43501 x0 x1
  by_cases c44001 : n ≤ 44500
  · exact C44001 n (by omega) c44001 x0 x1
  by_cases c44501 : n ≤ 45000
  · exact C44501 n (by omega) c44501 x0 x1
  by_cases c45001 : n ≤ 45500
  · exact C45001 n (by omega) c45001 x0 x1
  by_cases c45501 : n ≤ 46000
  · exact C45501 n (by omega) c45501 x0 x1
  by_cases c46001 : n ≤ 46500
  · exact C46001 n (by omega) c46001 x0 x1
  by_cases c46501 : n ≤ 47000
  · exact C46501 n (by omega) c46501 x0 x1
  by_cases c47001 : n ≤ 47500
  · exact C47001 n (by omega) c47001 x0 x1
  by_cases c47501 : n ≤ 48000
  · exact C47501 n (by omega) c47501 x0 x1
  by_cases c48001 : n ≤ 48500
  · exact C48001 n (by omega) c48001 x0 x1
  by_cases c48501 : n ≤ 49000
  · exact C48501 n (by omega) c48501 x0 x1
  by_cases c49001 : n ≤ 49500
  · exact C49001 n (by omega) c49001 x0 x1
  exact C49501 n (by omega) h2 x0 x1
