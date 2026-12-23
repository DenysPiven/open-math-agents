import OMAReductions.R_oeis_a047949_R2_H3_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a047949_R2_H3_R1_H2_R1_H1

theorem kk_ (n m : ℕ) (h : m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by refine ⟨by norm_num, by norm_num, by norm_num⟩) :
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := ⟨m, h⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C20151 : ∀ n : ℕ, 20151 ≤ n → n ≤ 20650 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 22, kk_ _ 24, kk_ _ 6, kk_ _ 44, kk_ _ 42, kk_ _ 0, kk_ _ 14, kk_ _ 18, kk_ _ 6,
    kk_ _ 8, kk_ _ 48, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 90, kk_ _ 20, kk_ _ 0, kk_ _ 84, kk_ _ 14,
    kk_ _ 12, kk_ _ 42, kk_ _ 76, kk_ _ 66, kk_ _ 36, kk_ _ 50, kk_ _ 0, kk_ _ 30, kk_ _ 28,
    kk_ _ 24, kk_ _ 60, kk_ _ 38, kk_ _ 36, kk_ _ 54, kk_ _ 16, kk_ _ 0, kk_ _ 48, kk_ _ 46,
    kk_ _ 6, kk_ _ 114, kk_ _ 68, kk_ _ 0, kk_ _ 0, kk_ _ 34, kk_ _ 60, kk_ _ 150, kk_ _ 8,
    kk_ _ 114, kk_ _ 96, kk_ _ 14, kk_ _ 0, kk_ _ 18, kk_ _ 34, kk_ _ 6, kk_ _ 84, kk_ _ 10,
    kk_ _ 0, kk_ _ 90, kk_ _ 4, kk_ _ 66, kk_ _ 0, kk_ _ 52, kk_ _ 24, kk_ _ 114, kk_ _ 46,
    kk_ _ 18, kk_ _ 108, kk_ _ 14, kk_ _ 84, kk_ _ 0, kk_ _ 58, kk_ _ 42, kk_ _ 60, kk_ _ 46,
    kk_ _ 0, kk_ _ 210, kk_ _ 32, kk_ _ 54, kk_ _ 18, kk_ _ 20, kk_ _ 48, kk_ _ 42, kk_ _ 44,
    kk_ _ 18, kk_ _ 30, kk_ _ 22, kk_ _ 72, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 60, kk_ _ 62, kk_ _ 0,
    kk_ _ 12, kk_ _ 4, kk_ _ 138, kk_ _ 0, kk_ _ 10, kk_ _ 12, kk_ _ 0, kk_ _ 8, kk_ _ 18, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 8, kk_ _ 6, kk_ _ 24, kk_ _ 26, kk_ _ 0, kk_ _ 18, kk_ _ 16,
    kk_ _ 18, kk_ _ 30, kk_ _ 10, kk_ _ 12, kk_ _ 24, kk_ _ 26, kk_ _ 54, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 36, kk_ _ 44, kk_ _ 0, kk_ _ 42, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 66, kk_ _ 16, kk_ _ 24, kk_ _ 12, kk_ _ 10, kk_ _ 54, kk_ _ 18, kk_ _ 16, kk_ _ 198,
    kk_ _ 0, kk_ _ 44, kk_ _ 42, kk_ _ 6, kk_ _ 40, kk_ _ 0, kk_ _ 0, kk_ _ 34, kk_ _ 36, kk_ _ 60,
    kk_ _ 58, kk_ _ 54, kk_ _ 24, kk_ _ 26, kk_ _ 18, kk_ _ 18, kk_ _ 20, kk_ _ 216, kk_ _ 126,
    kk_ _ 38, kk_ _ 72, kk_ _ 120, kk_ _ 32, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 78,
    kk_ _ 46, kk_ _ 192, kk_ _ 60, kk_ _ 14, kk_ _ 12, kk_ _ 54, kk_ _ 22, kk_ _ 252, kk_ _ 60,
    kk_ _ 28, kk_ _ 0, kk_ _ 0, kk_ _ 32, kk_ _ 30, kk_ _ 6, kk_ _ 34, kk_ _ 108, kk_ _ 0,
    kk_ _ 40, kk_ _ 18, kk_ _ 6, kk_ _ 20, kk_ _ 132, kk_ _ 0, kk_ _ 14, kk_ _ 126, kk_ _ 60,
    kk_ _ 8, kk_ _ 0, kk_ _ 66, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 10, kk_ _ 72, kk_ _ 6, kk_ _ 52,
    kk_ _ 78, kk_ _ 0, kk_ _ 154, kk_ _ 60, kk_ _ 138, kk_ _ 22, kk_ _ 66, kk_ _ 24, kk_ _ 34,
    kk_ _ 102, kk_ _ 18, kk_ _ 176, kk_ _ 42, kk_ _ 24, kk_ _ 38, kk_ _ 48, kk_ _ 0, kk_ _ 32,
    kk_ _ 120, kk_ _ 0, kk_ _ 38, kk_ _ 60, kk_ _ 6, kk_ _ 56, kk_ _ 198, kk_ _ 0, kk_ _ 14,
    kk_ _ 66, kk_ _ 24, kk_ _ 8, kk_ _ 72, kk_ _ 234, kk_ _ 14, kk_ _ 0, kk_ _ 78, kk_ _ 32,
    kk_ _ 6, kk_ _ 72, kk_ _ 26, kk_ _ 0, kk_ _ 0, kk_ _ 50, kk_ _ 18, kk_ _ 84, kk_ _ 98]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C20651 : ∀ n : ℕ, 20651 ≤ n → n ≤ 21150 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 12, kk_ _ 54, kk_ _ 62, kk_ _ 114, kk_ _ 48, kk_ _ 20, kk_ _ 0, kk_ _ 54, kk_ _ 26,
    kk_ _ 120, kk_ _ 60, kk_ _ 34, kk_ _ 132, kk_ _ 66, kk_ _ 38, kk_ _ 0, kk_ _ 90, kk_ _ 22,
    kk_ _ 6, kk_ _ 168, kk_ _ 28, kk_ _ 0, kk_ _ 54, kk_ _ 34, kk_ _ 18, kk_ _ 108, kk_ _ 40,
    kk_ _ 12, kk_ _ 0, kk_ _ 98, kk_ _ 48, kk_ _ 6, kk_ _ 34, kk_ _ 0, kk_ _ 0, kk_ _ 28, kk_ _ 30,
    kk_ _ 6, kk_ _ 20, kk_ _ 252, kk_ _ 0, kk_ _ 14, kk_ _ 18, kk_ _ 6, kk_ _ 8, kk_ _ 48, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 144, kk_ _ 14, kk_ _ 0, kk_ _ 12, kk_ _ 10,
    kk_ _ 6, kk_ _ 216, kk_ _ 20, kk_ _ 0, kk_ _ 0, kk_ _ 32, kk_ _ 30, kk_ _ 30, kk_ _ 8,
    kk_ _ 24, kk_ _ 144, kk_ _ 70, kk_ _ 0, kk_ _ 18, kk_ _ 86, kk_ _ 78, kk_ _ 90, kk_ _ 10,
    kk_ _ 48, kk_ _ 54, kk_ _ 52, kk_ _ 0, kk_ _ 0, kk_ _ 38, kk_ _ 60, kk_ _ 42, kk_ _ 70,
    kk_ _ 30, kk_ _ 78, kk_ _ 34, kk_ _ 54, kk_ _ 120, kk_ _ 20, kk_ _ 42, kk_ _ 24, kk_ _ 62,
    kk_ _ 66, kk_ _ 90, kk_ _ 32, kk_ _ 36, kk_ _ 102, kk_ _ 40, kk_ _ 0, kk_ _ 78, kk_ _ 4,
    kk_ _ 48, kk_ _ 0, kk_ _ 70, kk_ _ 12, kk_ _ 120, kk_ _ 8, kk_ _ 96, kk_ _ 60, kk_ _ 112,
    kk_ _ 0, kk_ _ 126, kk_ _ 20, kk_ _ 0, kk_ _ 132, kk_ _ 4, kk_ _ 12, kk_ _ 0, kk_ _ 10,
    kk_ _ 12, kk_ _ 6, kk_ _ 8, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 96, kk_ _ 154, kk_ _ 12,
    kk_ _ 102, kk_ _ 16, kk_ _ 66, kk_ _ 30, kk_ _ 20, kk_ _ 0, kk_ _ 24, kk_ _ 4, kk_ _ 54,
    kk_ _ 0, kk_ _ 28, kk_ _ 30, kk_ _ 48, kk_ _ 64, kk_ _ 0, kk_ _ 42, kk_ _ 4, kk_ _ 66, kk_ _ 0,
    kk_ _ 10, kk_ _ 12, kk_ _ 6, kk_ _ 8, kk_ _ 54, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 18, kk_ _ 46,
    kk_ _ 48, kk_ _ 12, kk_ _ 10, kk_ _ 36, kk_ _ 90, kk_ _ 32, kk_ _ 0, kk_ _ 0, kk_ _ 26,
    kk_ _ 24, kk_ _ 30, kk_ _ 10, kk_ _ 30, kk_ _ 36, kk_ _ 14, kk_ _ 18, kk_ _ 0, kk_ _ 20,
    kk_ _ 84, kk_ _ 6, kk_ _ 8, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 6, kk_ _ 4, kk_ _ 150, kk_ _ 0, kk_ _ 74, kk_ _ 24, kk_ _ 24, kk_ _ 20, kk_ _ 18,
    kk_ _ 24, kk_ _ 14, kk_ _ 144, kk_ _ 18, kk_ _ 38, kk_ _ 36, kk_ _ 108, kk_ _ 44, kk_ _ 0,
    kk_ _ 0, kk_ _ 4, kk_ _ 42, kk_ _ 0, kk_ _ 38, kk_ _ 108, kk_ _ 90, kk_ _ 14, kk_ _ 66,
    kk_ _ 60, kk_ _ 20, kk_ _ 24, kk_ _ 54, kk_ _ 20, kk_ _ 0, kk_ _ 30, kk_ _ 70, kk_ _ 6,
    kk_ _ 66, kk_ _ 40, kk_ _ 0, kk_ _ 36, kk_ _ 16, kk_ _ 0, kk_ _ 48, kk_ _ 10, kk_ _ 210,
    kk_ _ 48, kk_ _ 94, kk_ _ 30, kk_ _ 0, kk_ _ 16, kk_ _ 18, kk_ _ 60, kk_ _ 28, kk_ _ 192,
    kk_ _ 114, kk_ _ 14, kk_ _ 240, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 24, kk_ _ 40, kk_ _ 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C21151 : ∀ n : ℕ, 21151 ≤ n → n ≤ 21650 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 12, kk_ _ 4, kk_ _ 66, kk_ _ 0, kk_ _ 10, kk_ _ 18, kk_ _ 0, kk_ _ 22, kk_ _ 24,
    kk_ _ 0, kk_ _ 8, kk_ _ 150, kk_ _ 12, kk_ _ 14, kk_ _ 0, kk_ _ 12, kk_ _ 4, kk_ _ 6, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 16, kk_ _ 180, kk_ _ 12, kk_ _ 10, kk_ _ 24, kk_ _ 42,
    kk_ _ 14, kk_ _ 18, kk_ _ 0, kk_ _ 34, kk_ _ 108, kk_ _ 30, kk_ _ 8, kk_ _ 0, kk_ _ 54,
    kk_ _ 158, kk_ _ 0, kk_ _ 18, kk_ _ 38, kk_ _ 84, kk_ _ 42, kk_ _ 10, kk_ _ 138, kk_ _ 72,
    kk_ _ 74, kk_ _ 24, kk_ _ 0, kk_ _ 28, kk_ _ 72, kk_ _ 60, kk_ _ 28, kk_ _ 66, kk_ _ 120,
    kk_ _ 118, kk_ _ 84, kk_ _ 18, kk_ _ 46, kk_ _ 0, kk_ _ 108, kk_ _ 4, kk_ _ 48, kk_ _ 0,
    kk_ _ 68, kk_ _ 60, kk_ _ 0, kk_ _ 38, kk_ _ 60, kk_ _ 102, kk_ _ 22, kk_ _ 24, kk_ _ 18,
    kk_ _ 20, kk_ _ 78, kk_ _ 18, kk_ _ 20, kk_ _ 36, kk_ _ 186, kk_ _ 32, kk_ _ 90, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 156, kk_ _ 14, kk_ _ 12, kk_ _ 48, kk_ _ 14,
    kk_ _ 12, kk_ _ 54, kk_ _ 62, kk_ _ 0, kk_ _ 150, kk_ _ 32, kk_ _ 0, kk_ _ 30, kk_ _ 28,
    kk_ _ 30, kk_ _ 36, kk_ _ 34, kk_ _ 18, kk_ _ 168, kk_ _ 16, kk_ _ 18, kk_ _ 120, kk_ _ 22,
    kk_ _ 30, kk_ _ 60, kk_ _ 58, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 12,
    kk_ _ 0, kk_ _ 14, kk_ _ 12, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 84, kk_ _ 14, kk_ _ 0, kk_ _ 90,
    kk_ _ 70, kk_ _ 6, kk_ _ 18, kk_ _ 16, kk_ _ 0, kk_ _ 102, kk_ _ 44, kk_ _ 42, kk_ _ 150,
    kk_ _ 38, kk_ _ 90, kk_ _ 0, kk_ _ 52, kk_ _ 30, kk_ _ 42, kk_ _ 40, kk_ _ 24, kk_ _ 48,
    kk_ _ 40, kk_ _ 42, kk_ _ 72, kk_ _ 34, kk_ _ 36, kk_ _ 24, kk_ _ 40, kk_ _ 42, kk_ _ 30,
    kk_ _ 58, kk_ _ 0, kk_ _ 90, kk_ _ 52, kk_ _ 90, kk_ _ 42, kk_ _ 10, kk_ _ 12, kk_ _ 0,
    kk_ _ 16, kk_ _ 18, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 12, kk_ _ 14, kk_ _ 90, kk_ _ 12, kk_ _ 10, kk_ _ 48, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 0, kk_ _ 4, kk_ _ 36, kk_ _ 0, kk_ _ 28, kk_ _ 30, kk_ _ 42, kk_ _ 20, kk_ _ 18,
    kk_ _ 18, kk_ _ 14, kk_ _ 24, kk_ _ 30, kk_ _ 20, kk_ _ 48, kk_ _ 24, kk_ _ 32, kk_ _ 0,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 36, kk_ _ 10, kk_ _ 0, kk_ _ 42, kk_ _ 4, kk_ _ 12, kk_ _ 0,
    kk_ _ 10, kk_ _ 18, kk_ _ 6, kk_ _ 16, kk_ _ 0, kk_ _ 0, kk_ _ 22, kk_ _ 6, kk_ _ 6, kk_ _ 20,
    kk_ _ 0, kk_ _ 0, kk_ _ 14, kk_ _ 6, kk_ _ 6, kk_ _ 8, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 30, kk_ _ 52, kk_ _ 24, kk_ _ 24, kk_ _ 110, kk_ _ 18, kk_ _ 18, kk_ _ 16, kk_ _ 48,
    kk_ _ 24, kk_ _ 22, kk_ _ 42, kk_ _ 30, kk_ _ 28, kk_ _ 0, kk_ _ 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C21651 : ∀ n : ℕ, 21651 ≤ n → n ≤ 22150 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 50, kk_ _ 84, kk_ _ 6, kk_ _ 44, kk_ _ 42, kk_ _ 0, kk_ _ 50, kk_ _ 18, kk_ _ 6,
    kk_ _ 58, kk_ _ 102, kk_ _ 0, kk_ _ 26, kk_ _ 60, kk_ _ 78, kk_ _ 20, kk_ _ 0, kk_ _ 72,
    kk_ _ 14, kk_ _ 78, kk_ _ 168, kk_ _ 20, kk_ _ 78, kk_ _ 120, kk_ _ 38, kk_ _ 0, kk_ _ 54,
    kk_ _ 22, kk_ _ 6, kk_ _ 48, kk_ _ 28, kk_ _ 0, kk_ _ 42, kk_ _ 34, kk_ _ 18, kk_ _ 120,
    kk_ _ 50, kk_ _ 12, kk_ _ 0, kk_ _ 28, kk_ _ 120, kk_ _ 6, kk_ _ 22, kk_ _ 0, kk_ _ 0,
    kk_ _ 58, kk_ _ 30, kk_ _ 6, kk_ _ 10, kk_ _ 102, kk_ _ 0, kk_ _ 14, kk_ _ 18, kk_ _ 0,
    kk_ _ 8, kk_ _ 60, kk_ _ 24, kk_ _ 8, kk_ _ 0, kk_ _ 18, kk_ _ 32, kk_ _ 0, kk_ _ 24, kk_ _ 10,
    kk_ _ 42, kk_ _ 180, kk_ _ 16, kk_ _ 18, kk_ _ 0, kk_ _ 32, kk_ _ 90, kk_ _ 6, kk_ _ 8,
    kk_ _ 24, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 54, kk_ _ 34, kk_ _ 42, kk_ _ 60, kk_ _ 26,
    kk_ _ 48, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 36, kk_ _ 26, kk_ _ 24, kk_ _ 12, kk_ _ 10,
    kk_ _ 30, kk_ _ 36, kk_ _ 34, kk_ _ 0, kk_ _ 0, kk_ _ 86, kk_ _ 6, kk_ _ 90, kk_ _ 10, kk_ _ 0,
    kk_ _ 240, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 168, kk_ _ 0,
    kk_ _ 56, kk_ _ 36, kk_ _ 60, kk_ _ 58, kk_ _ 0, kk_ _ 144, kk_ _ 26, kk_ _ 6, kk_ _ 48,
    kk_ _ 20, kk_ _ 0, kk_ _ 96, kk_ _ 46, kk_ _ 78, kk_ _ 42, kk_ _ 40, kk_ _ 24, kk_ _ 36,
    kk_ _ 28, kk_ _ 0, kk_ _ 114, kk_ _ 22, kk_ _ 96, kk_ _ 78, kk_ _ 40, kk_ _ 150, kk_ _ 66,
    kk_ _ 16, kk_ _ 0, kk_ _ 60, kk_ _ 4, kk_ _ 42, kk_ _ 0, kk_ _ 58, kk_ _ 90, kk_ _ 0, kk_ _ 16,
    kk_ _ 66, kk_ _ 12, kk_ _ 40, kk_ _ 24, kk_ _ 84, kk_ _ 20, kk_ _ 78, kk_ _ 0, kk_ _ 34,
    kk_ _ 72, kk_ _ 24, kk_ _ 8, kk_ _ 42, kk_ _ 30, kk_ _ 38, kk_ _ 0, kk_ _ 18, kk_ _ 70,
    kk_ _ 54, kk_ _ 42, kk_ _ 10, kk_ _ 78, kk_ _ 0, kk_ _ 100, kk_ _ 18, kk_ _ 0, kk_ _ 38,
    kk_ _ 72, kk_ _ 0, kk_ _ 8, kk_ _ 30, kk_ _ 18, kk_ _ 20, kk_ _ 0, kk_ _ 12, kk_ _ 14,
    kk_ _ 90, kk_ _ 18, kk_ _ 86, kk_ _ 12, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 0,
    kk_ _ 0, kk_ _ 10, kk_ _ 30, kk_ _ 6, kk_ _ 16, kk_ _ 18, kk_ _ 0, kk_ _ 14, kk_ _ 18, kk_ _ 6,
    kk_ _ 8, kk_ _ 30, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 42, kk_ _ 8, kk_ _ 0, kk_ _ 36, kk_ _ 14,
    kk_ _ 0, kk_ _ 30, kk_ _ 10, kk_ _ 6, kk_ _ 24, kk_ _ 22, kk_ _ 0, kk_ _ 0, kk_ _ 16, kk_ _ 60,
    kk_ _ 48, kk_ _ 8, kk_ _ 30, kk_ _ 42, kk_ _ 16, kk_ _ 0, kk_ _ 0, kk_ _ 20, kk_ _ 42, kk_ _ 6,
    kk_ _ 10, kk_ _ 12, kk_ _ 0, kk_ _ 32, kk_ _ 150, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 12,
    kk_ _ 110, kk_ _ 108, kk_ _ 12, kk_ _ 10, kk_ _ 12, kk_ _ 0, kk_ _ 40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C22151 : ∀ n : ℕ, 22151 ≤ n → n ≤ 22650 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 42, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 28, kk_ _ 30, kk_ _ 6, kk_ _ 104,
    kk_ _ 60, kk_ _ 0, kk_ _ 16, kk_ _ 18, kk_ _ 114, kk_ _ 50, kk_ _ 48, kk_ _ 90, kk_ _ 62,
    kk_ _ 96, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 84, kk_ _ 50, kk_ _ 108, kk_ _ 72, kk_ _ 44,
    kk_ _ 72, kk_ _ 84, kk_ _ 20, kk_ _ 18, kk_ _ 60, kk_ _ 44, kk_ _ 60, kk_ _ 60, kk_ _ 50,
    kk_ _ 144, kk_ _ 54, kk_ _ 56, kk_ _ 0, kk_ _ 42, kk_ _ 40, kk_ _ 42, kk_ _ 66, kk_ _ 68,
    kk_ _ 108, kk_ _ 204, kk_ _ 98, kk_ _ 0, kk_ _ 120, kk_ _ 22, kk_ _ 6, kk_ _ 126, kk_ _ 86,
    kk_ _ 0, kk_ _ 108, kk_ _ 16, kk_ _ 6, kk_ _ 114, kk_ _ 10, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 18, kk_ _ 0, kk_ _ 10, kk_ _ 12, kk_ _ 6,
    kk_ _ 8, kk_ _ 42, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 138, kk_ _ 32, kk_ _ 30, kk_ _ 126,
    kk_ _ 26, kk_ _ 48, kk_ _ 48, kk_ _ 20, kk_ _ 18, kk_ _ 54, kk_ _ 38, kk_ _ 60, kk_ _ 210,
    kk_ _ 32, kk_ _ 30, kk_ _ 192, kk_ _ 50, kk_ _ 0, kk_ _ 156, kk_ _ 44, kk_ _ 0, kk_ _ 180,
    kk_ _ 80, kk_ _ 12, kk_ _ 84, kk_ _ 10, kk_ _ 252, kk_ _ 84, kk_ _ 16, kk_ _ 0, kk_ _ 0,
    kk_ _ 98, kk_ _ 24, kk_ _ 6, kk_ _ 70, kk_ _ 12, kk_ _ 0, kk_ _ 14, kk_ _ 126, kk_ _ 96,
    kk_ _ 8, kk_ _ 0, kk_ _ 90, kk_ _ 14, kk_ _ 0, kk_ _ 240, kk_ _ 32, kk_ _ 6, kk_ _ 36,
    kk_ _ 26, kk_ _ 0, kk_ _ 30, kk_ _ 70, kk_ _ 18, kk_ _ 36, kk_ _ 22, kk_ _ 12, kk_ _ 120,
    kk_ _ 16, kk_ _ 84, kk_ _ 138, kk_ _ 22, kk_ _ 0, kk_ _ 66, kk_ _ 4, kk_ _ 30, kk_ _ 0,
    kk_ _ 10, kk_ _ 36, kk_ _ 0, kk_ _ 52, kk_ _ 18, kk_ _ 0, kk_ _ 14, kk_ _ 24, kk_ _ 90,
    kk_ _ 8, kk_ _ 156, kk_ _ 18, kk_ _ 14, kk_ _ 0, kk_ _ 30, kk_ _ 76, kk_ _ 6, kk_ _ 24,
    kk_ _ 32, kk_ _ 0, kk_ _ 0, kk_ _ 16, kk_ _ 54, kk_ _ 42, kk_ _ 10, kk_ _ 126, kk_ _ 48,
    kk_ _ 14, kk_ _ 192, kk_ _ 0, kk_ _ 70, kk_ _ 36, kk_ _ 24, kk_ _ 40, kk_ _ 0, kk_ _ 30,
    kk_ _ 34, kk_ _ 120, kk_ _ 150, kk_ _ 10, kk_ _ 90, kk_ _ 24, kk_ _ 16, kk_ _ 162, kk_ _ 0,
    kk_ _ 80, kk_ _ 102, kk_ _ 6, kk_ _ 28, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 66, kk_ _ 0, kk_ _ 20,
    kk_ _ 84, kk_ _ 12, kk_ _ 14, kk_ _ 78, kk_ _ 12, kk_ _ 80, kk_ _ 54, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 0, kk_ _ 44, kk_ _ 36, kk_ _ 138, kk_ _ 32, kk_ _ 114, kk_ _ 36, kk_ _ 56,
    kk_ _ 48, kk_ _ 48, kk_ _ 20, kk_ _ 24, kk_ _ 24, kk_ _ 98, kk_ _ 90, kk_ _ 36, kk_ _ 32,
    kk_ _ 36, kk_ _ 42, kk_ _ 40, kk_ _ 0, kk_ _ 84, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 56, kk_ _ 12,
    kk_ _ 180, kk_ _ 8, kk_ _ 12, kk_ _ 66, kk_ _ 16, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6,
    kk_ _ 4, kk_ _ 30]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C22651 : ∀ n : ℕ, 22651 ≤ n → n ≤ 23150 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 0, kk_ _ 16, kk_ _ 36, kk_ _ 84, kk_ _ 20, kk_ _ 18, kk_ _ 114, kk_ _ 14, kk_ _ 24,
    kk_ _ 0, kk_ _ 20, kk_ _ 36, kk_ _ 24, kk_ _ 40, kk_ _ 0, kk_ _ 60, kk_ _ 14, kk_ _ 6,
    kk_ _ 120, kk_ _ 10, kk_ _ 0, kk_ _ 24, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 50, kk_ _ 6, kk_ _ 36,
    kk_ _ 10, kk_ _ 0, kk_ _ 72, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 54, kk_ _ 16,
    kk_ _ 0, kk_ _ 12, kk_ _ 10, kk_ _ 6, kk_ _ 186, kk_ _ 40, kk_ _ 0, kk_ _ 0, kk_ _ 26, kk_ _ 6,
    kk_ _ 30, kk_ _ 28, kk_ _ 0, kk_ _ 54, kk_ _ 14, kk_ _ 30, kk_ _ 18, kk_ _ 22, kk_ _ 24,
    kk_ _ 96, kk_ _ 16, kk_ _ 0, kk_ _ 150, kk_ _ 4, kk_ _ 36, kk_ _ 0, kk_ _ 28, kk_ _ 30,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 72, kk_ _ 70, kk_ _ 24, kk_ _ 12, kk_ _ 10, kk_ _ 12,
    kk_ _ 60, kk_ _ 104, kk_ _ 54, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 240, kk_ _ 38, kk_ _ 0,
    kk_ _ 42, kk_ _ 38, kk_ _ 36, kk_ _ 186, kk_ _ 44, kk_ _ 42, kk_ _ 90, kk_ _ 26, kk_ _ 18,
    kk_ _ 216, kk_ _ 22, kk_ _ 30, kk_ _ 174, kk_ _ 62, kk_ _ 30, kk_ _ 72, kk_ _ 110, kk_ _ 0,
    kk_ _ 138, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 80, kk_ _ 6, kk_ _ 126, kk_ _ 8, kk_ _ 0, kk_ _ 90,
    kk_ _ 68, kk_ _ 0, kk_ _ 138, kk_ _ 20, kk_ _ 24, kk_ _ 78, kk_ _ 34, kk_ _ 12, kk_ _ 30,
    kk_ _ 110, kk_ _ 42, kk_ _ 114, kk_ _ 22, kk_ _ 0, kk_ _ 126, kk_ _ 88, kk_ _ 0, kk_ _ 102,
    kk_ _ 10, kk_ _ 60, kk_ _ 138, kk_ _ 46, kk_ _ 18, kk_ _ 0, kk_ _ 70, kk_ _ 18, kk_ _ 66,
    kk_ _ 8, kk_ _ 30, kk_ _ 126, kk_ _ 28, kk_ _ 0, kk_ _ 78, kk_ _ 20, kk_ _ 0, kk_ _ 84,
    kk_ _ 26, kk_ _ 12, kk_ _ 90, kk_ _ 10, kk_ _ 18, kk_ _ 36, kk_ _ 52, kk_ _ 0, kk_ _ 0,
    kk_ _ 28, kk_ _ 6, kk_ _ 48, kk_ _ 50, kk_ _ 0, kk_ _ 54, kk_ _ 16, kk_ _ 42, kk_ _ 60,
    kk_ _ 10, kk_ _ 42, kk_ _ 24, kk_ _ 28, kk_ _ 30, kk_ _ 0, kk_ _ 22, kk_ _ 24, kk_ _ 432,
    kk_ _ 28, kk_ _ 0, kk_ _ 12, kk_ _ 4, kk_ _ 48, kk_ _ 0, kk_ _ 40, kk_ _ 12, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 10, kk_ _ 6, kk_ _ 6, kk_ _ 16, kk_ _ 0,
    kk_ _ 0, kk_ _ 14, kk_ _ 18, kk_ _ 6, kk_ _ 8, kk_ _ 12, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 12, kk_ _ 0, kk_ _ 14, kk_ _ 12, kk_ _ 66, kk_ _ 8,
    kk_ _ 0, kk_ _ 90, kk_ _ 14, kk_ _ 0, kk_ _ 78, kk_ _ 52, kk_ _ 6, kk_ _ 36, kk_ _ 34, kk_ _ 0,
    kk_ _ 30, kk_ _ 40, kk_ _ 84, kk_ _ 36, kk_ _ 22, kk_ _ 48, kk_ _ 54, kk_ _ 16, kk_ _ 0,
    kk_ _ 48, kk_ _ 22, kk_ _ 36, kk_ _ 72, kk_ _ 40, kk_ _ 30, kk_ _ 0, kk_ _ 34, kk_ _ 54,
    kk_ _ 6, kk_ _ 58, kk_ _ 60, kk_ _ 0, kk_ _ 14, kk_ _ 144, kk_ _ 18]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C23151 : ∀ n : ℕ, 23151 ≤ n → n ≤ 23650 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 8, kk_ _ 36, kk_ _ 12, kk_ _ 40, kk_ _ 0, kk_ _ 90, kk_ _ 4, kk_ _ 126, kk_ _ 0,
    kk_ _ 82, kk_ _ 108, kk_ _ 0, kk_ _ 76, kk_ _ 114, kk_ _ 48, kk_ _ 8, kk_ _ 96, kk_ _ 12,
    kk_ _ 14, kk_ _ 0, kk_ _ 18, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 4,
    kk_ _ 90, kk_ _ 0, kk_ _ 68, kk_ _ 114, kk_ _ 12, kk_ _ 74, kk_ _ 60, kk_ _ 48, kk_ _ 56,
    kk_ _ 66, kk_ _ 0, kk_ _ 40, kk_ _ 168, kk_ _ 36, kk_ _ 34, kk_ _ 120, kk_ _ 12, kk_ _ 38,
    kk_ _ 54, kk_ _ 48, kk_ _ 44, kk_ _ 48, kk_ _ 0, kk_ _ 26, kk_ _ 66, kk_ _ 54, kk_ _ 32,
    kk_ _ 60, kk_ _ 210, kk_ _ 14, kk_ _ 66, kk_ _ 0, kk_ _ 20, kk_ _ 84, kk_ _ 222, kk_ _ 50,
    kk_ _ 0, kk_ _ 12, kk_ _ 14, kk_ _ 6, kk_ _ 84, kk_ _ 38, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 72, kk_ _ 10, kk_ _ 24, kk_ _ 234, kk_ _ 14, kk_ _ 12, kk_ _ 0, kk_ _ 20, kk_ _ 18,
    kk_ _ 114, kk_ _ 8, kk_ _ 0, kk_ _ 150, kk_ _ 14, kk_ _ 0, kk_ _ 102, kk_ _ 38, kk_ _ 0,
    kk_ _ 138, kk_ _ 110, kk_ _ 0, kk_ _ 30, kk_ _ 74, kk_ _ 12, kk_ _ 150, kk_ _ 22, kk_ _ 18,
    kk_ _ 144, kk_ _ 16, kk_ _ 0, kk_ _ 150, kk_ _ 70, kk_ _ 6, kk_ _ 192, kk_ _ 164, kk_ _ 0,
    kk_ _ 0, kk_ _ 164, kk_ _ 42, kk_ _ 180, kk_ _ 52, kk_ _ 180, kk_ _ 90, kk_ _ 14, kk_ _ 30,
    kk_ _ 120, kk_ _ 140, kk_ _ 24, kk_ _ 102, kk_ _ 76, kk_ _ 0, kk_ _ 30, kk_ _ 70, kk_ _ 126,
    kk_ _ 156, kk_ _ 38, kk_ _ 120, kk_ _ 144, kk_ _ 16, kk_ _ 0, kk_ _ 210, kk_ _ 52, kk_ _ 24,
    kk_ _ 114, kk_ _ 70, kk_ _ 30, kk_ _ 0, kk_ _ 64, kk_ _ 96, kk_ _ 126, kk_ _ 8, kk_ _ 108,
    kk_ _ 150, kk_ _ 14, kk_ _ 0, kk_ _ 180, kk_ _ 80, kk_ _ 6, kk_ _ 84, kk_ _ 40, kk_ _ 0,
    kk_ _ 168, kk_ _ 46, kk_ _ 66, kk_ _ 96, kk_ _ 70, kk_ _ 132, kk_ _ 0, kk_ _ 106, kk_ _ 60,
    kk_ _ 210, kk_ _ 50, kk_ _ 66, kk_ _ 12, kk_ _ 70, kk_ _ 42, kk_ _ 18, kk_ _ 46, kk_ _ 36,
    kk_ _ 0, kk_ _ 40, kk_ _ 102, kk_ _ 6, kk_ _ 32, kk_ _ 60, kk_ _ 0, kk_ _ 38, kk_ _ 54,
    kk_ _ 42, kk_ _ 20, kk_ _ 150, kk_ _ 150, kk_ _ 14, kk_ _ 78, kk_ _ 30, kk_ _ 20, kk_ _ 0,
    kk_ _ 24, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 68, kk_ _ 6, kk_ _ 36, kk_ _ 10, kk_ _ 0, kk_ _ 12,
    kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 12, kk_ _ 10,
    kk_ _ 36, kk_ _ 18, kk_ _ 16, kk_ _ 30, kk_ _ 0, kk_ _ 16, kk_ _ 18, kk_ _ 6, kk_ _ 40,
    kk_ _ 42, kk_ _ 0, kk_ _ 14, kk_ _ 30, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 24, kk_ _ 26, kk_ _ 0,
    kk_ _ 12, kk_ _ 10, kk_ _ 12, kk_ _ 54, kk_ _ 10, kk_ _ 12, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 36, kk_ _ 34, kk_ _ 30, kk_ _ 48, kk_ _ 20, kk_ _ 18, kk_ _ 24,
    kk_ _ 20]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C23651 : ∀ n : ℕ, 23651 ≤ n → n ≤ 24150 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 18, kk_ _ 24, kk_ _ 22, kk_ _ 30, kk_ _ 30, kk_ _ 28, kk_ _ 0, kk_ _ 102, kk_ _ 4,
    kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 12, kk_ _ 0, kk_ _ 8, kk_ _ 72, kk_ _ 6, kk_ _ 56, kk_ _ 0,
    kk_ _ 0, kk_ _ 28, kk_ _ 60, kk_ _ 24, kk_ _ 64, kk_ _ 90, kk_ _ 72, kk_ _ 16, kk_ _ 36,
    kk_ _ 36, kk_ _ 32, kk_ _ 42, kk_ _ 114, kk_ _ 26, kk_ _ 30, kk_ _ 0, kk_ _ 32, kk_ _ 90,
    kk_ _ 36, kk_ _ 40, kk_ _ 60, kk_ _ 12, kk_ _ 14, kk_ _ 66, kk_ _ 156, kk_ _ 50, kk_ _ 0,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 78, kk_ _ 10, kk_ _ 0, kk_ _ 12, kk_ _ 4, kk_ _ 72, kk_ _ 0,
    kk_ _ 10, kk_ _ 24, kk_ _ 0, kk_ _ 50, kk_ _ 18, kk_ _ 0, kk_ _ 14, kk_ _ 24, kk_ _ 90,
    kk_ _ 8, kk_ _ 30, kk_ _ 42, kk_ _ 14, kk_ _ 0, kk_ _ 102, kk_ _ 20, kk_ _ 6, kk_ _ 30,
    kk_ _ 32, kk_ _ 0, kk_ _ 30, kk_ _ 52, kk_ _ 6, kk_ _ 48, kk_ _ 22, kk_ _ 0, kk_ _ 42,
    kk_ _ 16, kk_ _ 0, kk_ _ 48, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 22,
    kk_ _ 36, kk_ _ 72, kk_ _ 28, kk_ _ 30, kk_ _ 12, kk_ _ 46, kk_ _ 30, kk_ _ 18, kk_ _ 20,
    kk_ _ 24, kk_ _ 0, kk_ _ 28, kk_ _ 48, kk_ _ 6, kk_ _ 8, kk_ _ 114, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 18, kk_ _ 104, kk_ _ 0, kk_ _ 12, kk_ _ 4, kk_ _ 72, kk_ _ 0, kk_ _ 10, kk_ _ 18,
    kk_ _ 0, kk_ _ 16, kk_ _ 84, kk_ _ 0, kk_ _ 8, kk_ _ 90, kk_ _ 6, kk_ _ 50, kk_ _ 0, kk_ _ 0,
    kk_ _ 4, kk_ _ 42, kk_ _ 0, kk_ _ 10, kk_ _ 102, kk_ _ 6, kk_ _ 32, kk_ _ 54, kk_ _ 0,
    kk_ _ 62, kk_ _ 24, kk_ _ 36, kk_ _ 20, kk_ _ 138, kk_ _ 30, kk_ _ 14, kk_ _ 36, kk_ _ 30,
    kk_ _ 32, kk_ _ 42, kk_ _ 24, kk_ _ 26, kk_ _ 0, kk_ _ 42, kk_ _ 32, kk_ _ 144, kk_ _ 36,
    kk_ _ 10, kk_ _ 12, kk_ _ 0, kk_ _ 56, kk_ _ 18, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 66, kk_ _ 8,
    kk_ _ 6, kk_ _ 12, kk_ _ 10, kk_ _ 0, kk_ _ 24, kk_ _ 4, kk_ _ 180, kk_ _ 0, kk_ _ 26,
    kk_ _ 24, kk_ _ 0, kk_ _ 52, kk_ _ 18, kk_ _ 6, kk_ _ 8, kk_ _ 60, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 18, kk_ _ 34, kk_ _ 0, kk_ _ 12, kk_ _ 10, kk_ _ 42, kk_ _ 60, kk_ _ 10, kk_ _ 162,
    kk_ _ 0, kk_ _ 16, kk_ _ 24, kk_ _ 0, kk_ _ 32, kk_ _ 24, kk_ _ 6, kk_ _ 14, kk_ _ 78, kk_ _ 0,
    kk_ _ 14, kk_ _ 42, kk_ _ 24, kk_ _ 8, kk_ _ 0, kk_ _ 24, kk_ _ 32, kk_ _ 0, kk_ _ 18,
    kk_ _ 10, kk_ _ 0, kk_ _ 24, kk_ _ 4, kk_ _ 18, kk_ _ 0, kk_ _ 10, kk_ _ 12, kk_ _ 0, kk_ _ 8,
    kk_ _ 78, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 162,
    kk_ _ 0, kk_ _ 10, kk_ _ 12, kk_ _ 6, kk_ _ 8, kk_ _ 48, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 30,
    kk_ _ 28, kk_ _ 36, kk_ _ 24, kk_ _ 34, kk_ _ 168]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C24151 : ∀ n : ℕ, 24151 ≤ n → n ≤ 24650 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 0, kk_ _ 16, kk_ _ 42, kk_ _ 24, kk_ _ 22, kk_ _ 78, kk_ _ 60, kk_ _ 14, kk_ _ 30,
    kk_ _ 0, kk_ _ 58, kk_ _ 66, kk_ _ 6, kk_ _ 26, kk_ _ 0, kk_ _ 0, kk_ _ 14, kk_ _ 228,
    kk_ _ 36, kk_ _ 8, kk_ _ 12, kk_ _ 144, kk_ _ 44, kk_ _ 0, kk_ _ 30, kk_ _ 22, kk_ _ 0,
    kk_ _ 24, kk_ _ 74, kk_ _ 30, kk_ _ 162, kk_ _ 10, kk_ _ 36, kk_ _ 120, kk_ _ 98, kk_ _ 18,
    kk_ _ 0, kk_ _ 22, kk_ _ 24, kk_ _ 0, kk_ _ 8, kk_ _ 96, kk_ _ 12, kk_ _ 14, kk_ _ 0,
    kk_ _ 132, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 84, kk_ _ 26, kk_ _ 60, kk_ _ 78,
    kk_ _ 110, kk_ _ 66, kk_ _ 114, kk_ _ 70, kk_ _ 90, kk_ _ 102, kk_ _ 44, kk_ _ 96, kk_ _ 96,
    kk_ _ 50, kk_ _ 0, kk_ _ 54, kk_ _ 88, kk_ _ 84, kk_ _ 180, kk_ _ 68, kk_ _ 114, kk_ _ 126,
    kk_ _ 74, kk_ _ 18, kk_ _ 72, kk_ _ 56, kk_ _ 24, kk_ _ 84, kk_ _ 28, kk_ _ 60, kk_ _ 66,
    kk_ _ 64, kk_ _ 0, kk_ _ 72, kk_ _ 70, kk_ _ 6, kk_ _ 96, kk_ _ 10, kk_ _ 0, kk_ _ 108,
    kk_ _ 4, kk_ _ 84, kk_ _ 0, kk_ _ 100, kk_ _ 102, kk_ _ 96, kk_ _ 28, kk_ _ 66, kk_ _ 120,
    kk_ _ 22, kk_ _ 156, kk_ _ 18, kk_ _ 160, kk_ _ 0, kk_ _ 138, kk_ _ 184, kk_ _ 6, kk_ _ 264,
    kk_ _ 10, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 96, kk_ _ 0, kk_ _ 10, kk_ _ 24, kk_ _ 6, kk_ _ 140,
    kk_ _ 18, kk_ _ 0, kk_ _ 14, kk_ _ 24, kk_ _ 24, kk_ _ 8, kk_ _ 42, kk_ _ 66, kk_ _ 14,
    kk_ _ 0, kk_ _ 30, kk_ _ 32, kk_ _ 0, kk_ _ 24, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 16, kk_ _ 18,
    kk_ _ 54, kk_ _ 10, kk_ _ 12, kk_ _ 264, kk_ _ 64, kk_ _ 156, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 24, kk_ _ 26, kk_ _ 78, kk_ _ 30, kk_ _ 46, kk_ _ 96, kk_ _ 234, kk_ _ 40, kk_ _ 48,
    kk_ _ 84, kk_ _ 44, kk_ _ 60, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 72, kk_ _ 0,
    kk_ _ 44, kk_ _ 42, kk_ _ 306, kk_ _ 20, kk_ _ 18, kk_ _ 24, kk_ _ 14, kk_ _ 54, kk_ _ 0,
    kk_ _ 32, kk_ _ 30, kk_ _ 66, kk_ _ 26, kk_ _ 0, kk_ _ 120, kk_ _ 4, kk_ _ 96, kk_ _ 0,
    kk_ _ 112, kk_ _ 12, kk_ _ 24, kk_ _ 8, kk_ _ 0, kk_ _ 348, kk_ _ 62, kk_ _ 0, kk_ _ 36,
    kk_ _ 10, kk_ _ 12, kk_ _ 150, kk_ _ 206, kk_ _ 126, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 180,
    kk_ _ 38, kk_ _ 114, kk_ _ 12, kk_ _ 10, kk_ _ 30, kk_ _ 66, kk_ _ 124, kk_ _ 42, kk_ _ 0,
    kk_ _ 104, kk_ _ 48, kk_ _ 156, kk_ _ 32, kk_ _ 30, kk_ _ 114, kk_ _ 38, kk_ _ 36, kk_ _ 42,
    kk_ _ 20, kk_ _ 0, kk_ _ 96, kk_ _ 26, kk_ _ 72, kk_ _ 30, kk_ _ 56, kk_ _ 54, kk_ _ 90,
    kk_ _ 62, kk_ _ 0, kk_ _ 96, kk_ _ 44, kk_ _ 6, kk_ _ 72, kk_ _ 10, kk_ _ 0, kk_ _ 108,
    kk_ _ 4, kk_ _ 120, kk_ _ 0, kk_ _ 100, kk_ _ 24, kk_ _ 156, kk_ _ 170, kk_ _ 18, kk_ _ 204,
    kk_ _ 14, kk_ _ 24, kk_ _ 132]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C24651 : ∀ n : ℕ, 24651 ≤ n → n ≤ 25150 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 20, kk_ _ 30, kk_ _ 108, kk_ _ 26, kk_ _ 0, kk_ _ 30, kk_ _ 70, kk_ _ 6, kk_ _ 96,
    kk_ _ 98, kk_ _ 0, kk_ _ 126, kk_ _ 16, kk_ _ 0, kk_ _ 162, kk_ _ 10, kk_ _ 0, kk_ _ 114,
    kk_ _ 4, kk_ _ 78, kk_ _ 0, kk_ _ 16, kk_ _ 72, kk_ _ 0, kk_ _ 68, kk_ _ 108, kk_ _ 6,
    kk_ _ 28, kk_ _ 114, kk_ _ 0, kk_ _ 52, kk_ _ 36, kk_ _ 18, kk_ _ 46, kk_ _ 48, kk_ _ 12,
    kk_ _ 26, kk_ _ 42, kk_ _ 36, kk_ _ 20, kk_ _ 120, kk_ _ 0, kk_ _ 58, kk_ _ 114, kk_ _ 42,
    kk_ _ 8, kk_ _ 66, kk_ _ 36, kk_ _ 176, kk_ _ 0, kk_ _ 42, kk_ _ 56, kk_ _ 96, kk_ _ 24,
    kk_ _ 50, kk_ _ 90, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 72, kk_ _ 22, kk_ _ 150, kk_ _ 66,
    kk_ _ 44, kk_ _ 30, kk_ _ 0, kk_ _ 16, kk_ _ 36, kk_ _ 6, kk_ _ 118, kk_ _ 132, kk_ _ 0,
    kk_ _ 14, kk_ _ 120, kk_ _ 0, kk_ _ 8, kk_ _ 120, kk_ _ 42, kk_ _ 14, kk_ _ 0, kk_ _ 30,
    kk_ _ 46, kk_ _ 6, kk_ _ 24, kk_ _ 70, kk_ _ 0, kk_ _ 24, kk_ _ 16, kk_ _ 144, kk_ _ 30,
    kk_ _ 10, kk_ _ 84, kk_ _ 42, kk_ _ 70, kk_ _ 288, kk_ _ 0, kk_ _ 34, kk_ _ 78, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 174, kk_ _ 0, kk_ _ 62, kk_ _ 54, kk_ _ 24, kk_ _ 86,
    kk_ _ 48, kk_ _ 72, kk_ _ 80, kk_ _ 198, kk_ _ 0, kk_ _ 28, kk_ _ 72, kk_ _ 6, kk_ _ 34,
    kk_ _ 36, kk_ _ 0, kk_ _ 32, kk_ _ 84, kk_ _ 48, kk_ _ 20, kk_ _ 78, kk_ _ 42, kk_ _ 14,
    kk_ _ 84, kk_ _ 0, kk_ _ 58, kk_ _ 60, kk_ _ 6, kk_ _ 8, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 18, kk_ _ 50, kk_ _ 108, kk_ _ 12, kk_ _ 10, kk_ _ 18, kk_ _ 30, kk_ _ 32, kk_ _ 90,
    kk_ _ 0, kk_ _ 22, kk_ _ 24, kk_ _ 30, kk_ _ 28, kk_ _ 0, kk_ _ 12, kk_ _ 14, kk_ _ 138,
    kk_ _ 18, kk_ _ 74, kk_ _ 12, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 0, kk_ _ 0,
    kk_ _ 92, kk_ _ 6, kk_ _ 126, kk_ _ 44, kk_ _ 0, kk_ _ 192, kk_ _ 40, kk_ _ 18, kk_ _ 90,
    kk_ _ 32, kk_ _ 12, kk_ _ 84, kk_ _ 26, kk_ _ 30, kk_ _ 102, kk_ _ 22, kk_ _ 0, kk_ _ 72,
    kk_ _ 40, kk_ _ 102, kk_ _ 132, kk_ _ 10, kk_ _ 12, kk_ _ 60, kk_ _ 58, kk_ _ 0, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 72, kk_ _ 70, kk_ _ 30, kk_ _ 12, kk_ _ 10, kk_ _ 72, kk_ _ 132,
    kk_ _ 20, kk_ _ 18, kk_ _ 0, kk_ _ 28, kk_ _ 108, kk_ _ 84, kk_ _ 8, kk_ _ 30, kk_ _ 102,
    kk_ _ 40, kk_ _ 0, kk_ _ 42, kk_ _ 20, kk_ _ 42, kk_ _ 102, kk_ _ 70, kk_ _ 12, kk_ _ 0,
    kk_ _ 32, kk_ _ 78, kk_ _ 60, kk_ _ 22, kk_ _ 0, kk_ _ 12, kk_ _ 68, kk_ _ 66, kk_ _ 48,
    kk_ _ 10, kk_ _ 12, kk_ _ 0, kk_ _ 40, kk_ _ 138, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 66,
    kk_ _ 28, kk_ _ 0, kk_ _ 18, kk_ _ 58, kk_ _ 36, kk_ _ 18, kk_ _ 10, kk_ _ 108, kk_ _ 30,
    kk_ _ 26, kk_ _ 18, kk_ _ 0, kk_ _ 22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C25151 : ∀ n : ℕ, 25151 ≤ n → n ≤ 25650 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 78, kk_ _ 0, kk_ _ 8, kk_ _ 144, kk_ _ 12, kk_ _ 8, kk_ _ 0, kk_ _ 18, kk_ _ 4,
    kk_ _ 0, kk_ _ 0, kk_ _ 10, kk_ _ 54, kk_ _ 6, kk_ _ 10, kk_ _ 168, kk_ _ 0, kk_ _ 58,
    kk_ _ 60, kk_ _ 0, kk_ _ 28, kk_ _ 156, kk_ _ 24, kk_ _ 50, kk_ _ 30, kk_ _ 18, kk_ _ 34,
    kk_ _ 42, kk_ _ 36, kk_ _ 20, kk_ _ 42, kk_ _ 24, kk_ _ 32, kk_ _ 90, kk_ _ 0, kk_ _ 32,
    kk_ _ 126, kk_ _ 36, kk_ _ 74, kk_ _ 0, kk_ _ 12, kk_ _ 4, kk_ _ 66, kk_ _ 0, kk_ _ 68,
    kk_ _ 12, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 12, kk_ _ 88, kk_ _ 0, kk_ _ 66, kk_ _ 4, kk_ _ 90,
    kk_ _ 0, kk_ _ 44, kk_ _ 36, kk_ _ 156, kk_ _ 32, kk_ _ 102, kk_ _ 30, kk_ _ 28, kk_ _ 24,
    kk_ _ 42, kk_ _ 20, kk_ _ 156, kk_ _ 24, kk_ _ 34, kk_ _ 60, kk_ _ 30, kk_ _ 46, kk_ _ 48,
    kk_ _ 60, kk_ _ 110, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 10, kk_ _ 60, kk_ _ 6,
    kk_ _ 56, kk_ _ 72, kk_ _ 0, kk_ _ 16, kk_ _ 18, kk_ _ 84, kk_ _ 20, kk_ _ 78, kk_ _ 24,
    kk_ _ 14, kk_ _ 30, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 102, kk_ _ 26, kk_ _ 0, kk_ _ 408,
    kk_ _ 4, kk_ _ 12, kk_ _ 0, kk_ _ 50, kk_ _ 12, kk_ _ 60, kk_ _ 8, kk_ _ 0, kk_ _ 252,
    kk_ _ 68, kk_ _ 0, kk_ _ 36, kk_ _ 34, kk_ _ 12, kk_ _ 42, kk_ _ 26, kk_ _ 78, kk_ _ 66,
    kk_ _ 22, kk_ _ 0, kk_ _ 54, kk_ _ 28, kk_ _ 144, kk_ _ 138, kk_ _ 10, kk_ _ 36, kk_ _ 48,
    kk_ _ 16, kk_ _ 0, kk_ _ 0, kk_ _ 40, kk_ _ 24, kk_ _ 6, kk_ _ 28, kk_ _ 48, kk_ _ 0, kk_ _ 14,
    kk_ _ 36, kk_ _ 18, kk_ _ 8, kk_ _ 24, kk_ _ 12, kk_ _ 26, kk_ _ 0, kk_ _ 30, kk_ _ 4,
    kk_ _ 78, kk_ _ 0, kk_ _ 92, kk_ _ 12, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 12, kk_ _ 8, kk_ _ 0,
    kk_ _ 144, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 50, kk_ _ 66, kk_ _ 156, kk_ _ 122, kk_ _ 42,
    kk_ _ 126, kk_ _ 38, kk_ _ 96, kk_ _ 132, kk_ _ 118, kk_ _ 30, kk_ _ 42, kk_ _ 26, kk_ _ 42,
    kk_ _ 78, kk_ _ 34, kk_ _ 36, kk_ _ 54, kk_ _ 52, kk_ _ 72, kk_ _ 66, kk_ _ 46, kk_ _ 60,
    kk_ _ 198, kk_ _ 58, kk_ _ 0, kk_ _ 54, kk_ _ 56, kk_ _ 60, kk_ _ 78, kk_ _ 70, kk_ _ 66,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 90, kk_ _ 76, kk_ _ 156, kk_ _ 12, kk_ _ 10, kk_ _ 30,
    kk_ _ 84, kk_ _ 20, kk_ _ 18, kk_ _ 0, kk_ _ 26, kk_ _ 24, kk_ _ 306, kk_ _ 8, kk_ _ 30,
    kk_ _ 36, kk_ _ 14, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 24, kk_ _ 46, kk_ _ 0, kk_ _ 12,
    kk_ _ 10, kk_ _ 6, kk_ _ 36, kk_ _ 10, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 66, kk_ _ 0, kk_ _ 10,
    kk_ _ 30, kk_ _ 6, kk_ _ 16, kk_ _ 180, kk_ _ 0, kk_ _ 20, kk_ _ 42, kk_ _ 6, kk_ _ 28,
    kk_ _ 42, kk_ _ 0, kk_ _ 32, kk_ _ 36, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 12, kk_ _ 26,
    kk_ _ 192]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C25651 : ∀ n : ℕ, 25651 ≤ n → n ≤ 26150 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 42, kk_ _ 14, kk_ _ 12, kk_ _ 0, kk_ _ 20, kk_ _ 18, kk_ _ 30, kk_ _ 8, kk_ _ 0,
    kk_ _ 48, kk_ _ 32, kk_ _ 0, kk_ _ 18, kk_ _ 56, kk_ _ 0, kk_ _ 60, kk_ _ 10, kk_ _ 18,
    kk_ _ 30, kk_ _ 110, kk_ _ 12, kk_ _ 0, kk_ _ 22, kk_ _ 96, kk_ _ 42, kk_ _ 58, kk_ _ 0,
    kk_ _ 12, kk_ _ 34, kk_ _ 132, kk_ _ 90, kk_ _ 20, kk_ _ 48, kk_ _ 0, kk_ _ 40, kk_ _ 42,
    kk_ _ 144, kk_ _ 8, kk_ _ 186, kk_ _ 12, kk_ _ 28, kk_ _ 0, kk_ _ 114, kk_ _ 4, kk_ _ 60,
    kk_ _ 0, kk_ _ 50, kk_ _ 102, kk_ _ 0, kk_ _ 70, kk_ _ 48, kk_ _ 6, kk_ _ 8, kk_ _ 84, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 228, kk_ _ 0, kk_ _ 26, kk_ _ 72, kk_ _ 156,
    kk_ _ 20, kk_ _ 18, kk_ _ 36, kk_ _ 14, kk_ _ 54, kk_ _ 30, kk_ _ 28, kk_ _ 0, kk_ _ 24,
    kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 44, kk_ _ 42, kk_ _ 60, kk_ _ 10, kk_ _ 78, kk_ _ 54,
    kk_ _ 52, kk_ _ 24, kk_ _ 0, kk_ _ 20, kk_ _ 24, kk_ _ 24, kk_ _ 86, kk_ _ 360, kk_ _ 72,
    kk_ _ 14, kk_ _ 162, kk_ _ 36, kk_ _ 80, kk_ _ 0, kk_ _ 24, kk_ _ 4, kk_ _ 0, kk_ _ 0,
    kk_ _ 52, kk_ _ 60, kk_ _ 84, kk_ _ 10, kk_ _ 60, kk_ _ 12, kk_ _ 70, kk_ _ 24, kk_ _ 0,
    kk_ _ 20, kk_ _ 72, kk_ _ 0, kk_ _ 28, kk_ _ 36, kk_ _ 60, kk_ _ 8, kk_ _ 36, kk_ _ 18,
    kk_ _ 46, kk_ _ 0, kk_ _ 42, kk_ _ 20, kk_ _ 48, kk_ _ 156, kk_ _ 32, kk_ _ 12, kk_ _ 0,
    kk_ _ 38, kk_ _ 114, kk_ _ 42, kk_ _ 8, kk_ _ 0, kk_ _ 66, kk_ _ 14, kk_ _ 0, kk_ _ 18,
    kk_ _ 10, kk_ _ 6, kk_ _ 24, kk_ _ 10, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 150, kk_ _ 0, kk_ _ 50, kk_ _ 42, kk_ _ 24, kk_ _ 40,
    kk_ _ 42, kk_ _ 90, kk_ _ 32, kk_ _ 36, kk_ _ 0, kk_ _ 28, kk_ _ 30, kk_ _ 6, kk_ _ 26,
    kk_ _ 132, kk_ _ 0, kk_ _ 14, kk_ _ 186, kk_ _ 54, kk_ _ 8, kk_ _ 150, kk_ _ 24, kk_ _ 26,
    kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 24, kk_ _ 10, kk_ _ 12, kk_ _ 30, kk_ _ 16, kk_ _ 84,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 84, kk_ _ 0, kk_ _ 10, kk_ _ 120, kk_ _ 6,
    kk_ _ 16, kk_ _ 150, kk_ _ 0, kk_ _ 40, kk_ _ 126, kk_ _ 6, kk_ _ 50, kk_ _ 48, kk_ _ 0,
    kk_ _ 52, kk_ _ 54, kk_ _ 60, kk_ _ 58, kk_ _ 120, kk_ _ 48, kk_ _ 46, kk_ _ 72, kk_ _ 42,
    kk_ _ 104, kk_ _ 78, kk_ _ 36, kk_ _ 62, kk_ _ 60, kk_ _ 0, kk_ _ 56, kk_ _ 66, kk_ _ 72,
    kk_ _ 8, kk_ _ 90, kk_ _ 12, kk_ _ 14, kk_ _ 0, kk_ _ 18, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 120, kk_ _ 0, kk_ _ 68, kk_ _ 126, kk_ _ 84, kk_ _ 14,
    kk_ _ 108, kk_ _ 78, kk_ _ 20, kk_ _ 36, kk_ _ 24, kk_ _ 32, kk_ _ 0, kk_ _ 60, kk_ _ 26,
    kk_ _ 6, kk_ _ 168]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C26151 : ∀ n : ℕ, 26151 ≤ n → n ≤ 26650 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 10, kk_ _ 0, kk_ _ 48, kk_ _ 4, kk_ _ 18, kk_ _ 0, kk_ _ 64, kk_ _ 12, kk_ _ 60,
    kk_ _ 8, kk_ _ 0, kk_ _ 54, kk_ _ 14, kk_ _ 0, kk_ _ 72, kk_ _ 28, kk_ _ 0, kk_ _ 24, kk_ _ 16,
    kk_ _ 0, kk_ _ 72, kk_ _ 10, kk_ _ 42, kk_ _ 450, kk_ _ 10, kk_ _ 48, kk_ _ 0, kk_ _ 22,
    kk_ _ 30, kk_ _ 0, kk_ _ 40, kk_ _ 24, kk_ _ 12, kk_ _ 34, kk_ _ 30, kk_ _ 318, kk_ _ 14,
    kk_ _ 36, kk_ _ 0, kk_ _ 20, kk_ _ 78, kk_ _ 30, kk_ _ 26, kk_ _ 0, kk_ _ 12, kk_ _ 52,
    kk_ _ 6, kk_ _ 18, kk_ _ 20, kk_ _ 0, kk_ _ 0, kk_ _ 44, kk_ _ 6, kk_ _ 6, kk_ _ 8, kk_ _ 0,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 162, kk_ _ 22, kk_ _ 24, kk_ _ 72, kk_ _ 16, kk_ _ 18,
    kk_ _ 168, kk_ _ 34, kk_ _ 24, kk_ _ 60, kk_ _ 28, kk_ _ 30, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 48, kk_ _ 8, kk_ _ 6, kk_ _ 12, kk_ _ 10, kk_ _ 0, kk_ _ 60, kk_ _ 4, kk_ _ 6, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 114, kk_ _ 32, kk_ _ 30, kk_ _ 78, kk_ _ 68, kk_ _ 24, kk_ _ 72,
    kk_ _ 20, kk_ _ 0, kk_ _ 90, kk_ _ 4, kk_ _ 48, kk_ _ 0, kk_ _ 82, kk_ _ 42, kk_ _ 126,
    kk_ _ 16, kk_ _ 0, kk_ _ 12, kk_ _ 98, kk_ _ 24, kk_ _ 72, kk_ _ 20, kk_ _ 30, kk_ _ 0,
    kk_ _ 26, kk_ _ 18, kk_ _ 30, kk_ _ 8, kk_ _ 42, kk_ _ 66, kk_ _ 14, kk_ _ 0, kk_ _ 18,
    kk_ _ 98, kk_ _ 0, kk_ _ 102, kk_ _ 10, kk_ _ 0, kk_ _ 30, kk_ _ 4, kk_ _ 12, kk_ _ 0,
    kk_ _ 22, kk_ _ 12, kk_ _ 66, kk_ _ 8, kk_ _ 0, kk_ _ 12, kk_ _ 28, kk_ _ 0, kk_ _ 54, kk_ _ 4,
    kk_ _ 30, kk_ _ 0, kk_ _ 16, kk_ _ 78, kk_ _ 0, kk_ _ 40, kk_ _ 18, kk_ _ 6, kk_ _ 14,
    kk_ _ 54, kk_ _ 0, kk_ _ 28, kk_ _ 36, kk_ _ 24, kk_ _ 40, kk_ _ 0, kk_ _ 252, kk_ _ 26,
    kk_ _ 48, kk_ _ 30, kk_ _ 10, kk_ _ 162, kk_ _ 24, kk_ _ 26, kk_ _ 84, kk_ _ 0, kk_ _ 32,
    kk_ _ 90, kk_ _ 54, kk_ _ 70, kk_ _ 0, kk_ _ 240, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 54, kk_ _ 8, kk_ _ 6, kk_ _ 30, kk_ _ 62, kk_ _ 0, kk_ _ 168, kk_ _ 80, kk_ _ 162,
    kk_ _ 312, kk_ _ 34, kk_ _ 36, kk_ _ 30, kk_ _ 28, kk_ _ 30, kk_ _ 306, kk_ _ 22, kk_ _ 24,
    kk_ _ 0, kk_ _ 92, kk_ _ 30, kk_ _ 96, kk_ _ 50, kk_ _ 48, kk_ _ 180, kk_ _ 74, kk_ _ 42,
    kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 84, kk_ _ 8, kk_ _ 6, kk_ _ 72, kk_ _ 70, kk_ _ 0, kk_ _ 126,
    kk_ _ 20, kk_ _ 18, kk_ _ 102, kk_ _ 44, kk_ _ 12, kk_ _ 150, kk_ _ 92, kk_ _ 0, kk_ _ 54,
    kk_ _ 38, kk_ _ 0, kk_ _ 42, kk_ _ 40, kk_ _ 30, kk_ _ 108, kk_ _ 34, kk_ _ 18, kk_ _ 72,
    kk_ _ 56, kk_ _ 18, kk_ _ 120, kk_ _ 22, kk_ _ 48, kk_ _ 216, kk_ _ 68, kk_ _ 0, kk_ _ 72,
    kk_ _ 70, kk_ _ 0, kk_ _ 78, kk_ _ 4, kk_ _ 42, kk_ _ 0, kk_ _ 70, kk_ _ 48, kk_ _ 0, kk_ _ 52]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C26651 : ∀ n : ℕ, 26651 ≤ n → n ≤ 27150 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 18, kk_ _ 306, kk_ _ 14, kk_ _ 24, kk_ _ 162, kk_ _ 20, kk_ _ 30, kk_ _ 18,
    kk_ _ 20, kk_ _ 0, kk_ _ 30, kk_ _ 26, kk_ _ 6, kk_ _ 36, kk_ _ 32, kk_ _ 0, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 42, kk_ _ 8, kk_ _ 0, kk_ _ 138, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 10, kk_ _ 6,
    kk_ _ 6, kk_ _ 8, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 18, kk_ _ 8, kk_ _ 0, kk_ _ 12,
    kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 24, kk_ _ 0, kk_ _ 38, kk_ _ 18, kk_ _ 96, kk_ _ 14,
    kk_ _ 30, kk_ _ 210, kk_ _ 50, kk_ _ 24, kk_ _ 108, kk_ _ 20, kk_ _ 0, kk_ _ 60, kk_ _ 50,
    kk_ _ 36, kk_ _ 54, kk_ _ 32, kk_ _ 12, kk_ _ 60, kk_ _ 38, kk_ _ 0, kk_ _ 42, kk_ _ 52,
    kk_ _ 0, kk_ _ 48, kk_ _ 74, kk_ _ 12, kk_ _ 90, kk_ _ 56, kk_ _ 18, kk_ _ 66, kk_ _ 22,
    kk_ _ 0, kk_ _ 90, kk_ _ 28, kk_ _ 6, kk_ _ 72, kk_ _ 10, kk_ _ 0, kk_ _ 78, kk_ _ 4, kk_ _ 42,
    kk_ _ 0, kk_ _ 10, kk_ _ 24, kk_ _ 6, kk_ _ 52, kk_ _ 18, kk_ _ 0, kk_ _ 14, kk_ _ 24, kk_ _ 0,
    kk_ _ 8, kk_ _ 60, kk_ _ 108, kk_ _ 14, kk_ _ 0, kk_ _ 12, kk_ _ 40, kk_ _ 6, kk_ _ 24,
    kk_ _ 20, kk_ _ 0, kk_ _ 0, kk_ _ 16, kk_ _ 54, kk_ _ 222, kk_ _ 8, kk_ _ 114, kk_ _ 192,
    kk_ _ 14, kk_ _ 0, kk_ _ 0, kk_ _ 20, kk_ _ 6, kk_ _ 6, kk_ _ 172, kk_ _ 0, kk_ _ 0, kk_ _ 32,
    kk_ _ 6, kk_ _ 60, kk_ _ 20, kk_ _ 0, kk_ _ 42, kk_ _ 14, kk_ _ 18, kk_ _ 48, kk_ _ 34,
    kk_ _ 12, kk_ _ 36, kk_ _ 28, kk_ _ 0, kk_ _ 30, kk_ _ 22, kk_ _ 0, kk_ _ 198, kk_ _ 28,
    kk_ _ 54, kk_ _ 96, kk_ _ 10, kk_ _ 12, kk_ _ 102, kk_ _ 16, kk_ _ 42, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 30, kk_ _ 0, kk_ _ 70, kk_ _ 114, kk_ _ 102, kk_ _ 14,
    kk_ _ 18, kk_ _ 90, kk_ _ 14, kk_ _ 84, kk_ _ 84, kk_ _ 32, kk_ _ 0, kk_ _ 90, kk_ _ 26,
    kk_ _ 0, kk_ _ 42, kk_ _ 40, kk_ _ 0, kk_ _ 36, kk_ _ 46, kk_ _ 12, kk_ _ 42, kk_ _ 56,
    kk_ _ 12, kk_ _ 54, kk_ _ 22, kk_ _ 0, kk_ _ 54, kk_ _ 28, kk_ _ 0, kk_ _ 72, kk_ _ 10,
    kk_ _ 36, kk_ _ 66, kk_ _ 16, kk_ _ 48, kk_ _ 0, kk_ _ 40, kk_ _ 24, kk_ _ 6, kk_ _ 22,
    kk_ _ 138, kk_ _ 0, kk_ _ 14, kk_ _ 30, kk_ _ 18, kk_ _ 8, kk_ _ 126, kk_ _ 12, kk_ _ 46,
    kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 78, kk_ _ 0, kk_ _ 8, kk_ _ 120, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 12, kk_ _ 22, kk_ _ 24, kk_ _ 18, kk_ _ 20, kk_ _ 102, kk_ _ 0, kk_ _ 16, kk_ _ 84,
    kk_ _ 6, kk_ _ 8, kk_ _ 42, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 68, kk_ _ 126, kk_ _ 12,
    kk_ _ 10, kk_ _ 60, kk_ _ 90, kk_ _ 20, kk_ _ 18, kk_ _ 0, kk_ _ 62, kk_ _ 150, kk_ _ 294,
    kk_ _ 8, kk_ _ 60, kk_ _ 72, kk_ _ 38, kk_ _ 0, kk_ _ 114, kk_ _ 44, kk_ _ 42]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C27151 : ∀ n : ℕ, 27151 ≤ n → n ≤ 27650 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 60, kk_ _ 26, kk_ _ 144, kk_ _ 54, kk_ _ 32, kk_ _ 18, kk_ _ 90, kk_ _ 74,
    kk_ _ 24, kk_ _ 42, kk_ _ 68, kk_ _ 66, kk_ _ 66, kk_ _ 34, kk_ _ 0, kk_ _ 72, kk_ _ 56,
    kk_ _ 6, kk_ _ 84, kk_ _ 82, kk_ _ 0, kk_ _ 66, kk_ _ 16, kk_ _ 0, kk_ _ 72, kk_ _ 10,
    kk_ _ 96, kk_ _ 78, kk_ _ 64, kk_ _ 30, kk_ _ 0, kk_ _ 70, kk_ _ 24, kk_ _ 144, kk_ _ 22,
    kk_ _ 78, kk_ _ 114, kk_ _ 14, kk_ _ 210, kk_ _ 138, kk_ _ 40, kk_ _ 174, kk_ _ 24, kk_ _ 40,
    kk_ _ 0, kk_ _ 0, kk_ _ 166, kk_ _ 54, kk_ _ 6, kk_ _ 10, kk_ _ 258, kk_ _ 0, kk_ _ 16,
    kk_ _ 150, kk_ _ 0, kk_ _ 20, kk_ _ 66, kk_ _ 6, kk_ _ 14, kk_ _ 30, kk_ _ 0, kk_ _ 94,
    kk_ _ 132, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 14, kk_ _ 144, kk_ _ 48, kk_ _ 8,
    kk_ _ 114, kk_ _ 42, kk_ _ 100, kk_ _ 0, kk_ _ 60, kk_ _ 26, kk_ _ 24, kk_ _ 30, kk_ _ 28,
    kk_ _ 120, kk_ _ 54, kk_ _ 172, kk_ _ 120, kk_ _ 42, kk_ _ 40, kk_ _ 84, kk_ _ 42, kk_ _ 130,
    kk_ _ 0, kk_ _ 78, kk_ _ 4, kk_ _ 96, kk_ _ 0, kk_ _ 58, kk_ _ 198, kk_ _ 66, kk_ _ 16,
    kk_ _ 204, kk_ _ 12, kk_ _ 80, kk_ _ 54, kk_ _ 72, kk_ _ 74, kk_ _ 78, kk_ _ 0, kk_ _ 34,
    kk_ _ 66, kk_ _ 0, kk_ _ 40, kk_ _ 180, kk_ _ 36, kk_ _ 104, kk_ _ 234, kk_ _ 18, kk_ _ 98,
    kk_ _ 54, kk_ _ 24, kk_ _ 20, kk_ _ 60, kk_ _ 138, kk_ _ 56, kk_ _ 114, kk_ _ 0, kk_ _ 32,
    kk_ _ 210, kk_ _ 6, kk_ _ 44, kk_ _ 0, kk_ _ 0, kk_ _ 128, kk_ _ 114, kk_ _ 324, kk_ _ 10,
    kk_ _ 12, kk_ _ 60, kk_ _ 14, kk_ _ 126, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 24, kk_ _ 74,
    kk_ _ 0, kk_ _ 42, kk_ _ 142, kk_ _ 6, kk_ _ 36, kk_ _ 10, kk_ _ 0, kk_ _ 90, kk_ _ 4,
    kk_ _ 24, kk_ _ 0, kk_ _ 22, kk_ _ 282, kk_ _ 66, kk_ _ 16, kk_ _ 60, kk_ _ 12, kk_ _ 110,
    kk_ _ 36, kk_ _ 66, kk_ _ 50, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 54, kk_ _ 0, kk_ _ 40, kk_ _ 60,
    kk_ _ 36, kk_ _ 14, kk_ _ 306, kk_ _ 42, kk_ _ 172, kk_ _ 24, kk_ _ 24, kk_ _ 20, kk_ _ 0,
    kk_ _ 30, kk_ _ 26, kk_ _ 36, kk_ _ 156, kk_ _ 10, kk_ _ 90, kk_ _ 240, kk_ _ 16, kk_ _ 0,
    kk_ _ 0, kk_ _ 50, kk_ _ 6, kk_ _ 6, kk_ _ 80, kk_ _ 0, kk_ _ 0, kk_ _ 146, kk_ _ 6, kk_ _ 150,
    kk_ _ 62, kk_ _ 0, kk_ _ 144, kk_ _ 26, kk_ _ 360, kk_ _ 72, kk_ _ 20, kk_ _ 54, kk_ _ 108,
    kk_ _ 16, kk_ _ 42, kk_ _ 162, kk_ _ 44, kk_ _ 36, kk_ _ 96, kk_ _ 38, kk_ _ 0, kk_ _ 0,
    kk_ _ 46, kk_ _ 60, kk_ _ 102, kk_ _ 40, kk_ _ 54, kk_ _ 138, kk_ _ 14, kk_ _ 18, kk_ _ 72,
    kk_ _ 94, kk_ _ 96, kk_ _ 24, kk_ _ 80, kk_ _ 0, kk_ _ 84, kk_ _ 32, kk_ _ 0, kk_ _ 78,
    kk_ _ 10, kk_ _ 114, kk_ _ 138, kk_ _ 46, kk_ _ 18, kk_ _ 0, kk_ _ 104, kk_ _ 18, kk_ _ 54,
    kk_ _ 8, kk_ _ 60, kk_ _ 156, kk_ _ 28, kk_ _ 0, kk_ _ 168]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C27651 : ∀ n : ℕ, 27651 ≤ n → n ≤ 28150 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 40, kk_ _ 0, kk_ _ 168, kk_ _ 40, kk_ _ 42, kk_ _ 30, kk_ _ 10, kk_ _ 84, kk_ _ 84,
    kk_ _ 22, kk_ _ 18, kk_ _ 0, kk_ _ 22, kk_ _ 24, kk_ _ 138, kk_ _ 8, kk_ _ 66, kk_ _ 12,
    kk_ _ 14, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 30, kk_ _ 32,
    kk_ _ 60, kk_ _ 252, kk_ _ 22, kk_ _ 24, kk_ _ 18, kk_ _ 16, kk_ _ 18, kk_ _ 30, kk_ _ 26,
    kk_ _ 24, kk_ _ 36, kk_ _ 38, kk_ _ 42, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 6, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 10, kk_ _ 12, kk_ _ 6, kk_ _ 8, kk_ _ 12, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 30, kk_ _ 8, kk_ _ 0, kk_ _ 24, kk_ _ 14, kk_ _ 0, kk_ _ 18, kk_ _ 10,
    kk_ _ 6, kk_ _ 36, kk_ _ 10, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 12, kk_ _ 16, kk_ _ 0, kk_ _ 12, kk_ _ 4, kk_ _ 12, kk_ _ 0, kk_ _ 28, kk_ _ 30, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 90, kk_ _ 52, kk_ _ 60, kk_ _ 12, kk_ _ 10, kk_ _ 12, kk_ _ 42,
    kk_ _ 40, kk_ _ 72, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 30, kk_ _ 28, kk_ _ 84, kk_ _ 42,
    kk_ _ 58, kk_ _ 54, kk_ _ 18, kk_ _ 16, kk_ _ 78, kk_ _ 48, kk_ _ 46, kk_ _ 66, kk_ _ 84,
    kk_ _ 62, kk_ _ 72, kk_ _ 0, kk_ _ 34, kk_ _ 60, kk_ _ 72, kk_ _ 92, kk_ _ 0, kk_ _ 48,
    kk_ _ 4, kk_ _ 48, kk_ _ 0, kk_ _ 80, kk_ _ 12, kk_ _ 60, kk_ _ 8, kk_ _ 108, kk_ _ 30,
    kk_ _ 32, kk_ _ 0, kk_ _ 0, kk_ _ 20, kk_ _ 30, kk_ _ 42, kk_ _ 26, kk_ _ 12, kk_ _ 12,
    kk_ _ 14, kk_ _ 18, kk_ _ 90, kk_ _ 22, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 48, kk_ _ 10,
    kk_ _ 0, kk_ _ 12, kk_ _ 4, kk_ _ 42, kk_ _ 0, kk_ _ 20, kk_ _ 18, kk_ _ 0, kk_ _ 28, kk_ _ 30,
    kk_ _ 54, kk_ _ 8, kk_ _ 24, kk_ _ 18, kk_ _ 20, kk_ _ 0, kk_ _ 42, kk_ _ 40, kk_ _ 42,
    kk_ _ 90, kk_ _ 26, kk_ _ 102, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 84, kk_ _ 22, kk_ _ 24,
    kk_ _ 42, kk_ _ 58, kk_ _ 96, kk_ _ 54, kk_ _ 34, kk_ _ 0, kk_ _ 60, kk_ _ 4, kk_ _ 6, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 36, kk_ _ 16, kk_ _ 144, kk_ _ 12, kk_ _ 10, kk_ _ 234, kk_ _ 78,
    kk_ _ 50, kk_ _ 48, kk_ _ 0, kk_ _ 34, kk_ _ 54, kk_ _ 0, kk_ _ 28, kk_ _ 120, kk_ _ 6,
    kk_ _ 34, kk_ _ 84, kk_ _ 0, kk_ _ 40, kk_ _ 90, kk_ _ 6, kk_ _ 20, kk_ _ 132, kk_ _ 0,
    kk_ _ 14, kk_ _ 66, kk_ _ 0, kk_ _ 8, kk_ _ 60, kk_ _ 6, kk_ _ 14, kk_ _ 0, kk_ _ 0, kk_ _ 50,
    kk_ _ 6, kk_ _ 6, kk_ _ 56, kk_ _ 0, kk_ _ 0, kk_ _ 116, kk_ _ 96, kk_ _ 6, kk_ _ 32, kk_ _ 90,
    kk_ _ 0, kk_ _ 26, kk_ _ 180, kk_ _ 72, kk_ _ 20, kk_ _ 150, kk_ _ 48, kk_ _ 14, kk_ _ 42,
    kk_ _ 42, kk_ _ 20, kk_ _ 36, kk_ _ 36, kk_ _ 52]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C28151 : ∀ n : ℕ, 28151 ≤ n → n ≤ 28650 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 0, kk_ _ 30, kk_ _ 46, kk_ _ 6, kk_ _ 60, kk_ _ 50, kk_ _ 0, kk_ _ 54, kk_ _ 16,
    kk_ _ 60, kk_ _ 48, kk_ _ 10, kk_ _ 144, kk_ _ 120, kk_ _ 98, kk_ _ 0, kk_ _ 0, kk_ _ 34,
    kk_ _ 24, kk_ _ 90, kk_ _ 10, kk_ _ 84, kk_ _ 84, kk_ _ 14, kk_ _ 90, kk_ _ 0, kk_ _ 80,
    kk_ _ 24, kk_ _ 180, kk_ _ 98, kk_ _ 0, kk_ _ 216, kk_ _ 4, kk_ _ 66, kk_ _ 0, kk_ _ 58,
    kk_ _ 60, kk_ _ 126, kk_ _ 176, kk_ _ 0, kk_ _ 48, kk_ _ 50, kk_ _ 54, kk_ _ 114, kk_ _ 38,
    kk_ _ 78, kk_ _ 144, kk_ _ 34, kk_ _ 36, kk_ _ 30, kk_ _ 32, kk_ _ 24, kk_ _ 54, kk_ _ 94,
    kk_ _ 30, kk_ _ 150, kk_ _ 34, kk_ _ 54, kk_ _ 84, kk_ _ 40, kk_ _ 162, kk_ _ 174, kk_ _ 74,
    kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 66, kk_ _ 10, kk_ _ 0, kk_ _ 222, kk_ _ 4, kk_ _ 12,
    kk_ _ 0, kk_ _ 10, kk_ _ 18, kk_ _ 6, kk_ _ 104, kk_ _ 0, kk_ _ 0, kk_ _ 82, kk_ _ 6, kk_ _ 36,
    kk_ _ 34, kk_ _ 0, kk_ _ 252, kk_ _ 26, kk_ _ 114, kk_ _ 246, kk_ _ 20, kk_ _ 102, kk_ _ 54,
    kk_ _ 16, kk_ _ 126, kk_ _ 138, kk_ _ 52, kk_ _ 60, kk_ _ 48, kk_ _ 40, kk_ _ 0, kk_ _ 0,
    kk_ _ 34, kk_ _ 48, kk_ _ 156, kk_ _ 50, kk_ _ 42, kk_ _ 66, kk_ _ 46, kk_ _ 204, kk_ _ 18,
    kk_ _ 22, kk_ _ 66, kk_ _ 174, kk_ _ 26, kk_ _ 30, kk_ _ 30, kk_ _ 64, kk_ _ 78, kk_ _ 0,
    kk_ _ 40, kk_ _ 42, kk_ _ 0, kk_ _ 8, kk_ _ 120, kk_ _ 12, kk_ _ 8, kk_ _ 0, kk_ _ 108,
    kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 20, kk_ _ 126, kk_ _ 30, kk_ _ 10, kk_ _ 12, kk_ _ 114,
    kk_ _ 14, kk_ _ 120, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 42, kk_ _ 26, kk_ _ 0, kk_ _ 132,
    kk_ _ 4, kk_ _ 96, kk_ _ 0, kk_ _ 98, kk_ _ 12, kk_ _ 24, kk_ _ 8, kk_ _ 150, kk_ _ 162,
    kk_ _ 32, kk_ _ 0, kk_ _ 72, kk_ _ 74, kk_ _ 30, kk_ _ 42, kk_ _ 26, kk_ _ 42, kk_ _ 0,
    kk_ _ 68, kk_ _ 18, kk_ _ 54, kk_ _ 8, kk_ _ 54, kk_ _ 60, kk_ _ 58, kk_ _ 0, kk_ _ 18,
    kk_ _ 20, kk_ _ 0, kk_ _ 72, kk_ _ 10, kk_ _ 12, kk_ _ 30, kk_ _ 32, kk_ _ 48, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 72, kk_ _ 28, kk_ _ 24, kk_ _ 12, kk_ _ 10, kk_ _ 12, kk_ _ 18,
    kk_ _ 16, kk_ _ 36, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 52,
    kk_ _ 6, kk_ _ 18, kk_ _ 16, kk_ _ 0, kk_ _ 12, kk_ _ 16, kk_ _ 6, kk_ _ 30, kk_ _ 10, kk_ _ 0,
    kk_ _ 0, kk_ _ 4, kk_ _ 30, kk_ _ 0, kk_ _ 10, kk_ _ 24, kk_ _ 6, kk_ _ 16, kk_ _ 18, kk_ _ 0,
    kk_ _ 14, kk_ _ 24, kk_ _ 0, kk_ _ 8, kk_ _ 30, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 12, kk_ _ 8,
    kk_ _ 6, kk_ _ 12, kk_ _ 10, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 30, kk_ _ 8, kk_ _ 6, kk_ _ 18, kk_ _ 20, kk_ _ 0, kk_ _ 18, kk_ _ 16, kk_ _ 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C28651 : ∀ n : ℕ, 28651 ≤ n → n ≤ 29150 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 60, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 36,
    kk_ _ 0, kk_ _ 40, kk_ _ 24, kk_ _ 12, kk_ _ 20, kk_ _ 18, kk_ _ 78, kk_ _ 14, kk_ _ 66,
    kk_ _ 0, kk_ _ 40, kk_ _ 60, kk_ _ 30, kk_ _ 8, kk_ _ 0, kk_ _ 12, kk_ _ 52, kk_ _ 0, kk_ _ 18,
    kk_ _ 4, kk_ _ 150, kk_ _ 0, kk_ _ 10, kk_ _ 144, kk_ _ 6, kk_ _ 32, kk_ _ 72, kk_ _ 0,
    kk_ _ 28, kk_ _ 24, kk_ _ 0, kk_ _ 20, kk_ _ 84, kk_ _ 24, kk_ _ 14, kk_ _ 78, kk_ _ 12,
    kk_ _ 46, kk_ _ 48, kk_ _ 24, kk_ _ 88, kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 60, kk_ _ 0, kk_ _ 10,
    kk_ _ 216, kk_ _ 6, kk_ _ 70, kk_ _ 210, kk_ _ 0, kk_ _ 20, kk_ _ 126, kk_ _ 66, kk_ _ 28,
    kk_ _ 78, kk_ _ 24, kk_ _ 32, kk_ _ 84, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 42, kk_ _ 46,
    kk_ _ 102, kk_ _ 12, kk_ _ 10, kk_ _ 12, kk_ _ 0, kk_ _ 50, kk_ _ 60, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 48, kk_ _ 50, kk_ _ 126, kk_ _ 12, kk_ _ 10, kk_ _ 132, kk_ _ 78, kk_ _ 26,
    kk_ _ 174, kk_ _ 0, kk_ _ 32, kk_ _ 138, kk_ _ 0, kk_ _ 56, kk_ _ 54, kk_ _ 60, kk_ _ 8,
    kk_ _ 156, kk_ _ 12, kk_ _ 14, kk_ _ 0, kk_ _ 18, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 6, kk_ _ 4, kk_ _ 84, kk_ _ 0, kk_ _ 68, kk_ _ 66, kk_ _ 42, kk_ _ 74, kk_ _ 72,
    kk_ _ 132, kk_ _ 34, kk_ _ 234, kk_ _ 30, kk_ _ 28, kk_ _ 0, kk_ _ 24, kk_ _ 4, kk_ _ 114,
    kk_ _ 0, kk_ _ 10, kk_ _ 96, kk_ _ 6, kk_ _ 16, kk_ _ 60, kk_ _ 0, kk_ _ 56, kk_ _ 24, kk_ _ 0,
    kk_ _ 20, kk_ _ 30, kk_ _ 0, kk_ _ 14, kk_ _ 186, kk_ _ 228, kk_ _ 8, kk_ _ 84, kk_ _ 78,
    kk_ _ 14, kk_ _ 0, kk_ _ 72, kk_ _ 26, kk_ _ 6, kk_ _ 120, kk_ _ 50, kk_ _ 0, kk_ _ 54,
    kk_ _ 44, kk_ _ 66, kk_ _ 48, kk_ _ 38, kk_ _ 156, kk_ _ 42, kk_ _ 44, kk_ _ 0, kk_ _ 192,
    kk_ _ 34, kk_ _ 24, kk_ _ 144, kk_ _ 28, kk_ _ 30, kk_ _ 66, kk_ _ 68, kk_ _ 36, kk_ _ 78,
    kk_ _ 22, kk_ _ 24, kk_ _ 72, kk_ _ 140, kk_ _ 0, kk_ _ 90, kk_ _ 4, kk_ _ 6, kk_ _ 0, kk_ _ 2,
    kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 102, kk_ _ 70, kk_ _ 0, kk_ _ 102, kk_ _ 110,
    kk_ _ 90, kk_ _ 18, kk_ _ 16, kk_ _ 18, kk_ _ 30, kk_ _ 28, kk_ _ 72, kk_ _ 120, kk_ _ 22,
    kk_ _ 96, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 144, kk_ _ 34, kk_ _ 60, kk_ _ 138, kk_ _ 50,
    kk_ _ 48, kk_ _ 0, kk_ _ 52, kk_ _ 48, kk_ _ 204, kk_ _ 52, kk_ _ 60, kk_ _ 12, kk_ _ 32,
    kk_ _ 30, kk_ _ 36, kk_ _ 34, kk_ _ 198, kk_ _ 0, kk_ _ 26, kk_ _ 42, kk_ _ 30, kk_ _ 82,
    kk_ _ 90, kk_ _ 54, kk_ _ 14, kk_ _ 84, kk_ _ 18, kk_ _ 58, kk_ _ 0, kk_ _ 48, kk_ _ 4,
    kk_ _ 0, kk_ _ 0, kk_ _ 4, kk_ _ 12, kk_ _ 0, kk_ _ 8, kk_ _ 12, kk_ _ 66, kk_ _ 8, kk_ _ 0,
    kk_ _ 18]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C29151 : ∀ n : ℕ, 29151 ≤ n → n ≤ 29650 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 22, kk_ _ 0, kk_ _ 18, kk_ _ 10, kk_ _ 138, kk_ _ 30, kk_ _ 10, kk_ _ 36, kk_ _ 0,
    kk_ _ 22, kk_ _ 162, kk_ _ 0, kk_ _ 46, kk_ _ 24, kk_ _ 0, kk_ _ 28, kk_ _ 60, kk_ _ 6,
    kk_ _ 14, kk_ _ 42, kk_ _ 0, kk_ _ 14, kk_ _ 48, kk_ _ 24, kk_ _ 8, kk_ _ 0, kk_ _ 66, kk_ _ 4,
    kk_ _ 0, kk_ _ 0, kk_ _ 10, kk_ _ 84, kk_ _ 6, kk_ _ 26, kk_ _ 12, kk_ _ 0, kk_ _ 160,
    kk_ _ 18, kk_ _ 60, kk_ _ 22, kk_ _ 0, kk_ _ 54, kk_ _ 34, kk_ _ 6, kk_ _ 30, kk_ _ 10,
    kk_ _ 0, kk_ _ 24, kk_ _ 4, kk_ _ 48, kk_ _ 0, kk_ _ 44, kk_ _ 48, kk_ _ 90, kk_ _ 28,
    kk_ _ 138, kk_ _ 84, kk_ _ 22, kk_ _ 36, kk_ _ 0, kk_ _ 40, kk_ _ 30, kk_ _ 108, kk_ _ 26,
    kk_ _ 48, kk_ _ 30, kk_ _ 14, kk_ _ 42, kk_ _ 0, kk_ _ 38, kk_ _ 48, kk_ _ 234, kk_ _ 8,
    kk_ _ 0, kk_ _ 12, kk_ _ 32, kk_ _ 0, kk_ _ 84, kk_ _ 4, kk_ _ 78, kk_ _ 0, kk_ _ 26, kk_ _ 12,
    kk_ _ 30, kk_ _ 8, kk_ _ 18, kk_ _ 114, kk_ _ 14, kk_ _ 0, kk_ _ 18, kk_ _ 80, kk_ _ 0,
    kk_ _ 48, kk_ _ 10, kk_ _ 0, kk_ _ 132, kk_ _ 4, kk_ _ 18, kk_ _ 0, kk_ _ 38, kk_ _ 12,
    kk_ _ 84, kk_ _ 8, kk_ _ 30, kk_ _ 168, kk_ _ 22, kk_ _ 0, kk_ _ 18, kk_ _ 20, kk_ _ 30,
    kk_ _ 102, kk_ _ 10, kk_ _ 12, kk_ _ 66, kk_ _ 32, kk_ _ 18, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 0, kk_ _ 8, kk_ _ 6, kk_ _ 6, kk_ _ 14, kk_ _ 0, kk_ _ 0, kk_ _ 20, kk_ _ 6, kk_ _ 120,
    kk_ _ 20, kk_ _ 0, kk_ _ 24, kk_ _ 14, kk_ _ 6, kk_ _ 18, kk_ _ 22, kk_ _ 0, kk_ _ 156,
    kk_ _ 16, kk_ _ 0, kk_ _ 42, kk_ _ 4, kk_ _ 48, kk_ _ 0, kk_ _ 92, kk_ _ 12, kk_ _ 0, kk_ _ 8,
    kk_ _ 36, kk_ _ 138, kk_ _ 22, kk_ _ 0, kk_ _ 18, kk_ _ 70, kk_ _ 72, kk_ _ 150, kk_ _ 10,
    kk_ _ 36, kk_ _ 120, kk_ _ 32, kk_ _ 60, kk_ _ 0, kk_ _ 52, kk_ _ 24, kk_ _ 90, kk_ _ 92,
    kk_ _ 0, kk_ _ 42, kk_ _ 14, kk_ _ 78, kk_ _ 90, kk_ _ 94, kk_ _ 42, kk_ _ 114, kk_ _ 70,
    kk_ _ 0, kk_ _ 66, kk_ _ 22, kk_ _ 24, kk_ _ 72, kk_ _ 58, kk_ _ 60, kk_ _ 72, kk_ _ 64,
    kk_ _ 18, kk_ _ 48, kk_ _ 50, kk_ _ 42, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 96, kk_ _ 34, kk_ _ 0,
    kk_ _ 102, kk_ _ 40, kk_ _ 90, kk_ _ 258, kk_ _ 20, kk_ _ 18, kk_ _ 78, kk_ _ 16, kk_ _ 18,
    kk_ _ 30, kk_ _ 22, kk_ _ 108, kk_ _ 36, kk_ _ 34, kk_ _ 0, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 6,
    kk_ _ 4, kk_ _ 180, kk_ _ 0, kk_ _ 16, kk_ _ 48, kk_ _ 0, kk_ _ 22, kk_ _ 162, kk_ _ 6,
    kk_ _ 68, kk_ _ 66, kk_ _ 0, kk_ _ 28, kk_ _ 30, kk_ _ 6, kk_ _ 26, kk_ _ 108, kk_ _ 0,
    kk_ _ 140, kk_ _ 48, kk_ _ 144, kk_ _ 50, kk_ _ 48, kk_ _ 180, kk_ _ 38, kk_ _ 90, kk_ _ 0,
    kk_ _ 2, kk_ _ 0, kk_ _ 6, kk_ _ 4, kk_ _ 102, kk_ _ 0, kk_ _ 74, kk_ _ 72, kk_ _ 36, kk_ _ 20]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C29651 : ∀ n : ℕ, 29651 ≤ n → n ≤ 30000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n <;> first | (absurd x1; decide; done) | skip
  exacts [kk_ _ 18, kk_ _ 180, kk_ _ 14, kk_ _ 84, kk_ _ 222, kk_ _ 62, kk_ _ 0, kk_ _ 96, kk_ _ 4,
    kk_ _ 0, kk_ _ 0, kk_ _ 10, kk_ _ 42, kk_ _ 6, kk_ _ 38, kk_ _ 108, kk_ _ 0, kk_ _ 56,
    kk_ _ 54, kk_ _ 162, kk_ _ 50, kk_ _ 24, kk_ _ 66, kk_ _ 26, kk_ _ 168, kk_ _ 60, kk_ _ 20,
    kk_ _ 36, kk_ _ 96, kk_ _ 80, kk_ _ 42, kk_ _ 270, kk_ _ 44, kk_ _ 0, kk_ _ 132, kk_ _ 38,
    kk_ _ 0, kk_ _ 126, kk_ _ 140, kk_ _ 12, kk_ _ 102, kk_ _ 70, kk_ _ 18, kk_ _ 66, kk_ _ 22,
    kk_ _ 0, kk_ _ 60, kk_ _ 74, kk_ _ 6, kk_ _ 168, kk_ _ 10, kk_ _ 0, kk_ _ 126, kk_ _ 4,
    kk_ _ 0, kk_ _ 0, kk_ _ 40, kk_ _ 24, kk_ _ 84, kk_ _ 98, kk_ _ 18, kk_ _ 90, kk_ _ 14,
    kk_ _ 60, kk_ _ 138, kk_ _ 22, kk_ _ 246, kk_ _ 174, kk_ _ 46, kk_ _ 0, kk_ _ 192, kk_ _ 40,
    kk_ _ 42, kk_ _ 36, kk_ _ 38, kk_ _ 78, kk_ _ 0, kk_ _ 46, kk_ _ 66, kk_ _ 138, kk_ _ 8,
    kk_ _ 24, kk_ _ 132, kk_ _ 56, kk_ _ 0, kk_ _ 60, kk_ _ 160, kk_ _ 102, kk_ _ 24, kk_ _ 88,
    kk_ _ 42, kk_ _ 0, kk_ _ 2, kk_ _ 0, kk_ _ 78, kk_ _ 22, kk_ _ 24, kk_ _ 246, kk_ _ 164,
    kk_ _ 30, kk_ _ 0, kk_ _ 20, kk_ _ 18, kk_ _ 6, kk_ _ 8, kk_ _ 198, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 228, kk_ _ 8, kk_ _ 0, kk_ _ 42, kk_ _ 4, kk_ _ 0, kk_ _ 0, kk_ _ 64, kk_ _ 126,
    kk_ _ 126, kk_ _ 38, kk_ _ 138, kk_ _ 90, kk_ _ 22, kk_ _ 24, kk_ _ 18, kk_ _ 20, kk_ _ 24,
    kk_ _ 42, kk_ _ 40, kk_ _ 120, kk_ _ 48, kk_ _ 34, kk_ _ 96, kk_ _ 0, kk_ _ 2, kk_ _ 0,
    kk_ _ 60, kk_ _ 58, kk_ _ 0, kk_ _ 168, kk_ _ 52, kk_ _ 96, kk_ _ 54, kk_ _ 10, kk_ _ 72,
    kk_ _ 270, kk_ _ 16, kk_ _ 66, kk_ _ 0, kk_ _ 98, kk_ _ 78, kk_ _ 6, kk_ _ 28, kk_ _ 90,
    kk_ _ 0, kk_ _ 98, kk_ _ 84, kk_ _ 18, kk_ _ 46, kk_ _ 42, kk_ _ 12, kk_ _ 56, kk_ _ 54,
    kk_ _ 114, kk_ _ 32, kk_ _ 108, kk_ _ 0, kk_ _ 26, kk_ _ 60, kk_ _ 0, kk_ _ 112, kk_ _ 66,
    kk_ _ 114, kk_ _ 14, kk_ _ 72]

end OMA.Sol_oeis_a047949_R2_H3_R1_H2_R1_H1

open OMA.Sol_oeis_a047949_R2_H3_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a047949_R2_H3_R1_H2_R1.H1 := by
  intro n h1 h2 x0 x1
  by_cases c20151 : n ≤ 20650
  · exact C20151 n (by omega) c20151 x0 x1
  by_cases c20651 : n ≤ 21150
  · exact C20651 n (by omega) c20651 x0 x1
  by_cases c21151 : n ≤ 21650
  · exact C21151 n (by omega) c21151 x0 x1
  by_cases c21651 : n ≤ 22150
  · exact C21651 n (by omega) c21651 x0 x1
  by_cases c22151 : n ≤ 22650
  · exact C22151 n (by omega) c22151 x0 x1
  by_cases c22651 : n ≤ 23150
  · exact C22651 n (by omega) c22651 x0 x1
  by_cases c23151 : n ≤ 23650
  · exact C23151 n (by omega) c23151 x0 x1
  by_cases c23651 : n ≤ 24150
  · exact C23651 n (by omega) c23651 x0 x1
  by_cases c24151 : n ≤ 24650
  · exact C24151 n (by omega) c24151 x0 x1
  by_cases c24651 : n ≤ 25150
  · exact C24651 n (by omega) c24651 x0 x1
  by_cases c25151 : n ≤ 25650
  · exact C25151 n (by omega) c25151 x0 x1
  by_cases c25651 : n ≤ 26150
  · exact C25651 n (by omega) c25651 x0 x1
  by_cases c26151 : n ≤ 26650
  · exact C26151 n (by omega) c26151 x0 x1
  by_cases c26651 : n ≤ 27150
  · exact C26651 n (by omega) c26651 x0 x1
  by_cases c27151 : n ≤ 27650
  · exact C27151 n (by omega) c27151 x0 x1
  by_cases c27651 : n ≤ 28150
  · exact C27651 n (by omega) c27651 x0 x1
  by_cases c28151 : n ≤ 28650
  · exact C28151 n (by omega) c28151 x0 x1
  by_cases c28651 : n ≤ 29150
  · exact C28651 n (by omega) c28651 x0 x1
  by_cases c29151 : n ≤ 29650
  · exact C29151 n (by omega) c29151 x0 x1
  exact C29651 n (by omega) h2 x0 x1
