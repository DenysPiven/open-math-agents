import OMAReductions.R_oeis_a078611_R2_H1_R1

open  OMA.R_oeis_a078611_R2_H1_R1 in
theorem OMA.k (p k : ℕ) (h : 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := ⟨k, h⟩


namespace OMA.Sol_oeis_a078611_R2_H1_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C301 : ∀ p : ℕ, 301 ≤ p → p ≤ 800 → p % 4 = 1 → p.Prime → 3 < p → 
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  intro p h1 h2 x0 x1 x2
  interval_cases p <;> first | (absurd x1; norm_num; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 36, OMA.k _ 36, OMA.k _ 30, OMA.k _ 18, OMA.k _ 6, OMA.k _ 6, OMA.k _ 30,
    OMA.k _ 24, OMA.k _ 18, OMA.k _ 12, OMA.k _ 12, OMA.k _ 24, OMA.k _ 18, OMA.k _ 84, OMA.k _ 18,
    OMA.k _ 48, OMA.k _ 42, OMA.k _ 78, OMA.k _ 36, OMA.k _ 48, OMA.k _ 30, OMA.k _ 6, OMA.k _ 30,
    OMA.k _ 6, OMA.k _ 24, OMA.k _ 42, OMA.k _ 6, OMA.k _ 30, OMA.k _ 54, OMA.k _ 24, OMA.k _ 18,
    OMA.k _ 18, OMA.k _ 6, OMA.k _ 30, OMA.k _ 60, OMA.k _ 18, OMA.k _ 54, OMA.k _ 24]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C801 : ∀ p : ℕ, 801 ≤ p → p ≤ 1300 → p % 4 = 1 → p.Prime → 3 < p → 
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  intro p h1 h2 x0 x1 x2
  interval_cases p <;> first | (absurd x1; norm_num; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 12, OMA.k _ 60, OMA.k _ 78, OMA.k _ 24, OMA.k _ 30, OMA.k _ 90, OMA.k _ 60,
    OMA.k _ 18, OMA.k _ 30, OMA.k _ 12, OMA.k _ 24, OMA.k _ 6, OMA.k _ 90, OMA.k _ 12, OMA.k _ 36,
    OMA.k _ 12, OMA.k _ 36, OMA.k _ 102, OMA.k _ 30, OMA.k _ 18, OMA.k _ 24, OMA.k _ 6, OMA.k _ 78,
    OMA.k _ 54, OMA.k _ 42, OMA.k _ 60, OMA.k _ 78, OMA.k _ 30, OMA.k _ 30, OMA.k _ 84, OMA.k _ 66,
    OMA.k _ 48, OMA.k _ 66, OMA.k _ 48, OMA.k _ 84, OMA.k _ 12, OMA.k _ 6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1301 : ∀ p : ℕ, 1301 ≤ p → p ≤ 1800 → p % 4 = 1 → p.Prime → 3 < p → 
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  intro p h1 h2 x0 x1 x2
  interval_cases p <;> first | (absurd x0; decide; done) | (absurd x1; norm_num; done) | skip
  exacts [OMA.k _ 18, OMA.k _ 108, OMA.k _ 72, OMA.k _ 54, OMA.k _ 78, OMA.k _ 42, OMA.k _ 30,
    OMA.k _ 6, OMA.k _ 6, OMA.k _ 30, OMA.k _ 42, OMA.k _ 6, OMA.k _ 18, OMA.k _ 30, OMA.k _ 30,
    OMA.k _ 18, OMA.k _ 12, OMA.k _ 6, OMA.k _ 42, OMA.k _ 30, OMA.k _ 36, OMA.k _ 72, OMA.k _ 30,
    OMA.k _ 90, OMA.k _ 12, OMA.k _ 12, OMA.k _ 114, OMA.k _ 18, OMA.k _ 6, OMA.k _ 24, OMA.k _ 12]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1801 : ∀ p : ℕ, 1801 ≤ p → p ≤ 2300 → p % 4 = 1 → p.Prime → 3 < p → 
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  intro p h1 h2 x0 x1 x2
  interval_cases p <;> first | (absurd x0; decide; done) | (absurd x1; norm_num; done) | skip
  exacts [OMA.k _ 60, OMA.k _ 72, OMA.k _ 6, OMA.k _ 30, OMA.k _ 12, OMA.k _ 12, OMA.k _ 36,
    OMA.k _ 54, OMA.k _ 48, OMA.k _ 24, OMA.k _ 6, OMA.k _ 66, OMA.k _ 66, OMA.k _ 150, OMA.k _ 36,
    OMA.k _ 30, OMA.k _ 18, OMA.k _ 72, OMA.k _ 24, OMA.k _ 180, OMA.k _ 6, OMA.k _ 12, OMA.k _ 54,
    OMA.k _ 18, OMA.k _ 60, OMA.k _ 18, OMA.k _ 30, OMA.k _ 18, OMA.k _ 36, OMA.k _ 12, OMA.k _ 54,
    OMA.k _ 54]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2301 : ∀ p : ℕ, 2301 ≤ p → p ≤ 2800 → p % 4 = 1 → p.Prime → 3 < p → 
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  intro p h1 h2 x0 x1 x2
  interval_cases p <;> first | (absurd x1; norm_num; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 42, OMA.k _ 24, OMA.k _ 30, OMA.k _ 24, OMA.k _ 6, OMA.k _ 30, OMA.k _ 48,
    OMA.k _ 54, OMA.k _ 6, OMA.k _ 66, OMA.k _ 18, OMA.k _ 84, OMA.k _ 54, OMA.k _ 18, OMA.k _ 72,
    OMA.k _ 36, OMA.k _ 54, OMA.k _ 78, OMA.k _ 60, OMA.k _ 12, OMA.k _ 24, OMA.k _ 36, OMA.k _ 6,
    OMA.k _ 18, OMA.k _ 6, OMA.k _ 6, OMA.k _ 72, OMA.k _ 12, OMA.k _ 18, OMA.k _ 24, OMA.k _ 24,
    OMA.k _ 12, OMA.k _ 6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2801 : ∀ p : ℕ, 2801 ≤ p → p ≤ 3000 → p % 4 = 1 → p.Prime → 3 < p → 
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  intro p h1 h2 x0 x1 x2
  interval_cases p <;> first | (absurd x0; decide; done) | (absurd x1; norm_num; done) | skip
  exacts [OMA.k _ 60, OMA.k _ 84, OMA.k _ 60, OMA.k _ 60, OMA.k _ 18, OMA.k _ 60, OMA.k _ 30,
    OMA.k _ 84, OMA.k _ 66, OMA.k _ 54, OMA.k _ 30]

end OMA.Sol_oeis_a078611_R2_H1_R1_H1

open OMA.Sol_oeis_a078611_R2_H1_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a078611_R2_H1_R1.H1 := by
  intro p h1 h2 x0 x1 x2
  by_cases c301 : p ≤ 800
  · exact C301 p (by omega) c301 x0 x1 x2
  by_cases c801 : p ≤ 1300
  · exact C801 p (by omega) c801 x0 x1 x2
  by_cases c1301 : p ≤ 1800
  · exact C1301 p (by omega) c1301 x0 x1 x2
  by_cases c1801 : p ≤ 2300
  · exact C1801 p (by omega) c1801 x0 x1 x2
  by_cases c2301 : p ≤ 2800
  · exact C2301 p (by omega) c2301 x0 x1 x2
  exact C2801 p (by omega) h2 x0 x1 x2
