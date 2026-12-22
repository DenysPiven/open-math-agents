import OMAReductions.R_oeis_a078611_R2_H1_R1

open  OMA.R_oeis_a078611_R2_H1_R1 in
theorem OMA.k (p k : ℕ) (h : 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := ⟨k, h⟩


namespace OMA.Sol_oeis_a078611_R2_H1_R1_H2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3001 : ∀ p : ℕ, 3001 ≤ p → p ≤ 3500 → p % 4 = 1 → p.Prime → 3 < p → 
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  intro p h1 h2 x0 x1 x2
  interval_cases p <;> first | (absurd x0; decide; done) | (absurd x1; norm_num; done) | skip
  exacts [OMA.k _ 48, OMA.k _ 84, OMA.k _ 42, OMA.k _ 12, OMA.k _ 60, OMA.k _ 48, OMA.k _ 60,
    OMA.k _ 42, OMA.k _ 54, OMA.k _ 48, OMA.k _ 72, OMA.k _ 42, OMA.k _ 36, OMA.k _ 30, OMA.k _ 42,
    OMA.k _ 66, OMA.k _ 66, OMA.k _ 30, OMA.k _ 6, OMA.k _ 30, OMA.k _ 30, OMA.k _ 60, OMA.k _ 18,
    OMA.k _ 54, OMA.k _ 114, OMA.k _ 42, OMA.k _ 84, OMA.k _ 72, OMA.k _ 78]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3501 : ∀ p : ℕ, 3501 ≤ p → p ≤ 4000 → p % 4 = 1 → p.Prime → 3 < p → 
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  intro p h1 h2 x0 x1 x2
  interval_cases p <;> first | (absurd x1; norm_num; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 54, OMA.k _ 12, OMA.k _ 6, OMA.k _ 30, OMA.k _ 24, OMA.k _ 42, OMA.k _ 66,
    OMA.k _ 30, OMA.k _ 60, OMA.k _ 6, OMA.k _ 36, OMA.k _ 84, OMA.k _ 126, OMA.k _ 78, OMA.k _ 18,
    OMA.k _ 6, OMA.k _ 42, OMA.k _ 78, OMA.k _ 54, OMA.k _ 36, OMA.k _ 42, OMA.k _ 30, OMA.k _ 114,
    OMA.k _ 30, OMA.k _ 30, OMA.k _ 42, OMA.k _ 6, OMA.k _ 18, OMA.k _ 60]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4001 : ∀ p : ℕ, 4001 ≤ p → p ≤ 4500 → p % 4 = 1 → p.Prime → 3 < p → 
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  intro p h1 h2 x0 x1 x2
  interval_cases p <;> first | (absurd x0; decide; done) | (absurd x1; norm_num; done) | skip
  exacts [OMA.k _ 12, OMA.k _ 6, OMA.k _ 78, OMA.k _ 30, OMA.k _ 36, OMA.k _ 54, OMA.k _ 36,
    OMA.k _ 30, OMA.k _ 6, OMA.k _ 24, OMA.k _ 84, OMA.k _ 24, OMA.k _ 42, OMA.k _ 204, OMA.k _ 12,
    OMA.k _ 12, OMA.k _ 36, OMA.k _ 102, OMA.k _ 54, OMA.k _ 48, OMA.k _ 66, OMA.k _ 54,
    OMA.k _ 60, OMA.k _ 84, OMA.k _ 24, OMA.k _ 24, OMA.k _ 12, OMA.k _ 30, OMA.k _ 78, OMA.k _ 6,
    OMA.k _ 192, OMA.k _ 30]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4501 : ∀ p : ℕ, 4501 ≤ p → p ≤ 5000 → p % 4 = 1 → p.Prime → 3 < p → 
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  intro p h1 h2 x0 x1 x2
  interval_cases p <;> first | (absurd x1; norm_num; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 6, OMA.k _ 66, OMA.k _ 42, OMA.k _ 42, OMA.k _ 6, OMA.k _ 18, OMA.k _ 54,
    OMA.k _ 102, OMA.k _ 6, OMA.k _ 30, OMA.k _ 30, OMA.k _ 72, OMA.k _ 54, OMA.k _ 168, OMA.k _ 6,
    OMA.k _ 12, OMA.k _ 90, OMA.k _ 114, OMA.k _ 48, OMA.k _ 60, OMA.k _ 198, OMA.k _ 48,
    OMA.k _ 24, OMA.k _ 6, OMA.k _ 54, OMA.k _ 18, OMA.k _ 30, OMA.k _ 6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5001 : ∀ p : ℕ, 5001 ≤ p → p ≤ 5500 → p % 4 = 1 → p.Prime → 3 < p → 
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  intro p h1 h2 x0 x1 x2
  interval_cases p <;> first | (absurd x1; norm_num; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 42, OMA.k _ 18, OMA.k _ 90, OMA.k _ 72, OMA.k _ 78, OMA.k _ 6, OMA.k _ 144,
    OMA.k _ 42, OMA.k _ 30, OMA.k _ 198, OMA.k _ 114, OMA.k _ 66, OMA.k _ 72, OMA.k _ 36,
    OMA.k _ 162, OMA.k _ 36, OMA.k _ 72, OMA.k _ 54, OMA.k _ 102, OMA.k _ 6, OMA.k _ 6, OMA.k _ 24,
    OMA.k _ 6, OMA.k _ 42, OMA.k _ 30, OMA.k _ 6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5501 : ∀ p : ℕ, 5501 ≤ p → p ≤ 6000 → p % 4 = 1 → p.Prime → 3 < p → 
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  intro p h1 h2 x0 x1 x2
  interval_cases p <;> first | (absurd x0; decide; done) | (absurd x1; norm_num; done) | skip
  exacts [OMA.k _ 18, OMA.k _ 42, OMA.k _ 126, OMA.k _ 12, OMA.k _ 66, OMA.k _ 60, OMA.k _ 18,
    OMA.k _ 6, OMA.k _ 84, OMA.k _ 138, OMA.k _ 48, OMA.k _ 24, OMA.k _ 42, OMA.k _ 24, OMA.k _ 54,
    OMA.k _ 72, OMA.k _ 90, OMA.k _ 60, OMA.k _ 30, OMA.k _ 30, OMA.k _ 48, OMA.k _ 66, OMA.k _ 18,
    OMA.k _ 12, OMA.k _ 42, OMA.k _ 30, OMA.k _ 84, OMA.k _ 120]

end OMA.Sol_oeis_a078611_R2_H1_R1_H2

open OMA.Sol_oeis_a078611_R2_H1_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a078611_R2_H1_R1.H2 := by
  intro p h1 h2 x0 x1 x2
  by_cases c3001 : p ≤ 3500
  · exact C3001 p (by omega) c3001 x0 x1 x2
  by_cases c3501 : p ≤ 4000
  · exact C3501 p (by omega) c3501 x0 x1 x2
  by_cases c4001 : p ≤ 4500
  · exact C4001 p (by omega) c4001 x0 x1 x2
  by_cases c4501 : p ≤ 5000
  · exact C4501 p (by omega) c4501 x0 x1 x2
  by_cases c5001 : p ≤ 5500
  · exact C5001 p (by omega) c5001 x0 x1 x2
  exact C5501 p (by omega) h2 x0 x1 x2
