import OMAReductions.R_oeis_a078496_R1_H2_R1
import Mathlib

open  OMA.R_oeis_a078496_R1_H2_R1 in
theorem OMA.k (n p : ℕ) (h : p < n ∧ p.Prime ∧ (2*n-p).Prime := by refine ⟨by norm_num, by norm_num, by norm_num⟩) :
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := ⟨p, h⟩


namespace OMA.Sol_oeis_a078496_R1_H2_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C9796 : ∀ n : ℕ, 9796 ≤ n → n ≤ 10295 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 9767, OMA.k _ 9739, OMA.k _ 9733, OMA.k _ 9787, OMA.k _ 9743, OMA.k _ 9791,
    OMA.k _ 9623, OMA.k _ 9791, OMA.k _ 9817, OMA.k _ 9859, OMA.k _ 9859, OMA.k _ 9851,
    OMA.k _ 9871, OMA.k _ 9883, OMA.k _ 9839, OMA.k _ 9851, OMA.k _ 9769, OMA.k _ 9803,
    OMA.k _ 9931, OMA.k _ 9661, OMA.k _ 9907, OMA.k _ 9923, OMA.k _ 9949, OMA.k _ 10007,
    OMA.k _ 10009, OMA.k _ 9941, OMA.k _ 9941, OMA.k _ 10039, OMA.k _ 10067, OMA.k _ 10079,
    OMA.k _ 10009, OMA.k _ 10039, OMA.k _ 10067, OMA.k _ 9949, OMA.k _ 10103, OMA.k _ 10067,
    OMA.k _ 10039, OMA.k _ 10139, OMA.k _ 10141, OMA.k _ 10133, OMA.k _ 10091, OMA.k _ 10111,
    OMA.k _ 10169, OMA.k _ 10163, OMA.k _ 10169, OMA.k _ 10193, OMA.k _ 10009, OMA.k _ 10223,
    OMA.k _ 10247, OMA.k _ 10247, OMA.k _ 10177, OMA.k _ 10253, OMA.k _ 10243, OMA.k _ 10247]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10296 : ∀ n : ℕ, 10296 ≤ n → n ≤ 10795 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 10289, OMA.k _ 10273, OMA.k _ 10289, OMA.k _ 10273, OMA.k _ 10271, OMA.k _ 10267,
    OMA.k _ 10331, OMA.k _ 10259, OMA.k _ 9883, OMA.k _ 10141, OMA.k _ 10253, OMA.k _ 10369,
    OMA.k _ 10391, OMA.k _ 10399, OMA.k _ 10337, OMA.k _ 10429, OMA.k _ 10427, OMA.k _ 10321,
    OMA.k _ 10427, OMA.k _ 10453, OMA.k _ 10343, OMA.k _ 10391, OMA.k _ 10273, OMA.k _ 10459,
    OMA.k _ 10499, OMA.k _ 10399, OMA.k _ 10529, OMA.k _ 10477, OMA.k _ 10487, OMA.k _ 10567,
    OMA.k _ 10589, OMA.k _ 10601, OMA.k _ 10559, OMA.k _ 10597, OMA.k _ 10529, OMA.k _ 10627,
    OMA.k _ 10639, OMA.k _ 10651, OMA.k _ 10639, OMA.k _ 10601, OMA.k _ 10663, OMA.k _ 10601,
    OMA.k _ 10559, OMA.k _ 10651, OMA.k _ 10657, OMA.k _ 10687, OMA.k _ 10667, OMA.k _ 10631,
    OMA.k _ 10639, OMA.k _ 10753, OMA.k _ 10709, OMA.k _ 10711]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10796 : ∀ n : ℕ, 10796 ≤ n → n ≤ 11295 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 10739, OMA.k _ 10771, OMA.k _ 10771, OMA.k _ 10691, OMA.k _ 10847, OMA.k _ 10781,
    OMA.k _ 10831, OMA.k _ 10831, OMA.k _ 10739, OMA.k _ 10799, OMA.k _ 10789, OMA.k _ 10867,
    OMA.k _ 10861, OMA.k _ 10847, OMA.k _ 10891, OMA.k _ 10781, OMA.k _ 10867, OMA.k _ 10889,
    OMA.k _ 10889, OMA.k _ 10903, OMA.k _ 10939, OMA.k _ 10979, OMA.k _ 10937, OMA.k _ 10837,
    OMA.k _ 11027, OMA.k _ 11047, OMA.k _ 10979, OMA.k _ 11059, OMA.k _ 11047, OMA.k _ 11057,
    OMA.k _ 11069, OMA.k _ 10987, OMA.k _ 11057, OMA.k _ 10987, OMA.k _ 11113, OMA.k _ 11059,
    OMA.k _ 11057, OMA.k _ 11149, OMA.k _ 11069, OMA.k _ 11149, OMA.k _ 11093, OMA.k _ 11083,
    OMA.k _ 11057, OMA.k _ 11161, OMA.k _ 11213, OMA.k _ 11173, OMA.k _ 11197, OMA.k _ 11243,
    OMA.k _ 11177, OMA.k _ 11159, OMA.k _ 11257]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C11296 : ∀ n : ℕ, 11296 ≤ n → n ≤ 11795 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 11287, OMA.k _ 11239, OMA.k _ 11251, OMA.k _ 11273, OMA.k _ 11161, OMA.k _ 11279,
    OMA.k _ 11239, OMA.k _ 11159, OMA.k _ 11329, OMA.k _ 11087, OMA.k _ 11351, OMA.k _ 11399,
    OMA.k _ 11399, OMA.k _ 11383, OMA.k _ 11383, OMA.k _ 11423, OMA.k _ 11443, OMA.k _ 11423,
    OMA.k _ 11447, OMA.k _ 11399, OMA.k _ 11251, OMA.k _ 11491, OMA.k _ 11329, OMA.k _ 11489,
    OMA.k _ 11503, OMA.k _ 11519, OMA.k _ 11383, OMA.k _ 11369, OMA.k _ 11497, OMA.k _ 11497,
    OMA.k _ 11411, OMA.k _ 11503, OMA.k _ 11411, OMA.k _ 11549, OMA.k _ 11633, OMA.k _ 11527,
    OMA.k _ 11579, OMA.k _ 11677, OMA.k _ 11681, OMA.k _ 11443, OMA.k _ 11657, OMA.k _ 11617,
    OMA.k _ 11719, OMA.k _ 11527, OMA.k _ 11657, OMA.k _ 11731, OMA.k _ 11777, OMA.k _ 11777]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C11796 : ∀ n : ℕ, 11796 ≤ n → n ≤ 12000 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 11789, OMA.k _ 11801, OMA.k _ 11717, OMA.k _ 11779, OMA.k _ 11821, OMA.k _ 11681,
    OMA.k _ 11827, OMA.k _ 11719, OMA.k _ 11839, OMA.k _ 11831, OMA.k _ 11833, OMA.k _ 11867,
    OMA.k _ 11897, OMA.k _ 11831, OMA.k _ 11887, OMA.k _ 11867, OMA.k _ 11927, OMA.k _ 11909,
    OMA.k _ 11923, OMA.k _ 11863, OMA.k _ 11821, OMA.k _ 11927, OMA.k _ 11833, OMA.k _ 11813,
    OMA.k _ 11933]

end OMA.Sol_oeis_a078496_R1_H2_R1_H1

open OMA.Sol_oeis_a078496_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a078496_R1_H2_R1.H1 := by
  intro n h1 h2 x0
  by_cases c9796 : n ≤ 10295
  · exact C9796 n (by omega) c9796 x0
  by_cases c10296 : n ≤ 10795
  · exact C10296 n (by omega) c10296 x0
  by_cases c10796 : n ≤ 11295
  · exact C10796 n (by omega) c10796 x0
  by_cases c11296 : n ≤ 11795
  · exact C11296 n (by omega) c11296 x0
  exact C11796 n (by omega) h2 x0
