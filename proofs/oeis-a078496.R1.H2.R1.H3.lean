import OMAReductions.R_oeis_a078496_R1_H2_R1
import Mathlib

open  OMA.R_oeis_a078496_R1_H2_R1 in
theorem OMA.k (n p : ℕ) (h : p < n ∧ p.Prime ∧ (2*n-p).Prime := by refine ⟨by norm_num, by norm_num, by norm_num⟩) :
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := ⟨p, h⟩


namespace OMA.Sol_oeis_a078496_R1_H2_R1_H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C15001 : ∀ n : ℕ, 15001 ≤ n → n ≤ 15500 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 14887, OMA.k _ 14957, OMA.k _ 14923, OMA.k _ 14969, OMA.k _ 15031, OMA.k _ 14947,
    OMA.k _ 15053, OMA.k _ 15017, OMA.k _ 15061, OMA.k _ 15053, OMA.k _ 15083, OMA.k _ 14983,
    OMA.k _ 15101, OMA.k _ 15101, OMA.k _ 15091, OMA.k _ 15137, OMA.k _ 15149, OMA.k _ 15083,
    OMA.k _ 15061, OMA.k _ 15187, OMA.k _ 15139, OMA.k _ 15193, OMA.k _ 15077, OMA.k _ 15137,
    OMA.k _ 15193, OMA.k _ 15241, OMA.k _ 15227, OMA.k _ 15161, OMA.k _ 15193, OMA.k _ 15241,
    OMA.k _ 15173, OMA.k _ 15271, OMA.k _ 15269, OMA.k _ 15241, OMA.k _ 15307, OMA.k _ 15307,
    OMA.k _ 15299, OMA.k _ 15313, OMA.k _ 15307, OMA.k _ 15149, OMA.k _ 15349, OMA.k _ 15319,
    OMA.k _ 15287, OMA.k _ 15299, OMA.k _ 15331, OMA.k _ 15359, OMA.k _ 15383, OMA.k _ 15361,
    OMA.k _ 15427, OMA.k _ 15413, OMA.k _ 15391, OMA.k _ 15173, OMA.k _ 15461, OMA.k _ 15377,
    OMA.k _ 15427, OMA.k _ 15467]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C15501 : ∀ n : ℕ, 15501 ≤ n → n ≤ 16000 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 15439, OMA.k _ 15473, OMA.k _ 15439, OMA.k _ 15473, OMA.k _ 15511, OMA.k _ 15497,
    OMA.k _ 15413, OMA.k _ 15559, OMA.k _ 15583, OMA.k _ 15427, OMA.k _ 15559, OMA.k _ 15527,
    OMA.k _ 15551, OMA.k _ 15619, OMA.k _ 15527, OMA.k _ 15619, OMA.k _ 15643, OMA.k _ 15607,
    OMA.k _ 15581, OMA.k _ 15619, OMA.k _ 15629, OMA.k _ 15667, OMA.k _ 15671, OMA.k _ 15727,
    OMA.k _ 15683, OMA.k _ 15661, OMA.k _ 15737, OMA.k _ 15749, OMA.k _ 15761, OMA.k _ 15749,
    OMA.k _ 15667, OMA.k _ 15773, OMA.k _ 15791, OMA.k _ 15797, OMA.k _ 15737, OMA.k _ 15733,
    OMA.k _ 15787, OMA.k _ 15817, OMA.k _ 15817, OMA.k _ 15803, OMA.k _ 15803, OMA.k _ 15877,
    OMA.k _ 15889, OMA.k _ 15901, OMA.k _ 15907, OMA.k _ 15901, OMA.k _ 15887, OMA.k _ 15901,
    OMA.k _ 15791, OMA.k _ 15881, OMA.k _ 15913, OMA.k _ 15919]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C16001 : ∀ n : ℕ, 16001 ≤ n → n ≤ 16500 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 15809, OMA.k _ 15923, OMA.k _ 15877, OMA.k _ 15973, OMA.k _ 15803, OMA.k _ 16057,
    OMA.k _ 16061, OMA.k _ 15907, OMA.k _ 16007, OMA.k _ 16063, OMA.k _ 15959, OMA.k _ 16091,
    OMA.k _ 16067, OMA.k _ 16033, OMA.k _ 16067, OMA.k _ 16091, OMA.k _ 16033, OMA.k _ 16033,
    OMA.k _ 16073, OMA.k _ 16111, OMA.k _ 16067, OMA.k _ 16073, OMA.k _ 16217, OMA.k _ 16139,
    OMA.k _ 16189, OMA.k _ 16231, OMA.k _ 16187, OMA.k _ 16087, OMA.k _ 16183, OMA.k _ 16253,
    OMA.k _ 16217, OMA.k _ 16249, OMA.k _ 16267, OMA.k _ 16217, OMA.k _ 16301, OMA.k _ 16273,
    OMA.k _ 16087, OMA.k _ 16189, OMA.k _ 16369, OMA.k _ 16381, OMA.k _ 16361, OMA.k _ 16421,
    OMA.k _ 16319, OMA.k _ 16417, OMA.k _ 16421, OMA.k _ 16339, OMA.k _ 16381, OMA.k _ 16433,
    OMA.k _ 16481, OMA.k _ 16433]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C16501 : ∀ n : ℕ, 16501 ≤ n → n ≤ 17000 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 16477, OMA.k _ 16451, OMA.k _ 16487, OMA.k _ 16487, OMA.k _ 16519, OMA.k _ 16561,
    OMA.k _ 16453, OMA.k _ 16573, OMA.k _ 16553, OMA.k _ 16607, OMA.k _ 16451, OMA.k _ 16573,
    OMA.k _ 16607, OMA.k _ 16603, OMA.k _ 16573, OMA.k _ 16649, OMA.k _ 16319, OMA.k _ 16619,
    OMA.k _ 16657, OMA.k _ 16657, OMA.k _ 16619, OMA.k _ 16699, OMA.k _ 16651, OMA.k _ 16651,
    OMA.k _ 16477, OMA.k _ 16703, OMA.k _ 16763, OMA.k _ 16691, OMA.k _ 16763, OMA.k _ 16787,
    OMA.k _ 16759, OMA.k _ 16759, OMA.k _ 16811, OMA.k _ 16831, OMA.k _ 16829, OMA.k _ 16661,
    OMA.k _ 16871, OMA.k _ 16879, OMA.k _ 16879, OMA.k _ 16843, OMA.k _ 16883, OMA.k _ 16931,
    OMA.k _ 16787, OMA.k _ 16879, OMA.k _ 16937, OMA.k _ 16921, OMA.k _ 16981, OMA.k _ 16879]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C17001 : ∀ n : ℕ, 17001 ≤ n → n ≤ 17500 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 16993, OMA.k _ 16943, OMA.k _ 17021, OMA.k _ 17011, OMA.k _ 16943, OMA.k _ 17029,
    OMA.k _ 17041, OMA.k _ 17029, OMA.k _ 17047, OMA.k _ 17027, OMA.k _ 16871, OMA.k _ 17077,
    OMA.k _ 17027, OMA.k _ 16829, OMA.k _ 17107, OMA.k _ 17027, OMA.k _ 17077, OMA.k _ 17159,
    OMA.k _ 17027, OMA.k _ 17041, OMA.k _ 17167, OMA.k _ 17183, OMA.k _ 17077, OMA.k _ 16979,
    OMA.k _ 17137, OMA.k _ 17137, OMA.k _ 17231, OMA.k _ 17209, OMA.k _ 17257, OMA.k _ 17293,
    OMA.k _ 17291, OMA.k _ 17321, OMA.k _ 17189, OMA.k _ 17299, OMA.k _ 17231, OMA.k _ 17341,
    OMA.k _ 17257, OMA.k _ 17377, OMA.k _ 17291, OMA.k _ 17377, OMA.k _ 17207, OMA.k _ 17383,
    OMA.k _ 17351, OMA.k _ 17389, OMA.k _ 17419, OMA.k _ 17419, OMA.k _ 17431, OMA.k _ 17443,
    OMA.k _ 17333, OMA.k _ 17471, OMA.k _ 17477, OMA.k _ 17351, OMA.k _ 17443, OMA.k _ 17443]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C17501 : ∀ n : ℕ, 17501 ≤ n → n ≤ 18000 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 17467, OMA.k _ 17291, OMA.k _ 17509, OMA.k _ 17443, OMA.k _ 17539, OMA.k _ 17519,
    OMA.k _ 17489, OMA.k _ 17539, OMA.k _ 17387, OMA.k _ 17539, OMA.k _ 17489, OMA.k _ 17539,
    OMA.k _ 17597, OMA.k _ 17477, OMA.k _ 17581, OMA.k _ 17657, OMA.k _ 17579, OMA.k _ 17659,
    OMA.k _ 17623, OMA.k _ 17599, OMA.k _ 17669, OMA.k _ 17713, OMA.k _ 17657, OMA.k _ 17737,
    OMA.k _ 17683, OMA.k _ 17729, OMA.k _ 17669, OMA.k _ 17659, OMA.k _ 17657, OMA.k _ 17791,
    OMA.k _ 17783, OMA.k _ 17827, OMA.k _ 17839, OMA.k _ 17749, OMA.k _ 17851, OMA.k _ 17471,
    OMA.k _ 17747, OMA.k _ 17837, OMA.k _ 17863, OMA.k _ 17903, OMA.k _ 17749, OMA.k _ 17881,
    OMA.k _ 17921, OMA.k _ 17837, OMA.k _ 17929, OMA.k _ 17929, OMA.k _ 17911, OMA.k _ 17921,
    OMA.k _ 17783, OMA.k _ 17929]

end OMA.Sol_oeis_a078496_R1_H2_R1_H3

open OMA.Sol_oeis_a078496_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a078496_R1_H2_R1.H3 := by
  intro n h1 h2 x0
  by_cases c15001 : n ≤ 15500
  · exact C15001 n (by omega) c15001 x0
  by_cases c15501 : n ≤ 16000
  · exact C15501 n (by omega) c15501 x0
  by_cases c16001 : n ≤ 16500
  · exact C16001 n (by omega) c16001 x0
  by_cases c16501 : n ≤ 17000
  · exact C16501 n (by omega) c16501 x0
  by_cases c17001 : n ≤ 17500
  · exact C17001 n (by omega) c17001 x0
  exact C17501 n (by omega) h2 x0
