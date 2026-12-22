import OMAReductions.R_oeis_a078496_R1_H2_R1
import Mathlib

open  OMA.R_oeis_a078496_R1_H2_R1 in
theorem OMA.k (n p : ℕ) (h : p < n ∧ p.Prime ∧ (2*n-p).Prime := by refine ⟨by norm_num, by norm_num, by norm_num⟩) :
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := ⟨p, h⟩


namespace OMA.Sol_oeis_a078496_R1_H2_R1_H2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C12001 : ∀ n : ℕ, 12001 ≤ n → n ≤ 12500 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 11971, OMA.k _ 11981, OMA.k _ 11863, OMA.k _ 12011, OMA.k _ 12037, OMA.k _ 11941,
    OMA.k _ 12041, OMA.k _ 12049, OMA.k _ 12037, OMA.k _ 12041, OMA.k _ 12101, OMA.k _ 12007,
    OMA.k _ 12107, OMA.k _ 12041, OMA.k _ 11939, OMA.k _ 12101, OMA.k _ 12073, OMA.k _ 12119,
    OMA.k _ 12073, OMA.k _ 12143, OMA.k _ 12143, OMA.k _ 12049, OMA.k _ 12203, OMA.k _ 12227,
    OMA.k _ 12109, OMA.k _ 12239, OMA.k _ 12163, OMA.k _ 12203, OMA.k _ 12161, OMA.k _ 12253,
    OMA.k _ 12239, OMA.k _ 12277, OMA.k _ 12211, OMA.k _ 12269, OMA.k _ 12281, OMA.k _ 12277,
    OMA.k _ 12281, OMA.k _ 12289, OMA.k _ 12281, OMA.k _ 12301, OMA.k _ 12373, OMA.k _ 12329,
    OMA.k _ 12301, OMA.k _ 12347, OMA.k _ 12409, OMA.k _ 12409, OMA.k _ 12401, OMA.k _ 12391,
    OMA.k _ 12373, OMA.k _ 12377, OMA.k _ 12347, OMA.k _ 12457, OMA.k _ 12479, OMA.k _ 12491]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C12501 : ∀ n : ℕ, 12501 ≤ n → n ≤ 13000 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 12479, OMA.k _ 12433, OMA.k _ 12487, OMA.k _ 12413, OMA.k _ 12437, OMA.k _ 12379,
    OMA.k _ 12541, OMA.k _ 12517, OMA.k _ 12527, OMA.k _ 12553, OMA.k _ 12577, OMA.k _ 12577,
    OMA.k _ 12589, OMA.k _ 12569, OMA.k _ 12589, OMA.k _ 12601, OMA.k _ 12577, OMA.k _ 12611,
    OMA.k _ 12641, OMA.k _ 12647, OMA.k _ 12647, OMA.k _ 12653, OMA.k _ 12569, OMA.k _ 12637,
    OMA.k _ 12583, OMA.k _ 12527, OMA.k _ 12703, OMA.k _ 12721, OMA.k _ 12569, OMA.k _ 12547,
    OMA.k _ 12703, OMA.k _ 12763, OMA.k _ 12689, OMA.k _ 12757, OMA.k _ 12659, OMA.k _ 12743,
    OMA.k _ 12757, OMA.k _ 12739, OMA.k _ 12829, OMA.k _ 12799, OMA.k _ 12799, OMA.k _ 12743,
    OMA.k _ 12791, OMA.k _ 12841, OMA.k _ 12899, OMA.k _ 12911, OMA.k _ 12829, OMA.k _ 12893,
    OMA.k _ 12923, OMA.k _ 12923, OMA.k _ 12917, OMA.k _ 12841, OMA.k _ 12967, OMA.k _ 12799,
    OMA.k _ 12959]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C13001 : ∀ n : ℕ, 13001 ≤ n → n ≤ 13500 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 12959, OMA.k _ 12973, OMA.k _ 12911, OMA.k _ 12919, OMA.k _ 13003, OMA.k _ 12953,
    OMA.k _ 13037, OMA.k _ 12911, OMA.k _ 13033, OMA.k _ 13009, OMA.k _ 12979, OMA.k _ 13043,
    OMA.k _ 13001, OMA.k _ 13001, OMA.k _ 13103, OMA.k _ 13003, OMA.k _ 13043, OMA.k _ 13147,
    OMA.k _ 13109, OMA.k _ 13159, OMA.k _ 13171, OMA.k _ 13147, OMA.k _ 13043, OMA.k _ 13121,
    OMA.k _ 13171, OMA.k _ 13217, OMA.k _ 13151, OMA.k _ 13171, OMA.k _ 13187, OMA.k _ 13093,
    OMA.k _ 13183, OMA.k _ 13267, OMA.k _ 13291, OMA.k _ 13259, OMA.k _ 13177, OMA.k _ 13241,
    OMA.k _ 13217, OMA.k _ 13297, OMA.k _ 13337, OMA.k _ 13249, OMA.k _ 13337, OMA.k _ 13381,
    OMA.k _ 13381, OMA.k _ 13297, OMA.k _ 13229, OMA.k _ 13291, OMA.k _ 13151, OMA.k _ 13451,
    OMA.k _ 13457, OMA.k _ 13451, OMA.k _ 13441, OMA.k _ 13451, OMA.k _ 13421]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C13501 : ∀ n : ℕ, 13501 ≤ n → n ≤ 14000 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 13399, OMA.k _ 13469, OMA.k _ 13477, OMA.k _ 13487, OMA.k _ 13537, OMA.k _ 13463,
    OMA.k _ 13513, OMA.k _ 13567, OMA.k _ 13577, OMA.k _ 13487, OMA.k _ 13567, OMA.k _ 13597,
    OMA.k _ 13619, OMA.k _ 13627, OMA.k _ 13649, OMA.k _ 13669, OMA.k _ 13681, OMA.k _ 13619,
    OMA.k _ 13627, OMA.k _ 13613, OMA.k _ 13697, OMA.k _ 13693, OMA.k _ 13691, OMA.k _ 13687,
    OMA.k _ 13669, OMA.k _ 13721, OMA.k _ 13751, OMA.k _ 13729, OMA.k _ 13697, OMA.k _ 13763,
    OMA.k _ 13567, OMA.k _ 13757, OMA.k _ 13711, OMA.k _ 13799, OMA.k _ 13789, OMA.k _ 13799,
    OMA.k _ 13841, OMA.k _ 13597, OMA.k _ 13841, OMA.k _ 13759, OMA.k _ 13859, OMA.k _ 13751,
    OMA.k _ 13873, OMA.k _ 13901, OMA.k _ 13859, OMA.k _ 13879, OMA.k _ 13829, OMA.k _ 13903,
    OMA.k _ 13729, OMA.k _ 13901, OMA.k _ 13913, OMA.k _ 13597]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C14001 : ∀ n : ℕ, 14001 ≤ n → n ≤ 14500 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 13967, OMA.k _ 13879, OMA.k _ 13807, OMA.k _ 14009, OMA.k _ 13859, OMA.k _ 14033,
    OMA.k _ 13999, OMA.k _ 14009, OMA.k _ 13873, OMA.k _ 13997, OMA.k _ 14071, OMA.k _ 13963,
    OMA.k _ 13879, OMA.k _ 14057, OMA.k _ 13997, OMA.k _ 14149, OMA.k _ 14051, OMA.k _ 14173,
    OMA.k _ 14087, OMA.k _ 14149, OMA.k _ 14159, OMA.k _ 14177, OMA.k _ 14221, OMA.k _ 14221,
    OMA.k _ 14197, OMA.k _ 14159, OMA.k _ 14153, OMA.k _ 14197, OMA.k _ 14243, OMA.k _ 14293,
    OMA.k _ 14293, OMA.k _ 14327, OMA.k _ 14327, OMA.k _ 14347, OMA.k _ 14341, OMA.k _ 14281,
    OMA.k _ 14303, OMA.k _ 14407, OMA.k _ 14327, OMA.k _ 14401, OMA.k _ 14341, OMA.k _ 14303,
    OMA.k _ 14437, OMA.k _ 14419, OMA.k _ 14407, OMA.k _ 14387]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C14501 : ∀ n : ℕ, 14501 ≤ n → n ≤ 15000 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 14449, OMA.k _ 14489, OMA.k _ 14503, OMA.k _ 14447, OMA.k _ 14537, OMA.k _ 14537,
    OMA.k _ 14449, OMA.k _ 14551, OMA.k _ 14489, OMA.k _ 14533, OMA.k _ 14561, OMA.k _ 14557,
    OMA.k _ 14543, OMA.k _ 14621, OMA.k _ 14479, OMA.k _ 14627, OMA.k _ 14621, OMA.k _ 14593,
    OMA.k _ 14591, OMA.k _ 14639, OMA.k _ 14653, OMA.k _ 14657, OMA.k _ 14629, OMA.k _ 14621,
    OMA.k _ 14699, OMA.k _ 14683, OMA.k _ 14653, OMA.k _ 14723, OMA.k _ 14741, OMA.k _ 14747,
    OMA.k _ 14747, OMA.k _ 14737, OMA.k _ 14759, OMA.k _ 14737, OMA.k _ 14753, OMA.k _ 14767,
    OMA.k _ 14783, OMA.k _ 14713, OMA.k _ 14767, OMA.k _ 14783, OMA.k _ 14747, OMA.k _ 14779,
    OMA.k _ 14843, OMA.k _ 14851, OMA.k _ 14867, OMA.k _ 14851, OMA.k _ 14843, OMA.k _ 14843,
    OMA.k _ 14653, OMA.k _ 14827, OMA.k _ 14771, OMA.k _ 14821, OMA.k _ 14771, OMA.k _ 14897,
    OMA.k _ 14831, OMA.k _ 14827]

end OMA.Sol_oeis_a078496_R1_H2_R1_H2

open OMA.Sol_oeis_a078496_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a078496_R1_H2_R1.H2 := by
  intro n h1 h2 x0
  by_cases c12001 : n ≤ 12500
  · exact C12001 n (by omega) c12001 x0
  by_cases c12501 : n ≤ 13000
  · exact C12501 n (by omega) c12501 x0
  by_cases c13001 : n ≤ 13500
  · exact C13001 n (by omega) c13001 x0
  by_cases c13501 : n ≤ 14000
  · exact C13501 n (by omega) c13501 x0
  by_cases c14001 : n ≤ 14500
  · exact C14001 n (by omega) c14001 x0
  exact C14501 n (by omega) h2 x0
