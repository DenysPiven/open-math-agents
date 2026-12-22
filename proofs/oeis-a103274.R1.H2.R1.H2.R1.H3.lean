import OMAReductions.R_oeis_a103274_R1_H2_R1_H2_R1
import Mathlib

open  OMA.R_oeis_a103274_R1_H2_R1_H2_R1 in
theorem OMA.k (p q r : ℕ) (h : q.Prime ∧ r.Prime ∧ p = 2 * q + r := by refine ⟨by norm_num, by norm_num, by norm_num⟩) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := ⟨q, r, h⟩


namespace OMA.Sol_oeis_a103274_R1_H2_R1_H2_R1_H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6001 : ∀ p : ℕ, 6001 ≤ p → p ≤ 6500 → p.Prime → 
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 13 5981, OMA.k _ 2 6007, OMA.k _ 11 6007, OMA.k _ 13 6011, OMA.k _ 3 6037,
    OMA.k _ 2 6043, OMA.k _ 3 6047, OMA.k _ 7 6053, OMA.k _ 3 6067, OMA.k _ 3 6073, OMA.k _ 5 6079,
    OMA.k _ 19 6053, OMA.k _ 5 6091, OMA.k _ 11 6091, OMA.k _ 37 6047, OMA.k _ 5 6121,
    OMA.k _ 43 6047, OMA.k _ 5 6133, OMA.k _ 19 6113, OMA.k _ 31 6101, OMA.k _ 5 6163,
    OMA.k _ 17 6163, OMA.k _ 13 6173, OMA.k _ 2 6199, OMA.k _ 7 6197, OMA.k _ 3 6211,
    OMA.k _ 2 6217, OMA.k _ 13 6203, OMA.k _ 13 6221, OMA.k _ 5 6247, OMA.k _ 3 6257,
    OMA.k _ 3 6263, OMA.k _ 7 6257, OMA.k _ 3 6271, OMA.k _ 5 6277, OMA.k _ 11 6277,
    OMA.k _ 7 6287, OMA.k _ 5 6301, OMA.k _ 3 6311, OMA.k _ 3 6317, OMA.k _ 3 6323, OMA.k _ 7 6323,
    OMA.k _ 3 6337, OMA.k _ 5 6343, OMA.k _ 3 6353, OMA.k _ 19 6323, OMA.k _ 3 6361,
    OMA.k _ 3 6367, OMA.k _ 3 6373, OMA.k _ 5 6379, OMA.k _ 19 6359, OMA.k _ 31 6359,
    OMA.k _ 3 6421, OMA.k _ 11 6427, OMA.k _ 31 6389, OMA.k _ 73 6323, OMA.k _ 2 6469,
    OMA.k _ 61 6359, OMA.k _ 5 6481]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6501 : ∀ p : ℕ, 6501 ≤ p → p ≤ 7000 → p.Prime → 
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 47 6427, OMA.k _ 19 6491, OMA.k _ 13 6521, OMA.k _ 2 6547, OMA.k _ 3 6547,
    OMA.k _ 5 6553, OMA.k _ 3 6563, OMA.k _ 61 6449, OMA.k _ 3 6571, OMA.k _ 2 6577,
    OMA.k _ 11 6577, OMA.k _ 13 6581, OMA.k _ 19 6581, OMA.k _ 19 6599, OMA.k _ 17 6619,
    OMA.k _ 3 6653, OMA.k _ 31 6599, OMA.k _ 7 6659, OMA.k _ 3 6673, OMA.k _ 5 6679,
    OMA.k _ 19 6653, OMA.k _ 5 6691, OMA.k _ 7 6689, OMA.k _ 3 6703, OMA.k _ 5 6709,
    OMA.k _ 7 6719, OMA.k _ 2 6733, OMA.k _ 29 6703, OMA.k _ 13 6737, OMA.k _ 23 6733,
    OMA.k _ 31 6719, OMA.k _ 5 6781, OMA.k _ 7 6779, OMA.k _ 5 6793, OMA.k _ 31 6761,
    OMA.k _ 2 6823, OMA.k _ 3 6823, OMA.k _ 2 6829, OMA.k _ 7 6827, OMA.k _ 17 6823,
    OMA.k _ 3 6857, OMA.k _ 3 6863, OMA.k _ 7 6857, OMA.k _ 7 6869, OMA.k _ 29 6841,
    OMA.k _ 19 6869, OMA.k _ 2 6907, OMA.k _ 3 6911, OMA.k _ 53 6841, OMA.k _ 19 6911,
    OMA.k _ 5 6949, OMA.k _ 7 6947, OMA.k _ 3 6961, OMA.k _ 2 6967, OMA.k _ 3 6971, OMA.k _ 3 6977,
    OMA.k _ 7 6977, OMA.k _ 3 6991]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7001 : ∀ p : ℕ, 7001 ≤ p → p ≤ 7500 → p.Prime → 
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 2 6997, OMA.k _ 11 6991, OMA.k _ 3 7013, OMA.k _ 7 7013, OMA.k _ 13 7013,
    OMA.k _ 2 7039, OMA.k _ 7 7043, OMA.k _ 13 7043, OMA.k _ 5 7069, OMA.k _ 17 7069,
    OMA.k _ 3 7103, OMA.k _ 41 7039, OMA.k _ 3 7121, OMA.k _ 13 7103, OMA.k _ 11 7129,
    OMA.k _ 19 7121, OMA.k _ 13 7151, OMA.k _ 5 7177, OMA.k _ 3 7187, OMA.k _ 7 7193,
    OMA.k _ 2 7207, OMA.k _ 3 7207, OMA.k _ 3 7213, OMA.k _ 5 7219, OMA.k _ 13 7211,
    OMA.k _ 3 7237, OMA.k _ 2 7243, OMA.k _ 3 7247, OMA.k _ 23 7237, OMA.k _ 7 7283,
    OMA.k _ 5 7297, OMA.k _ 13 7283, OMA.k _ 7 7307, OMA.k _ 5 7321, OMA.k _ 13 7307,
    OMA.k _ 53 7243, OMA.k _ 61 7229, OMA.k _ 19 7331, OMA.k _ 31 7331, OMA.k _ 31 7349,
    OMA.k _ 3 7411, OMA.k _ 11 7411, OMA.k _ 17 7417, OMA.k _ 3 7451, OMA.k _ 13 7433,
    OMA.k _ 13 7451, OMA.k _ 2 7477, OMA.k _ 3 7481, OMA.k _ 19 7451, OMA.k _ 5 7489]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7501 : ∀ p : ℕ, 7501 ≤ p → p ≤ 8000 → p.Prime → 
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 13 7481, OMA.k _ 5 7507, OMA.k _ 3 7517, OMA.k _ 3 7523, OMA.k _ 7 7523,
    OMA.k _ 2 7537, OMA.k _ 3 7541, OMA.k _ 13 7523, OMA.k _ 5 7549, OMA.k _ 7 7547,
    OMA.k _ 7 7559, OMA.k _ 2 7573, OMA.k _ 3 7577, OMA.k _ 3 7583, OMA.k _ 7 7577, OMA.k _ 7 7589,
    OMA.k _ 2 7603, OMA.k _ 7 7607, OMA.k _ 31 7577, OMA.k _ 2 7639, OMA.k _ 3 7643,
    OMA.k _ 13 7643, OMA.k _ 2 7669, OMA.k _ 19 7643, OMA.k _ 3 7681, OMA.k _ 2 7687,
    OMA.k _ 13 7673, OMA.k _ 2 7699, OMA.k _ 7 7703, OMA.k _ 3 7717, OMA.k _ 2 7723,
    OMA.k _ 7 7727, OMA.k _ 13 7727, OMA.k _ 2 7753, OMA.k _ 3 7753, OMA.k _ 31 7727,
    OMA.k _ 2 7789, OMA.k _ 29 7759, OMA.k _ 3 7817, OMA.k _ 3 7823, OMA.k _ 41 7759,
    OMA.k _ 47 7759, OMA.k _ 7 7853, OMA.k _ 3 7867, OMA.k _ 2 7873, OMA.k _ 3 7873,
    OMA.k _ 2 7879, OMA.k _ 11 7879, OMA.k _ 3 7901, OMA.k _ 23 7873, OMA.k _ 13 7901,
    OMA.k _ 3 7927, OMA.k _ 2 7933, OMA.k _ 11 7927, OMA.k _ 7 7937, OMA.k _ 7 7949,
    OMA.k _ 37 7919]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8001 : ∀ p : ℕ, 8001 ≤ p → p ≤ 8500 → p.Prime → 
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 23 7963, OMA.k _ 31 7949, OMA.k _ 3 8011, OMA.k _ 11 8017, OMA.k _ 7 8039,
    OMA.k _ 3 8053, OMA.k _ 5 8059, OMA.k _ 11 8059, OMA.k _ 3 8081, OMA.k _ 103 7883,
    OMA.k _ 2 8089, OMA.k _ 7 8087, OMA.k _ 5 8101, OMA.k _ 3 8111, OMA.k _ 3 8117,
    OMA.k _ 23 8101, OMA.k _ 7 8147, OMA.k _ 3 8161, OMA.k _ 2 8167, OMA.k _ 31 8117,
    OMA.k _ 37 8117, OMA.k _ 19 8171, OMA.k _ 5 8209, OMA.k _ 37 8147, OMA.k _ 5 8221,
    OMA.k _ 7 8219, OMA.k _ 2 8233, OMA.k _ 3 8237, OMA.k _ 13 8237, OMA.k _ 3 8263,
    OMA.k _ 2 8269, OMA.k _ 7 8273, OMA.k _ 2 8287, OMA.k _ 3 8287, OMA.k _ 2 8293, OMA.k _ 7 8297,
    OMA.k _ 3 8311, OMA.k _ 19 8291, OMA.k _ 31 8291, OMA.k _ 5 8353, OMA.k _ 3 8363,
    OMA.k _ 7 8363, OMA.k _ 5 8377, OMA.k _ 13 8363, OMA.k _ 61 8297, OMA.k _ 2 8419,
    OMA.k _ 3 8423, OMA.k _ 31 8369, OMA.k _ 7 8429, OMA.k _ 2 8443, OMA.k _ 7 8447,
    OMA.k _ 3 8461]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8501 : ∀ p : ℕ, 8501 ≤ p → p ≤ 9000 → p.Prime → 
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 17 8467, OMA.k _ 23 8467, OMA.k _ 37 8447, OMA.k _ 3 8521, OMA.k _ 5 8527,
    OMA.k _ 13 8513, OMA.k _ 2 8539, OMA.k _ 13 8537, OMA.k _ 5 8563, OMA.k _ 19 8543,
    OMA.k _ 17 8563, OMA.k _ 13 8573, OMA.k _ 5 8599, OMA.k _ 7 8609, OMA.k _ 2 8623,
    OMA.k _ 3 8623, OMA.k _ 7 8627, OMA.k _ 3 8641, OMA.k _ 11 8641, OMA.k _ 3 8663,
    OMA.k _ 7 8663, OMA.k _ 2 8677, OMA.k _ 13 8663, OMA.k _ 2 8689, OMA.k _ 3 8693,
    OMA.k _ 7 8693, OMA.k _ 3 8707, OMA.k _ 3 8713, OMA.k _ 19 8693, OMA.k _ 3 8731,
    OMA.k _ 2 8737, OMA.k _ 3 8741, OMA.k _ 3 8747, OMA.k _ 7 8747, OMA.k _ 13 8753,
    OMA.k _ 2 8779, OMA.k _ 31 8741, OMA.k _ 2 8803, OMA.k _ 29 8761, OMA.k _ 7 8807,
    OMA.k _ 5 8821, OMA.k _ 3 8831, OMA.k _ 43 8753, OMA.k _ 5 8839, OMA.k _ 11 8839,
    OMA.k _ 7 8849, OMA.k _ 2 8863, OMA.k _ 13 8861, OMA.k _ 3 8887, OMA.k _ 31 8861,
    OMA.k _ 3 8923, OMA.k _ 2 8929, OMA.k _ 37 8867, OMA.k _ 5 8941, OMA.k _ 11 8941,
    OMA.k _ 3 8963, OMA.k _ 19 8933, OMA.k _ 29 8941]

end OMA.Sol_oeis_a103274_R1_H2_R1_H2_R1_H3

open OMA.Sol_oeis_a103274_R1_H2_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a103274_R1_H2_R1_H2_R1.H3 := by
  intro p h1 h2 x0
  by_cases c6001 : p ≤ 6500
  · exact C6001 p (by omega) c6001 x0
  by_cases c6501 : p ≤ 7000
  · exact C6501 p (by omega) c6501 x0
  by_cases c7001 : p ≤ 7500
  · exact C7001 p (by omega) c7001 x0
  by_cases c7501 : p ≤ 8000
  · exact C7501 p (by omega) c7501 x0
  by_cases c8001 : p ≤ 8500
  · exact C8001 p (by omega) c8001 x0
  exact C8501 p (by omega) h2 x0
