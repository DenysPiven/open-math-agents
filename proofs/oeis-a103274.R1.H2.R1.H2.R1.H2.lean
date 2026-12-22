import OMAReductions.R_oeis_a103274_R1_H2_R1_H2_R1
import Mathlib

open  OMA.R_oeis_a103274_R1_H2_R1_H2_R1 in
theorem OMA.k (p q r : ℕ) (h : q.Prime ∧ r.Prime ∧ p = 2 * q + r := by refine ⟨by norm_num, by norm_num, by norm_num⟩) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := ⟨q, r, h⟩


namespace OMA.Sol_oeis_a103274_R1_H2_R1_H2_R1_H2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3001 : ∀ p : ℕ, 3001 ≤ p → p ≤ 3500 → p.Prime → 
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 19 2963, OMA.k _ 5 3001, OMA.k _ 31 2957, OMA.k _ 2 3019, OMA.k _ 7 3023,
    OMA.k _ 2 3037, OMA.k _ 13 3023, OMA.k _ 19 3023, OMA.k _ 3 3061, OMA.k _ 19 3041,
    OMA.k _ 2 3079, OMA.k _ 3 3083, OMA.k _ 13 3083, OMA.k _ 5 3109, OMA.k _ 19 3083,
    OMA.k _ 29 3079, OMA.k _ 13 3137, OMA.k _ 2 3163, OMA.k _ 3 3163, OMA.k _ 7 3167,
    OMA.k _ 3 3181, OMA.k _ 2 3187, OMA.k _ 11 3181, OMA.k _ 3 3203, OMA.k _ 7 3203,
    OMA.k _ 2 3217, OMA.k _ 13 3203, OMA.k _ 11 3229, OMA.k _ 31 3191, OMA.k _ 2 3253,
    OMA.k _ 3 3253, OMA.k _ 7 3257, OMA.k _ 23 3253, OMA.k _ 67 3167, OMA.k _ 3 3301,
    OMA.k _ 3 3307, OMA.k _ 3 3313, OMA.k _ 2 3319, OMA.k _ 3 3323, OMA.k _ 37 3257,
    OMA.k _ 7 3329, OMA.k _ 2 3343, OMA.k _ 23 3313, OMA.k _ 7 3347, OMA.k _ 5 3361,
    OMA.k _ 7 3359, OMA.k _ 23 3343, OMA.k _ 31 3329, OMA.k _ 17 3373, OMA.k _ 3 3407,
    OMA.k _ 13 3407, OMA.k _ 29 3391, OMA.k _ 43 3371, OMA.k _ 2 3457, OMA.k _ 3 3457,
    OMA.k _ 2 3463, OMA.k _ 3 3463, OMA.k _ 11 3469, OMA.k _ 19 3461]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3501 : ∀ p : ℕ, 3501 ≤ p → p ≤ 4000 → p.Prime → 
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 31 3449, OMA.k _ 3 3511, OMA.k _ 5 3517, OMA.k _ 19 3491, OMA.k _ 2 3529,
    OMA.k _ 3 3533, OMA.k _ 7 3527, OMA.k _ 3 3541, OMA.k _ 5 3547, OMA.k _ 13 3533,
    OMA.k _ 7 3557, OMA.k _ 5 3571, OMA.k _ 13 3557, OMA.k _ 5 3583, OMA.k _ 7 3593,
    OMA.k _ 3 3607, OMA.k _ 2 3613, OMA.k _ 3 3617, OMA.k _ 7 3617, OMA.k _ 3 3631, OMA.k _ 3 3637,
    OMA.k _ 11 3637, OMA.k _ 17 3637, OMA.k _ 7 3659, OMA.k _ 2 3673, OMA.k _ 7 3677,
    OMA.k _ 3 3691, OMA.k _ 2 3697, OMA.k _ 19 3671, OMA.k _ 5 3709, OMA.k _ 13 3701,
    OMA.k _ 3 3727, OMA.k _ 3 3733, OMA.k _ 11 3739, OMA.k _ 3 3761, OMA.k _ 73 3623,
    OMA.k _ 5 3769, OMA.k _ 7 3779, OMA.k _ 2 3793, OMA.k _ 3 3797, OMA.k _ 41 3739,
    OMA.k _ 13 3797, OMA.k _ 5 3823, OMA.k _ 7 3833, OMA.k _ 2 3847, OMA.k _ 3 3847,
    OMA.k _ 5 3853, OMA.k _ 7 3863, OMA.k _ 2 3877, OMA.k _ 13 3863, OMA.k _ 13 3881,
    OMA.k _ 2 3907, OMA.k _ 3 3911, OMA.k _ 19 3881, OMA.k _ 2 3919, OMA.k _ 3 3923,
    OMA.k _ 7 3917, OMA.k _ 7 3929, OMA.k _ 2 3943, OMA.k _ 19 3929, OMA.k _ 11 3967]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4001 : ∀ p : ℕ, 4001 ≤ p → p ≤ 4500 → p.Prime → 
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 17 3967, OMA.k _ 7 3989, OMA.k _ 2 4003, OMA.k _ 3 4007, OMA.k _ 3 4013,
    OMA.k _ 7 4007, OMA.k _ 3 4021, OMA.k _ 11 4027, OMA.k _ 19 4013, OMA.k _ 3 4051,
    OMA.k _ 11 4051, OMA.k _ 3 4073, OMA.k _ 17 4057, OMA.k _ 7 4079, OMA.k _ 3 4093,
    OMA.k _ 19 4073, OMA.k _ 17 4093, OMA.k _ 19 4091, OMA.k _ 2 4129, OMA.k _ 3 4133,
    OMA.k _ 7 4139, OMA.k _ 2 4153, OMA.k _ 3 4153, OMA.k _ 19 4139, OMA.k _ 31 4139,
    OMA.k _ 5 4201, OMA.k _ 3 4211, OMA.k _ 31 4157, OMA.k _ 5 4219, OMA.k _ 7 4217,
    OMA.k _ 5 4231, OMA.k _ 7 4229, OMA.k _ 5 4243, OMA.k _ 3 4253, OMA.k _ 61 4139,
    OMA.k _ 5 4261, OMA.k _ 7 4259, OMA.k _ 5 4273, OMA.k _ 3 4283, OMA.k _ 7 4283,
    OMA.k _ 19 4289, OMA.k _ 5 4327, OMA.k _ 43 4253, OMA.k _ 5 4339, OMA.k _ 37 4283,
    OMA.k _ 3 4357, OMA.k _ 5 4363, OMA.k _ 17 4357, OMA.k _ 3 4391, OMA.k _ 23 4363,
    OMA.k _ 29 4363, OMA.k _ 7 4409, OMA.k _ 79 4283, OMA.k _ 3 4441, OMA.k _ 2 4447,
    OMA.k _ 3 4451, OMA.k _ 3 4457, OMA.k _ 17 4447, OMA.k _ 13 4457, OMA.k _ 5 4483]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4501 : ∀ p : ℕ, 4501 ≤ p → p ≤ 5000 → p.Prime → 
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 7 4493, OMA.k _ 3 4507, OMA.k _ 2 4513, OMA.k _ 3 4513, OMA.k _ 2 4519,
    OMA.k _ 17 4513, OMA.k _ 13 4523, OMA.k _ 7 4547, OMA.k _ 3 4561, OMA.k _ 11 4561,
    OMA.k _ 37 4517, OMA.k _ 3 4591, OMA.k _ 3 4597, OMA.k _ 19 4583, OMA.k _ 17 4603,
    OMA.k _ 61 4517, OMA.k _ 2 4639, OMA.k _ 3 4643, OMA.k _ 7 4637, OMA.k _ 3 4651,
    OMA.k _ 3 4657, OMA.k _ 5 4663, OMA.k _ 3 4673, OMA.k _ 17 4657, OMA.k _ 23 4657,
    OMA.k _ 29 4663, OMA.k _ 37 4649, OMA.k _ 3 4723, OMA.k _ 2 4729, OMA.k _ 11 4729,
    OMA.k _ 13 4733, OMA.k _ 31 4721, OMA.k _ 2 4783, OMA.k _ 3 4783, OMA.k _ 2 4789,
    OMA.k _ 3 4793, OMA.k _ 7 4787, OMA.k _ 7 4799, OMA.k _ 2 4813, OMA.k _ 7 4817,
    OMA.k _ 31 4799, OMA.k _ 5 4861, OMA.k _ 3 4871, OMA.k _ 29 4831, OMA.k _ 7 4889,
    OMA.k _ 3 4903, OMA.k _ 5 4909, OMA.k _ 11 4909, OMA.k _ 7 4919, OMA.k _ 2 4933,
    OMA.k _ 3 4937, OMA.k _ 7 4937, OMA.k _ 3 4951, OMA.k _ 5 4957, OMA.k _ 13 4943,
    OMA.k _ 2 4969, OMA.k _ 7 4973, OMA.k _ 3 4987, OMA.k _ 3 4993]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5001 : ∀ p : ℕ, 5001 ≤ p → p ≤ 5500 → p.Prime → 
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 2 4999, OMA.k _ 3 5003, OMA.k _ 19 4973, OMA.k _ 5 5011, OMA.k _ 7 5009,
    OMA.k _ 23 4993, OMA.k _ 29 4993, OMA.k _ 19 5021, OMA.k _ 13 5051, OMA.k _ 2 5077,
    OMA.k _ 3 5081, OMA.k _ 11 5077, OMA.k _ 7 5087, OMA.k _ 3 5101, OMA.k _ 3 5107,
    OMA.k _ 3 5113, OMA.k _ 17 5113, OMA.k _ 3 5147, OMA.k _ 7 5153, OMA.k _ 2 5167,
    OMA.k _ 13 5153, OMA.k _ 5 5179, OMA.k _ 13 5171, OMA.k _ 19 5171, OMA.k _ 19 5189,
    OMA.k _ 2 5227, OMA.k _ 3 5227, OMA.k _ 2 5233, OMA.k _ 17 5227, OMA.k _ 23 5227,
    OMA.k _ 3 5273, OMA.k _ 67 5147, OMA.k _ 59 5179, OMA.k _ 3 5297, OMA.k _ 3 5303,
    OMA.k _ 7 5309, OMA.k _ 5 5323, OMA.k _ 7 5333, OMA.k _ 2 5347, OMA.k _ 17 5347,
    OMA.k _ 3 5381, OMA.k _ 3 5387, OMA.k _ 3 5393, OMA.k _ 7 5393, OMA.k _ 3 5407, OMA.k _ 2 5413,
    OMA.k _ 3 5413, OMA.k _ 7 5417, OMA.k _ 3 5431, OMA.k _ 2 5437, OMA.k _ 3 5437, OMA.k _ 3 5443,
    OMA.k _ 11 5449, OMA.k _ 3 5471, OMA.k _ 19 5441, OMA.k _ 2 5479]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5501 : ∀ p : ℕ, 5501 ≤ p → p ≤ 6000 → p.Prime → 
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 11 5479, OMA.k _ 13 5477, OMA.k _ 2 5503, OMA.k _ 41 5437, OMA.k _ 7 5507,
    OMA.k _ 3 5521, OMA.k _ 2 5527, OMA.k _ 13 5531, OMA.k _ 3 5557, OMA.k _ 3 5563,
    OMA.k _ 2 5569, OMA.k _ 31 5519, OMA.k _ 5 5581, OMA.k _ 61 5501, OMA.k _ 29 5581,
    OMA.k _ 61 5519, OMA.k _ 3 5641, OMA.k _ 2 5647, OMA.k _ 3 5647, OMA.k _ 2 5653,
    OMA.k _ 3 5653, OMA.k _ 5 5659, OMA.k _ 7 5669, OMA.k _ 3 5683, OMA.k _ 2 5689,
    OMA.k _ 31 5639, OMA.k _ 5 5701, OMA.k _ 3 5711, OMA.k _ 13 5711, OMA.k _ 2 5737,
    OMA.k _ 3 5737, OMA.k _ 3 5743, OMA.k _ 19 5741, OMA.k _ 2 5779, OMA.k _ 37 5717,
    OMA.k _ 5 5791, OMA.k _ 3 5801, OMA.k _ 3 5807, OMA.k _ 7 5807, OMA.k _ 3 5821,
    OMA.k _ 13 5813, OMA.k _ 2 5839, OMA.k _ 3 5843, OMA.k _ 19 5813, OMA.k _ 3 5851,
    OMA.k _ 2 5857, OMA.k _ 3 5861, OMA.k _ 13 5843, OMA.k _ 5 5869, OMA.k _ 7 5867,
    OMA.k _ 23 5851, OMA.k _ 3 5897, OMA.k _ 13 5897, OMA.k _ 2 5923, OMA.k _ 29 5881,
    OMA.k _ 7 5939, OMA.k _ 29 5923, OMA.k _ 3 5981]

end OMA.Sol_oeis_a103274_R1_H2_R1_H2_R1_H2

open OMA.Sol_oeis_a103274_R1_H2_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a103274_R1_H2_R1_H2_R1.H2 := by
  intro p h1 h2 x0
  by_cases c3001 : p ≤ 3500
  · exact C3001 p (by omega) c3001 x0
  by_cases c3501 : p ≤ 4000
  · exact C3501 p (by omega) c3501 x0
  by_cases c4001 : p ≤ 4500
  · exact C4001 p (by omega) c4001 x0
  by_cases c4501 : p ≤ 5000
  · exact C4501 p (by omega) c4501 x0
  by_cases c5001 : p ≤ 5500
  · exact C5001 p (by omega) c5001 x0
  exact C5501 p (by omega) h2 x0
