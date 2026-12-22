import OMAReductions.R_oeis_a393460_R1_H2_R1

import Mathlib

theorem OMA.k (n p r : ℕ) (h : p.Prime ∧ p < n ∧ (n - p) % 10 ≠ 0 ∧ OMA.S_oeis_a393460.reverseDigits (n - p) = r ∧
    r.Prime := by refine ⟨by norm_num, by norm_num, by norm_num, by decide, by norm_num⟩) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := ⟨p, h.1, h.2.1, h.2.2.1, h.2.2.2.1 ▸ h.2.2.2.2⟩



namespace OMA.Sol_oeis_a393460_R1_H2_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C101 : ∀ n : ℕ, 101 ≤ n → n ≤ 600 → Odd n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 3 89, OMA.k _ 2 101, OMA.k _ 7 89, OMA.k _ 3 401, OMA.k _ 2 701, OMA.k _ 5 601, 
    OMA.k _ 7 601, OMA.k _ 2 311, OMA.k _ 5 211, OMA.k _ 7 211, OMA.k _ 2 911, OMA.k _ 5 811, 
    OMA.k _ 7 811, OMA.k _ 2 521, OMA.k _ 5 421, OMA.k _ 3 821, OMA.k _ 2 131, OMA.k _ 2 331, 
    OMA.k _ 3 431, OMA.k _ 3 631, OMA.k _ 5 631, OMA.k _ 7 631, OMA.k _ 3 241, OMA.k _ 2 541, 
    OMA.k _ 3 641, OMA.k _ 2 941, OMA.k _ 2 151, OMA.k _ 3 251, OMA.k _ 5 251, OMA.k _ 2 751, 
    OMA.k _ 19 241, OMA.k _ 11 251, OMA.k _ 13 251, OMA.k _ 3 461, OMA.k _ 2 761, OMA.k _ 5 661, 
    OMA.k _ 7 661, OMA.k _ 3 271, OMA.k _ 2 571, OMA.k _ 7 271, OMA.k _ 2 971, OMA.k _ 2 181, 
    OMA.k _ 3 281, OMA.k _ 5 281, OMA.k _ 7 281, OMA.k _ 3 881, OMA.k _ 2 191, OMA.k _ 7 881, 
    OMA.k _ 3 491, OMA.k _ 3 691, OMA.k _ 2 991, OMA.k _ 7 691, OMA.k _ 11 491, OMA.k _ 11 691, 
    OMA.k _ 13 691, OMA.k _ 17 491, OMA.k _ 17 691, OMA.k _ 19 691, OMA.k _ 23 491, 
    OMA.k _ 23 691, OMA.k _ 79 241, OMA.k _ 29 491, OMA.k _ 29 691, OMA.k _ 31 691, 
    OMA.k _ 41 881, OMA.k _ 37 491, OMA.k _ 37 691, OMA.k _ 41 491, OMA.k _ 41 691, 
    OMA.k _ 43 691, OMA.k _ 47 491, OMA.k _ 47 691, OMA.k _ 73 271, OMA.k _ 53 491, 
    OMA.k _ 53 691, OMA.k _ 79 271, OMA.k _ 59 491, OMA.k _ 59 691, OMA.k _ 61 691, 
    OMA.k _ 71 881, OMA.k _ 67 491, OMA.k _ 67 691, OMA.k _ 71 491, OMA.k _ 71 691, 
    OMA.k _ 73 691, OMA.k _ 83 881, OMA.k _ 79 491, OMA.k _ 79 691, OMA.k _ 83 491, 
    OMA.k _ 83 691, OMA.k _ 109 271, OMA.k _ 89 491, OMA.k _ 89 691, OMA.k _ 151 631, 
    OMA.k _ 101 881, OMA.k _ 97 491, OMA.k _ 97 691, OMA.k _ 101 491, OMA.k _ 101 691, 
    OMA.k _ 103 691, OMA.k _ 107 491, OMA.k _ 2 103, OMA.k _ 109 691, OMA.k _ 2 503, 
    OMA.k _ 113 691, OMA.k _ 139 271, OMA.k _ 2 113, OMA.k _ 2 313, OMA.k _ 151 661, 
    OMA.k _ 3 613, OMA.k _ 5 613, OMA.k _ 7 613, OMA.k _ 3 223, OMA.k _ 2 523, OMA.k _ 7 223, 
    OMA.k _ 3 823, OMA.k _ 5 823, OMA.k _ 3 233, OMA.k _ 3 433, OMA.k _ 2 733, OMA.k _ 7 433, 
    OMA.k _ 11 233, OMA.k _ 11 433, OMA.k _ 3 443, OMA.k _ 2 743, OMA.k _ 5 643, OMA.k _ 7 643, 
    OMA.k _ 2 353, OMA.k _ 11 643, OMA.k _ 3 653, OMA.k _ 2 953, OMA.k _ 2 163, OMA.k _ 3 263, 
    OMA.k _ 2 563, OMA.k _ 5 463, OMA.k _ 3 863, OMA.k _ 2 173, OMA.k _ 2 373, OMA.k _ 13 463, 
    OMA.k _ 2 773, OMA.k _ 5 673, OMA.k _ 7 673, OMA.k _ 2 383, OMA.k _ 5 283, OMA.k _ 3 683, 
    OMA.k _ 2 983, OMA.k _ 2 193, OMA.k _ 3 293, OMA.k _ 2 593, OMA.k _ 7 293, OMA.k _ 13 883, 
    OMA.k _ 11 293, OMA.k _ 13 293, OMA.k _ 19 883, OMA.k _ 17 293, OMA.k _ 19 293, 
    OMA.k _ 31 283, OMA.k _ 23 293, OMA.k _ 29 883, OMA.k _ 31 883, OMA.k _ 29 293, 
    OMA.k _ 31 293, OMA.k _ 37 883, OMA.k _ 41 683, OMA.k _ 37 293, OMA.k _ 43 883, 
    OMA.k _ 41 293, OMA.k _ 43 293, OMA.k _ 61 673, OMA.k _ 47 293, OMA.k _ 53 883, 
    OMA.k _ 61 283, OMA.k _ 53 293, OMA.k _ 59 883, OMA.k _ 61 883, OMA.k _ 59 293, 
    OMA.k _ 61 293, OMA.k _ 67 883, OMA.k _ 71 683, OMA.k _ 67 293, OMA.k _ 73 883, 
    OMA.k _ 71 293, OMA.k _ 73 293, OMA.k _ 79 883, OMA.k _ 83 683, OMA.k _ 79 293, 
    OMA.k _ 97 673, OMA.k _ 83 293, OMA.k _ 89 883, OMA.k _ 97 283, OMA.k _ 89 293, 
    OMA.k _ 97 683, OMA.k _ 97 883, OMA.k _ 101 683, OMA.k _ 97 293, OMA.k _ 103 883, 
    OMA.k _ 101 293, OMA.k _ 103 293, OMA.k _ 109 883, OMA.k _ 107 293, OMA.k _ 109 293, 
    OMA.k _ 127 673, OMA.k _ 113 293, OMA.k _ 131 673, OMA.k _ 127 283, OMA.k _ 149 263, 
    OMA.k _ 127 683, OMA.k _ 127 883, OMA.k _ 131 683, OMA.k _ 127 293, OMA.k _ 139 283, 
    OMA.k _ 131 293, OMA.k _ 137 883, OMA.k _ 139 883, OMA.k _ 137 293, OMA.k _ 139 293, 
    OMA.k _ 151 283, OMA.k _ 149 683, OMA.k _ 149 883, OMA.k _ 151 883, OMA.k _ 149 293, 
    OMA.k _ 151 293, OMA.k _ 157 883, OMA.k _ 179 863, OMA.k _ 157 293, OMA.k _ 163 883, 
    OMA.k _ 167 683, OMA.k _ 163 293, OMA.k _ 181 673, OMA.k _ 167 293, OMA.k _ 173 883, 
    OMA.k _ 181 283, OMA.k _ 173 293, OMA.k _ 179 883, OMA.k _ 181 883, OMA.k _ 179 293, 
    OMA.k _ 181 293, OMA.k _ 193 283, OMA.k _ 191 683, OMA.k _ 191 883, OMA.k _ 193 883, 
    OMA.k _ 191 293, OMA.k _ 193 293, OMA.k _ 199 883, OMA.k _ 197 293, OMA.k _ 199 293, 
    OMA.k _ 211 283, OMA.k _ 227 863, OMA.k _ 211 683, OMA.k _ 211 883]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C601 : ∀ n : ℕ, 601 ≤ n → n ≤ 1100 → Odd n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 233 863, OMA.k _ 211 293, OMA.k _ 223 283, OMA.k _ 239 863, OMA.k _ 223 683, 
    OMA.k _ 223 883, OMA.k _ 227 683, OMA.k _ 223 293, OMA.k _ 229 883, OMA.k _ 227 293, 
    OMA.k _ 229 293, OMA.k _ 241 283, OMA.k _ 233 293, OMA.k _ 239 883, OMA.k _ 241 883, 
    OMA.k _ 239 293, OMA.k _ 241 293, OMA.k _ 271 463, OMA.k _ 251 683, OMA.k _ 251 883, 
    OMA.k _ 277 463, OMA.k _ 251 293, OMA.k _ 257 883, OMA.k _ 271 673, OMA.k _ 257 293, 
    OMA.k _ 263 883, OMA.k _ 271 283, OMA.k _ 263 293, OMA.k _ 269 883, OMA.k _ 271 883, 
    OMA.k _ 269 293, OMA.k _ 271 293, OMA.k _ 277 883, OMA.k _ 281 683, OMA.k _ 277 293, 
    OMA.k _ 283 883, OMA.k _ 281 293, OMA.k _ 283 293, OMA.k _ 313 463, OMA.k _ 293 683, 
    OMA.k _ 293 883, OMA.k _ 307 673, OMA.k _ 293 293, OMA.k _ 311 673, OMA.k _ 307 283, 
    OMA.k _ 347 443, OMA.k _ 307 683, OMA.k _ 307 883, OMA.k _ 311 683, OMA.k _ 307 293, 
    OMA.k _ 313 883, OMA.k _ 2 107, OMA.k _ 2 307, OMA.k _ 331 673, OMA.k _ 3 607, OMA.k _ 2 907, 
    OMA.k _ 7 607, OMA.k _ 2 317, OMA.k _ 11 607, OMA.k _ 3 617, OMA.k _ 5 617, OMA.k _ 2 127, 
    OMA.k _ 3 227, OMA.k _ 5 227, OMA.k _ 2 727, OMA.k _ 3 827, OMA.k _ 2 137, OMA.k _ 2 337, 
    OMA.k _ 31 607, OMA.k _ 11 827, OMA.k _ 2 937, OMA.k _ 37 607, OMA.k _ 2 347, OMA.k _ 2 547, 
    OMA.k _ 3 647, OMA.k _ 2 947, OMA.k _ 2 157, OMA.k _ 3 257, OMA.k _ 2 557, OMA.k _ 2 757, 
    OMA.k _ 3 857, OMA.k _ 2 167, OMA.k _ 2 367, OMA.k _ 3 467, OMA.k _ 5 467, OMA.k _ 2 967, 
    OMA.k _ 19 457, OMA.k _ 3 277, OMA.k _ 2 577, OMA.k _ 3 677, OMA.k _ 2 977, OMA.k _ 5 877, 
    OMA.k _ 7 877, OMA.k _ 2 587, OMA.k _ 2 787, OMA.k _ 3 887, OMA.k _ 2 197, OMA.k _ 2 397, 
    OMA.k _ 13 487, OMA.k _ 2 797, OMA.k _ 2 997, OMA.k _ 19 487, OMA.k _ 17 887, OMA.k _ 19 887, 
    OMA.k _ 31 877, OMA.k _ 23 887, OMA.k _ 29 487, OMA.k _ 31 487, OMA.k _ 29 887, 
    OMA.k _ 31 887, OMA.k _ 37 487, OMA.k _ 47 677, OMA.k _ 37 887, OMA.k _ 43 487, 
    OMA.k _ 41 887, OMA.k _ 43 887, OMA.k _ 61 277, OMA.k _ 47 887, OMA.k _ 53 487, 
    OMA.k _ 61 877, OMA.k _ 53 887, OMA.k _ 59 487, OMA.k _ 61 487, OMA.k _ 59 887, 
    OMA.k _ 61 887, OMA.k _ 67 487, OMA.k _ 89 467, OMA.k _ 67 887, OMA.k _ 73 487, 
    OMA.k _ 71 887, OMA.k _ 73 887, OMA.k _ 79 487, OMA.k _ 89 677, OMA.k _ 79 887, 
    OMA.k _ 97 277, OMA.k _ 83 887, OMA.k _ 89 487, OMA.k _ 97 877, OMA.k _ 89 887, 
    OMA.k _ 101 877, OMA.k _ 97 487, OMA.k _ 107 677, OMA.k _ 97 887, OMA.k _ 103 487, 
    OMA.k _ 101 887, OMA.k _ 103 887, OMA.k _ 109 487, OMA.k _ 107 887, OMA.k _ 109 887, 
    OMA.k _ 127 277, OMA.k _ 113 887, OMA.k _ 2 109, OMA.k _ 127 877, OMA.k _ 2 509, 
    OMA.k _ 2 709, OMA.k _ 3 809, OMA.k _ 5 809, OMA.k _ 7 809, OMA.k _ 3 419, OMA.k _ 2 719, 
    OMA.k _ 2 919, OMA.k _ 7 619, OMA.k _ 3 229, OMA.k _ 5 229, OMA.k _ 7 229, OMA.k _ 2 929, 
    OMA.k _ 2 139, OMA.k _ 3 239, OMA.k _ 3 439, OMA.k _ 2 739, OMA.k _ 3 839, OMA.k _ 2 149, 
    OMA.k _ 2 349, OMA.k _ 3 449, OMA.k _ 5 449, OMA.k _ 7 449, OMA.k _ 19 439, OMA.k _ 2 359, 
    OMA.k _ 13 449, OMA.k _ 3 659, OMA.k _ 3 859, OMA.k _ 5 859, OMA.k _ 3 269, OMA.k _ 2 569, 
    OMA.k _ 2 769, OMA.k _ 13 859, OMA.k _ 2 179, OMA.k _ 2 379, OMA.k _ 3 479, OMA.k _ 5 479, 
    OMA.k _ 7 479, OMA.k _ 61 229, OMA.k _ 2 389, OMA.k _ 13 479, OMA.k _ 31 859, OMA.k _ 17 479, 
    OMA.k _ 2 199, OMA.k _ 37 859, OMA.k _ 2 599, OMA.k _ 5 499, OMA.k _ 7 499, OMA.k _ 29 479, 
    OMA.k _ 2 3001, OMA.k _ 3 4001, OMA.k _ 2 7001, OMA.k _ 2 9001, OMA.k _ 19 499, 
    OMA.k _ 11 4001, OMA.k _ 2 5101, OMA.k _ 3 6101, OMA.k _ 3 8101, OMA.k _ 2 1201, 
    OMA.k _ 7 8101, OMA.k _ 3 4201, OMA.k _ 5 4201, OMA.k _ 7 4201, OMA.k _ 2 1301, 
    OMA.k _ 2 3301, OMA.k _ 13 4201, OMA.k _ 3 6301, OMA.k _ 5 6301, OMA.k _ 7 6301, 
    OMA.k _ 29 6101, OMA.k _ 11 6301, OMA.k _ 13 6301, OMA.k _ 47 4001, OMA.k _ 17 6301, 
    OMA.k _ 19 6301, OMA.k _ 2 5501, OMA.k _ 23 6301, OMA.k _ 3 8501, OMA.k _ 2 1601, 
    OMA.k _ 7 8501, OMA.k _ 31 6301, OMA.k _ 11 8501, OMA.k _ 2 9601, OMA.k _ 37 6301, 
    OMA.k _ 2 3701, OMA.k _ 2 5701, OMA.k _ 3 6701, OMA.k _ 5 6701, OMA.k _ 2 1801, 
    OMA.k _ 3 2801, OMA.k _ 2 5801, OMA.k _ 5 4801, OMA.k _ 7 4801, OMA.k _ 2 1901, 
    OMA.k _ 11 4801, OMA.k _ 13 4801, OMA.k _ 2 7901]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1101 : ∀ n : ℕ, 1101 ≤ n → n ≤ 1600 → Odd n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 2 9901, OMA.k _ 19 4801, OMA.k _ 2 3011, OMA.k _ 2 5011, OMA.k _ 3 6011, 
    OMA.k _ 2 9011, OMA.k _ 5 8011, OMA.k _ 3 2111, OMA.k _ 3 4111, OMA.k _ 5 4111, 
    OMA.k _ 3 8111, OMA.k _ 5 8111, OMA.k _ 7 8111, OMA.k _ 3 4211, OMA.k _ 2 7211, 
    OMA.k _ 5 6211, OMA.k _ 7 6211, OMA.k _ 3 2311, OMA.k _ 5 2311, OMA.k _ 3 6311, 
    OMA.k _ 2 9311, OMA.k _ 5 8311, OMA.k _ 3 2411, OMA.k _ 5 2411, OMA.k _ 2 7411, 
    OMA.k _ 13 8311, OMA.k _ 2 1511, OMA.k _ 2 3511, OMA.k _ 19 8311, OMA.k _ 17 2411, 
    OMA.k _ 2 9511, OMA.k _ 31 2311, OMA.k _ 23 2411, OMA.k _ 29 8311, OMA.k _ 31 8311, 
    OMA.k _ 29 2411, OMA.k _ 31 2411, OMA.k _ 3 2711, OMA.k _ 2 5711, OMA.k _ 7 2711, 
    OMA.k _ 43 8311, OMA.k _ 2 1811, OMA.k _ 13 2711, OMA.k _ 61 6211, OMA.k _ 17 2711, 
    OMA.k _ 2 9811, OMA.k _ 61 2311, OMA.k _ 2 3911, OMA.k _ 59 8311, OMA.k _ 3 6911, 
    OMA.k _ 5 6911, OMA.k _ 2 1021, OMA.k _ 67 8311, OMA.k _ 2 5021, OMA.k _ 5 4021, 
    OMA.k _ 7 4021, OMA.k _ 17 6911, OMA.k _ 2 3121, OMA.k _ 13 4021, OMA.k _ 2 7121, 
    OMA.k _ 5 6121, OMA.k _ 7 6121, OMA.k _ 2 3221, OMA.k _ 5 2221, OMA.k _ 3 6221, 
    OMA.k _ 2 9221, OMA.k _ 2 1321, OMA.k _ 7 8221, OMA.k _ 11 6221, OMA.k _ 2 7321, 
    OMA.k _ 13 8221, OMA.k _ 17 6221, OMA.k _ 17 8221, OMA.k _ 3 4421, OMA.k _ 3 6421, 
    OMA.k _ 2 9421, OMA.k _ 7 6421, OMA.k _ 3 2521, OMA.k _ 2 5521, OMA.k _ 3 6521, 
    OMA.k _ 2 9521, OMA.k _ 2 1621, OMA.k _ 3 2621, OMA.k _ 3 4621, OMA.k _ 2 7621, 
    OMA.k _ 7 4621, OMA.k _ 2 1721, OMA.k _ 11 4621, OMA.k _ 3 4721, OMA.k _ 5 4721, 
    OMA.k _ 2 9721, OMA.k _ 19 4621, OMA.k _ 2 3821, OMA.k _ 2 5821, OMA.k _ 31 8521, 
    OMA.k _ 3 8821, OMA.k _ 5 8821, OMA.k _ 7 8821, OMA.k _ 23 4721, OMA.k _ 11 8821, 
    OMA.k _ 13 8821, OMA.k _ 2 1031, OMA.k _ 17 8821, OMA.k _ 19 8821, OMA.k _ 47 2621, 
    OMA.k _ 23 8821, OMA.k _ 61 2521, OMA.k _ 3 2131, OMA.k _ 5 2131, OMA.k _ 3 6131, 
    OMA.k _ 5 6131, OMA.k _ 2 1231, OMA.k _ 13 2131, OMA.k _ 2 5231, OMA.k _ 5 4231, 
    OMA.k _ 3 8231, OMA.k _ 5 8231, OMA.k _ 2 3331, OMA.k _ 13 4231, OMA.k _ 2 7331, 
    OMA.k _ 13 8231, OMA.k _ 19 4231, OMA.k _ 17 8231, OMA.k _ 2 5431, OMA.k _ 37 2131, 
    OMA.k _ 2 9431, OMA.k _ 2 1531, OMA.k _ 3 2531, OMA.k _ 2 5531, OMA.k _ 7 2531, 
    OMA.k _ 13 8431, OMA.k _ 11 2531, OMA.k _ 2 3631, OMA.k _ 19 8431, OMA.k _ 17 2531, 
    OMA.k _ 2 9631, OMA.k _ 61 2131, OMA.k _ 3 2731, OMA.k _ 5 2731, OMA.k _ 7 2731, 
    OMA.k _ 3 8731, OMA.k _ 2 1831, OMA.k _ 7 8731, OMA.k _ 3 4831, OMA.k _ 5 4831, 
    OMA.k _ 3 8831, OMA.k _ 2 1931, OMA.k _ 2 3931, OMA.k _ 3 4931, OMA.k _ 5 4931, 
    OMA.k _ 2 9931, OMA.k _ 19 4831, OMA.k _ 2 3041, OMA.k _ 13 4931, OMA.k _ 31 8731, 
    OMA.k _ 2 9041, OMA.k _ 19 4931, OMA.k _ 3 2141, OMA.k _ 5 2141, OMA.k _ 7 2141, 
    OMA.k _ 37 4831, OMA.k _ 11 2141, OMA.k _ 13 2141, OMA.k _ 3 4241, OMA.k _ 5 4241, 
    OMA.k _ 2 9241, OMA.k _ 61 2731, OMA.k _ 3 2341, OMA.k _ 5 2341, OMA.k _ 7 2341, 
    OMA.k _ 2 9341, OMA.k _ 11 2341, OMA.k _ 3 2441, OMA.k _ 2 5441, OMA.k _ 5 4441, 
    OMA.k _ 7 4441, OMA.k _ 11 2441, OMA.k _ 2 3541, OMA.k _ 13 4441, OMA.k _ 2 7541, 
    OMA.k _ 17 4441, OMA.k _ 19 4441, OMA.k _ 23 2441, OMA.k _ 2 5641, OMA.k _ 37 2341, 
    OMA.k _ 3 8641, OMA.k _ 2 1741, OMA.k _ 3 2741, OMA.k _ 2 5741, OMA.k _ 2 7741, 
    OMA.k _ 3 8741, OMA.k _ 5 8741, OMA.k _ 7 8741, OMA.k _ 19 8641, OMA.k _ 2 7841, 
    OMA.k _ 5 6841, OMA.k _ 7 6841, OMA.k _ 17 8741, OMA.k _ 11 6841, OMA.k _ 13 6841, 
    OMA.k _ 2 9941, OMA.k _ 2 1051, OMA.k _ 7 8941, OMA.k _ 2 5051, OMA.k _ 5 4051, 
    OMA.k _ 7 4051, OMA.k _ 2 1151, OMA.k _ 11 4051, OMA.k _ 13 4051, OMA.k _ 2 7151, 
    OMA.k _ 2 9151, OMA.k _ 7 6151, OMA.k _ 2 3251, OMA.k _ 5 2251, OMA.k _ 7 2251, 
    OMA.k _ 53 8741, OMA.k _ 11 2251, OMA.k _ 3 2351, OMA.k _ 2 5351, OMA.k _ 2 7351, 
    OMA.k _ 19 2251, OMA.k _ 2 1451, OMA.k _ 13 2351, OMA.k _ 3 4451, OMA.k _ 2 7451, 
    OMA.k _ 5 6451, OMA.k _ 7 6451, OMA.k _ 3 2551, OMA.k _ 5 2551, OMA.k _ 3 6551, 
    OMA.k _ 2 9551, OMA.k _ 7 6551, OMA.k _ 13 2551, OMA.k _ 2 5651, OMA.k _ 5 4651, 
    OMA.k _ 7 4651, OMA.k _ 17 6551, OMA.k _ 11 4651, OMA.k _ 3 4751, OMA.k _ 5 4751, 
    OMA.k _ 7 4751, OMA.k _ 19 4651, OMA.k _ 2 3851, OMA.k _ 2 5851, OMA.k _ 7 2851, 
    OMA.k _ 2 9851, OMA.k _ 2 1951, OMA.k _ 13 2851, OMA.k _ 3 4951, OMA.k _ 2 7951]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1601 : ∀ n : ℕ, 1601 ≤ n → n ≤ 2100 → Odd n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 3 8951, OMA.k _ 2 1061, OMA.k _ 2 3061, OMA.k _ 13 4951, OMA.k _ 11 8951, 
    OMA.k _ 13 8951, OMA.k _ 19 4951, OMA.k _ 3 2161, OMA.k _ 5 2161, OMA.k _ 7 2161, 
    OMA.k _ 2 9161, OMA.k _ 5 8161, OMA.k _ 7 8161, OMA.k _ 2 5261, OMA.k _ 5 4261, 
    OMA.k _ 7 4261, OMA.k _ 2 1361, OMA.k _ 2 3361, OMA.k _ 13 4261, OMA.k _ 3 6361, 
    OMA.k _ 5 6361, OMA.k _ 7 6361, OMA.k _ 2 3461, OMA.k _ 11 6361, OMA.k _ 13 6361, 
    OMA.k _ 2 9461, OMA.k _ 5 8461, OMA.k _ 7 8461, OMA.k _ 3 4561, OMA.k _ 2 7561, 
    OMA.k _ 7 4561, OMA.k _ 89 4751, OMA.k _ 11 4561, OMA.k _ 13 4561, OMA.k _ 3 6661, 
    OMA.k _ 2 9661, OMA.k _ 7 6661, OMA.k _ 2 3761, OMA.k _ 11 6661, OMA.k _ 3 6761, 
    OMA.k _ 3 8761, OMA.k _ 2 1861, OMA.k _ 3 2861, OMA.k _ 2 5861, OMA.k _ 5 4861, 
    OMA.k _ 3 8861, OMA.k _ 5 8861, OMA.k _ 7 8861, OMA.k _ 13 4861, OMA.k _ 3 6961, 
    OMA.k _ 5 6961, OMA.k _ 7 6961, OMA.k _ 17 8861, OMA.k _ 11 6961, OMA.k _ 13 6961, 
    OMA.k _ 23 8861, OMA.k _ 2 1171, OMA.k _ 19 6961, OMA.k _ 2 5171, OMA.k _ 23 6961, 
    OMA.k _ 3 8171, OMA.k _ 5 8171, OMA.k _ 2 3271, OMA.k _ 3 4271, OMA.k _ 3 6271, 
    OMA.k _ 5 6271, OMA.k _ 7 6271, OMA.k _ 2 3371, OMA.k _ 5 2371, OMA.k _ 7 2371, 
    OMA.k _ 2 9371, OMA.k _ 2 1471, OMA.k _ 13 2371, OMA.k _ 2 5471, OMA.k _ 17 2371, 
    OMA.k _ 19 2371, OMA.k _ 2 1571, OMA.k _ 2 3571, OMA.k _ 31 6271, OMA.k _ 3 6571, 
    OMA.k _ 5 6571, OMA.k _ 7 6571, OMA.k _ 2 3671, OMA.k _ 5 2671, OMA.k _ 7 2671, 
    OMA.k _ 47 4271, OMA.k _ 11 2671, OMA.k _ 13 2671, OMA.k _ 53 4271, OMA.k _ 17 2671, 
    OMA.k _ 19 2671, OMA.k _ 2 1871, OMA.k _ 23 2671, OMA.k _ 3 4871, OMA.k _ 3 6871, 
    OMA.k _ 2 9871, OMA.k _ 7 6871, OMA.k _ 3 2971, OMA.k _ 5 2971, OMA.k _ 3 6971, 
    OMA.k _ 3 8971, OMA.k _ 5 8971, OMA.k _ 3 2081, OMA.k _ 2 5081, OMA.k _ 7 2081, 
    OMA.k _ 3 8081, OMA.k _ 2 1181, OMA.k _ 2 3181, OMA.k _ 19 8971, OMA.k _ 11 8081, 
    OMA.k _ 2 9181, OMA.k _ 31 2971, OMA.k _ 3 2281, OMA.k _ 2 5281, OMA.k _ 7 2281, 
    OMA.k _ 2 9281, OMA.k _ 2 1381, OMA.k _ 3 2381, OMA.k _ 2 5381, OMA.k _ 7 2381, 
    OMA.k _ 19 2281, OMA.k _ 2 1481, OMA.k _ 13 2381, OMA.k _ 3 4481, OMA.k _ 2 7481, 
    OMA.k _ 5 6481, OMA.k _ 7 6481, OMA.k _ 2 3581, OMA.k _ 2 5581, OMA.k _ 3 6581, 
    OMA.k _ 3 8581, OMA.k _ 5 8581, OMA.k _ 7 8581, OMA.k _ 11 6581, OMA.k _ 2 7681, 
    OMA.k _ 3 8681, OMA.k _ 5 8681, OMA.k _ 7 8681, OMA.k _ 19 8581, OMA.k _ 3 6781, 
    OMA.k _ 2 9781, OMA.k _ 7 6781, OMA.k _ 2 3881, OMA.k _ 2 5881, OMA.k _ 13 6781, 
    OMA.k _ 23 8681, OMA.k _ 17 6781, OMA.k _ 19 6781, OMA.k _ 2 5981, OMA.k _ 23 6781, 
    OMA.k _ 43 8581, OMA.k _ 2 1091, OMA.k _ 29 6781, OMA.k _ 3 4091, OMA.k _ 3 6091, 
    OMA.k _ 2 9091, OMA.k _ 7 6091, OMA.k _ 2 3191, OMA.k _ 11 6091, OMA.k _ 13 6091, 
    OMA.k _ 3 8191, OMA.k _ 2 1291, OMA.k _ 7 8191, OMA.k _ 23 4091, OMA.k _ 11 8191, 
    OMA.k _ 3 8291, OMA.k _ 5 8291, OMA.k _ 2 3391, OMA.k _ 3 4391, OMA.k _ 5 4391, 
    OMA.k _ 2 9391, OMA.k _ 37 6091, OMA.k _ 2 3491, OMA.k _ 13 4391, OMA.k _ 3 6491, 
    OMA.k _ 2 9491, OMA.k _ 7 6491, OMA.k _ 3 2591, OMA.k _ 2 5591, OMA.k _ 2 7591, 
    OMA.k _ 7 4591, OMA.k _ 11 2591, OMA.k _ 2 3691, OMA.k _ 3 4691, OMA.k _ 2 7691, 
    OMA.k _ 5 6691, OMA.k _ 7 6691, OMA.k _ 3 2791, OMA.k _ 2 5791, OMA.k _ 3 6791, 
    OMA.k _ 2 9791, OMA.k _ 7 6791, OMA.k _ 13 2791, OMA.k _ 11 6791, OMA.k _ 13 6791, 
    OMA.k _ 19 2791, OMA.k _ 17 6791, OMA.k _ 19 6791, OMA.k _ 31 6691, OMA.k _ 3 6991, 
    OMA.k _ 5 6991, OMA.k _ 7 6991, OMA.k _ 29 6791, OMA.k _ 11 6991, OMA.k _ 13 6991, 
    OMA.k _ 47 4691, OMA.k _ 17 6991, OMA.k _ 19 6991, OMA.k _ 41 6791, OMA.k _ 23 6991, 
    OMA.k _ 67 4591, OMA.k _ 47 6791, OMA.k _ 29 6991, OMA.k _ 31 6991, OMA.k _ 53 6791, 
    OMA.k _ 59 2791, OMA.k _ 37 6991, OMA.k _ 59 6791, OMA.k _ 41 6991, OMA.k _ 43 6991, 
    OMA.k _ 89 2591, OMA.k _ 47 6991, OMA.k _ 73 2791, OMA.k _ 71 6791, OMA.k _ 53 6991, 
    OMA.k _ 79 2791, OMA.k _ 89 4691, OMA.k _ 59 6991, OMA.k _ 61 6991, OMA.k _ 83 6791, 
    OMA.k _ 89 2791, OMA.k _ 67 6991, OMA.k _ 89 6791, OMA.k _ 71 6991, OMA.k _ 73 6991, 
    OMA.k _ 107 4691, OMA.k _ 97 6791, OMA.k _ 79 6991, OMA.k _ 101 6791, OMA.k _ 83 6991, 
    OMA.k _ 109 2791, OMA.k _ 107 6791, OMA.k _ 89 6991, OMA.k _ 181 6091, OMA.k _ 113 6791, 
    OMA.k _ 127 4691, OMA.k _ 97 6991, OMA.k _ 131 4691, OMA.k _ 101 6991, OMA.k _ 103 6991]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2101 : ∀ n : ℕ, 2101 ≤ n → n ≤ 2600 → Odd n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 137 4691, OMA.k _ 107 6991, OMA.k _ 109 6991, OMA.k _ 131 6791, 
    OMA.k _ 113 6991, OMA.k _ 139 2791, OMA.k _ 137 6791, OMA.k _ 139 6791, OMA.k _ 151 6691, 
    OMA.k _ 167 2591, OMA.k _ 149 2791, OMA.k _ 127 6991, OMA.k _ 149 6791, OMA.k _ 131 6991, 
    OMA.k _ 157 2791, OMA.k _ 167 4691, OMA.k _ 137 6991, OMA.k _ 139 6991, OMA.k _ 173 4691, 
    OMA.k _ 163 6791, OMA.k _ 223 8191, OMA.k _ 167 6791, OMA.k _ 149 6991, OMA.k _ 151 6991, 
    OMA.k _ 173 6791, OMA.k _ 179 2791, OMA.k _ 157 6991, OMA.k _ 179 6791, OMA.k _ 181 6791, 
    OMA.k _ 163 6991, OMA.k _ 197 4691, OMA.k _ 167 6991, OMA.k _ 193 2791, OMA.k _ 191 6791, 
    OMA.k _ 173 6991, OMA.k _ 199 2791, OMA.k _ 197 6791, OMA.k _ 179 6991, OMA.k _ 181 6991, 
    OMA.k _ 227 2591, OMA.k _ 227 4591, OMA.k _ 211 2791, OMA.k _ 233 2591, OMA.k _ 191 6991, 
    OMA.k _ 193 6991, OMA.k _ 227 4691, OMA.k _ 197 6991, OMA.k _ 199 6991, OMA.k _ 233 4691, 
    OMA.k _ 223 6791, OMA.k _ 229 2791, OMA.k _ 227 6791, OMA.k _ 229 6791, OMA.k _ 211 6991, 
    OMA.k _ 233 6791, OMA.k _ 239 2791, OMA.k _ 241 2791, OMA.k _ 239 6791, OMA.k _ 241 6791, 
    OMA.k _ 223 6991, OMA.k _ 257 4691, OMA.k _ 227 6991, OMA.k _ 229 6991, OMA.k _ 251 6791, 
    OMA.k _ 233 6991, OMA.k _ 277 4591, OMA.k _ 257 6791, OMA.k _ 239 6991, OMA.k _ 241 6991, 
    OMA.k _ 263 6791, OMA.k _ 269 2791, OMA.k _ 271 2791, OMA.k _ 269 6791, OMA.k _ 251 6991, 
    OMA.k _ 277 2791, OMA.k _ 317 4391, OMA.k _ 257 6991, OMA.k _ 283 2791, OMA.k _ 281 6791, 
    OMA.k _ 263 6991, OMA.k _ 307 4591, OMA.k _ 311 2591, OMA.k _ 269 6991, OMA.k _ 271 6991, 
    OMA.k _ 293 6791, OMA.k _ 307 4691, OMA.k _ 277 6991, OMA.k _ 311 4691, OMA.k _ 281 6991, 
    OMA.k _ 283 6991, OMA.k _ 317 4691, OMA.k _ 307 6791, OMA.k _ 313 2791, OMA.k _ 311 6791, 
    OMA.k _ 293 6991, OMA.k _ 337 4591, OMA.k _ 317 6791, OMA.k _ 331 4691, OMA.k _ 331 6691, 
    OMA.k _ 347 2591, OMA.k _ 337 4691, OMA.k _ 307 6991, OMA.k _ 353 2591, OMA.k _ 311 6991, 
    OMA.k _ 313 6991, OMA.k _ 347 4691, OMA.k _ 317 6991, OMA.k _ 349 6691, OMA.k _ 353 4691, 
    OMA.k _ 347 2791, OMA.k _ 349 2791, OMA.k _ 347 6791, OMA.k _ 349 6791, OMA.k _ 331 6991, 
    OMA.k _ 353 6791, OMA.k _ 359 2791, OMA.k _ 337 6991, OMA.k _ 359 6791, OMA.k _ 373 4691, 
    OMA.k _ 367 2791, OMA.k _ 389 2591, OMA.k _ 347 6991, OMA.k _ 349 6991, OMA.k _ 383 4691, 
    OMA.k _ 353 6991, OMA.k _ 379 2791, OMA.k _ 389 4691, OMA.k _ 359 6991, OMA.k _ 439 8191, 
    OMA.k _ 383 6791, OMA.k _ 389 2791, OMA.k _ 367 6991, OMA.k _ 389 6791, OMA.k _ 401 6691, 
    OMA.k _ 373 6991, OMA.k _ 419 2591, OMA.k _ 397 6791, OMA.k _ 379 6991, OMA.k _ 401 6791, 
    OMA.k _ 383 6991, OMA.k _ 409 2791, OMA.k _ 419 4691, OMA.k _ 389 6991, OMA.k _ 421 6691, 
    OMA.k _ 443 6491, OMA.k _ 419 2791, OMA.k _ 397 6991, OMA.k _ 419 6791, OMA.k _ 401 6991, 
    OMA.k _ 433 6691, OMA.k _ 449 2591, OMA.k _ 431 2791, OMA.k _ 409 6991, OMA.k _ 431 6791, 
    OMA.k _ 433 6791, OMA.k _ 439 2791, OMA.k _ 449 4691, OMA.k _ 419 6991, OMA.k _ 421 6991, 
    OMA.k _ 443 6791, OMA.k _ 449 2791, OMA.k _ 457 6691, OMA.k _ 449 6791, OMA.k _ 431 6991, 
    OMA.k _ 433 6991, OMA.k _ 467 4691, OMA.k _ 457 6791, OMA.k _ 439 6991, OMA.k _ 461 6791, 
    OMA.k _ 443 6991, OMA.k _ 487 4591, OMA.k _ 467 6791, OMA.k _ 449 6991, OMA.k _ 541 6091, 
    OMA.k _ 503 6491, OMA.k _ 479 2791, OMA.k _ 457 6991, OMA.k _ 479 6791, OMA.k _ 461 6991, 
    OMA.k _ 463 6991, OMA.k _ 509 2591, OMA.k _ 467 6991, OMA.k _ 499 6691, OMA.k _ 491 6791, 
    OMA.k _ 503 6691, OMA.k _ 499 2791, OMA.k _ 509 4691, OMA.k _ 479 6991, OMA.k _ 523 4591, 
    OMA.k _ 503 6791, OMA.k _ 509 2791, OMA.k _ 487 6991, OMA.k _ 509 6791, OMA.k _ 491 6991, 
    OMA.k _ 523 6691, OMA.k _ 557 4391, OMA.k _ 521 2791, OMA.k _ 499 6991, OMA.k _ 521 6791, 
    OMA.k _ 503 6991, OMA.k _ 547 4591, OMA.k _ 557 6491, OMA.k _ 509 6991, OMA.k _ 541 6691, 
    OMA.k _ 557 2591, OMA.k _ 547 4691, OMA.k _ 541 2791, OMA.k _ 563 2591, OMA.k _ 521 6991, 
    OMA.k _ 523 6991, OMA.k _ 557 4691, OMA.k _ 547 6791, OMA.k _ 571 4591, OMA.k _ 563 4691, 
    OMA.k _ 557 2791, OMA.k _ 577 4591, OMA.k _ 557 6791, OMA.k _ 563 2791, OMA.k _ 541 6991, 
    OMA.k _ 563 6791, OMA.k _ 569 2791, OMA.k _ 547 6991, OMA.k _ 569 6791, OMA.k _ 571 6791, 
    OMA.k _ 577 2791, OMA.k _ 587 4691, OMA.k _ 557 6991, OMA.k _ 601 4591, OMA.k _ 593 4691, 
    OMA.k _ 563 6991, OMA.k _ 607 4591, OMA.k _ 587 6791, OMA.k _ 569 6991, OMA.k _ 571 6991, 
    OMA.k _ 593 6791, OMA.k _ 599 2791, OMA.k _ 577 6991, OMA.k _ 599 6791, OMA.k _ 601 6791, 
    OMA.k _ 607 2791, OMA.k _ 617 4691, OMA.k _ 587 6991, OMA.k _ 613 2791, OMA.k _ 641 6491, 
    OMA.k _ 593 6991, OMA.k _ 619 2791, OMA.k _ 617 6791, OMA.k _ 599 6991, OMA.k _ 601 6991, 
    OMA.k _ 647 2591]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2601 : ∀ n : ℕ, 2601 ≤ n → n ≤ 3000 → Odd n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n <;> first | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 647 4591, OMA.k _ 607 6991, OMA.k _ 641 4691, OMA.k _ 631 6791, 
    OMA.k _ 613 6991, OMA.k _ 647 4691, OMA.k _ 617 6991, OMA.k _ 619 6991, OMA.k _ 641 6791, 
    OMA.k _ 643 6791, OMA.k _ 823 8971, OMA.k _ 647 6791, OMA.k _ 653 2791, OMA.k _ 631 6991, 
    OMA.k _ 653 6791, OMA.k _ 659 2791, OMA.k _ 661 2791, OMA.k _ 659 6791, OMA.k _ 641 6991, 
    OMA.k _ 643 6991, OMA.k _ 677 4691, OMA.k _ 647 6991, OMA.k _ 673 2791, OMA.k _ 683 4691, 
    OMA.k _ 653 6991, OMA.k _ 733 8191, OMA.k _ 677 6791, OMA.k _ 659 6991, OMA.k _ 661 6991, 
    OMA.k _ 683 6791, OMA.k _ 709 2591, OMA.k _ 691 2791, OMA.k _ 701 4691, OMA.k _ 691 6791, 
    OMA.k _ 673 6991, OMA.k _ 719 2591, OMA.k _ 677 6991, OMA.k _ 709 6691, OMA.k _ 701 6791, 
    OMA.k _ 683 6991, OMA.k _ 709 2791, OMA.k _ 719 4691, OMA.k _ 709 6791, OMA.k _ 691 6991, 
    OMA.k _ 743 6491, OMA.k _ 719 2791, OMA.k _ 727 6691, OMA.k _ 719 6791, OMA.k _ 701 6991, 
    OMA.k _ 727 2791, OMA.k _ 773 8291, OMA.k _ 727 6791, OMA.k _ 709 6991, OMA.k _ 743 4691, 
    OMA.k _ 733 6791, OMA.k _ 739 2791, OMA.k _ 761 2591, OMA.k _ 719 6991, OMA.k _ 751 6691, 
    OMA.k _ 743 6791, OMA.k _ 757 4691, OMA.k _ 727 6991, OMA.k _ 761 4691, OMA.k _ 751 6791, 
    OMA.k _ 733 6991, OMA.k _ 797 4391, OMA.k _ 757 6791, OMA.k _ 739 6991, OMA.k _ 761 6791, 
    OMA.k _ 743 6991, OMA.k _ 769 2791, OMA.k _ 797 6491, OMA.k _ 769 6791, OMA.k _ 751 6991, 
    OMA.k _ 773 6791, OMA.k _ 787 4691, OMA.k _ 757 6991, OMA.k _ 809 6491, OMA.k _ 761 6991, 
    OMA.k _ 787 2791, OMA.k _ 797 4691, OMA.k _ 787 6791, OMA.k _ 769 6991, OMA.k _ 821 6491, 
    OMA.k _ 773 6991, OMA.k _ 853 8191, OMA.k _ 797 6791, OMA.k _ 809 6691, OMA.k _ 811 6691, 
    OMA.k _ 827 2591, OMA.k _ 809 2791, OMA.k _ 787 6991, OMA.k _ 809 6791, OMA.k _ 811 6791, 
    OMA.k _ 823 6691, OMA.k _ 827 4691, OMA.k _ 797 6991, OMA.k _ 823 2791, OMA.k _ 821 6791, 
    OMA.k _ 823 6791, OMA.k _ 829 2791, OMA.k _ 827 6791, OMA.k _ 809 6991, OMA.k _ 811 6991, 
    OMA.k _ 857 2591, OMA.k _ 839 2791, OMA.k _ 859 4591, OMA.k _ 839 6791, OMA.k _ 821 6991, 
    OMA.k _ 823 6991, OMA.k _ 857 4691, OMA.k _ 827 6991, OMA.k _ 829 6991, OMA.k _ 863 4691, 
    OMA.k _ 853 6791, OMA.k _ 859 2791, OMA.k _ 857 6791, OMA.k _ 839 6991, OMA.k _ 883 4591, 
    OMA.k _ 863 6791, OMA.k _ 877 4691, OMA.k _ 877 6691, OMA.k _ 881 4691, OMA.k _ 881 6691, 
    OMA.k _ 853 6991, OMA.k _ 887 4691, OMA.k _ 857 6991, OMA.k _ 859 6991, OMA.k _ 881 6791, 
    OMA.k _ 863 6991, OMA.k _ 907 4591, OMA.k _ 887 6791, OMA.k _ 911 4591, OMA.k _ 991 6781, 
    OMA.k _ 941 8291, OMA.k _ 907 4691, OMA.k _ 877 6991, OMA.k _ 911 4691, OMA.k _ 881 6991, 
    OMA.k _ 883 6991, OMA.k _ 929 2591, OMA.k _ 887 6991, OMA.k _ 919 6691, OMA.k _ 911 6791, 
    OMA.k _ 937 2591, OMA.k _ 919 2791, OMA.k _ 929 4691, OMA.k _ 919 6791, OMA.k _ 991 6091, 
    OMA.k _ 947 2591, OMA.k _ 929 2791, OMA.k _ 907 6991, OMA.k _ 929 6791, OMA.k _ 911 6991, 
    OMA.k _ 937 2791, OMA.k _ 947 4691, OMA.k _ 937 6791, OMA.k _ 919 6991, OMA.k _ 941 6791, 
    OMA.k _ 947 2791, OMA.k _ 967 4591, OMA.k _ 947 6791, OMA.k _ 929 6991, OMA.k _ 1009 8191, 
    OMA.k _ 953 6791, OMA.k _ 967 4691, OMA.k _ 937 6991, OMA.k _ 971 4691, OMA.k _ 941 6991, 
    OMA.k _ 967 2791, OMA.k _ 977 4691, OMA.k _ 947 6991, OMA.k _ 991 4591, OMA.k _ 971 6791, 
    OMA.k _ 953 6991, OMA.k _ 997 4591, OMA.k _ 977 6791, OMA.k _ 983 2791, OMA.k _ 991 6691, 
    OMA.k _ 983 6791, OMA.k _ 997 4691, OMA.k _ 967 6991, OMA.k _ 1013 2591, OMA.k _ 971 6991, 
    OMA.k _ 997 2791, OMA.k _ 1019 2591, OMA.k _ 977 6991, OMA.k _ 1009 6691, OMA.k _ 1013 4691, 
    OMA.k _ 983 6991, OMA.k _ 1009 2791, OMA.k _ 1019 4691, OMA.k _ 1009 6791, OMA.k _ 991 6991, 
    OMA.k _ 1013 6791, OMA.k _ 1019 2791, OMA.k _ 997 6991, OMA.k _ 1019 6791, OMA.k _ 1021 6791, 
    OMA.k _ 1033 6691]

end OMA.Sol_oeis_a393460_R1_H2_R1_H1

open OMA.Sol_oeis_a393460_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a393460_R1_H2_R1.H1 := by
  intro n h1 h2 x0
  by_cases c101 : n ≤ 600
  · exact C101 n (by omega) c101 x0
  by_cases c601 : n ≤ 1100
  · exact C601 n (by omega) c601 x0
  by_cases c1101 : n ≤ 1600
  · exact C1101 n (by omega) c1101 x0
  by_cases c1601 : n ≤ 2100
  · exact C1601 n (by omega) c1601 x0
  by_cases c2101 : n ≤ 2600
  · exact C2101 n (by omega) c2101 x0
  exact C2601 n (by omega) h2 x0
