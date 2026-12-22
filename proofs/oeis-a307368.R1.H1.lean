import OMAReductions.R_oeis_a307368_R1
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

open  OMA.R_oeis_a307368_R1 in
theorem OMA.k (a p q : ℕ) (h : p.Prime ∧ q.Prime ∧ 2 * a * p = q + 1 := by refine ⟨by norm_num, by norm_num, by norm_num⟩) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * a * p = q + 1 := ⟨p, q, h⟩

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a307368_R1.H1 := by
  intro a ha ha0
  interval_cases a
  exacts [OMA.k _ 2 3, OMA.k _ 2 7, OMA.k _ 2 11, OMA.k _ 3 23, OMA.k _ 2 19, OMA.k _ 2 23,
    OMA.k _ 3 41, OMA.k _ 2 31, OMA.k _ 3 53, OMA.k _ 3 59, OMA.k _ 2 43, OMA.k _ 2 47,
    OMA.k _ 7 181, OMA.k _ 3 83, OMA.k _ 2 59, OMA.k _ 7 223, OMA.k _ 2 67, OMA.k _ 2 71,
    OMA.k _ 3 113, OMA.k _ 2 79, OMA.k _ 2 83, OMA.k _ 3 131, OMA.k _ 3 137, OMA.k _ 5 239,
    OMA.k _ 3 149, OMA.k _ 2 103, OMA.k _ 2 107, OMA.k _ 3 167, OMA.k _ 3 173, OMA.k _ 3 179,
    OMA.k _ 7 433, OMA.k _ 2 127, OMA.k _ 2 131, OMA.k _ 13 883, OMA.k _ 2 139, OMA.k _ 5 359,
    OMA.k _ 31 2293, OMA.k _ 2 151, OMA.k _ 3 233, OMA.k _ 3 239, OMA.k _ 2 163, OMA.k _ 2 167,
    OMA.k _ 3 257, OMA.k _ 3 263, OMA.k _ 2 179, OMA.k _ 7 643, OMA.k _ 3 281, OMA.k _ 2 191,
    OMA.k _ 3 293, OMA.k _ 2 199, OMA.k _ 5 509, OMA.k _ 3 311, OMA.k _ 2 211, OMA.k _ 11 1187,
    OMA.k _ 7 769, OMA.k _ 2 223, OMA.k _ 2 227, OMA.k _ 3 347, OMA.k _ 3 353, OMA.k _ 2 239,
    OMA.k _ 7 853, OMA.k _ 5 619, OMA.k _ 2 251, OMA.k _ 3 383, OMA.k _ 3 389, OMA.k _ 2 263,
    OMA.k _ 3 401, OMA.k _ 2 271, OMA.k _ 19 2621, OMA.k _ 3 419, OMA.k _ 2 283, OMA.k _ 3 431,
    OMA.k _ 7 1021, OMA.k _ 3 443, OMA.k _ 3 449, OMA.k _ 7 1063, OMA.k _ 2 307, OMA.k _ 2 311,
    OMA.k _ 13 2053, OMA.k _ 3 479, OMA.k _ 5 809, OMA.k _ 3 491, OMA.k _ 2 331, OMA.k _ 3 503,
    OMA.k _ 3 509, OMA.k _ 5 859, OMA.k _ 2 347, OMA.k _ 7 1231, OMA.k _ 23 4093, OMA.k _ 2 359,
    OMA.k _ 19 3457, OMA.k _ 2 367, OMA.k _ 3 557, OMA.k _ 3 563, OMA.k _ 2 379, OMA.k _ 2 383,
    OMA.k _ 13 2521, OMA.k _ 3 587, OMA.k _ 3 593, OMA.k _ 3 599, OMA.k _ 5 1009, OMA.k _ 5 1019,
    OMA.k _ 3 617, OMA.k _ 5 1039, OMA.k _ 2 419, OMA.k _ 7 1483, OMA.k _ 3 641, OMA.k _ 2 431,
    OMA.k _ 3 653, OMA.k _ 2 439, OMA.k _ 2 443, OMA.k _ 7 1567, OMA.k _ 3 677, OMA.k _ 3 683,
    OMA.k _ 7 1609, OMA.k _ 2 463, OMA.k _ 2 467, OMA.k _ 13 3067, OMA.k _ 11 2617, OMA.k _ 2 479,
    OMA.k _ 7 1693, OMA.k _ 2 487, OMA.k _ 2 491, OMA.k _ 3 743, OMA.k _ 2 499, OMA.k _ 2 503,
    OMA.k _ 3 761, OMA.k _ 5 1279, OMA.k _ 3 773, OMA.k _ 31 8059, OMA.k _ 2 523, OMA.k _ 5 1319,
    OMA.k _ 3 797, OMA.k _ 23 6163, OMA.k _ 3 809, OMA.k _ 19 5167, OMA.k _ 2 547, OMA.k _ 3 827,
    OMA.k _ 13 3613, OMA.k _ 3 839, OMA.k _ 2 563, OMA.k _ 7 1987, OMA.k _ 2 571, OMA.k _ 3 863,
    OMA.k _ 7 2029, OMA.k _ 5 1459, OMA.k _ 2 587, OMA.k _ 3 887, OMA.k _ 5 1489, OMA.k _ 2 599,
    OMA.k _ 7 2113, OMA.k _ 2 607, OMA.k _ 7 2141, OMA.k _ 13 4003, OMA.k _ 2 619, OMA.k _ 5 1559,
    OMA.k _ 3 941, OMA.k _ 2 631, OMA.k _ 3 953, OMA.k _ 7 2239, OMA.k _ 2 643, OMA.k _ 2 647,
    OMA.k _ 3 977, OMA.k _ 3 983, OMA.k _ 2 659, OMA.k _ 79 26227, OMA.k _ 5 1669, OMA.k _ 7 2351,
    OMA.k _ 3 1013, OMA.k _ 3 1019, OMA.k _ 2 683, OMA.k _ 3 1031, OMA.k _ 2 691, OMA.k _ 13 4523,
    OMA.k _ 3 1049, OMA.k _ 5 1759, OMA.k _ 3 1061, OMA.k _ 19 6763, OMA.k _ 5 1789, OMA.k _ 2 719,
    OMA.k _ 79 28597, OMA.k _ 2 727, OMA.k _ 3 1097, OMA.k _ 3 1103, OMA.k _ 2 739, OMA.k _ 2 743,
    OMA.k _ 7 2617, OMA.k _ 2 751, OMA.k _ 5 1889, OMA.k _ 7 2659, OMA.k _ 11 4201, OMA.k _ 3 1151,
    OMA.k _ 19 7333, OMA.k _ 3 1163, OMA.k _ 5 1949, OMA.k _ 37 14503, OMA.k _ 2 787,
    OMA.k _ 3 1187, OMA.k _ 3 1193, OMA.k _ 5 1999, OMA.k _ 11 4421, OMA.k _ 37 14947,
    OMA.k _ 2 811, OMA.k _ 3 1223, OMA.k _ 3 1229, OMA.k _ 2 823, OMA.k _ 2 827, OMA.k _ 13 5407,
    OMA.k _ 5 2089, OMA.k _ 2 839, OMA.k _ 7 2953, OMA.k _ 11 4663, OMA.k _ 3 1277, OMA.k _ 3 1283,
    OMA.k _ 2 859, OMA.k _ 2 863, OMA.k _ 3 1301, OMA.k _ 3 1307, OMA.k _ 11 4817, OMA.k _ 3 1319,
    OMA.k _ 2 883, OMA.k _ 2 887, OMA.k _ 7 3121, OMA.k _ 5 2239, OMA.k _ 13 5849, OMA.k _ 7 3163,
    OMA.k _ 2 907, OMA.k _ 2 911, OMA.k _ 3 1373, OMA.k _ 2 919, OMA.k _ 5 2309, OMA.k _ 37 17167,
    OMA.k _ 29 13513, OMA.k _ 5 2339, OMA.k _ 3 1409, OMA.k _ 29 13687, OMA.k _ 2 947,
    OMA.k _ 3 1427, OMA.k _ 3 1433, OMA.k _ 3 1439, OMA.k _ 7 3373, OMA.k _ 2 967, OMA.k _ 2 971,
    OMA.k _ 13 6343, OMA.k _ 17 8329, OMA.k _ 2 983, OMA.k _ 3 1481, OMA.k _ 2 991, OMA.k _ 3 1493,
    OMA.k _ 3 1499, OMA.k _ 11 5521, OMA.k _ 3 1511, OMA.k _ 7 3541, OMA.k _ 3 1523,
    OMA.k _ 2 1019, OMA.k _ 7 3583, OMA.k _ 11 5653, OMA.k _ 2 1031, OMA.k _ 3 1553,
    OMA.k _ 2 1039, OMA.k _ 5 2609, OMA.k _ 3 1571, OMA.k _ 2 1051, OMA.k _ 3 1583, OMA.k _ 7 3709,
    OMA.k _ 2 1063, OMA.k _ 3 1601, OMA.k _ 3 1607, OMA.k _ 3 1613, OMA.k _ 3 1619, OMA.k _ 7 3793,
    OMA.k _ 2 1087, OMA.k _ 2 1091, OMA.k _ 31 16987, OMA.k _ 5 2749, OMA.k _ 2 1103,
    OMA.k _ 7 3877, OMA.k _ 3 1667, OMA.k _ 5 2789, OMA.k _ 7 3919, OMA.k _ 2 1123, OMA.k _ 5 2819,
    OMA.k _ 3 1697, OMA.k _ 11 6247, OMA.k _ 3 1709, OMA.k _ 7 4003, OMA.k _ 3 1721,
    OMA.k _ 2 1151, OMA.k _ 3 1733, OMA.k _ 11 6379, OMA.k _ 2 1163, OMA.k _ 13 7591,
    OMA.k _ 2 1171, OMA.k _ 5 2939, OMA.k _ 7 4129, OMA.k _ 29 17167, OMA.k _ 2 1187,
    OMA.k _ 3 1787, OMA.k _ 11 6577, OMA.k _ 5 2999]
