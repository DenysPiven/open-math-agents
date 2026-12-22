import OMAReductions.R_oeis_a103274_R1_H2_R1_H2_R1
import Mathlib

open  OMA.R_oeis_a103274_R1_H2_R1_H2_R1 in
theorem OMA.k (p q r : ℕ) (h : q.Prime ∧ r.Prime ∧ p = 2 * q + r := by refine ⟨by norm_num, by norm_num, by norm_num⟩) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := ⟨q, r, h⟩


namespace OMA.Sol_oeis_a103274_R1_H2_R1_H2_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C551 : ∀ p : ℕ, 551 ≤ p → p ≤ 1050 → p.Prime → 
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 5 547, OMA.k _ 3 557, OMA.k _ 3 563, OMA.k _ 7 557, OMA.k _ 3 571, OMA.k _ 5 577,
    OMA.k _ 3 587, OMA.k _ 3 593, OMA.k _ 7 587, OMA.k _ 3 601, OMA.k _ 3 607, OMA.k _ 2 613,
    OMA.k _ 3 613, OMA.k _ 7 617, OMA.k _ 5 631, OMA.k _ 13 617, OMA.k _ 2 643, OMA.k _ 3 647,
    OMA.k _ 3 653, OMA.k _ 7 647, OMA.k _ 7 659, OMA.k _ 2 673, OMA.k _ 3 677, OMA.k _ 7 677,
    OMA.k _ 5 691, OMA.k _ 13 683, OMA.k _ 5 709, OMA.k _ 13 701, OMA.k _ 3 727, OMA.k _ 3 733,
    OMA.k _ 2 739, OMA.k _ 37 677, OMA.k _ 3 751, OMA.k _ 2 757, OMA.k _ 13 743, OMA.k _ 2 769,
    OMA.k _ 7 773, OMA.k _ 5 787, OMA.k _ 11 787, OMA.k _ 7 797, OMA.k _ 5 811, OMA.k _ 7 809,
    OMA.k _ 2 823, OMA.k _ 3 823, OMA.k _ 5 829, OMA.k _ 7 839, OMA.k _ 2 853, OMA.k _ 3 853,
    OMA.k _ 2 859, OMA.k _ 7 863, OMA.k _ 2 877, OMA.k _ 3 877, OMA.k _ 2 883, OMA.k _ 13 881,
    OMA.k _ 2 907, OMA.k _ 19 881, OMA.k _ 5 919, OMA.k _ 13 911, OMA.k _ 2 937, OMA.k _ 3 941,
    OMA.k _ 3 947, OMA.k _ 7 953, OMA.k _ 2 967, OMA.k _ 3 971, OMA.k _ 3 977, OMA.k _ 7 977,
    OMA.k _ 3 991, OMA.k _ 13 983, OMA.k _ 2 1009, OMA.k _ 3 1013, OMA.k _ 19 983, OMA.k _ 5 1021,
    OMA.k _ 7 1019, OMA.k _ 3 1033, OMA.k _ 5 1039]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1051 : ∀ p : ℕ, 1051 ≤ p → p ≤ 1550 → p.Prime → 
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 19 1013, OMA.k _ 5 1051, OMA.k _ 7 1049, OMA.k _ 3 1063, OMA.k _ 13 1061,
    OMA.k _ 2 1087, OMA.k _ 3 1087, OMA.k _ 2 1093, OMA.k _ 3 1097, OMA.k _ 3 1103, OMA.k _ 7 1103,
    OMA.k _ 3 1117, OMA.k _ 3 1123, OMA.k _ 11 1129, OMA.k _ 31 1091, OMA.k _ 5 1153,
    OMA.k _ 31 1109, OMA.k _ 5 1171, OMA.k _ 3 1181, OMA.k _ 3 1187, OMA.k _ 7 1187,
    OMA.k _ 13 1187, OMA.k _ 2 1213, OMA.k _ 3 1217, OMA.k _ 3 1223, OMA.k _ 7 1217,
    OMA.k _ 3 1231, OMA.k _ 13 1223, OMA.k _ 5 1249, OMA.k _ 23 1231, OMA.k _ 31 1217,
    OMA.k _ 2 1279, OMA.k _ 3 1283, OMA.k _ 7 1277, OMA.k _ 3 1291, OMA.k _ 2 1297, OMA.k _ 3 1297,
    OMA.k _ 2 1303, OMA.k _ 11 1297, OMA.k _ 7 1307, OMA.k _ 3 1321, OMA.k _ 17 1327,
    OMA.k _ 3 1361, OMA.k _ 3 1367, OMA.k _ 7 1367, OMA.k _ 13 1373, OMA.k _ 5 1399,
    OMA.k _ 7 1409, OMA.k _ 2 1423, OMA.k _ 3 1423, OMA.k _ 2 1429, OMA.k _ 3 1433, OMA.k _ 7 1433,
    OMA.k _ 2 1447, OMA.k _ 3 1447, OMA.k _ 3 1453, OMA.k _ 19 1433, OMA.k _ 5 1471,
    OMA.k _ 37 1409, OMA.k _ 2 1483, OMA.k _ 3 1483, OMA.k _ 2 1489, OMA.k _ 3 1493,
    OMA.k _ 11 1489, OMA.k _ 17 1489, OMA.k _ 19 1493, OMA.k _ 31 1481, OMA.k _ 3 1543]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1551 : ∀ p : ℕ, 1551 ≤ p → p ≤ 2050 → p.Prime → 
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 2 1549, OMA.k _ 3 1553, OMA.k _ 7 1553, OMA.k _ 2 1567, OMA.k _ 13 1553,
    OMA.k _ 2 1579, OMA.k _ 7 1583, OMA.k _ 2 1597, OMA.k _ 3 1601, OMA.k _ 13 1583,
    OMA.k _ 2 1609, OMA.k _ 3 1613, OMA.k _ 7 1607, OMA.k _ 3 1621, OMA.k _ 5 1627,
    OMA.k _ 19 1619, OMA.k _ 3 1657, OMA.k _ 2 1663, OMA.k _ 3 1663, OMA.k _ 13 1667,
    OMA.k _ 2 1693, OMA.k _ 3 1693, OMA.k _ 5 1699, OMA.k _ 11 1699, OMA.k _ 7 1709,
    OMA.k _ 5 1723, OMA.k _ 37 1667, OMA.k _ 3 1741, OMA.k _ 3 1747, OMA.k _ 3 1753,
    OMA.k _ 79 1619, OMA.k _ 3 1777, OMA.k _ 2 1783, OMA.k _ 3 1783, OMA.k _ 7 1787,
    OMA.k _ 5 1801, OMA.k _ 11 1801, OMA.k _ 61 1709, OMA.k _ 23 1801, OMA.k _ 7 1847,
    OMA.k _ 3 1861, OMA.k _ 2 1867, OMA.k _ 3 1867, OMA.k _ 2 1873, OMA.k _ 3 1873, OMA.k _ 5 1879,
    OMA.k _ 11 1879, OMA.k _ 3 1901, OMA.k _ 3 1907, OMA.k _ 29 1873, OMA.k _ 13 1907,
    OMA.k _ 41 1867, OMA.k _ 19 1913, OMA.k _ 11 1951, OMA.k _ 3 1973, OMA.k _ 7 1973,
    OMA.k _ 3 1987, OMA.k _ 2 1993, OMA.k _ 3 1993, OMA.k _ 2 1999, OMA.k _ 7 1997, OMA.k _ 3 2011,
    OMA.k _ 5 2017, OMA.k _ 13 2003, OMA.k _ 5 2029]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2051 : ∀ p : ℕ, 2051 ≤ p → p ≤ 2550 → p.Prime → 
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 7 2039, OMA.k _ 5 2053, OMA.k _ 3 2063, OMA.k _ 41 1999, OMA.k _ 7 2069,
    OMA.k _ 2 2083, OMA.k _ 3 2083, OMA.k _ 5 2089, OMA.k _ 11 2089, OMA.k _ 7 2099,
    OMA.k _ 23 2083, OMA.k _ 31 2069, OMA.k _ 3 2131, OMA.k _ 2 2137, OMA.k _ 3 2137,
    OMA.k _ 5 2143, OMA.k _ 31 2099, OMA.k _ 13 2153, OMA.k _ 31 2141, OMA.k _ 2 2203,
    OMA.k _ 3 2207, OMA.k _ 7 2207, OMA.k _ 17 2203, OMA.k _ 13 2213, OMA.k _ 2 2239,
    OMA.k _ 7 2237, OMA.k _ 23 2221, OMA.k _ 13 2243, OMA.k _ 2 2269, OMA.k _ 7 2267,
    OMA.k _ 3 2281, OMA.k _ 3 2287, OMA.k _ 2 2293, OMA.k _ 11 2287, OMA.k _ 7 2297,
    OMA.k _ 11 2311, OMA.k _ 3 2333, OMA.k _ 37 2267, OMA.k _ 3 2341, OMA.k _ 2 2347,
    OMA.k _ 3 2351, OMA.k _ 7 2357, OMA.k _ 3 2371, OMA.k _ 2 2377, OMA.k _ 3 2377, OMA.k _ 3 2383,
    OMA.k _ 2 2389, OMA.k _ 3 2393, OMA.k _ 11 2389, OMA.k _ 3 2411, OMA.k _ 3 2417,
    OMA.k _ 7 2423, OMA.k _ 2 2437, OMA.k _ 3 2441, OMA.k _ 11 2437, OMA.k _ 13 2441,
    OMA.k _ 3 2467, OMA.k _ 2 2473, OMA.k _ 13 2477, OMA.k _ 31 2459, OMA.k _ 5 2521,
    OMA.k _ 31 2477, OMA.k _ 2 2539, OMA.k _ 3 2543]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2551 : ∀ p : ℕ, 2551 ≤ p → p ≤ 3000 → p.Prime → 
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
  intro p h1 h2 x0
  interval_cases p <;> first | (absurd x0; norm_num; done) | skip
  exacts [OMA.k _ 37 2477, OMA.k _ 3 2551, OMA.k _ 11 2557, OMA.k _ 17 2557, OMA.k _ 7 2579,
    OMA.k _ 29 2551, OMA.k _ 13 2591, OMA.k _ 2 2617, OMA.k _ 41 2551, OMA.k _ 7 2633,
    OMA.k _ 5 2647, OMA.k _ 13 2633, OMA.k _ 2 2659, OMA.k _ 7 2657, OMA.k _ 3 2671,
    OMA.k _ 3 2677, OMA.k _ 2 2683, OMA.k _ 3 2683, OMA.k _ 2 2689, OMA.k _ 3 2693, OMA.k _ 7 2693,
    OMA.k _ 2 2707, OMA.k _ 3 2707, OMA.k _ 3 2713, OMA.k _ 5 2719, OMA.k _ 19 2693,
    OMA.k _ 5 2731, OMA.k _ 19 2711, OMA.k _ 2 2749, OMA.k _ 7 2753, OMA.k _ 5 2767,
    OMA.k _ 11 2767, OMA.k _ 7 2777, OMA.k _ 3 2791, OMA.k _ 2 2797, OMA.k _ 3 2797,
    OMA.k _ 11 2797, OMA.k _ 7 2819, OMA.k _ 2 2833, OMA.k _ 3 2837, OMA.k _ 7 2837,
    OMA.k _ 3 2851, OMA.k _ 2 2857, OMA.k _ 11 2857, OMA.k _ 13 2861, OMA.k _ 5 2887,
    OMA.k _ 3 2897, OMA.k _ 3 2903, OMA.k _ 7 2903, OMA.k _ 5 2917, OMA.k _ 11 2917,
    OMA.k _ 7 2939, OMA.k _ 2 2953, OMA.k _ 3 2957, OMA.k _ 3 2963, OMA.k _ 7 2957,
    OMA.k _ 23 2953]

end OMA.Sol_oeis_a103274_R1_H2_R1_H2_R1_H1

open OMA.Sol_oeis_a103274_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a103274_R1_H2_R1_H2_R1.H1 := by
  intro p h1 h2 x0
  by_cases c551 : p ≤ 1050
  · exact C551 p (by omega) c551 x0
  by_cases c1051 : p ≤ 1550
  · exact C1051 p (by omega) c1051 x0
  by_cases c1551 : p ≤ 2050
  · exact C1551 p (by omega) c1551 x0
  by_cases c2051 : p ≤ 2550
  · exact C2051 p (by omega) c2051 x0
  exact C2551 p (by omega) h2 x0
