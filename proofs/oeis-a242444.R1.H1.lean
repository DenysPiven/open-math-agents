import OMAReductions.R_oeis_a242444_R1

open  OMA.R_oeis_a242444_R1 in
theorem OMA.k (n k p : ℕ) (h : k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by refine ⟨by norm_num, by norm_num, by norm_num, by decide⟩) :
    ∃ k p : ℕ, k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := ⟨k, p, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a242444_R1.H1 := by
  intro n h1 h2
  interval_cases n
  exacts [OMA.k _ 4 809, OMA.k _ 3 1439, OMA.k _ 2 463, OMA.k _ 11 1301, OMA.k _ 5 593,
    OMA.k _ 7 1627, OMA.k _ 8 29, OMA.k _ 7 1553, OMA.k _ 4 1741, OMA.k _ 5 223, OMA.k _ 6 1291,
    OMA.k _ 11 661, OMA.k _ 4 349, OMA.k _ 5 149, OMA.k _ 13 463, OMA.k _ 3 1657, OMA.k _ 2 1399,
    OMA.k _ 7 457, OMA.k _ 2 467, OMA.k _ 3 1453, OMA.k _ 8 1723, OMA.k _ 3 1039, OMA.k _ 7 1451,
    OMA.k _ 11 1609, OMA.k _ 8 439, OMA.k _ 9 509, OMA.k _ 11 31, OMA.k _ 5 1801, OMA.k _ 12 1499,
    OMA.k _ 5 601, OMA.k _ 16 1123, OMA.k _ 13 89, OMA.k _ 4 823, OMA.k _ 33 1367, OMA.k _ 16 331,
    OMA.k _ 5 829, OMA.k _ 3 419, OMA.k _ 9 163, OMA.k _ 5 151, OMA.k _ 3 1049, OMA.k _ 6 997,
    OMA.k _ 17 739, OMA.k _ 9 607, OMA.k _ 13 1433, OMA.k _ 16 1087, OMA.k _ 3 421, OMA.k _ 11 971,
    OMA.k _ 17 433, OMA.k _ 2 1423, OMA.k _ 3 211, OMA.k _ 4 1543, OMA.k _ 7 349, OMA.k _ 4 1307,
    OMA.k _ 11 1399, OMA.k _ 9 47, OMA.k _ 3 1481, OMA.k _ 2 1429, OMA.k _ 7 389, OMA.k _ 6 53,
    OMA.k _ 5 229, OMA.k _ 3 1697, OMA.k _ 13 599, OMA.k _ 11 1453, OMA.k _ 7 1873, OMA.k _ 7 937,
    OMA.k _ 13 487, OMA.k _ 2 479, OMA.k _ 9 1301, OMA.k _ 7 313, OMA.k _ 5 1381, OMA.k _ 3 853,
    OMA.k _ 7 1489, OMA.k _ 4 1801, OMA.k _ 5 1307, OMA.k _ 4 601, OMA.k _ 3 1069, OMA.k _ 29 911,
    OMA.k _ 13 661, OMA.k _ 8 271, OMA.k _ 3 857, OMA.k _ 2 1447, OMA.k _ 7 709, OMA.k _ 16 1667,
    OMA.k _ 5 541, OMA.k _ 32 353, OMA.k _ 13 103, OMA.k _ 7 79, OMA.k _ 3 1721, OMA.k _ 2 1453,
    OMA.k _ 5 1783, OMA.k _ 3 431, OMA.k _ 7 1069, OMA.k _ 5 1087, OMA.k _ 5 1709, OMA.k _ 4 1093,
    OMA.k _ 11 241, OMA.k _ 2 1459, OMA.k _ 11 193, OMA.k _ 2 487, OMA.k _ 3 433, OMA.k _ 6 379,
    OMA.k _ 7 199, OMA.k _ 5 1873, OMA.k _ 5 937, OMA.k _ 4 1831, OMA.k _ 9 193, OMA.k _ 8 1619,
    OMA.k _ 5 313, OMA.k _ 4 367, OMA.k _ 3 1523, OMA.k _ 16 1783, OMA.k _ 13 1009, OMA.k _ 2 1471,
    OMA.k _ 5 157, OMA.k _ 2 491, OMA.k _ 9 97, OMA.k _ 8 829, OMA.k _ 13 349, OMA.k _ 24 823,
    OMA.k _ 7 241, OMA.k _ 23 67, OMA.k _ 11 521, OMA.k _ 7 1609, OMA.k _ 3 1753, OMA.k _ 3 877,
    OMA.k _ 5 79, OMA.k _ 3 439, OMA.k _ 9 1049, OMA.k _ 2 1483, OMA.k _ 31 883, OMA.k _ 7 727,
    OMA.k _ 17 829, OMA.k _ 5 317, OMA.k _ 3 881, OMA.k _ 8 31, OMA.k _ 11 1033, OMA.k _ 2 1489,
    OMA.k _ 7 1297, OMA.k _ 16 163, OMA.k _ 9 1129, OMA.k _ 4 373, OMA.k _ 7 1259, OMA.k _ 6 719,
    OMA.k _ 5 1753, OMA.k _ 3 443, OMA.k _ 13 59, OMA.k _ 2 499, OMA.k _ 3 1109, OMA.k _ 4 1373,
    OMA.k _ 5 1039, OMA.k _ 3 1777, OMA.k _ 7 449, OMA.k _ 14 439, OMA.k _ 17 1621, OMA.k _ 5 641,
    OMA.k _ 7 409, OMA.k _ 14 1381, OMA.k _ 3 223, OMA.k _ 4 1129, OMA.k _ 5 241, OMA.k _ 17 431,
    OMA.k _ 17 619, OMA.k _ 2 503, OMA.k _ 11 1297, OMA.k _ 10 463, OMA.k _ 5 1289, OMA.k _ 8 1039,
    OMA.k _ 5 1129, OMA.k _ 8 977, OMA.k _ 5 1453, OMA.k _ 4 631, OMA.k _ 3 449, OMA.k _ 4 379,
    OMA.k _ 7 619, OMA.k _ 6 281, OMA.k _ 17 2017, OMA.k _ 14 31, OMA.k _ 3 1801, OMA.k _ 15 1009,
    OMA.k _ 11 1609, OMA.k _ 5 487, OMA.k _ 3 1579, OMA.k _ 4 127, OMA.k _ 3 1129, OMA.k _ 7 83,
    OMA.k _ 7 1951, OMA.k _ 2 509, OMA.k _ 5 733, OMA.k _ 5 163, OMA.k _ 7 1123, OMA.k _ 17 127,
    OMA.k _ 7 1249, OMA.k _ 2 1531, OMA.k _ 3 227, OMA.k _ 5 1471, OMA.k _ 17 389, OMA.k _ 9 101,
    OMA.k _ 7 1879, OMA.k _ 18 1093, OMA.k _ 11 457, OMA.k _ 8 2017, OMA.k _ 9 1721, OMA.k _ 4 641,
    OMA.k _ 29 61, OMA.k _ 7 419, OMA.k _ 9 1699, OMA.k _ 29 1471, OMA.k _ 3 457, OMA.k _ 2 1543,
    OMA.k _ 13 1303, OMA.k _ 7 2017, OMA.k _ 3 229, OMA.k _ 7 673, OMA.k _ 11 409, OMA.k _ 13 1709,
    OMA.k _ 5 1321, OMA.k _ 2 1549, OMA.k _ 3 1607, OMA.k _ 14 1951, OMA.k _ 5 1489, OMA.k _ 8 97,
    OMA.k _ 19 1531, OMA.k _ 8 809, OMA.k _ 5 1409, OMA.k _ 4 907, OMA.k _ 3 461, OMA.k _ 8 1459,
    OMA.k _ 5 1993, OMA.k _ 5 997, OMA.k _ 17 151, OMA.k _ 5 499, OMA.k _ 9 1361, OMA.k _ 4 1951,
    OMA.k _ 11 499, OMA.k _ 2 521, OMA.k _ 3 1621, OMA.k _ 8 619, OMA.k _ 5 751, OMA.k _ 5 167,
    OMA.k _ 7 1321, OMA.k _ 2 1567, OMA.k _ 3 929, OMA.k _ 2 523, OMA.k _ 25 241, OMA.k _ 4 1439,
    OMA.k _ 5 1759, OMA.k _ 4 131, OMA.k _ 3 233, OMA.k _ 13 1489, OMA.k _ 5 1091, OMA.k _ 11 1249,
    OMA.k _ 13 1429]
