import OMAReductions.R_oeis_a156642_R1
-- Step oeis-a156642.R1.H1: hypothesis H1 of reduction oeis-a156642.R1
-- Credit: @muhuuh

/-!
A finite check: for each `1 ≤ n ≤ 300` explicit primes `p, q ≡ 3 (mod 4)` with
`p + q = 4n + 2` (by `norm_num`).
-/

open  OMA.R_oeis_a156642_R1 in
theorem OMA.k (n p q : ℕ) (h : p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * n + 2 := by norm_num) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * n + 2 := ⟨p, q, h⟩

theorem OMA.solution : OMA.R_oeis_a156642_R1.H1 := by
  intro n hn h1
  interval_cases n
  exacts [OMA.k _ 3 3, OMA.k _ 3 7, OMA.k _ 3 11, OMA.k _ 7 11, OMA.k _ 3 19, OMA.k _ 3 23,
    OMA.k _ 7 23, OMA.k _ 3 31, OMA.k _ 7 31, OMA.k _ 11 31, OMA.k _ 3 43, OMA.k _ 3 47,
    OMA.k _ 7 47, OMA.k _ 11 47, OMA.k _ 3 59, OMA.k _ 7 59, OMA.k _ 3 67, OMA.k _ 3 71,
    OMA.k _ 7 71, OMA.k _ 3 79, OMA.k _ 3 83, OMA.k _ 7 83, OMA.k _ 11 83, OMA.k _ 19 79,
    OMA.k _ 19 83, OMA.k _ 3 103, OMA.k _ 3 107, OMA.k _ 7 107, OMA.k _ 11 107, OMA.k _ 19 103,
    OMA.k _ 19 107, OMA.k _ 3 127, OMA.k _ 3 131, OMA.k _ 7 131, OMA.k _ 3 139, OMA.k _ 7 139,
    OMA.k _ 11 139, OMA.k _ 3 151, OMA.k _ 7 151, OMA.k _ 11 151, OMA.k _ 3 163, OMA.k _ 3 167,
    OMA.k _ 7 167, OMA.k _ 11 167, OMA.k _ 3 179, OMA.k _ 7 179, OMA.k _ 11 179, OMA.k _ 3 191,
    OMA.k _ 7 191, OMA.k _ 3 199, OMA.k _ 7 199, OMA.k _ 11 199, OMA.k _ 3 211, OMA.k _ 7 211,
    OMA.k _ 11 211, OMA.k _ 3 223, OMA.k _ 3 227, OMA.k _ 7 227, OMA.k _ 11 227, OMA.k _ 3 239,
    OMA.k _ 7 239, OMA.k _ 11 239, OMA.k _ 3 251, OMA.k _ 7 251, OMA.k _ 11 251, OMA.k _ 3 263,
    OMA.k _ 7 263, OMA.k _ 3 271, OMA.k _ 7 271, OMA.k _ 11 271, OMA.k _ 3 283, OMA.k _ 7 283,
    OMA.k _ 11 283, OMA.k _ 47 251, OMA.k _ 19 283, OMA.k _ 23 283, OMA.k _ 3 307, OMA.k _ 3 311,
    OMA.k _ 7 311, OMA.k _ 11 311, OMA.k _ 19 307, OMA.k _ 19 311, OMA.k _ 3 331, OMA.k _ 7 331,
    OMA.k _ 11 331, OMA.k _ 83 263, OMA.k _ 3 347, OMA.k _ 7 347, OMA.k _ 11 347, OMA.k _ 3 359,
    OMA.k _ 7 359, OMA.k _ 3 367, OMA.k _ 7 367, OMA.k _ 11 367, OMA.k _ 3 379, OMA.k _ 3 383,
    OMA.k _ 7 383, OMA.k _ 11 383, OMA.k _ 19 379, OMA.k _ 19 383, OMA.k _ 23 383, OMA.k _ 31 379,
    OMA.k _ 31 383, OMA.k _ 59 359, OMA.k _ 3 419, OMA.k _ 7 419, OMA.k _ 11 419, OMA.k _ 3 431,
    OMA.k _ 7 431, OMA.k _ 3 439, OMA.k _ 3 443, OMA.k _ 7 443, OMA.k _ 11 443, OMA.k _ 19 439,
    OMA.k _ 19 443, OMA.k _ 3 463, OMA.k _ 3 467, OMA.k _ 7 467, OMA.k _ 11 467, OMA.k _ 3 479,
    OMA.k _ 7 479, OMA.k _ 3 487, OMA.k _ 3 491, OMA.k _ 7 491, OMA.k _ 3 499, OMA.k _ 3 503,
    OMA.k _ 7 503, OMA.k _ 11 503, OMA.k _ 19 499, OMA.k _ 19 503, OMA.k _ 3 523, OMA.k _ 7 523,
    OMA.k _ 11 523, OMA.k _ 47 491, OMA.k _ 19 523, OMA.k _ 23 523, OMA.k _ 3 547, OMA.k _ 7 547,
    OMA.k _ 11 547, OMA.k _ 59 503, OMA.k _ 3 563, OMA.k _ 7 563, OMA.k _ 3 571, OMA.k _ 7 571,
    OMA.k _ 11 571, OMA.k _ 23 563, OMA.k _ 3 587, OMA.k _ 7 587, OMA.k _ 11 587, OMA.k _ 3 599,
    OMA.k _ 7 599, OMA.k _ 3 607, OMA.k _ 7 607, OMA.k _ 11 607, OMA.k _ 3 619, OMA.k _ 7 619,
    OMA.k _ 11 619, OMA.k _ 3 631, OMA.k _ 7 631, OMA.k _ 11 631, OMA.k _ 3 643, OMA.k _ 3 647,
    OMA.k _ 7 647, OMA.k _ 11 647, OMA.k _ 3 659, OMA.k _ 7 659, OMA.k _ 11 659, OMA.k _ 31 643,
    OMA.k _ 19 659, OMA.k _ 23 659, OMA.k _ 3 683, OMA.k _ 7 683, OMA.k _ 3 691, OMA.k _ 7 691,
    OMA.k _ 11 691, OMA.k _ 23 683, OMA.k _ 19 691, OMA.k _ 23 691, OMA.k _ 59 659, OMA.k _ 3 719,
    OMA.k _ 7 719, OMA.k _ 3 727, OMA.k _ 7 727, OMA.k _ 11 727, OMA.k _ 3 739, OMA.k _ 3 743,
    OMA.k _ 7 743, OMA.k _ 3 751, OMA.k _ 7 751, OMA.k _ 11 751, OMA.k _ 23 743, OMA.k _ 19 751,
    OMA.k _ 23 751, OMA.k _ 59 719, OMA.k _ 31 751, OMA.k _ 43 743, OMA.k _ 3 787, OMA.k _ 7 787,
    OMA.k _ 11 787, OMA.k _ 59 743, OMA.k _ 19 787, OMA.k _ 23 787, OMA.k _ 3 811, OMA.k _ 7 811,
    OMA.k _ 11 811, OMA.k _ 3 823, OMA.k _ 3 827, OMA.k _ 7 827, OMA.k _ 11 827, OMA.k _ 3 839,
    OMA.k _ 7 839, OMA.k _ 11 839, OMA.k _ 31 823, OMA.k _ 19 839, OMA.k _ 3 859, OMA.k _ 3 863,
    OMA.k _ 7 863, OMA.k _ 11 863, OMA.k _ 19 859, OMA.k _ 19 863, OMA.k _ 3 883, OMA.k _ 3 887,
    OMA.k _ 7 887, OMA.k _ 11 887, OMA.k _ 19 883, OMA.k _ 19 887, OMA.k _ 3 907, OMA.k _ 3 911,
    OMA.k _ 7 911, OMA.k _ 3 919, OMA.k _ 7 919, OMA.k _ 11 919, OMA.k _ 23 911, OMA.k _ 19 919,
    OMA.k _ 23 919, OMA.k _ 59 887, OMA.k _ 3 947, OMA.k _ 7 947, OMA.k _ 11 947, OMA.k _ 43 919,
    OMA.k _ 19 947, OMA.k _ 3 967, OMA.k _ 3 971, OMA.k _ 7 971, OMA.k _ 11 971, OMA.k _ 3 983,
    OMA.k _ 7 983, OMA.k _ 3 991, OMA.k _ 7 991, OMA.k _ 11 991, OMA.k _ 23 983, OMA.k _ 19 991,
    OMA.k _ 23 991, OMA.k _ 47 971, OMA.k _ 3 1019, OMA.k _ 7 1019, OMA.k _ 11 1019,
    OMA.k _ 3 1031, OMA.k _ 7 1031, OMA.k _ 3 1039, OMA.k _ 7 1039, OMA.k _ 11 1039,
    OMA.k _ 3 1051, OMA.k _ 7 1051, OMA.k _ 11 1051, OMA.k _ 3 1063, OMA.k _ 7 1063,
    OMA.k _ 11 1063, OMA.k _ 47 1031, OMA.k _ 19 1063, OMA.k _ 23 1063, OMA.k _ 3 1087,
    OMA.k _ 3 1091, OMA.k _ 7 1091, OMA.k _ 11 1091, OMA.k _ 3 1103, OMA.k _ 7 1103,
    OMA.k _ 11 1103, OMA.k _ 31 1087, OMA.k _ 19 1103, OMA.k _ 3 1123, OMA.k _ 7 1123,
    OMA.k _ 11 1123, OMA.k _ 47 1091, OMA.k _ 19 1123, OMA.k _ 23 1123, OMA.k _ 47 1103,
    OMA.k _ 3 1151, OMA.k _ 7 1151, OMA.k _ 11 1151, OMA.k _ 3 1163, OMA.k _ 7 1163,
    OMA.k _ 3 1171, OMA.k _ 7 1171, OMA.k _ 11 1171, OMA.k _ 23 1163, OMA.k _ 3 1187,
    OMA.k _ 7 1187, OMA.k _ 11 1187, OMA.k _ 31 1171]
