import OMAReductions.R_oeis_a317595_R1
-- Step oeis-a317595.R1.H1: hypothesis H1 of reduction oeis-a317595.R1
-- Credit: @muhuuh

/-!
A finite check: for each `2 ≤ n ≤ 300` explicit primes `p + q = 2n` (by `norm_num`).
-/

theorem kk_ {n : ℕ} (p q : ℕ) (h : p.Prime ∧ q.Prime ∧ p + q = 2 * n := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num) : OMA.S_oeis_a317595.DefinedAt n := ⟨p, q, h⟩

theorem OMA.solution : OMA.R_oeis_a317595_R1.H1 := by
  intro n hn h2
  interval_cases n
  exacts [kk_ 2 2,kk_ 3 3,kk_ 3 5,kk_ 3 7,kk_ 5 7,kk_ 3 11,kk_ 3 13,kk_ 5 13,kk_ 3 17,kk_ 3 19,
    kk_ 5 19,kk_ 3 23,kk_ 5 23,kk_ 7 23,kk_ 3 29,kk_ 3 31,kk_ 5 31,kk_ 7 31,kk_ 3 37,kk_ 5 37,
    kk_ 3 41,kk_ 3 43,kk_ 5 43,kk_ 3 47,kk_ 5 47,kk_ 7 47,kk_ 3 53,kk_ 5 53,kk_ 7 53,kk_ 3 59,
    kk_ 3 61,kk_ 5 61,kk_ 7 61,kk_ 3 67,kk_ 5 67,kk_ 3 71,kk_ 3 73,kk_ 5 73,kk_ 7 73,kk_ 3 79,
    kk_ 5 79,kk_ 3 83,kk_ 5 83,kk_ 7 83,kk_ 3 89,kk_ 5 89,kk_ 7 89,kk_ 19 79,kk_ 3 97,kk_ 5 97,
    kk_ 3 101,kk_ 3 103,kk_ 5 103,kk_ 3 107,kk_ 3 109,kk_ 5 109,kk_ 3 113,kk_ 5 113,kk_ 7 113,
    kk_ 13 109,kk_ 11 113,kk_ 13 113,kk_ 19 109,kk_ 3 127,kk_ 5 127,kk_ 3 131,kk_ 5 131,kk_ 7 131,
    kk_ 3 137,kk_ 3 139,kk_ 5 139,kk_ 7 139,kk_ 11 137,kk_ 11 139,kk_ 3 149,kk_ 3 151,kk_ 5 151,
    kk_ 7 151,kk_ 3 157,kk_ 5 157,kk_ 7 157,kk_ 3 163,kk_ 5 163,kk_ 3 167,kk_ 5 167,kk_ 7 167,
    kk_ 3 173,kk_ 5 173,kk_ 7 173,kk_ 3 179,kk_ 3 181,kk_ 5 181,kk_ 7 181,kk_ 11 179,kk_ 11 181,
    kk_ 3 191,kk_ 3 193,kk_ 5 193,kk_ 3 197,kk_ 3 199,kk_ 5 199,kk_ 7 199,kk_ 11 197,kk_ 11 199,
    kk_ 13 199,kk_ 3 211,kk_ 5 211,kk_ 7 211,kk_ 23 197,kk_ 11 211,kk_ 13 211,kk_ 3 223,kk_ 5 223,
    kk_ 3 227,kk_ 3 229,kk_ 5 229,kk_ 3 233,kk_ 5 233,kk_ 7 233,kk_ 3 239,kk_ 3 241,kk_ 5 241,
    kk_ 7 241,kk_ 11 239,kk_ 11 241,kk_ 3 251,kk_ 5 251,kk_ 7 251,kk_ 3 257,kk_ 5 257,kk_ 7 257,
    kk_ 3 263,kk_ 5 263,kk_ 7 263,kk_ 3 269,kk_ 3 271,kk_ 5 271,kk_ 7 271,kk_ 3 277,kk_ 5 277,
    kk_ 3 281,kk_ 3 283,kk_ 5 283,kk_ 7 283,kk_ 11 281,kk_ 11 283,kk_ 3 293,kk_ 5 293,kk_ 7 293,
    kk_ 19 283,kk_ 11 293,kk_ 13 293,kk_ 31 277,kk_ 3 307,kk_ 5 307,kk_ 3 311,kk_ 3 313,kk_ 5 313,
    kk_ 3 317,kk_ 5 317,kk_ 7 317,kk_ 13 313,kk_ 11 317,kk_ 13 317,kk_ 19 313,kk_ 3 331,kk_ 5 331,
    kk_ 7 331,kk_ 3 337,kk_ 5 337,kk_ 7 337,kk_ 29 317,kk_ 11 337,kk_ 3 347,kk_ 3 349,kk_ 5 349,
    kk_ 3 353,kk_ 5 353,kk_ 7 353,kk_ 3 359,kk_ 5 359,kk_ 7 359,kk_ 19 349,kk_ 3 367,kk_ 5 367,
    kk_ 7 367,kk_ 3 373,kk_ 5 373,kk_ 7 373,kk_ 3 379,kk_ 5 379,kk_ 3 383,kk_ 5 383,kk_ 7 383,
    kk_ 3 389,kk_ 5 389,kk_ 7 389,kk_ 19 379,kk_ 3 397,kk_ 5 397,kk_ 3 401,kk_ 5 401,kk_ 7 401,
    kk_ 13 397,kk_ 3 409,kk_ 5 409,kk_ 7 409,kk_ 17 401,kk_ 11 409,kk_ 3 419,kk_ 3 421,kk_ 5 421,
    kk_ 7 421,kk_ 11 419,kk_ 11 421,kk_ 3 431,kk_ 3 433,kk_ 5 433,kk_ 7 433,kk_ 3 439,kk_ 5 439,
    kk_ 3 443,kk_ 5 443,kk_ 7 443,kk_ 3 449,kk_ 5 449,kk_ 7 449,kk_ 19 439,kk_ 3 457,kk_ 5 457,
    kk_ 3 461,kk_ 3 463,kk_ 5 463,kk_ 3 467,kk_ 5 467,kk_ 7 467,kk_ 13 463,kk_ 11 467,kk_ 13 467,
    kk_ 3 479,kk_ 5 479,kk_ 7 479,kk_ 31 457,kk_ 3 487,kk_ 5 487,kk_ 3 491,kk_ 5 491,kk_ 7 491,
    kk_ 13 487,kk_ 3 499,kk_ 5 499,kk_ 3 503,kk_ 5 503,kk_ 7 503,kk_ 3 509,kk_ 5 509,kk_ 7 509,
    kk_ 19 499,kk_ 11 509,kk_ 13 509,kk_ 3 521,kk_ 3 523,kk_ 5 523,kk_ 7 523,kk_ 11 521,
    kk_ 11 523,kk_ 13 523,kk_ 17 521,kk_ 17 523,kk_ 19 523,kk_ 3 541,kk_ 5 541,kk_ 7 541,
    kk_ 3 547,kk_ 5 547,kk_ 7 547,kk_ 47 509,kk_ 11 547,kk_ 3 557,kk_ 5 557,kk_ 7 557,kk_ 3 563,
    kk_ 5 563,kk_ 7 563,kk_ 3 569,kk_ 3 571,kk_ 5 571,kk_ 7 571,kk_ 3 577,kk_ 5 577,kk_ 7 577,
    kk_ 17 569,kk_ 11 577,kk_ 3 587,kk_ 5 587,kk_ 7 587,kk_ 3 593,kk_ 5 593,kk_ 7 593]
