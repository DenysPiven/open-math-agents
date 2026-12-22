import OMAReductions.R_oeis_a290342_R1
import Mathlib

/-!
The registered finite range of A290342 extends from 3 through 200.
Supply the three witnesses from the w01 finite-range calculation in each
case. The kernel checks both positivity conditions and the original identity.
-/

open OMA.S_oeis_a290342 OMA.R_oeis_a290342_R1 in
theorem kk_ (n x y z : ℕ) (h : 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = n := by decide +kernel) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = n := ⟨x, y, z, h⟩
theorem OMA.solution : OMA.R_oeis_a290342_R1.H1 := by
  intro n hn hpos
  interval_cases n
  exacts [kk_ _ 0 1 1, kk_ _ 1 1 1, kk_ _ 0 1 2, kk_ _ 1 1 2, kk_ _ 2 1 1, kk_ _ 0 1 3,
    kk_ _ 0 2 1, kk_ _ 1 2 1, kk_ _ 0 2 2, kk_ _ 0 1 4, kk_ _ 1 1 4, kk_ _ 0 2 3, kk_ _ 1 2 3,
    kk_ _ 2 1 4, kk_ _ 0 1 5, kk_ _ 0 2 4, kk_ _ 0 3 1, kk_ _ 1 3 1, kk_ _ 0 3 2, kk_ _ 1 3 2,
    kk_ _ 0 1 6, kk_ _ 0 3 3, kk_ _ 1 3 3, kk_ _ 3 1 5, kk_ _ 2 1 6, kk_ _ 0 3 4, kk_ _ 0 2 6,
    kk_ _ 0 1 7, kk_ _ 1 1 7, kk_ _ 2 3 4, kk_ _ 0 3 5, kk_ _ 1 3 5, kk_ _ 0 4 2, kk_ _ 0 2 7,
    kk_ _ 1 2 7, kk_ _ 0 1 8, kk_ _ 0 3 6, kk_ _ 1 3 6, kk_ _ 6 1 2, kk_ _ 0 4 4, kk_ _ 1 4 4,
    kk_ _ 0 2 8, kk_ _ 1 2 8, kk_ _ 0 3 7, kk_ _ 0 1 9, kk_ _ 1 1 9, kk_ _ 4 3 5, kk_ _ 2 3 7,
    kk_ _ 0 5 1, kk_ _ 1 5 1, kk_ _ 0 2 9, kk_ _ 0 3 8, kk_ _ 1 3 8, kk_ _ 0 5 3, kk_ _ 0 1 10,
    kk_ _ 1 1 10, kk_ _ 6 1 6, kk_ _ 0 4 7, kk_ _ 1 4 7, kk_ _ 3 2 9, kk_ _ 0 2 10, kk_ _ 1 2 10,
    kk_ _ 0 5 5, kk_ _ 1 5 5, kk_ _ 2 2 10, kk_ _ 0 1 11, kk_ _ 1 1 11, kk_ _ 4 3 8, kk_ _ 0 5 6,
    kk_ _ 1 5 6, kk_ _ 0 3 10, kk_ _ 0 2 11, kk_ _ 0 6 2, kk_ _ 1 6 2, kk_ _ 0 4 9, kk_ _ 0 5 7,
    kk_ _ 1 5 7, kk_ _ 0 1 12, kk_ _ 1 1 12, kk_ _ 0 6 4, kk_ _ 1 6 4, kk_ _ 0 3 11, kk_ _ 1 3 11,
    kk_ _ 0 2 12, kk_ _ 0 4 10, kk_ _ 1 4 10, kk_ _ 3 1 12, kk_ _ 2 2 12, kk_ _ 2 4 10,
    kk_ _ 6 5 3, kk_ _ 0 1 13, kk_ _ 1 1 13, kk_ _ 0 5 9, kk_ _ 0 3 12, kk_ _ 1 3 12, kk_ _ 0 4 11,
    kk_ _ 0 2 13, kk_ _ 0 6 7, kk_ _ 0 7 2, kk_ _ 1 7 2, kk_ _ 2 2 13, kk_ _ 0 7 3, kk_ _ 0 5 10,
    kk_ _ 1 5 10, kk_ _ 0 1 14, kk_ _ 0 6 8, kk_ _ 0 3 13, kk_ _ 0 4 12, kk_ _ 1 4 12, kk_ _ 2 6 8,
    kk_ _ 0 2 14, kk_ _ 1 2 14, kk_ _ 4 2 13, kk_ _ 0 5 11, kk_ _ 0 6 9, kk_ _ 1 6 9, kk_ _ 0 7 6,
    kk_ _ 1 7 6, kk_ _ 2 6 9, kk_ _ 0 1 15, kk_ _ 0 3 14, kk_ _ 1 3 14, kk_ _ 3 5 11, kk_ _ 0 7 7,
    kk_ _ 0 6 10, kk_ _ 0 2 15, kk_ _ 0 8 1, kk_ _ 1 8 1, kk_ _ 0 8 2, kk_ _ 1 8 2, kk_ _ 2 8 1,
    kk_ _ 0 7 8, kk_ _ 1 7 8, kk_ _ 3 6 10, kk_ _ 0 4 14, kk_ _ 0 1 16, kk_ _ 1 1 16, kk_ _ 3 8 2,
    kk_ _ 0 5 13, kk_ _ 1 5 13, kk_ _ 0 7 9, kk_ _ 0 2 16, kk_ _ 1 2 16, kk_ _ 3 4 14, kk_ _ 2 7 9,
    kk_ _ 2 2 16, kk_ _ 0 8 6, kk_ _ 0 6 12, kk_ _ 1 6 12, kk_ _ 0 4 15, kk_ _ 0 7 10,
    kk_ _ 0 3 16, kk_ _ 0 1 17, kk_ _ 0 8 7, kk_ _ 1 8 7, kk_ _ 2 3 16, kk_ _ 2 1 17, kk_ _ 2 8 7,
    kk_ _ 0 2 17, kk_ _ 1 2 17, kk_ _ 0 6 13, kk_ _ 0 7 11, kk_ _ 0 9 2, kk_ _ 1 9 2, kk_ _ 2 6 13,
    kk_ _ 0 4 16, kk_ _ 1 4 16, kk_ _ 0 5 15, kk_ _ 0 3 17, kk_ _ 0 9 4, kk_ _ 0 1 18,
    kk_ _ 1 1 18, kk_ _ 2 3 17, kk_ _ 0 7 12, kk_ _ 0 6 14, kk_ _ 1 6 14, kk_ _ 0 2 18,
    kk_ _ 1 2 18, kk_ _ 2 6 14, kk_ _ 3 1 18, kk_ _ 0 8 10, kk_ _ 1 8 10, kk_ _ 0 4 17,
    kk_ _ 0 5 16, kk_ _ 1 5 16, kk_ _ 3 2 18, kk_ _ 0 3 18, kk_ _ 0 9 7, kk_ _ 1 9 7, kk_ _ 0 1 19,
    kk_ _ 1 1 19, kk_ _ 0 8 11, kk_ _ 1 8 11, kk_ _ 2 1 19, kk_ _ 5 9 4, kk_ _ 0 2 19,
    kk_ _ 1 2 19, kk_ _ 6 7 11]
