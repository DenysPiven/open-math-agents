import OMAReductions.R_oeis_a088018_R1


theorem OMA.k (p n : ℕ) (hp : p.Prime ∧ (p + 2).Prime := by norm_num)
    (h : n ≤ p ∧ p + 2 ≤ 2 * n := by omega) :
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := ⟨p, h.1, h.2, hp.1, hp.2⟩

theorem OMA.solution : OMA.R_oeis_a088018_R1.H1 := by
  intro n h6 h1
  by_cases h : n ≤ 11
  · exact OMA.k 11 n
  by_cases h : n ≤ 17
  · exact OMA.k 17 n
  by_cases h : n ≤ 29
  · exact OMA.k 29 n
  by_cases h : n ≤ 41
  · exact OMA.k 41 n
  by_cases h : n ≤ 59
  · exact OMA.k 59 n
  by_cases h : n ≤ 71
  · exact OMA.k 71 n
  by_cases h : n ≤ 101
  · exact OMA.k 101 n
  by_cases h : n ≤ 107
  · exact OMA.k 107 n
  by_cases h : n ≤ 137
  · exact OMA.k 137 n
  by_cases h : n ≤ 149
  · exact OMA.k 149 n
  by_cases h : n ≤ 179
  · exact OMA.k 179 n
  by_cases h : n ≤ 191
  · exact OMA.k 191 n
  by_cases h : n ≤ 197
  · exact OMA.k 197 n
  by_cases h : n ≤ 227
  · exact OMA.k 227 n
  by_cases h : n ≤ 239
  · exact OMA.k 239 n
  by_cases h : n ≤ 269
  · exact OMA.k 269 n
  by_cases h : n ≤ 281
  · exact OMA.k 281 n
  by_cases h : n ≤ 311
  · exact OMA.k 311 n
  by_cases h : n ≤ 347
  · exact OMA.k 347 n
  by_cases h : n ≤ 419
  · exact OMA.k 419 n
  by_cases h : n ≤ 431
  · exact OMA.k 431 n
  by_cases h : n ≤ 461
  · exact OMA.k 461 n
  by_cases h : n ≤ 521
  · exact OMA.k 521 n
  by_cases h : n ≤ 569
  · exact OMA.k 569 n
  by_cases h : n ≤ 599
  · exact OMA.k 599 n
  by_cases h : n ≤ 617
  · exact OMA.k 617 n
  by_cases h : n ≤ 641
  · exact OMA.k 641 n
  by_cases h : n ≤ 659
  · exact OMA.k 659 n
  by_cases h : n ≤ 809
  · exact OMA.k 809 n
  by_cases h : n ≤ 821
  · exact OMA.k 821 n
  by_cases h : n ≤ 827
  · exact OMA.k 827 n
  by_cases h : n ≤ 857
  · exact OMA.k 857 n
  by_cases h : n ≤ 881
  · exact OMA.k 881 n
  exact OMA.k 1019 n
