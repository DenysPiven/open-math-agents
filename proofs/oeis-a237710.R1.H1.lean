import OMAReductions.R_oeis_a237710_R1


theorem OMA.k (n p r : ℕ) (h : p.Prime ∧ p < n ∧ Nat.primeCounting (n - p) = r * r := by
    refine ⟨by norm_num, by norm_num, by decide⟩) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ IsSquare (Nat.primeCounting (n - p)) := ⟨p, h.1, h.2.1, r, h.2.2⟩

theorem OMA.solution : OMA.R_oeis_a237710_R1.H1 := by
  intro n h1 h2
  interval_cases n
  exacts [OMA.k _ 2 0, OMA.k _ 3 0, OMA.k _ 3 1, OMA.k _ 5 0, OMA.k _ 5 1, OMA.k _ 7 0,
    OMA.k _ 7 1, OMA.k _ 3 2, OMA.k _ 3 2, OMA.k _ 11 0, OMA.k _ 11 1, OMA.k _ 13 0,
    OMA.k _ 13 1, OMA.k _ 7 2, OMA.k _ 7 2, OMA.k _ 17 0, OMA.k _ 17 1, OMA.k _ 19 0,
    OMA.k _ 19 1, OMA.k _ 13 2, OMA.k _ 13 2, OMA.k _ 23 0, OMA.k _ 23 1, OMA.k _ 19 2,
    OMA.k _ 19 2, OMA.k _ 19 2, OMA.k _ 19 2, OMA.k _ 29 0, OMA.k _ 29 1, OMA.k _ 31 0,
    OMA.k _ 31 1, OMA.k _ 11 3, OMA.k _ 11 3, OMA.k _ 29 2, OMA.k _ 29 2, OMA.k _ 37 0,
    OMA.k _ 37 1, OMA.k _ 31 2, OMA.k _ 31 2, OMA.k _ 41 0, OMA.k _ 41 1, OMA.k _ 43 0,
    OMA.k _ 43 1, OMA.k _ 37 2, OMA.k _ 37 2, OMA.k _ 47 0, OMA.k _ 47 1, OMA.k _ 43 2,
    OMA.k _ 43 2, OMA.k _ 43 2, OMA.k _ 43 2, OMA.k _ 53 0, OMA.k _ 53 1, OMA.k _ 47 2,
    OMA.k _ 47 2, OMA.k _ 31 3, OMA.k _ 31 3, OMA.k _ 59 0, OMA.k _ 59 1, OMA.k _ 61 0,
    OMA.k _ 61 1, OMA.k _ 41 3, OMA.k _ 41 3, OMA.k _ 59 2, OMA.k _ 59 2, OMA.k _ 67 0,
    OMA.k _ 67 1, OMA.k _ 61 2, OMA.k _ 61 2, OMA.k _ 71 0, OMA.k _ 71 1, OMA.k _ 73 0,
    OMA.k _ 73 1, OMA.k _ 67 2, OMA.k _ 67 2, OMA.k _ 71 2, OMA.k _ 71 2, OMA.k _ 79 0,
    OMA.k _ 79 1, OMA.k _ 73 2, OMA.k _ 73 2, OMA.k _ 83 0, OMA.k _ 83 1, OMA.k _ 79 2,
    OMA.k _ 79 2, OMA.k _ 79 2, OMA.k _ 79 2, OMA.k _ 89 0, OMA.k _ 89 1, OMA.k _ 83 2,
    OMA.k _ 83 2, OMA.k _ 71 3, OMA.k _ 71 3, OMA.k _ 89 2, OMA.k _ 89 2, OMA.k _ 97 0,
    OMA.k _ 97 1, OMA.k _ 73 3]
