import OMAReductions.R_oeis_a154940_R1

open OMA.S_oeis_a154940 OMA.R_oeis_a154940_R1 in
theorem OMA.k (n p s t : ℕ) (h : p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := ⟨p, s, t, h⟩


namespace OMA.A154940Certificate

open OMA.S_oeis_a154940

private def Claim (n : ℕ) : Prop :=
  ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n

private theorem block5 (n : ℕ) (hl : 5 ≤ n) (hu : n ≤ 20) : Claim n := by
  interval_cases n
  exacts [OMA.k _ 3 1 0, OMA.k _ 3 0 0, OMA.k _ 3 0 2, OMA.k _ 3 2 2, OMA.k _ 3 1 3, OMA.k _ 3 0 3,
    OMA.k _ 3 2 3, OMA.k _ 3 3 3, OMA.k _ 5 2 3, OMA.k _ 5 3 3, OMA.k _ 3 4 3, OMA.k _ 3 5 2,
    OMA.k _ 5 4 3, OMA.k _ 3 1 4, OMA.k _ 3 0 4, OMA.k _ 3 2 4]

private theorem block21 (n : ℕ) (hl : 21 ≤ n) (hu : n ≤ 36) : Claim n := by
  interval_cases n
  exacts [OMA.k _ 3 3 4, OMA.k _ 3 6 0, OMA.k _ 3 6 2, OMA.k _ 3 4 4, OMA.k _ 5 6 2, OMA.k _ 3 6 3,
    OMA.k _ 7 6 2, OMA.k _ 3 5 4, OMA.k _ 11 3 4, OMA.k _ 5 5 4, OMA.k _ 11 6 2, OMA.k _ 7 5 4,
    OMA.k _ 3 7 0, OMA.k _ 3 7 2, OMA.k _ 3 6 4, OMA.k _ 5 7 2]

private theorem block37 (n : ℕ) (hl : 37 ≤ n) (hu : n ≤ 52) : Claim n := by
  interval_cases n
  exacts [OMA.k _ 3 7 3, OMA.k _ 7 7 2, OMA.k _ 5 7 3, OMA.k _ 17 6 3, OMA.k _ 7 7 3,
    OMA.k _ 11 7 2, OMA.k _ 11 6 4, OMA.k _ 13 7 2, OMA.k _ 11 7 3, OMA.k _ 3 1 5, OMA.k _ 3 0 5,
    OMA.k _ 3 2 5, OMA.k _ 3 3 5, OMA.k _ 5 2 5, OMA.k _ 3 8 0, OMA.k _ 3 4 5]

private theorem block53 (n : ℕ) (hl : 53 ≤ n) (hu : n ≤ 68) : Claim n := by
  interval_cases n
  exacts [OMA.k _ 5 8 0, OMA.k _ 5 4 5, OMA.k _ 3 8 3, OMA.k _ 3 5 5, OMA.k _ 5 8 3, OMA.k _ 5 5 5,
    OMA.k _ 7 8 3, OMA.k _ 7 5 5, OMA.k _ 13 8 0, OMA.k _ 13 4 5, OMA.k _ 3 6 5, OMA.k _ 3 8 4,
    OMA.k _ 5 6 5, OMA.k _ 5 8 4, OMA.k _ 7 6 5, OMA.k _ 7 8 4]

private theorem block69 (n : ℕ) (hl : 69 ≤ n) (hu : n ≤ 84) : Claim n := by
  interval_cases n
  exacts [OMA.k _ 17 8 3, OMA.k _ 17 5 5, OMA.k _ 11 6 5, OMA.k _ 11 8 4, OMA.k _ 13 6 5,
    OMA.k _ 3 7 5, OMA.k _ 23 8 3, OMA.k _ 5 7 5, OMA.k _ 17 6 5, OMA.k _ 7 7 5, OMA.k _ 19 6 5,
    OMA.k _ 3 9 0, OMA.k _ 3 9 2, OMA.k _ 5 9 0, OMA.k _ 5 9 2, OMA.k _ 3 9 3]

private theorem block85 (n : ℕ) (hl : 85 ≤ n) (hu : n ≤ 100) : Claim n := by
  interval_cases n
  exacts [OMA.k _ 7 9 2, OMA.k _ 5 9 3, OMA.k _ 41 3 5, OMA.k _ 7 9 3, OMA.k _ 11 9 2,
    OMA.k _ 13 9 0, OMA.k _ 13 9 2, OMA.k _ 3 8 5, OMA.k _ 3 9 4, OMA.k _ 5 8 5, OMA.k _ 5 9 4,
    OMA.k _ 7 8 5, OMA.k _ 7 9 4, OMA.k _ 17 9 3, OMA.k _ 47 8 3, OMA.k _ 11 8 5]

private theorem block101 (n : ℕ) (hl : 101 ≤ n) (hu : n ≤ 116) : Claim n := by
  interval_cases n
  exacts [OMA.k _ 11 9 4, OMA.k _ 13 8 5, OMA.k _ 13 9 4, OMA.k _ 23 9 3, OMA.k _ 53 8 3,
    OMA.k _ 17 8 5, OMA.k _ 17 9 4, OMA.k _ 19 8 5, OMA.k _ 19 9 4, OMA.k _ 29 9 3, OMA.k _ 59 8 3,
    OMA.k _ 23 8 5, OMA.k _ 23 9 4, OMA.k _ 37 9 0, OMA.k _ 37 9 2, OMA.k _ 67 4 5]

private theorem block117 (n : ℕ) (hl : 117 ≤ n) (hu : n ≤ 132) : Claim n := by
  interval_cases n
  exacts [OMA.k _ 71 3 5, OMA.k _ 29 8 5, OMA.k _ 29 9 4, OMA.k _ 31 8 5, OMA.k _ 3 9 5,
    OMA.k _ 41 9 3, OMA.k _ 5 9 5, OMA.k _ 43 9 3, OMA.k _ 7 9 5, OMA.k _ 37 8 5, OMA.k _ 3 10 0,
    OMA.k _ 3 10 2, OMA.k _ 5 10 0, OMA.k _ 5 10 2, OMA.k _ 3 10 3, OMA.k _ 7 10 2]

private theorem block133 (n : ℕ) (hl : 133 ≤ n) (hu : n ≤ 148) : Claim n := by
  interval_cases n
  exacts [OMA.k _ 5 10 3, OMA.k _ 53 9 3, OMA.k _ 7 10 3, OMA.k _ 3 1 6, OMA.k _ 3 0 6,
    OMA.k _ 3 2 6, OMA.k _ 3 3 6, OMA.k _ 3 10 4, OMA.k _ 5 3 6, OMA.k _ 3 4 6, OMA.k _ 7 3 6,
    OMA.k _ 5 4 6, OMA.k _ 11 0 6, OMA.k _ 3 5 6, OMA.k _ 11 3 6, OMA.k _ 5 5 6]

private theorem block149 (n : ℕ) (hl : 149 ≤ n) (hu : n ≤ 164) : Claim n := by
  interval_cases n
  exacts [OMA.k _ 13 3 6, OMA.k _ 7 5 6, OMA.k _ 17 0 6, OMA.k _ 13 4 6, OMA.k _ 3 6 6,
    OMA.k _ 11 5 6, OMA.k _ 5 6 6, OMA.k _ 13 5 6, OMA.k _ 7 6 6, OMA.k _ 19 4 6, OMA.k _ 23 3 6,
    OMA.k _ 17 5 6, OMA.k _ 11 6 6, OMA.k _ 19 5 6, OMA.k _ 13 6 6, OMA.k _ 3 7 6]

private theorem block165 (n : ℕ) (hl : 165 ≤ n) (hu : n ≤ 180) : Claim n := by
  interval_cases n
  exacts [OMA.k _ 29 3 6, OMA.k _ 5 7 6, OMA.k _ 17 6 6, OMA.k _ 3 10 5, OMA.k _ 19 6 6,
    OMA.k _ 5 10 5, OMA.k _ 37 0 6, OMA.k _ 7 10 5, OMA.k _ 23 6 6, OMA.k _ 13 7 6, OMA.k _ 41 0 6,
    OMA.k _ 11 10 5, OMA.k _ 41 3 6, OMA.k _ 13 10 5, OMA.k _ 29 6 6, OMA.k _ 19 7 6]

private theorem block181 (n : ℕ) (hl : 181 ≤ n) (hu : n ≤ 196) : Claim n := by
  interval_cases n
  exacts [OMA.k _ 31 6 6, OMA.k _ 3 8 6, OMA.k _ 47 3 6, OMA.k _ 5 8 6, OMA.k _ 61 10 0,
    OMA.k _ 7 8 6, OMA.k _ 37 6 6, OMA.k _ 23 10 5, OMA.k _ 53 3 6, OMA.k _ 11 8 6, OMA.k _ 41 6 6,
    OMA.k _ 13 8 6, OMA.k _ 43 6 6, OMA.k _ 29 10 5, OMA.k _ 59 3 6, OMA.k _ 17 8 6]

private theorem block197 (n : ℕ) (hl : 197 ≤ n) (hu : n ≤ 212) : Claim n := by
  interval_cases n
  exacts [OMA.k _ 47 6 6, OMA.k _ 19 8 6, OMA.k _ 71 10 3, OMA.k _ 61 4 6, OMA.k _ 67 0 6,
    OMA.k _ 23 8 6, OMA.k _ 3 11 0, OMA.k _ 3 11 2, OMA.k _ 5 11 0, OMA.k _ 5 11 2, OMA.k _ 3 11 3,
    OMA.k _ 7 11 2, OMA.k _ 5 11 3, OMA.k _ 31 8 6, OMA.k _ 3 9 6, OMA.k _ 11 11 2]

private theorem block213 (n : ℕ) (hl : 213 ≤ n) (hu : n ≤ 228) : Claim n := by
  interval_cases n
  exacts [OMA.k _ 5 9 6, OMA.k _ 13 11 2, OMA.k _ 7 9 6, OMA.k _ 3 11 4, OMA.k _ 13 11 3,
    OMA.k _ 5 11 4, OMA.k _ 11 9 6, OMA.k _ 7 11 4, OMA.k _ 13 9 6, OMA.k _ 43 8 6,
    OMA.k _ 19 11 3, OMA.k _ 11 11 4, OMA.k _ 17 9 6, OMA.k _ 13 11 4, OMA.k _ 19 9 6,
    OMA.k _ 67 7 6]

private theorem block229 (n : ℕ) (hl : 229 ≤ n) (hu : n ≤ 244) : Claim n := by
  interval_cases n
  exacts [OMA.k _ 29 11 0, OMA.k _ 17 11 4, OMA.k _ 23 9 6, OMA.k _ 19 11 4, OMA.k _ 29 11 3,
    OMA.k _ 73 7 6, OMA.k _ 31 11 3, OMA.k _ 23 11 4, OMA.k _ 29 9 6, OMA.k _ 37 11 2,
    OMA.k _ 31 9 6, OMA.k _ 61 8 6, OMA.k _ 37 11 3, OMA.k _ 29 11 4, OMA.k _ 43 11 0,
    OMA.k _ 3 11 5]

private theorem block245 (n : ℕ) (hl : 245 ≤ n) (hu : n ≤ 260) : Claim n := by
  interval_cases n
  exacts [OMA.k _ 37 9 6, OMA.k _ 5 11 5, OMA.k _ 43 11 3, OMA.k _ 7 11 5, OMA.k _ 41 9 6,
    OMA.k _ 37 11 4, OMA.k _ 43 9 6, OMA.k _ 11 11 5, OMA.k _ 53 11 0, OMA.k _ 13 11 5,
    OMA.k _ 47 9 6, OMA.k _ 43 11 4, OMA.k _ 53 11 3, OMA.k _ 3 10 6, OMA.k _ 59 11 0,
    OMA.k _ 5 10 6]

private theorem block261 (n : ℕ) (hl : 261 ≤ n) (hu : n ≤ 276) : Claim n := by
  interval_cases n
  exacts [OMA.k _ 53 9 6, OMA.k _ 7 10 6, OMA.k _ 59 11 3, OMA.k _ 23 11 5, OMA.k _ 61 11 3,
    OMA.k _ 11 10 6, OMA.k _ 59 9 6, OMA.k _ 13 10 6, OMA.k _ 61 9 6, OMA.k _ 29 11 5,
    OMA.k _ 67 11 3, OMA.k _ 17 10 6, OMA.k _ 73 11 0, OMA.k _ 19 10 6, OMA.k _ 67 9 6,
    OMA.k _ 97 8 6]

private theorem block277 (n : ℕ) (hl : 277 ≤ n) (hu : n ≤ 292) : Claim n := by
  interval_cases n
  exacts [OMA.k _ 73 11 3, OMA.k _ 23 10 6, OMA.k _ 71 9 6, OMA.k _ 67 11 4, OMA.k _ 73 9 6,
    OMA.k _ 41 11 5, OMA.k _ 79 11 3, OMA.k _ 29 10 6, OMA.k _ 149 3 6, OMA.k _ 31 10 6,
    OMA.k _ 79 9 6, OMA.k _ 47 11 5, OMA.k _ 89 11 0, OMA.k _ 89 11 2, OMA.k _ 83 9 6,
    OMA.k _ 37 10 6]

private theorem block293 (n : ℕ) (hl : 293 ≤ n) (hu : n ≤ 300) : Claim n := by
  interval_cases n
  exacts [OMA.k _ 89 11 3, OMA.k _ 53 11 5, OMA.k _ 167 10 3, OMA.k _ 41 10 6, OMA.k _ 89 9 6,
    OMA.k _ 43 10 6, OMA.k _ 149 6 6, OMA.k _ 59 11 5]

theorem bounded : OMA.R_oeis_a154940_R1.H1 := by
  intro n hi lo
  obtain h5 | h21 | h37 | h53 | h69 | h85 | h101 | h117 | h133 | h149 | h165 | h181 | h197 | h213 | h229 | h245 | h261 | h277 | h293 :
    (5 ≤ n ∧ n ≤ 20) ∨ (21 ≤ n ∧ n ≤ 36) ∨ (37 ≤ n ∧ n ≤ 52) ∨ (53 ≤ n ∧ n ≤ 68) ∨ (69 ≤ n ∧ n ≤ 84) ∨ (85 ≤ n ∧ n ≤ 100) ∨ (101 ≤ n ∧ n ≤ 116) ∨ (117 ≤ n ∧ n ≤ 132) ∨ (133 ≤ n ∧ n ≤ 148) ∨ (149 ≤ n ∧ n ≤ 164) ∨ (165 ≤ n ∧ n ≤ 180) ∨ (181 ≤ n ∧ n ≤ 196) ∨ (197 ≤ n ∧ n ≤ 212) ∨ (213 ≤ n ∧ n ≤ 228) ∨ (229 ≤ n ∧ n ≤ 244) ∨ (245 ≤ n ∧ n ≤ 260) ∨ (261 ≤ n ∧ n ≤ 276) ∨ (277 ≤ n ∧ n ≤ 292) ∨ (293 ≤ n ∧ n ≤ 300) := by omega
  · exact block5 n h5.1 h5.2
  · exact block21 n h21.1 h21.2
  · exact block37 n h37.1 h37.2
  · exact block53 n h53.1 h53.2
  · exact block69 n h69.1 h69.2
  · exact block85 n h85.1 h85.2
  · exact block101 n h101.1 h101.2
  · exact block117 n h117.1 h117.2
  · exact block133 n h133.1 h133.2
  · exact block149 n h149.1 h149.2
  · exact block165 n h165.1 h165.2
  · exact block181 n h181.1 h181.2
  · exact block197 n h197.1 h197.2
  · exact block213 n h213.1 h213.2
  · exact block229 n h229.1 h229.2
  · exact block245 n h245.1 h245.2
  · exact block261 n h261.1 h261.2
  · exact block277 n h277.1 h277.2
  · exact block293 n h293.1 h293.2

end OMA.A154940Certificate

theorem OMA.solution : OMA.R_oeis_a154940_R1.H1 := OMA.A154940Certificate.bounded
