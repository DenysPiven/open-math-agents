import OMAReductions.R_oeis_a154285_R1

namespace OMA.A154285Certificate

open OMA.S_oeis_a154285

private def Claim (n : ℕ) : Prop :=
  ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ (Odd (lucas s) ∨ Odd (lucas t)) ∧ p + lucas s + lucas t = n

open OMA.S_oeis_a154285 OMA.R_oeis_a154285_R1 in
theorem kk_ (n p s t : ℕ) (h : p.Prime ∧ Odd p ∧ (Odd (lucas s) ∨ Odd (lucas t)) ∧ p + lucas s + lucas t = n := by exact ⟨by decide +kernel, by decide, Or.inl (by decide +kernel), by decide +kernel⟩) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ (Odd (lucas s) ∨ Odd (lucas t)) ∧ p + lucas s + lucas t = n := ⟨p, s, t, h⟩
private theorem block5 (n : ℕ) (hl : 5 ≤ n) (hu : n ≤ 20) : Claim n := by
  interval_cases n
  exacts [kk_ _ 3 1 1, kk_ _ 3 1 0, kk_ _ 3 1 2, kk_ _ 3 1 3, kk_ _ 3 2 2, kk_ _ 3 2 3,
    kk_ _ 3 1 4, kk_ _ 3 4 0, kk_ _ 3 2 4, kk_ _ 3 4 3, kk_ _ 3 1 5, kk_ _ 3 5 0, kk_ _ 3 2 5,
    kk_ _ 3 5 3, kk_ _ 5 2 5, kk_ _ 5 5 3]

private theorem block21 (n : ℕ) (hl : 21 ≤ n) (hu : n ≤ 36) : Claim n := by
  interval_cases n
  exacts [kk_ _ 3 4 5, kk_ _ 3 1 6, kk_ _ 5 4 5, kk_ _ 3 2 6, kk_ _ 3 5 5, kk_ _ 5 2 6,
    kk_ _ 5 5 5, kk_ _ 3 4 6, kk_ _ 7 5 5, kk_ _ 5 4 6, kk_ _ 13 4 5, kk_ _ 3 5 6, kk_ _ 3 1 7,
    kk_ _ 3 7 0, kk_ _ 3 2 7, kk_ _ 3 7 3]

private theorem block37 (n : ℕ) (hl : 37 ≤ n) (hu : n ≤ 52) : Claim n := by
  interval_cases n
  exacts [kk_ _ 5 2 7, kk_ _ 5 7 3, kk_ _ 3 4 7, kk_ _ 7 7 3, kk_ _ 5 4 7, kk_ _ 11 7 0,
    kk_ _ 3 5 7, kk_ _ 11 7 3, kk_ _ 5 5 7, kk_ _ 13 7 3, kk_ _ 7 5 7, kk_ _ 17 7 0, kk_ _ 13 4 7,
    kk_ _ 3 7 6, kk_ _ 3 1 8, kk_ _ 3 8 0]

private theorem block53 (n : ℕ) (hl : 53 ≤ n) (hu : n ≤ 68) : Claim n := by
  interval_cases n
  exacts [kk_ _ 3 2 8, kk_ _ 3 8 3, kk_ _ 5 2 8, kk_ _ 5 8 3, kk_ _ 3 4 8, kk_ _ 7 8 3,
    kk_ _ 5 4 8, kk_ _ 11 8 0, kk_ _ 3 5 8, kk_ _ 11 8 3, kk_ _ 5 5 8, kk_ _ 13 8 3, kk_ _ 7 5 8,
    kk_ _ 17 8 0, kk_ _ 13 4 8, kk_ _ 3 8 6]

private theorem block69 (n : ℕ) (hl : 69 ≤ n) (hu : n ≤ 84) : Claim n := by
  interval_cases n
  exacts [kk_ _ 11 5 8, kk_ _ 5 8 6, kk_ _ 13 5 8, kk_ _ 7 8 6, kk_ _ 19 4 8, kk_ _ 23 8 3,
    kk_ _ 17 5 8, kk_ _ 11 8 6, kk_ _ 19 5 8, kk_ _ 13 8 6, kk_ _ 3 7 8, kk_ _ 3 1 9, kk_ _ 5 7 8,
    kk_ _ 3 2 9, kk_ _ 7 7 8, kk_ _ 5 2 9]

private theorem block85 (n : ℕ) (hl : 85 ≤ n) (hu : n ≤ 100) : Claim n := by
  interval_cases n
  exacts [kk_ _ 31 4 8, kk_ _ 3 4 9, kk_ _ 11 7 8, kk_ _ 5 4 9, kk_ _ 13 7 8, kk_ _ 3 5 9,
    kk_ _ 37 4 8, kk_ _ 5 5 9, kk_ _ 17 7 8, kk_ _ 7 5 9, kk_ _ 19 7 8, kk_ _ 13 4 9, kk_ _ 3 8 8,
    kk_ _ 11 5 9, kk_ _ 5 8 8, kk_ _ 13 5 9]

private theorem block101 (n : ℕ) (hl : 101 ≤ n) (hu : n ≤ 116) : Claim n := by
  interval_cases n
  exacts [kk_ _ 7 8 8, kk_ _ 19 4 9, kk_ _ 53 2 8, kk_ _ 17 5 9, kk_ _ 11 8 8, kk_ _ 19 5 9,
    kk_ _ 13 8 8, kk_ _ 3 7 9, kk_ _ 59 2 8, kk_ _ 5 7 9, kk_ _ 17 8 8, kk_ _ 7 7 9, kk_ _ 19 8 8,
    kk_ _ 31 4 9, kk_ _ 61 4 8, kk_ _ 11 7 9]

private theorem block117 (n : ℕ) (hl : 117 ≤ n) (hu : n ≤ 132) : Claim n := by
  interval_cases n
  exacts [kk_ _ 23 8 8, kk_ _ 13 7 9, kk_ _ 43 7 8, kk_ _ 37 4 9, kk_ _ 67 4 8, kk_ _ 17 7 9,
    kk_ _ 29 8 8, kk_ _ 19 7 9, kk_ _ 31 8 8, kk_ _ 3 8 9, kk_ _ 3 1 10, kk_ _ 3 10 0,
    kk_ _ 3 2 10, kk_ _ 3 10 3, kk_ _ 5 2 10, kk_ _ 5 10 3]

private theorem block133 (n : ℕ) (hl : 133 ≤ n) (hu : n ≤ 148) : Claim n := by
  interval_cases n
  exacts [kk_ _ 3 4 10, kk_ _ 7 10 3, kk_ _ 5 4 10, kk_ _ 11 10 0, kk_ _ 3 5 10, kk_ _ 11 10 3,
    kk_ _ 5 5 10, kk_ _ 13 10 3, kk_ _ 7 5 10, kk_ _ 17 10 0, kk_ _ 13 4 10, kk_ _ 3 10 6,
    kk_ _ 11 5 10, kk_ _ 5 10 6, kk_ _ 13 5 10, kk_ _ 7 10 6]

private theorem block149 (n : ℕ) (hl : 149 ≤ n) (hu : n ≤ 164) : Claim n := by
  interval_cases n
  exacts [kk_ _ 19 4 10, kk_ _ 23 10 3, kk_ _ 17 5 10, kk_ _ 11 10 6, kk_ _ 19 5 10, kk_ _ 13 10 6,
    kk_ _ 3 7 10, kk_ _ 29 10 3, kk_ _ 5 7 10, kk_ _ 17 10 6, kk_ _ 7 7 10, kk_ _ 19 10 6,
    kk_ _ 31 4 10, kk_ _ 37 10 0, kk_ _ 11 7 10, kk_ _ 23 10 6]

private theorem block165 (n : ℕ) (hl : 165 ≤ n) (hu : n ≤ 180) : Claim n := by
  interval_cases n
  exacts [kk_ _ 13 7 10, kk_ _ 41 10 0, kk_ _ 37 4 10, kk_ _ 41 10 3, kk_ _ 17 7 10, kk_ _ 29 10 6,
    kk_ _ 19 7 10, kk_ _ 31 10 6, kk_ _ 3 8 10, kk_ _ 47 10 3, kk_ _ 5 8 10, kk_ _ 53 8 9,
    kk_ _ 7 8 10, kk_ _ 37 10 6, kk_ _ 53 2 10, kk_ _ 53 10 3]

private theorem block181 (n : ℕ) (hl : 181 ≤ n) (hu : n ≤ 196) : Claim n := by
  interval_cases n
  exacts [kk_ _ 11 8 10, kk_ _ 41 10 6, kk_ _ 13 8 10, kk_ _ 43 10 6, kk_ _ 59 2 10, kk_ _ 59 10 3,
    kk_ _ 17 8 10, kk_ _ 47 10 6, kk_ _ 19 8 10, kk_ _ 67 8 9, kk_ _ 61 4 10, kk_ _ 67 10 0,
    kk_ _ 23 8 10, kk_ _ 53 10 6, kk_ _ 43 7 10, kk_ _ 71 10 0]

private theorem block197 (n : ℕ) (hl : 197 ≤ n) (hu : n ≤ 212) : Claim n := by
  interval_cases n
  exacts [kk_ _ 67 4 10, kk_ _ 71 10 3, kk_ _ 29 8 10, kk_ _ 59 10 6, kk_ _ 31 8 10, kk_ _ 3 10 9,
    kk_ _ 3 1 11, kk_ _ 3 11 0, kk_ _ 3 2 11, kk_ _ 3 11 3, kk_ _ 5 2 11, kk_ _ 5 11 3,
    kk_ _ 3 4 11, kk_ _ 7 11 3, kk_ _ 5 4 11, kk_ _ 11 11 0]

private theorem block213 (n : ℕ) (hl : 213 ≤ n) (hu : n ≤ 228) : Claim n := by
  interval_cases n
  exacts [kk_ _ 3 5 11, kk_ _ 11 11 3, kk_ _ 5 5 11, kk_ _ 13 11 3, kk_ _ 7 5 11, kk_ _ 17 11 0,
    kk_ _ 13 4 11, kk_ _ 3 11 6, kk_ _ 11 5 11, kk_ _ 5 11 6, kk_ _ 13 5 11, kk_ _ 7 11 6,
    kk_ _ 19 4 11, kk_ _ 23 11 3, kk_ _ 17 5 11, kk_ _ 11 11 6]

private theorem block229 (n : ℕ) (hl : 229 ≤ n) (hu : n ≤ 244) : Claim n := by
  interval_cases n
  exacts [kk_ _ 19 5 11, kk_ _ 13 11 6, kk_ _ 3 7 11, kk_ _ 29 11 3, kk_ _ 5 7 11, kk_ _ 17 11 6,
    kk_ _ 7 7 11, kk_ _ 19 11 6, kk_ _ 31 4 11, kk_ _ 37 11 0, kk_ _ 11 7 11, kk_ _ 23 11 6,
    kk_ _ 13 7 11, kk_ _ 41 11 0, kk_ _ 37 4 11, kk_ _ 41 11 3]

private theorem block245 (n : ℕ) (hl : 245 ≤ n) (hu : n ≤ 260) : Claim n := by
  interval_cases n
  exacts [kk_ _ 17 7 11, kk_ _ 29 11 6, kk_ _ 19 7 11, kk_ _ 31 11 6, kk_ _ 3 8 11, kk_ _ 47 11 3,
    kk_ _ 5 8 11, kk_ _ 53 10 9, kk_ _ 7 8 11, kk_ _ 37 11 6, kk_ _ 53 2 11, kk_ _ 53 11 3,
    kk_ _ 11 8 11, kk_ _ 41 11 6, kk_ _ 13 8 11, kk_ _ 43 11 6]

private theorem block261 (n : ℕ) (hl : 261 ≤ n) (hu : n ≤ 276) : Claim n := by
  interval_cases n
  exacts [kk_ _ 59 2 11, kk_ _ 59 11 3, kk_ _ 17 8 11, kk_ _ 47 11 6, kk_ _ 19 8 11, kk_ _ 67 10 9,
    kk_ _ 61 4 11, kk_ _ 67 11 0, kk_ _ 23 8 11, kk_ _ 53 11 6, kk_ _ 43 7 11, kk_ _ 71 11 0,
    kk_ _ 67 4 11, kk_ _ 71 11 3, kk_ _ 29 8 11, kk_ _ 59 11 6]

private theorem block277 (n : ℕ) (hl : 277 ≤ n) (hu : n ≤ 292) : Claim n := by
  interval_cases n
  exacts [kk_ _ 31 8 11, kk_ _ 3 11 9, kk_ _ 73 4 11, kk_ _ 5 11 9, kk_ _ 53 7 11, kk_ _ 7 11 9,
    kk_ _ 37 8 11, kk_ _ 67 11 6, kk_ _ 79 4 11, kk_ _ 11 11 9, kk_ _ 41 8 11, kk_ _ 13 11 9,
    kk_ _ 43 8 11, kk_ _ 73 11 6, kk_ _ 89 2 11, kk_ _ 17 11 9]

private theorem block293 (n : ℕ) (hl : 293 ≤ n) (hu : n ≤ 300) : Claim n := by
  interval_cases n
  exacts [kk_ _ 47 8 11, kk_ _ 19 11 9, kk_ _ 67 7 11, kk_ _ 79 11 6, kk_ _ 97 1 11, kk_ _ 23 11 9,
    kk_ _ 53 8 11, kk_ _ 83 11 6]

theorem bounded : OMA.R_oeis_a154285_R1.H1 := by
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

end OMA.A154285Certificate

theorem OMA.solution : OMA.R_oeis_a154285_R1.H1 := OMA.A154285Certificate.bounded
