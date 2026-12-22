import OMAReductions.R_oeis_a361930_R1

namespace OMA.A361930Aux

/-- Trial division from `d` on, with fuel. -/
def ptest (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, d => n < d * d || (n % d != 0 && ptest n k (d + 1))

/-- A kernel-friendly primality test. -/
def primeB (n : ℕ) : Bool := 2 ≤ n && ptest n n 2

theorem ptest_spec (n : ℕ) : ∀ k d, ptest n k d = true → ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n
  | 0, d, h => by simp [ptest] at h
  | k + 1, d, h => by
    intro m hdm hmm hdiv
    simp only [ptest, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
      · exact h1 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ptest_spec n k (d + 1) h2 m hlt hmm hdiv

theorem primeB_spec (n : ℕ) (h : primeB n = true) : n.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, fun m hm hms hdiv => ptest_spec n n 2 h.2 m hm ?_ hdiv⟩
  exact Nat.le_sqrt.mp hms

end OMA.A361930Aux

open  OMA.R_oeis_a361930_R1 in
theorem kk_ (P p q r : ℕ) (h : p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = P ^ 4 := by exact ⟨primeB_spec _ (by decide +kernel), by norm_num, by norm_num, by norm_num⟩) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = P ^ 4 := ⟨p, q, r, h⟩
open OMA.A361930Aux in
theorem OMA.solution : OMA.R_oeis_a361930_R1.H1 := by
  intro P hP100 hP h5
  interval_cases P <;> (try (norm_num at hP; done))
  exacts [kk_ _ 613 2 2, kk_ _ 2389 2 2, kk_ _ 14629 2 2, kk_ _ 28549 2 2, kk_ _ 83227 13 5,
    kk_ _ 130171 5 5, kk_ _ 279707 3 5, kk_ _ 707131 5 5, kk_ _ 923509 2 2, kk_ _ 1873867 13 5,
    kk_ _ 2825749 2 2, kk_ _ 3418627 7 5, kk_ _ 4879669 2 2, kk_ _ 7890347 3 5,
    kk_ _ 12116707 23 5, kk_ _ 13843507 47 5, kk_ _ 20150467 23 5, kk_ _ 25411387 13 5,
    kk_ _ 28398229 2 2, kk_ _ 38949947 3 5, kk_ _ 47458027 13 5, kk_ _ 62740267 43 5,
    kk_ _ 88529269 2 2]
