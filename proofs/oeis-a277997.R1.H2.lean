import OMAReductions.R_oeis_a277997_R1

-- Step oeis-a277997.R1.H2: no value of A277997 or of its absolute differences is repeated.
-- Credit: @DenysPiven

open OMA.S_oeis_a277997

namespace OMA.A277997

/-- For `t > 0` there are arbitrarily large primes `p` with `t + p` composite: otherwise
`p, p + t, p + 2 t, …` would all be prime, including `p + p t = p (1 + t)`. -/
lemma exists_prime (t M : ℕ) (ht : 0 < t) : ∃ p, p.Prime ∧ M < p ∧ ¬ (t + p).Prime := by
  by_contra h
  push_neg at h
  obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes (M + 1)
  have key : ∀ k : ℕ, (p + k * t).Prime := by
    intro k
    induction k with
    | zero => simpa using hp
    | succ k ih =>
      have h1 := h (p + k * t) ih (Nat.lt_of_lt_of_le (by omega) (Nat.le_add_right p (k * t)))
      have e : t + (p + k * t) = p + (k + 1) * t := by ring
      rwa [e] at h1
  have h2 := key p
  have e : p + p * t = p * (1 + t) := by ring
  rw [e] at h2
  have hp2 := hp.two_le
  exact Nat.not_prime_mul (by omega) (by omega) h2

lemma le_sum (l : List ℕ) : ∀ x ∈ l, x ≤ l.sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    intro x hx
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := ih x hx
      omega

/-- The defining set of `next l` is nonempty as soon as the newest term is positive. -/
lemma next_mem (l : List ℕ) (h : 0 < l.headD 0) :
    0 < next l ∧ ¬ (next l).Prime ∧ next l ∉ l ∧ (absDiff (next l) (l.headD 0)).Prime ∧
      absDiff (next l) (l.headD 0) ∉ diffs l := by
  have hne : {c : ℕ | 0 < c ∧ ¬ c.Prime ∧ c ∉ l ∧ (absDiff c (l.headD 0)).Prime ∧
      absDiff c (l.headD 0) ∉ diffs l}.Nonempty := by
    obtain ⟨p, hp, hM, hnp⟩ := exists_prime (l.headD 0) (l.sum + (diffs l).sum) h
    have hd : absDiff (l.headD 0 + p) (l.headD 0) = p := by
      unfold absDiff
      omega
    refine ⟨l.headD 0 + p, by omega, hnp, ?_, ?_, ?_⟩
    · intro hmem
      have := le_sum l _ hmem
      omega
    · rw [hd]
      exact hp
    · rw [hd]
      intro hmem
      have := le_sum _ _ hmem
      omega
  unfold next
  exact Nat.sInf_mem hne

lemma terms_succ (n : ℕ) : terms (n + 1) = next (terms n) :: terms n := rfl

lemma length_terms (n : ℕ) : (terms n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [terms_succ, List.length_cons, ih]

lemma head_pos (n : ℕ) : 0 < (terms n).headD 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [terms_succ, List.headD_cons]
    exact (next_mem (terms n) ih).1

lemma rev_getD (l : List ℕ) (n : ℕ) (h : l.length = n + 1) :
    l.reverse.getD n 0 = l.headD 0 := by
  cases l with
  | nil => simp at h
  | cons x t =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [List.getD_eq_getElem?_getD, h]

lemma a_succ (n : ℕ) : a (n + 1) = (terms n).headD 0 := by
  unfold a
  rw [terms_succ, List.reverse_cons, Nat.add_sub_cancel,
    List.getD_append _ _ _ _ (by rw [List.length_reverse, length_terms]; omega)]
  exact rev_getD _ _ (length_terms n)

lemma a_succ_succ (n : ℕ) : a (n + 2) = next (terms n) := by
  rw [a_succ, terms_succ, List.headD_cons]

lemma mem_terms {i n : ℕ} (h : i ≤ n) : a (i + 1) ∈ terms n := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    rw [a_succ]
    decide
  | succ n ih =>
    rcases Nat.lt_or_ge i (n + 1) with h' | h'
    · rw [terms_succ]
      exact List.mem_cons_of_mem _ (ih (by omega))
    · obtain rfl : i = n + 1 := by omega
      rw [a_succ_succ, terms_succ]
      exact List.mem_cons_self

lemma a_ne {i j : ℕ} (h : i < j) : a (i + 1) ≠ a (j + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [a_succ_succ]
  intro e
  exact (next_mem (terms k) (head_pos k)).2.2.1 (e ▸ mem_terms (by omega))

lemma a_not_prime (i : ℕ) : ¬ (a (i + 1)).Prime := by
  cases i with
  | zero =>
    rw [a_succ]
    decide
  | succ k =>
    rw [a_succ_succ]
    exact (next_mem (terms k) (head_pos k)).2.1

/-- The `n`-th absolute difference in terms of `next`. -/
lemma diff_eq (n : ℕ) :
    absDiff (a (n + 2)) (a (n + 1)) = absDiff (next (terms n)) ((terms n).headD 0) := by
  rw [a_succ_succ, a_succ]

lemma diffs_cons (c : ℕ) (l : List ℕ) (h : l ≠ []) :
    diffs (c :: l) = absDiff c (l.headD 0) :: diffs l := by
  cases l with
  | nil => exact absurd rfl h
  | cons x t => simp [diffs]

lemma terms_ne_nil (n : ℕ) : terms n ≠ [] := by
  intro h
  have := length_terms n
  rw [h] at this
  simp at this

lemma mem_diffs {i n : ℕ} (h : i < n) :
    absDiff (a (i + 2)) (a (i + 1)) ∈ diffs (terms n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [terms_succ, diffs_cons _ _ (terms_ne_nil n)]
    rcases Nat.lt_or_ge i n with h' | h'
    · exact List.mem_cons_of_mem _ (ih h')
    · obtain rfl : i = n := by omega
      rw [diff_eq]
      exact List.mem_cons_self

lemma diff_prime (n : ℕ) : (absDiff (a (n + 2)) (a (n + 1))).Prime := by
  rw [diff_eq]
  exact (next_mem (terms n) (head_pos n)).2.2.2.1

lemma diff_ne {i j : ℕ} (h : i < j) :
    absDiff (a (i + 2)) (a (i + 1)) ≠ absDiff (a (j + 2)) (a (j + 1)) := by
  intro e
  have h1 := mem_diffs h
  rw [e, diff_eq] at h1
  exact (next_mem (terms j) (head_pos j)).2.2.2.2 h1

end OMA.A277997

theorem OMA.solution : OMA.R_oeis_a277997_R1.H2 := by
  intro x _ y _ hxy
  rcases x with i | i <;> rcases y with j | j
  · have hxy' : a (i + 1) = a (j + 1) := hxy
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd hxy' (OMA.A277997.a_ne h)
    · rw [h]
    · exact absurd hxy'.symm (OMA.A277997.a_ne h)
  · have hxy' : a (i + 1) = absDiff (a (j + 2)) (a (j + 1)) := hxy
    exact absurd (hxy' ▸ OMA.A277997.diff_prime j) (OMA.A277997.a_not_prime i)
  · have hxy' : absDiff (a (i + 2)) (a (i + 1)) = a (j + 1) := hxy
    exact absurd (hxy' ▸ OMA.A277997.diff_prime i) (OMA.A277997.a_not_prime j)
  · have hxy' : absDiff (a (i + 2)) (a (i + 1)) = absDiff (a (j + 2)) (a (j + 1)) := hxy
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd hxy' (OMA.A277997.diff_ne h)
    · rw [h]
    · exact absurd hxy'.symm (OMA.A277997.diff_ne h)
