import OMAReductions.R_oeis_a093811_R2_H3_R1

-- Step oeis-a093811.R2.H3.R1.H1: hypothesis H1 of reduction oeis-a093811.R2.H3.R1
-- Credit: @mt211211
-- H1 := recordAt (10 ^ 5 - 2)

/-!
`10^5 - 2 = 99998` is a strict record of the divisor digit-product sum:
`digitProductSum 99998 = 78735`, while every `m` in `[1, 99997]` has
`digitProductSum m < 78735` (the largest value there is 72038, at `m = 99996`).

The direct sum over `Nat.divisors m` costs `m` kernel steps per index. Instead each
divisor `d ≤ √m` is paired with `m / d` (`Nat.sum_div_divisors`), so one index costs
about `√m` steps. Digit products use a fuel-bounded recursion proved equal to
`(Nat.digits 10 d).prod`. The range is checked in kernel-evaluated chunks of 50 indices, evaluated one after another inside\neight tactic proofs (one tactic proof keeps the kernel's memory flat; many small theorems do not).
-/

namespace A093811Record99998

open OMA.S_oeis_a093811 Finset

/-- Product of the decimal digits of `d`, with fuel `f`. -/
def dprod : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, d => if d = 0 then 1 else (d % 10) * dprod f (d / 10)

theorem dprod_eq : ∀ f d : ℕ, d ≤ f → dprod f d = (Nat.digits 10 d).prod
  | 0, d, h => by
      obtain rfl : d = 0 := by omega
      simp [dprod]
  | f+1, d, h => by
      by_cases hd : d = 0
      · subst hd; simp [dprod]
      · rw [dprod, if_neg hd, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hd),
          List.prod_cons, dprod_eq f (d / 10) (by omega)]

/-- Digit product of `d`. -/
def P (d : ℕ) : ℕ := dprod d d

theorem P_eq (d : ℕ) : P d = (Nat.digits 10 d).prod := dprod_eq d d le_rfl

/-- Contribution of the divisor pair `(d, m / d)`, counted from the side `d * d ≤ m`. -/
def T (m d : ℕ) : ℕ := if d * d = m then P d else if d * d < m then P d + P (m / d) else 0

/-- Kernel-friendly form of `if d ∣ m then T m d else 0`, using only `Nat.beq`/`Nat.blt`. -/
def termR (m d : ℕ) : ℕ :=
  cond (Nat.beq (Nat.mod m d) 0)
    (cond (Nat.beq (Nat.mul d d) m) (P d)
      (cond (Nat.blt (Nat.mul d d) m) (Nat.add (P d) (P (Nat.div m d))) 0)) 0

theorem termR_eq (m d : ℕ) : termR m d = if d ∣ m then T m d else 0 := by
  have e : termR m d = cond (Nat.beq (m % d) 0)
      (cond (Nat.beq (d * d) m) (P d) (cond (Nat.blt (d * d) m) (P d + P (m / d)) 0)) 0 := rfl
  rw [e]
  simp only [T, Bool.cond_eq_ite, Nat.beq_eq, Nat.blt_eq, Nat.dvd_iff_mod_eq_zero]

/-- `∑ d ∈ [1, K], termR m d`, as a primitive recursion the kernel runs fast. -/
def loopR (m K : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => Nat.add acc (termR m (Nat.succ k))) K

theorem loopR_eq (m : ℕ) : ∀ K, loopR m K = ∑ d ∈ Icc 1 K, if d ∣ m then T m d else 0
  | 0 => by simp [loopR]
  | K + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), ← loopR_eq m K, ← termR_eq]
    rfl

theorem cofactor_iff {m d : ℕ} (hd : d ∣ m) (hm : 0 < m) :
    m < (m / d) * (m / d) ↔ d * d < m := by
  obtain ⟨e, rfl⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  rw [Nat.mul_div_cancel_left e hd0]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : e ≤ d := by
      by_contra hc'
      push Not at hc'
      have : d * d < d * e := Nat.mul_lt_mul_of_pos_left hc' hd0
      omega
    have : d * e ≥ e * e := Nat.mul_le_mul_right e this
    omega
  · intro h
    have hde : d < e := by
      by_contra hc
      push Not at hc
      have : d * e ≤ d * d := Nat.mul_le_mul_left d hc
      omega
    have : d * e < e * e := Nat.mul_lt_mul_of_pos_right hde he0
    exact this

theorem sum_P_eq_sum_T (m : ℕ) (hm : 0 < m) :
    ∑ d ∈ m.divisors, P d = ∑ d ∈ m.divisors, T m d := by
  have hsplit : ∀ d, P d = (if d * d ≤ m then P d else 0) + (if m < d * d then P d else 0) := by
    intro d
    by_cases h : d * d ≤ m
    · simp [h, show ¬ m < d * d by omega]
    · simp [h, show m < d * d by omega]
  rw [Finset.sum_congr rfl (fun d _ => hsplit d), Finset.sum_add_distrib]
  rw [← Nat.sum_div_divisors m (fun e => if m < e * e then P e else 0)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
  simp only [cofactor_iff hdm hm]
  unfold T
  by_cases h1 : d * d = m
  · simp [h1]
  · by_cases h2 : d * d < m
    · simp [h1, h2, show d * d ≤ m by omega]
    · simp [h1, h2, show ¬ d * d ≤ m by omega]

theorem dps_eq_loop (m K : ℕ) (hm : 0 < m) (hK : m < (K + 1) * (K + 1)) :
    digitProductSum m = loopR m K := by
  have h1 : digitProductSum m = ∑ d ∈ m.divisors, P d := by
    simp only [digitProductSum, P_eq]
  rw [h1, sum_P_eq_sum_T m hm, loopR_eq]
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_subset
  · intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    exact Nat.mem_divisors.mpr ⟨hd.2, by omega⟩
  · intro d hd hnot
    have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hdK : K < d := by
      by_contra hc
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd0, by omega⟩, hdm⟩)
    have : (K + 1) * (K + 1) ≤ d * d := Nat.mul_le_mul hdK hdK
    unfold T
    rw [if_neg (by omega), if_neg (by omega)]

/-- Every index `a + i`, `i < c`, has `loopR (a + i) K < V`. -/
def okR (V a c K : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i b => and b (Nat.blt (loopR (Nat.add a i) K) V)) c

theorem okR_spec (V a K : ℕ) : ∀ c, okR V a c K = true → ∀ i, i < c → loopR (a + i) K < V
  | 0 => by intro _ i hi; omega
  | c + 1 => by
    intro h i hi
    have h' : (okR V a c K && Nat.blt (loopR (a + c) K) V) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact okR_spec V a K c h'.1 i hlt
    · simpa [Nat.blt_eq] using h'.2

theorem chunk_ok (V a c K m : ℕ) (h1 : a ≤ m) (h2 : m < a + c) (h0 : 0 < m)
    (h : okR V a c K = true := by decide +kernel)
    (hK : a + c ≤ (K + 1) * (K + 1) := by exact Nat.le_of_ble_eq_true rfl) :
    digitProductSum m < V := by
  rw [dps_eq_loop m K h0 (by omega)]
  have := okR_spec V a K c h (m - a) (by omega)
  rwa [show a + (m - a) = m by omega] at this

theorem value_99998 : digitProductSum 99998 = 78735 := by
  rw [dps_eq_loop 99998 316 (by norm_num) (by norm_num)]
  decide +kernel

set_option maxHeartbeats 0 in
/-- `[0, 12500)`, one kernel-evaluated chunk per branch, checked one after another. -/
theorem part0 (m : ℕ) (h0 : 0 < m) (hlo : 0 ≤ m) (hhi : m < 12500) :
    digitProductSum m < 78735 := by
  by_cases g0 : m < 0 + 50
  · exact chunk_ok 78735 0 50 7 m hlo g0 h0
  by_cases g1 : m < 50 + 50
  · exact chunk_ok 78735 50 50 9 m (Nat.le_of_not_lt g0) g1 h0
  by_cases g2 : m < 100 + 50
  · exact chunk_ok 78735 100 50 12 m (Nat.le_of_not_lt g1) g2 h0
  by_cases g3 : m < 150 + 50
  · exact chunk_ok 78735 150 50 14 m (Nat.le_of_not_lt g2) g3 h0
  by_cases g4 : m < 200 + 50
  · exact chunk_ok 78735 200 50 15 m (Nat.le_of_not_lt g3) g4 h0
  by_cases g5 : m < 250 + 50
  · exact chunk_ok 78735 250 50 17 m (Nat.le_of_not_lt g4) g5 h0
  by_cases g6 : m < 300 + 50
  · exact chunk_ok 78735 300 50 18 m (Nat.le_of_not_lt g5) g6 h0
  by_cases g7 : m < 350 + 50
  · exact chunk_ok 78735 350 50 19 m (Nat.le_of_not_lt g6) g7 h0
  by_cases g8 : m < 400 + 50
  · exact chunk_ok 78735 400 50 21 m (Nat.le_of_not_lt g7) g8 h0
  by_cases g9 : m < 450 + 50
  · exact chunk_ok 78735 450 50 22 m (Nat.le_of_not_lt g8) g9 h0
  by_cases g10 : m < 500 + 50
  · exact chunk_ok 78735 500 50 23 m (Nat.le_of_not_lt g9) g10 h0
  by_cases g11 : m < 550 + 50
  · exact chunk_ok 78735 550 50 24 m (Nat.le_of_not_lt g10) g11 h0
  by_cases g12 : m < 600 + 50
  · exact chunk_ok 78735 600 50 25 m (Nat.le_of_not_lt g11) g12 h0
  by_cases g13 : m < 650 + 50
  · exact chunk_ok 78735 650 50 26 m (Nat.le_of_not_lt g12) g13 h0
  by_cases g14 : m < 700 + 50
  · exact chunk_ok 78735 700 50 27 m (Nat.le_of_not_lt g13) g14 h0
  by_cases g15 : m < 750 + 50
  · exact chunk_ok 78735 750 50 28 m (Nat.le_of_not_lt g14) g15 h0
  by_cases g16 : m < 800 + 50
  · exact chunk_ok 78735 800 50 29 m (Nat.le_of_not_lt g15) g16 h0
  by_cases g17 : m < 850 + 50
  · exact chunk_ok 78735 850 50 29 m (Nat.le_of_not_lt g16) g17 h0
  by_cases g18 : m < 900 + 50
  · exact chunk_ok 78735 900 50 30 m (Nat.le_of_not_lt g17) g18 h0
  by_cases g19 : m < 950 + 50
  · exact chunk_ok 78735 950 50 31 m (Nat.le_of_not_lt g18) g19 h0
  by_cases g20 : m < 1000 + 50
  · exact chunk_ok 78735 1000 50 32 m (Nat.le_of_not_lt g19) g20 h0
  by_cases g21 : m < 1050 + 50
  · exact chunk_ok 78735 1050 50 33 m (Nat.le_of_not_lt g20) g21 h0
  by_cases g22 : m < 1100 + 50
  · exact chunk_ok 78735 1100 50 33 m (Nat.le_of_not_lt g21) g22 h0
  by_cases g23 : m < 1150 + 50
  · exact chunk_ok 78735 1150 50 34 m (Nat.le_of_not_lt g22) g23 h0
  by_cases g24 : m < 1200 + 50
  · exact chunk_ok 78735 1200 50 35 m (Nat.le_of_not_lt g23) g24 h0
  by_cases g25 : m < 1250 + 50
  · exact chunk_ok 78735 1250 50 36 m (Nat.le_of_not_lt g24) g25 h0
  by_cases g26 : m < 1300 + 50
  · exact chunk_ok 78735 1300 50 36 m (Nat.le_of_not_lt g25) g26 h0
  by_cases g27 : m < 1350 + 50
  · exact chunk_ok 78735 1350 50 37 m (Nat.le_of_not_lt g26) g27 h0
  by_cases g28 : m < 1400 + 50
  · exact chunk_ok 78735 1400 50 38 m (Nat.le_of_not_lt g27) g28 h0
  by_cases g29 : m < 1450 + 50
  · exact chunk_ok 78735 1450 50 38 m (Nat.le_of_not_lt g28) g29 h0
  by_cases g30 : m < 1500 + 50
  · exact chunk_ok 78735 1500 50 39 m (Nat.le_of_not_lt g29) g30 h0
  by_cases g31 : m < 1550 + 50
  · exact chunk_ok 78735 1550 50 39 m (Nat.le_of_not_lt g30) g31 h0
  by_cases g32 : m < 1600 + 50
  · exact chunk_ok 78735 1600 50 40 m (Nat.le_of_not_lt g31) g32 h0
  by_cases g33 : m < 1650 + 50
  · exact chunk_ok 78735 1650 50 41 m (Nat.le_of_not_lt g32) g33 h0
  by_cases g34 : m < 1700 + 50
  · exact chunk_ok 78735 1700 50 41 m (Nat.le_of_not_lt g33) g34 h0
  by_cases g35 : m < 1750 + 50
  · exact chunk_ok 78735 1750 50 42 m (Nat.le_of_not_lt g34) g35 h0
  by_cases g36 : m < 1800 + 50
  · exact chunk_ok 78735 1800 50 43 m (Nat.le_of_not_lt g35) g36 h0
  by_cases g37 : m < 1850 + 50
  · exact chunk_ok 78735 1850 50 43 m (Nat.le_of_not_lt g36) g37 h0
  by_cases g38 : m < 1900 + 50
  · exact chunk_ok 78735 1900 50 44 m (Nat.le_of_not_lt g37) g38 h0
  by_cases g39 : m < 1950 + 50
  · exact chunk_ok 78735 1950 50 44 m (Nat.le_of_not_lt g38) g39 h0
  by_cases g40 : m < 2000 + 50
  · exact chunk_ok 78735 2000 50 45 m (Nat.le_of_not_lt g39) g40 h0
  by_cases g41 : m < 2050 + 50
  · exact chunk_ok 78735 2050 50 45 m (Nat.le_of_not_lt g40) g41 h0
  by_cases g42 : m < 2100 + 50
  · exact chunk_ok 78735 2100 50 46 m (Nat.le_of_not_lt g41) g42 h0
  by_cases g43 : m < 2150 + 50
  · exact chunk_ok 78735 2150 50 46 m (Nat.le_of_not_lt g42) g43 h0
  by_cases g44 : m < 2200 + 50
  · exact chunk_ok 78735 2200 50 47 m (Nat.le_of_not_lt g43) g44 h0
  by_cases g45 : m < 2250 + 50
  · exact chunk_ok 78735 2250 50 47 m (Nat.le_of_not_lt g44) g45 h0
  by_cases g46 : m < 2300 + 50
  · exact chunk_ok 78735 2300 50 48 m (Nat.le_of_not_lt g45) g46 h0
  by_cases g47 : m < 2350 + 50
  · exact chunk_ok 78735 2350 50 48 m (Nat.le_of_not_lt g46) g47 h0
  by_cases g48 : m < 2400 + 50
  · exact chunk_ok 78735 2400 50 49 m (Nat.le_of_not_lt g47) g48 h0
  by_cases g49 : m < 2450 + 50
  · exact chunk_ok 78735 2450 50 49 m (Nat.le_of_not_lt g48) g49 h0
  by_cases g50 : m < 2500 + 50
  · exact chunk_ok 78735 2500 50 50 m (Nat.le_of_not_lt g49) g50 h0
  by_cases g51 : m < 2550 + 50
  · exact chunk_ok 78735 2550 50 50 m (Nat.le_of_not_lt g50) g51 h0
  by_cases g52 : m < 2600 + 50
  · exact chunk_ok 78735 2600 50 51 m (Nat.le_of_not_lt g51) g52 h0
  by_cases g53 : m < 2650 + 50
  · exact chunk_ok 78735 2650 50 51 m (Nat.le_of_not_lt g52) g53 h0
  by_cases g54 : m < 2700 + 50
  · exact chunk_ok 78735 2700 50 52 m (Nat.le_of_not_lt g53) g54 h0
  by_cases g55 : m < 2750 + 50
  · exact chunk_ok 78735 2750 50 52 m (Nat.le_of_not_lt g54) g55 h0
  by_cases g56 : m < 2800 + 50
  · exact chunk_ok 78735 2800 50 53 m (Nat.le_of_not_lt g55) g56 h0
  by_cases g57 : m < 2850 + 50
  · exact chunk_ok 78735 2850 50 53 m (Nat.le_of_not_lt g56) g57 h0
  by_cases g58 : m < 2900 + 50
  · exact chunk_ok 78735 2900 50 54 m (Nat.le_of_not_lt g57) g58 h0
  by_cases g59 : m < 2950 + 50
  · exact chunk_ok 78735 2950 50 54 m (Nat.le_of_not_lt g58) g59 h0
  by_cases g60 : m < 3000 + 50
  · exact chunk_ok 78735 3000 50 55 m (Nat.le_of_not_lt g59) g60 h0
  by_cases g61 : m < 3050 + 50
  · exact chunk_ok 78735 3050 50 55 m (Nat.le_of_not_lt g60) g61 h0
  by_cases g62 : m < 3100 + 50
  · exact chunk_ok 78735 3100 50 56 m (Nat.le_of_not_lt g61) g62 h0
  by_cases g63 : m < 3150 + 50
  · exact chunk_ok 78735 3150 50 56 m (Nat.le_of_not_lt g62) g63 h0
  by_cases g64 : m < 3200 + 50
  · exact chunk_ok 78735 3200 50 57 m (Nat.le_of_not_lt g63) g64 h0
  by_cases g65 : m < 3250 + 50
  · exact chunk_ok 78735 3250 50 57 m (Nat.le_of_not_lt g64) g65 h0
  by_cases g66 : m < 3300 + 50
  · exact chunk_ok 78735 3300 50 57 m (Nat.le_of_not_lt g65) g66 h0
  by_cases g67 : m < 3350 + 50
  · exact chunk_ok 78735 3350 50 58 m (Nat.le_of_not_lt g66) g67 h0
  by_cases g68 : m < 3400 + 50
  · exact chunk_ok 78735 3400 50 58 m (Nat.le_of_not_lt g67) g68 h0
  by_cases g69 : m < 3450 + 50
  · exact chunk_ok 78735 3450 50 59 m (Nat.le_of_not_lt g68) g69 h0
  by_cases g70 : m < 3500 + 50
  · exact chunk_ok 78735 3500 50 59 m (Nat.le_of_not_lt g69) g70 h0
  by_cases g71 : m < 3550 + 50
  · exact chunk_ok 78735 3550 50 59 m (Nat.le_of_not_lt g70) g71 h0
  by_cases g72 : m < 3600 + 50
  · exact chunk_ok 78735 3600 50 60 m (Nat.le_of_not_lt g71) g72 h0
  by_cases g73 : m < 3650 + 50
  · exact chunk_ok 78735 3650 50 60 m (Nat.le_of_not_lt g72) g73 h0
  by_cases g74 : m < 3700 + 50
  · exact chunk_ok 78735 3700 50 61 m (Nat.le_of_not_lt g73) g74 h0
  by_cases g75 : m < 3750 + 50
  · exact chunk_ok 78735 3750 50 61 m (Nat.le_of_not_lt g74) g75 h0
  by_cases g76 : m < 3800 + 50
  · exact chunk_ok 78735 3800 50 62 m (Nat.le_of_not_lt g75) g76 h0
  by_cases g77 : m < 3850 + 50
  · exact chunk_ok 78735 3850 50 62 m (Nat.le_of_not_lt g76) g77 h0
  by_cases g78 : m < 3900 + 50
  · exact chunk_ok 78735 3900 50 62 m (Nat.le_of_not_lt g77) g78 h0
  by_cases g79 : m < 3950 + 50
  · exact chunk_ok 78735 3950 50 63 m (Nat.le_of_not_lt g78) g79 h0
  by_cases g80 : m < 4000 + 50
  · exact chunk_ok 78735 4000 50 63 m (Nat.le_of_not_lt g79) g80 h0
  by_cases g81 : m < 4050 + 50
  · exact chunk_ok 78735 4050 50 64 m (Nat.le_of_not_lt g80) g81 h0
  by_cases g82 : m < 4100 + 50
  · exact chunk_ok 78735 4100 50 64 m (Nat.le_of_not_lt g81) g82 h0
  by_cases g83 : m < 4150 + 50
  · exact chunk_ok 78735 4150 50 64 m (Nat.le_of_not_lt g82) g83 h0
  by_cases g84 : m < 4200 + 50
  · exact chunk_ok 78735 4200 50 65 m (Nat.le_of_not_lt g83) g84 h0
  by_cases g85 : m < 4250 + 50
  · exact chunk_ok 78735 4250 50 65 m (Nat.le_of_not_lt g84) g85 h0
  by_cases g86 : m < 4300 + 50
  · exact chunk_ok 78735 4300 50 65 m (Nat.le_of_not_lt g85) g86 h0
  by_cases g87 : m < 4350 + 50
  · exact chunk_ok 78735 4350 50 66 m (Nat.le_of_not_lt g86) g87 h0
  by_cases g88 : m < 4400 + 50
  · exact chunk_ok 78735 4400 50 66 m (Nat.le_of_not_lt g87) g88 h0
  by_cases g89 : m < 4450 + 50
  · exact chunk_ok 78735 4450 50 67 m (Nat.le_of_not_lt g88) g89 h0
  by_cases g90 : m < 4500 + 50
  · exact chunk_ok 78735 4500 50 67 m (Nat.le_of_not_lt g89) g90 h0
  by_cases g91 : m < 4550 + 50
  · exact chunk_ok 78735 4550 50 67 m (Nat.le_of_not_lt g90) g91 h0
  by_cases g92 : m < 4600 + 50
  · exact chunk_ok 78735 4600 50 68 m (Nat.le_of_not_lt g91) g92 h0
  by_cases g93 : m < 4650 + 50
  · exact chunk_ok 78735 4650 50 68 m (Nat.le_of_not_lt g92) g93 h0
  by_cases g94 : m < 4700 + 50
  · exact chunk_ok 78735 4700 50 68 m (Nat.le_of_not_lt g93) g94 h0
  by_cases g95 : m < 4750 + 50
  · exact chunk_ok 78735 4750 50 69 m (Nat.le_of_not_lt g94) g95 h0
  by_cases g96 : m < 4800 + 50
  · exact chunk_ok 78735 4800 50 69 m (Nat.le_of_not_lt g95) g96 h0
  by_cases g97 : m < 4850 + 50
  · exact chunk_ok 78735 4850 50 69 m (Nat.le_of_not_lt g96) g97 h0
  by_cases g98 : m < 4900 + 50
  · exact chunk_ok 78735 4900 50 70 m (Nat.le_of_not_lt g97) g98 h0
  by_cases g99 : m < 4950 + 50
  · exact chunk_ok 78735 4950 50 70 m (Nat.le_of_not_lt g98) g99 h0
  by_cases g100 : m < 5000 + 50
  · exact chunk_ok 78735 5000 50 71 m (Nat.le_of_not_lt g99) g100 h0
  by_cases g101 : m < 5050 + 50
  · exact chunk_ok 78735 5050 50 71 m (Nat.le_of_not_lt g100) g101 h0
  by_cases g102 : m < 5100 + 50
  · exact chunk_ok 78735 5100 50 71 m (Nat.le_of_not_lt g101) g102 h0
  by_cases g103 : m < 5150 + 50
  · exact chunk_ok 78735 5150 50 72 m (Nat.le_of_not_lt g102) g103 h0
  by_cases g104 : m < 5200 + 50
  · exact chunk_ok 78735 5200 50 72 m (Nat.le_of_not_lt g103) g104 h0
  by_cases g105 : m < 5250 + 50
  · exact chunk_ok 78735 5250 50 72 m (Nat.le_of_not_lt g104) g105 h0
  by_cases g106 : m < 5300 + 50
  · exact chunk_ok 78735 5300 50 73 m (Nat.le_of_not_lt g105) g106 h0
  by_cases g107 : m < 5350 + 50
  · exact chunk_ok 78735 5350 50 73 m (Nat.le_of_not_lt g106) g107 h0
  by_cases g108 : m < 5400 + 50
  · exact chunk_ok 78735 5400 50 73 m (Nat.le_of_not_lt g107) g108 h0
  by_cases g109 : m < 5450 + 50
  · exact chunk_ok 78735 5450 50 74 m (Nat.le_of_not_lt g108) g109 h0
  by_cases g110 : m < 5500 + 50
  · exact chunk_ok 78735 5500 50 74 m (Nat.le_of_not_lt g109) g110 h0
  by_cases g111 : m < 5550 + 50
  · exact chunk_ok 78735 5550 50 74 m (Nat.le_of_not_lt g110) g111 h0
  by_cases g112 : m < 5600 + 50
  · exact chunk_ok 78735 5600 50 75 m (Nat.le_of_not_lt g111) g112 h0
  by_cases g113 : m < 5650 + 50
  · exact chunk_ok 78735 5650 50 75 m (Nat.le_of_not_lt g112) g113 h0
  by_cases g114 : m < 5700 + 50
  · exact chunk_ok 78735 5700 50 75 m (Nat.le_of_not_lt g113) g114 h0
  by_cases g115 : m < 5750 + 50
  · exact chunk_ok 78735 5750 50 76 m (Nat.le_of_not_lt g114) g115 h0
  by_cases g116 : m < 5800 + 50
  · exact chunk_ok 78735 5800 50 76 m (Nat.le_of_not_lt g115) g116 h0
  by_cases g117 : m < 5850 + 50
  · exact chunk_ok 78735 5850 50 76 m (Nat.le_of_not_lt g116) g117 h0
  by_cases g118 : m < 5900 + 50
  · exact chunk_ok 78735 5900 50 77 m (Nat.le_of_not_lt g117) g118 h0
  by_cases g119 : m < 5950 + 50
  · exact chunk_ok 78735 5950 50 77 m (Nat.le_of_not_lt g118) g119 h0
  by_cases g120 : m < 6000 + 50
  · exact chunk_ok 78735 6000 50 77 m (Nat.le_of_not_lt g119) g120 h0
  by_cases g121 : m < 6050 + 50
  · exact chunk_ok 78735 6050 50 78 m (Nat.le_of_not_lt g120) g121 h0
  by_cases g122 : m < 6100 + 50
  · exact chunk_ok 78735 6100 50 78 m (Nat.le_of_not_lt g121) g122 h0
  by_cases g123 : m < 6150 + 50
  · exact chunk_ok 78735 6150 50 78 m (Nat.le_of_not_lt g122) g123 h0
  by_cases g124 : m < 6200 + 50
  · exact chunk_ok 78735 6200 50 79 m (Nat.le_of_not_lt g123) g124 h0
  by_cases g125 : m < 6250 + 50
  · exact chunk_ok 78735 6250 50 79 m (Nat.le_of_not_lt g124) g125 h0
  by_cases g126 : m < 6300 + 50
  · exact chunk_ok 78735 6300 50 79 m (Nat.le_of_not_lt g125) g126 h0
  by_cases g127 : m < 6350 + 50
  · exact chunk_ok 78735 6350 50 79 m (Nat.le_of_not_lt g126) g127 h0
  by_cases g128 : m < 6400 + 50
  · exact chunk_ok 78735 6400 50 80 m (Nat.le_of_not_lt g127) g128 h0
  by_cases g129 : m < 6450 + 50
  · exact chunk_ok 78735 6450 50 80 m (Nat.le_of_not_lt g128) g129 h0
  by_cases g130 : m < 6500 + 50
  · exact chunk_ok 78735 6500 50 80 m (Nat.le_of_not_lt g129) g130 h0
  by_cases g131 : m < 6550 + 50
  · exact chunk_ok 78735 6550 50 81 m (Nat.le_of_not_lt g130) g131 h0
  by_cases g132 : m < 6600 + 50
  · exact chunk_ok 78735 6600 50 81 m (Nat.le_of_not_lt g131) g132 h0
  by_cases g133 : m < 6650 + 50
  · exact chunk_ok 78735 6650 50 81 m (Nat.le_of_not_lt g132) g133 h0
  by_cases g134 : m < 6700 + 50
  · exact chunk_ok 78735 6700 50 82 m (Nat.le_of_not_lt g133) g134 h0
  by_cases g135 : m < 6750 + 50
  · exact chunk_ok 78735 6750 50 82 m (Nat.le_of_not_lt g134) g135 h0
  by_cases g136 : m < 6800 + 50
  · exact chunk_ok 78735 6800 50 82 m (Nat.le_of_not_lt g135) g136 h0
  by_cases g137 : m < 6850 + 50
  · exact chunk_ok 78735 6850 50 83 m (Nat.le_of_not_lt g136) g137 h0
  by_cases g138 : m < 6900 + 50
  · exact chunk_ok 78735 6900 50 83 m (Nat.le_of_not_lt g137) g138 h0
  by_cases g139 : m < 6950 + 50
  · exact chunk_ok 78735 6950 50 83 m (Nat.le_of_not_lt g138) g139 h0
  by_cases g140 : m < 7000 + 50
  · exact chunk_ok 78735 7000 50 83 m (Nat.le_of_not_lt g139) g140 h0
  by_cases g141 : m < 7050 + 50
  · exact chunk_ok 78735 7050 50 84 m (Nat.le_of_not_lt g140) g141 h0
  by_cases g142 : m < 7100 + 50
  · exact chunk_ok 78735 7100 50 84 m (Nat.le_of_not_lt g141) g142 h0
  by_cases g143 : m < 7150 + 50
  · exact chunk_ok 78735 7150 50 84 m (Nat.le_of_not_lt g142) g143 h0
  by_cases g144 : m < 7200 + 50
  · exact chunk_ok 78735 7200 50 85 m (Nat.le_of_not_lt g143) g144 h0
  by_cases g145 : m < 7250 + 50
  · exact chunk_ok 78735 7250 50 85 m (Nat.le_of_not_lt g144) g145 h0
  by_cases g146 : m < 7300 + 50
  · exact chunk_ok 78735 7300 50 85 m (Nat.le_of_not_lt g145) g146 h0
  by_cases g147 : m < 7350 + 50
  · exact chunk_ok 78735 7350 50 86 m (Nat.le_of_not_lt g146) g147 h0
  by_cases g148 : m < 7400 + 50
  · exact chunk_ok 78735 7400 50 86 m (Nat.le_of_not_lt g147) g148 h0
  by_cases g149 : m < 7450 + 50
  · exact chunk_ok 78735 7450 50 86 m (Nat.le_of_not_lt g148) g149 h0
  by_cases g150 : m < 7500 + 50
  · exact chunk_ok 78735 7500 50 86 m (Nat.le_of_not_lt g149) g150 h0
  by_cases g151 : m < 7550 + 50
  · exact chunk_ok 78735 7550 50 87 m (Nat.le_of_not_lt g150) g151 h0
  by_cases g152 : m < 7600 + 50
  · exact chunk_ok 78735 7600 50 87 m (Nat.le_of_not_lt g151) g152 h0
  by_cases g153 : m < 7650 + 50
  · exact chunk_ok 78735 7650 50 87 m (Nat.le_of_not_lt g152) g153 h0
  by_cases g154 : m < 7700 + 50
  · exact chunk_ok 78735 7700 50 88 m (Nat.le_of_not_lt g153) g154 h0
  by_cases g155 : m < 7750 + 50
  · exact chunk_ok 78735 7750 50 88 m (Nat.le_of_not_lt g154) g155 h0
  by_cases g156 : m < 7800 + 50
  · exact chunk_ok 78735 7800 50 88 m (Nat.le_of_not_lt g155) g156 h0
  by_cases g157 : m < 7850 + 50
  · exact chunk_ok 78735 7850 50 88 m (Nat.le_of_not_lt g156) g157 h0
  by_cases g158 : m < 7900 + 50
  · exact chunk_ok 78735 7900 50 89 m (Nat.le_of_not_lt g157) g158 h0
  by_cases g159 : m < 7950 + 50
  · exact chunk_ok 78735 7950 50 89 m (Nat.le_of_not_lt g158) g159 h0
  by_cases g160 : m < 8000 + 50
  · exact chunk_ok 78735 8000 50 89 m (Nat.le_of_not_lt g159) g160 h0
  by_cases g161 : m < 8050 + 50
  · exact chunk_ok 78735 8050 50 89 m (Nat.le_of_not_lt g160) g161 h0
  by_cases g162 : m < 8100 + 50
  · exact chunk_ok 78735 8100 50 90 m (Nat.le_of_not_lt g161) g162 h0
  by_cases g163 : m < 8150 + 50
  · exact chunk_ok 78735 8150 50 90 m (Nat.le_of_not_lt g162) g163 h0
  by_cases g164 : m < 8200 + 50
  · exact chunk_ok 78735 8200 50 90 m (Nat.le_of_not_lt g163) g164 h0
  by_cases g165 : m < 8250 + 50
  · exact chunk_ok 78735 8250 50 91 m (Nat.le_of_not_lt g164) g165 h0
  by_cases g166 : m < 8300 + 50
  · exact chunk_ok 78735 8300 50 91 m (Nat.le_of_not_lt g165) g166 h0
  by_cases g167 : m < 8350 + 50
  · exact chunk_ok 78735 8350 50 91 m (Nat.le_of_not_lt g166) g167 h0
  by_cases g168 : m < 8400 + 50
  · exact chunk_ok 78735 8400 50 91 m (Nat.le_of_not_lt g167) g168 h0
  by_cases g169 : m < 8450 + 50
  · exact chunk_ok 78735 8450 50 92 m (Nat.le_of_not_lt g168) g169 h0
  by_cases g170 : m < 8500 + 50
  · exact chunk_ok 78735 8500 50 92 m (Nat.le_of_not_lt g169) g170 h0
  by_cases g171 : m < 8550 + 50
  · exact chunk_ok 78735 8550 50 92 m (Nat.le_of_not_lt g170) g171 h0
  by_cases g172 : m < 8600 + 50
  · exact chunk_ok 78735 8600 50 93 m (Nat.le_of_not_lt g171) g172 h0
  by_cases g173 : m < 8650 + 50
  · exact chunk_ok 78735 8650 50 93 m (Nat.le_of_not_lt g172) g173 h0
  by_cases g174 : m < 8700 + 50
  · exact chunk_ok 78735 8700 50 93 m (Nat.le_of_not_lt g173) g174 h0
  by_cases g175 : m < 8750 + 50
  · exact chunk_ok 78735 8750 50 93 m (Nat.le_of_not_lt g174) g175 h0
  by_cases g176 : m < 8800 + 50
  · exact chunk_ok 78735 8800 50 94 m (Nat.le_of_not_lt g175) g176 h0
  by_cases g177 : m < 8850 + 50
  · exact chunk_ok 78735 8850 50 94 m (Nat.le_of_not_lt g176) g177 h0
  by_cases g178 : m < 8900 + 50
  · exact chunk_ok 78735 8900 50 94 m (Nat.le_of_not_lt g177) g178 h0
  by_cases g179 : m < 8950 + 50
  · exact chunk_ok 78735 8950 50 94 m (Nat.le_of_not_lt g178) g179 h0
  by_cases g180 : m < 9000 + 50
  · exact chunk_ok 78735 9000 50 95 m (Nat.le_of_not_lt g179) g180 h0
  by_cases g181 : m < 9050 + 50
  · exact chunk_ok 78735 9050 50 95 m (Nat.le_of_not_lt g180) g181 h0
  by_cases g182 : m < 9100 + 50
  · exact chunk_ok 78735 9100 50 95 m (Nat.le_of_not_lt g181) g182 h0
  by_cases g183 : m < 9150 + 50
  · exact chunk_ok 78735 9150 50 95 m (Nat.le_of_not_lt g182) g183 h0
  by_cases g184 : m < 9200 + 50
  · exact chunk_ok 78735 9200 50 96 m (Nat.le_of_not_lt g183) g184 h0
  by_cases g185 : m < 9250 + 50
  · exact chunk_ok 78735 9250 50 96 m (Nat.le_of_not_lt g184) g185 h0
  by_cases g186 : m < 9300 + 50
  · exact chunk_ok 78735 9300 50 96 m (Nat.le_of_not_lt g185) g186 h0
  by_cases g187 : m < 9350 + 50
  · exact chunk_ok 78735 9350 50 96 m (Nat.le_of_not_lt g186) g187 h0
  by_cases g188 : m < 9400 + 50
  · exact chunk_ok 78735 9400 50 97 m (Nat.le_of_not_lt g187) g188 h0
  by_cases g189 : m < 9450 + 50
  · exact chunk_ok 78735 9450 50 97 m (Nat.le_of_not_lt g188) g189 h0
  by_cases g190 : m < 9500 + 50
  · exact chunk_ok 78735 9500 50 97 m (Nat.le_of_not_lt g189) g190 h0
  by_cases g191 : m < 9550 + 50
  · exact chunk_ok 78735 9550 50 97 m (Nat.le_of_not_lt g190) g191 h0
  by_cases g192 : m < 9600 + 50
  · exact chunk_ok 78735 9600 50 98 m (Nat.le_of_not_lt g191) g192 h0
  by_cases g193 : m < 9650 + 50
  · exact chunk_ok 78735 9650 50 98 m (Nat.le_of_not_lt g192) g193 h0
  by_cases g194 : m < 9700 + 50
  · exact chunk_ok 78735 9700 50 98 m (Nat.le_of_not_lt g193) g194 h0
  by_cases g195 : m < 9750 + 50
  · exact chunk_ok 78735 9750 50 98 m (Nat.le_of_not_lt g194) g195 h0
  by_cases g196 : m < 9800 + 50
  · exact chunk_ok 78735 9800 50 99 m (Nat.le_of_not_lt g195) g196 h0
  by_cases g197 : m < 9850 + 50
  · exact chunk_ok 78735 9850 50 99 m (Nat.le_of_not_lt g196) g197 h0
  by_cases g198 : m < 9900 + 50
  · exact chunk_ok 78735 9900 50 99 m (Nat.le_of_not_lt g197) g198 h0
  by_cases g199 : m < 9950 + 50
  · exact chunk_ok 78735 9950 50 99 m (Nat.le_of_not_lt g198) g199 h0
  by_cases g200 : m < 10000 + 50
  · exact chunk_ok 78735 10000 50 100 m (Nat.le_of_not_lt g199) g200 h0
  by_cases g201 : m < 10050 + 50
  · exact chunk_ok 78735 10050 50 100 m (Nat.le_of_not_lt g200) g201 h0
  by_cases g202 : m < 10100 + 50
  · exact chunk_ok 78735 10100 50 100 m (Nat.le_of_not_lt g201) g202 h0
  by_cases g203 : m < 10150 + 50
  · exact chunk_ok 78735 10150 50 100 m (Nat.le_of_not_lt g202) g203 h0
  by_cases g204 : m < 10200 + 50
  · exact chunk_ok 78735 10200 50 101 m (Nat.le_of_not_lt g203) g204 h0
  by_cases g205 : m < 10250 + 50
  · exact chunk_ok 78735 10250 50 101 m (Nat.le_of_not_lt g204) g205 h0
  by_cases g206 : m < 10300 + 50
  · exact chunk_ok 78735 10300 50 101 m (Nat.le_of_not_lt g205) g206 h0
  by_cases g207 : m < 10350 + 50
  · exact chunk_ok 78735 10350 50 101 m (Nat.le_of_not_lt g206) g207 h0
  by_cases g208 : m < 10400 + 50
  · exact chunk_ok 78735 10400 50 102 m (Nat.le_of_not_lt g207) g208 h0
  by_cases g209 : m < 10450 + 50
  · exact chunk_ok 78735 10450 50 102 m (Nat.le_of_not_lt g208) g209 h0
  by_cases g210 : m < 10500 + 50
  · exact chunk_ok 78735 10500 50 102 m (Nat.le_of_not_lt g209) g210 h0
  by_cases g211 : m < 10550 + 50
  · exact chunk_ok 78735 10550 50 102 m (Nat.le_of_not_lt g210) g211 h0
  by_cases g212 : m < 10600 + 50
  · exact chunk_ok 78735 10600 50 103 m (Nat.le_of_not_lt g211) g212 h0
  by_cases g213 : m < 10650 + 50
  · exact chunk_ok 78735 10650 50 103 m (Nat.le_of_not_lt g212) g213 h0
  by_cases g214 : m < 10700 + 50
  · exact chunk_ok 78735 10700 50 103 m (Nat.le_of_not_lt g213) g214 h0
  by_cases g215 : m < 10750 + 50
  · exact chunk_ok 78735 10750 50 103 m (Nat.le_of_not_lt g214) g215 h0
  by_cases g216 : m < 10800 + 50
  · exact chunk_ok 78735 10800 50 104 m (Nat.le_of_not_lt g215) g216 h0
  by_cases g217 : m < 10850 + 50
  · exact chunk_ok 78735 10850 50 104 m (Nat.le_of_not_lt g216) g217 h0
  by_cases g218 : m < 10900 + 50
  · exact chunk_ok 78735 10900 50 104 m (Nat.le_of_not_lt g217) g218 h0
  by_cases g219 : m < 10950 + 50
  · exact chunk_ok 78735 10950 50 104 m (Nat.le_of_not_lt g218) g219 h0
  by_cases g220 : m < 11000 + 50
  · exact chunk_ok 78735 11000 50 105 m (Nat.le_of_not_lt g219) g220 h0
  by_cases g221 : m < 11050 + 50
  · exact chunk_ok 78735 11050 50 105 m (Nat.le_of_not_lt g220) g221 h0
  by_cases g222 : m < 11100 + 50
  · exact chunk_ok 78735 11100 50 105 m (Nat.le_of_not_lt g221) g222 h0
  by_cases g223 : m < 11150 + 50
  · exact chunk_ok 78735 11150 50 105 m (Nat.le_of_not_lt g222) g223 h0
  by_cases g224 : m < 11200 + 50
  · exact chunk_ok 78735 11200 50 106 m (Nat.le_of_not_lt g223) g224 h0
  by_cases g225 : m < 11250 + 50
  · exact chunk_ok 78735 11250 50 106 m (Nat.le_of_not_lt g224) g225 h0
  by_cases g226 : m < 11300 + 50
  · exact chunk_ok 78735 11300 50 106 m (Nat.le_of_not_lt g225) g226 h0
  by_cases g227 : m < 11350 + 50
  · exact chunk_ok 78735 11350 50 106 m (Nat.le_of_not_lt g226) g227 h0
  by_cases g228 : m < 11400 + 50
  · exact chunk_ok 78735 11400 50 107 m (Nat.le_of_not_lt g227) g228 h0
  by_cases g229 : m < 11450 + 50
  · exact chunk_ok 78735 11450 50 107 m (Nat.le_of_not_lt g228) g229 h0
  by_cases g230 : m < 11500 + 50
  · exact chunk_ok 78735 11500 50 107 m (Nat.le_of_not_lt g229) g230 h0
  by_cases g231 : m < 11550 + 50
  · exact chunk_ok 78735 11550 50 107 m (Nat.le_of_not_lt g230) g231 h0
  by_cases g232 : m < 11600 + 50
  · exact chunk_ok 78735 11600 50 107 m (Nat.le_of_not_lt g231) g232 h0
  by_cases g233 : m < 11650 + 50
  · exact chunk_ok 78735 11650 50 108 m (Nat.le_of_not_lt g232) g233 h0
  by_cases g234 : m < 11700 + 50
  · exact chunk_ok 78735 11700 50 108 m (Nat.le_of_not_lt g233) g234 h0
  by_cases g235 : m < 11750 + 50
  · exact chunk_ok 78735 11750 50 108 m (Nat.le_of_not_lt g234) g235 h0
  by_cases g236 : m < 11800 + 50
  · exact chunk_ok 78735 11800 50 108 m (Nat.le_of_not_lt g235) g236 h0
  by_cases g237 : m < 11850 + 50
  · exact chunk_ok 78735 11850 50 109 m (Nat.le_of_not_lt g236) g237 h0
  by_cases g238 : m < 11900 + 50
  · exact chunk_ok 78735 11900 50 109 m (Nat.le_of_not_lt g237) g238 h0
  by_cases g239 : m < 11950 + 50
  · exact chunk_ok 78735 11950 50 109 m (Nat.le_of_not_lt g238) g239 h0
  by_cases g240 : m < 12000 + 50
  · exact chunk_ok 78735 12000 50 109 m (Nat.le_of_not_lt g239) g240 h0
  by_cases g241 : m < 12050 + 50
  · exact chunk_ok 78735 12050 50 109 m (Nat.le_of_not_lt g240) g241 h0
  by_cases g242 : m < 12100 + 50
  · exact chunk_ok 78735 12100 50 110 m (Nat.le_of_not_lt g241) g242 h0
  by_cases g243 : m < 12150 + 50
  · exact chunk_ok 78735 12150 50 110 m (Nat.le_of_not_lt g242) g243 h0
  by_cases g244 : m < 12200 + 50
  · exact chunk_ok 78735 12200 50 110 m (Nat.le_of_not_lt g243) g244 h0
  by_cases g245 : m < 12250 + 50
  · exact chunk_ok 78735 12250 50 110 m (Nat.le_of_not_lt g244) g245 h0
  by_cases g246 : m < 12300 + 50
  · exact chunk_ok 78735 12300 50 111 m (Nat.le_of_not_lt g245) g246 h0
  by_cases g247 : m < 12350 + 50
  · exact chunk_ok 78735 12350 50 111 m (Nat.le_of_not_lt g246) g247 h0
  by_cases g248 : m < 12400 + 50
  · exact chunk_ok 78735 12400 50 111 m (Nat.le_of_not_lt g247) g248 h0
  exact chunk_ok 78735 12450 50 111 m (Nat.le_of_not_lt g248) (lt_of_lt_of_eq hhi (by norm_num)) h0

set_option maxHeartbeats 0 in
/-- `[12500, 25000)`, one kernel-evaluated chunk per branch, checked one after another. -/
theorem part1 (m : ℕ) (h0 : 0 < m) (hlo : 12500 ≤ m) (hhi : m < 25000) :
    digitProductSum m < 78735 := by
  by_cases g0 : m < 12500 + 50
  · exact chunk_ok 78735 12500 50 112 m hlo g0 h0
  by_cases g1 : m < 12550 + 50
  · exact chunk_ok 78735 12550 50 112 m (Nat.le_of_not_lt g0) g1 h0
  by_cases g2 : m < 12600 + 50
  · exact chunk_ok 78735 12600 50 112 m (Nat.le_of_not_lt g1) g2 h0
  by_cases g3 : m < 12650 + 50
  · exact chunk_ok 78735 12650 50 112 m (Nat.le_of_not_lt g2) g3 h0
  by_cases g4 : m < 12700 + 50
  · exact chunk_ok 78735 12700 50 112 m (Nat.le_of_not_lt g3) g4 h0
  by_cases g5 : m < 12750 + 50
  · exact chunk_ok 78735 12750 50 113 m (Nat.le_of_not_lt g4) g5 h0
  by_cases g6 : m < 12800 + 50
  · exact chunk_ok 78735 12800 50 113 m (Nat.le_of_not_lt g5) g6 h0
  by_cases g7 : m < 12850 + 50
  · exact chunk_ok 78735 12850 50 113 m (Nat.le_of_not_lt g6) g7 h0
  by_cases g8 : m < 12900 + 50
  · exact chunk_ok 78735 12900 50 113 m (Nat.le_of_not_lt g7) g8 h0
  by_cases g9 : m < 12950 + 50
  · exact chunk_ok 78735 12950 50 114 m (Nat.le_of_not_lt g8) g9 h0
  by_cases g10 : m < 13000 + 50
  · exact chunk_ok 78735 13000 50 114 m (Nat.le_of_not_lt g9) g10 h0
  by_cases g11 : m < 13050 + 50
  · exact chunk_ok 78735 13050 50 114 m (Nat.le_of_not_lt g10) g11 h0
  by_cases g12 : m < 13100 + 50
  · exact chunk_ok 78735 13100 50 114 m (Nat.le_of_not_lt g11) g12 h0
  by_cases g13 : m < 13150 + 50
  · exact chunk_ok 78735 13150 50 114 m (Nat.le_of_not_lt g12) g13 h0
  by_cases g14 : m < 13200 + 50
  · exact chunk_ok 78735 13200 50 115 m (Nat.le_of_not_lt g13) g14 h0
  by_cases g15 : m < 13250 + 50
  · exact chunk_ok 78735 13250 50 115 m (Nat.le_of_not_lt g14) g15 h0
  by_cases g16 : m < 13300 + 50
  · exact chunk_ok 78735 13300 50 115 m (Nat.le_of_not_lt g15) g16 h0
  by_cases g17 : m < 13350 + 50
  · exact chunk_ok 78735 13350 50 115 m (Nat.le_of_not_lt g16) g17 h0
  by_cases g18 : m < 13400 + 50
  · exact chunk_ok 78735 13400 50 115 m (Nat.le_of_not_lt g17) g18 h0
  by_cases g19 : m < 13450 + 50
  · exact chunk_ok 78735 13450 50 116 m (Nat.le_of_not_lt g18) g19 h0
  by_cases g20 : m < 13500 + 50
  · exact chunk_ok 78735 13500 50 116 m (Nat.le_of_not_lt g19) g20 h0
  by_cases g21 : m < 13550 + 50
  · exact chunk_ok 78735 13550 50 116 m (Nat.le_of_not_lt g20) g21 h0
  by_cases g22 : m < 13600 + 50
  · exact chunk_ok 78735 13600 50 116 m (Nat.le_of_not_lt g21) g22 h0
  by_cases g23 : m < 13650 + 50
  · exact chunk_ok 78735 13650 50 117 m (Nat.le_of_not_lt g22) g23 h0
  by_cases g24 : m < 13700 + 50
  · exact chunk_ok 78735 13700 50 117 m (Nat.le_of_not_lt g23) g24 h0
  by_cases g25 : m < 13750 + 50
  · exact chunk_ok 78735 13750 50 117 m (Nat.le_of_not_lt g24) g25 h0
  by_cases g26 : m < 13800 + 50
  · exact chunk_ok 78735 13800 50 117 m (Nat.le_of_not_lt g25) g26 h0
  by_cases g27 : m < 13850 + 50
  · exact chunk_ok 78735 13850 50 117 m (Nat.le_of_not_lt g26) g27 h0
  by_cases g28 : m < 13900 + 50
  · exact chunk_ok 78735 13900 50 118 m (Nat.le_of_not_lt g27) g28 h0
  by_cases g29 : m < 13950 + 50
  · exact chunk_ok 78735 13950 50 118 m (Nat.le_of_not_lt g28) g29 h0
  by_cases g30 : m < 14000 + 50
  · exact chunk_ok 78735 14000 50 118 m (Nat.le_of_not_lt g29) g30 h0
  by_cases g31 : m < 14050 + 50
  · exact chunk_ok 78735 14050 50 118 m (Nat.le_of_not_lt g30) g31 h0
  by_cases g32 : m < 14100 + 50
  · exact chunk_ok 78735 14100 50 118 m (Nat.le_of_not_lt g31) g32 h0
  by_cases g33 : m < 14150 + 50
  · exact chunk_ok 78735 14150 50 119 m (Nat.le_of_not_lt g32) g33 h0
  by_cases g34 : m < 14200 + 50
  · exact chunk_ok 78735 14200 50 119 m (Nat.le_of_not_lt g33) g34 h0
  by_cases g35 : m < 14250 + 50
  · exact chunk_ok 78735 14250 50 119 m (Nat.le_of_not_lt g34) g35 h0
  by_cases g36 : m < 14300 + 50
  · exact chunk_ok 78735 14300 50 119 m (Nat.le_of_not_lt g35) g36 h0
  by_cases g37 : m < 14350 + 50
  · exact chunk_ok 78735 14350 50 119 m (Nat.le_of_not_lt g36) g37 h0
  by_cases g38 : m < 14400 + 50
  · exact chunk_ok 78735 14400 50 120 m (Nat.le_of_not_lt g37) g38 h0
  by_cases g39 : m < 14450 + 50
  · exact chunk_ok 78735 14450 50 120 m (Nat.le_of_not_lt g38) g39 h0
  by_cases g40 : m < 14500 + 50
  · exact chunk_ok 78735 14500 50 120 m (Nat.le_of_not_lt g39) g40 h0
  by_cases g41 : m < 14550 + 50
  · exact chunk_ok 78735 14550 50 120 m (Nat.le_of_not_lt g40) g41 h0
  by_cases g42 : m < 14600 + 50
  · exact chunk_ok 78735 14600 50 121 m (Nat.le_of_not_lt g41) g42 h0
  by_cases g43 : m < 14650 + 50
  · exact chunk_ok 78735 14650 50 121 m (Nat.le_of_not_lt g42) g43 h0
  by_cases g44 : m < 14700 + 50
  · exact chunk_ok 78735 14700 50 121 m (Nat.le_of_not_lt g43) g44 h0
  by_cases g45 : m < 14750 + 50
  · exact chunk_ok 78735 14750 50 121 m (Nat.le_of_not_lt g44) g45 h0
  by_cases g46 : m < 14800 + 50
  · exact chunk_ok 78735 14800 50 121 m (Nat.le_of_not_lt g45) g46 h0
  by_cases g47 : m < 14850 + 50
  · exact chunk_ok 78735 14850 50 122 m (Nat.le_of_not_lt g46) g47 h0
  by_cases g48 : m < 14900 + 50
  · exact chunk_ok 78735 14900 50 122 m (Nat.le_of_not_lt g47) g48 h0
  by_cases g49 : m < 14950 + 50
  · exact chunk_ok 78735 14950 50 122 m (Nat.le_of_not_lt g48) g49 h0
  by_cases g50 : m < 15000 + 50
  · exact chunk_ok 78735 15000 50 122 m (Nat.le_of_not_lt g49) g50 h0
  by_cases g51 : m < 15050 + 50
  · exact chunk_ok 78735 15050 50 122 m (Nat.le_of_not_lt g50) g51 h0
  by_cases g52 : m < 15100 + 50
  · exact chunk_ok 78735 15100 50 123 m (Nat.le_of_not_lt g51) g52 h0
  by_cases g53 : m < 15150 + 50
  · exact chunk_ok 78735 15150 50 123 m (Nat.le_of_not_lt g52) g53 h0
  by_cases g54 : m < 15200 + 50
  · exact chunk_ok 78735 15200 50 123 m (Nat.le_of_not_lt g53) g54 h0
  by_cases g55 : m < 15250 + 50
  · exact chunk_ok 78735 15250 50 123 m (Nat.le_of_not_lt g54) g55 h0
  by_cases g56 : m < 15300 + 50
  · exact chunk_ok 78735 15300 50 123 m (Nat.le_of_not_lt g55) g56 h0
  by_cases g57 : m < 15350 + 50
  · exact chunk_ok 78735 15350 50 124 m (Nat.le_of_not_lt g56) g57 h0
  by_cases g58 : m < 15400 + 50
  · exact chunk_ok 78735 15400 50 124 m (Nat.le_of_not_lt g57) g58 h0
  by_cases g59 : m < 15450 + 50
  · exact chunk_ok 78735 15450 50 124 m (Nat.le_of_not_lt g58) g59 h0
  by_cases g60 : m < 15500 + 50
  · exact chunk_ok 78735 15500 50 124 m (Nat.le_of_not_lt g59) g60 h0
  by_cases g61 : m < 15550 + 50
  · exact chunk_ok 78735 15550 50 124 m (Nat.le_of_not_lt g60) g61 h0
  by_cases g62 : m < 15600 + 50
  · exact chunk_ok 78735 15600 50 125 m (Nat.le_of_not_lt g61) g62 h0
  by_cases g63 : m < 15650 + 50
  · exact chunk_ok 78735 15650 50 125 m (Nat.le_of_not_lt g62) g63 h0
  by_cases g64 : m < 15700 + 50
  · exact chunk_ok 78735 15700 50 125 m (Nat.le_of_not_lt g63) g64 h0
  by_cases g65 : m < 15750 + 50
  · exact chunk_ok 78735 15750 50 125 m (Nat.le_of_not_lt g64) g65 h0
  by_cases g66 : m < 15800 + 50
  · exact chunk_ok 78735 15800 50 125 m (Nat.le_of_not_lt g65) g66 h0
  by_cases g67 : m < 15850 + 50
  · exact chunk_ok 78735 15850 50 126 m (Nat.le_of_not_lt g66) g67 h0
  by_cases g68 : m < 15900 + 50
  · exact chunk_ok 78735 15900 50 126 m (Nat.le_of_not_lt g67) g68 h0
  by_cases g69 : m < 15950 + 50
  · exact chunk_ok 78735 15950 50 126 m (Nat.le_of_not_lt g68) g69 h0
  by_cases g70 : m < 16000 + 50
  · exact chunk_ok 78735 16000 50 126 m (Nat.le_of_not_lt g69) g70 h0
  by_cases g71 : m < 16050 + 50
  · exact chunk_ok 78735 16050 50 126 m (Nat.le_of_not_lt g70) g71 h0
  by_cases g72 : m < 16100 + 50
  · exact chunk_ok 78735 16100 50 127 m (Nat.le_of_not_lt g71) g72 h0
  by_cases g73 : m < 16150 + 50
  · exact chunk_ok 78735 16150 50 127 m (Nat.le_of_not_lt g72) g73 h0
  by_cases g74 : m < 16200 + 50
  · exact chunk_ok 78735 16200 50 127 m (Nat.le_of_not_lt g73) g74 h0
  by_cases g75 : m < 16250 + 50
  · exact chunk_ok 78735 16250 50 127 m (Nat.le_of_not_lt g74) g75 h0
  by_cases g76 : m < 16300 + 50
  · exact chunk_ok 78735 16300 50 127 m (Nat.le_of_not_lt g75) g76 h0
  by_cases g77 : m < 16350 + 50
  · exact chunk_ok 78735 16350 50 128 m (Nat.le_of_not_lt g76) g77 h0
  by_cases g78 : m < 16400 + 50
  · exact chunk_ok 78735 16400 50 128 m (Nat.le_of_not_lt g77) g78 h0
  by_cases g79 : m < 16450 + 50
  · exact chunk_ok 78735 16450 50 128 m (Nat.le_of_not_lt g78) g79 h0
  by_cases g80 : m < 16500 + 50
  · exact chunk_ok 78735 16500 50 128 m (Nat.le_of_not_lt g79) g80 h0
  by_cases g81 : m < 16550 + 50
  · exact chunk_ok 78735 16550 50 128 m (Nat.le_of_not_lt g80) g81 h0
  by_cases g82 : m < 16600 + 50
  · exact chunk_ok 78735 16600 50 129 m (Nat.le_of_not_lt g81) g82 h0
  by_cases g83 : m < 16650 + 50
  · exact chunk_ok 78735 16650 50 129 m (Nat.le_of_not_lt g82) g83 h0
  by_cases g84 : m < 16700 + 50
  · exact chunk_ok 78735 16700 50 129 m (Nat.le_of_not_lt g83) g84 h0
  by_cases g85 : m < 16750 + 50
  · exact chunk_ok 78735 16750 50 129 m (Nat.le_of_not_lt g84) g85 h0
  by_cases g86 : m < 16800 + 50
  · exact chunk_ok 78735 16800 50 129 m (Nat.le_of_not_lt g85) g86 h0
  by_cases g87 : m < 16850 + 50
  · exact chunk_ok 78735 16850 50 129 m (Nat.le_of_not_lt g86) g87 h0
  by_cases g88 : m < 16900 + 50
  · exact chunk_ok 78735 16900 50 130 m (Nat.le_of_not_lt g87) g88 h0
  by_cases g89 : m < 16950 + 50
  · exact chunk_ok 78735 16950 50 130 m (Nat.le_of_not_lt g88) g89 h0
  by_cases g90 : m < 17000 + 50
  · exact chunk_ok 78735 17000 50 130 m (Nat.le_of_not_lt g89) g90 h0
  by_cases g91 : m < 17050 + 50
  · exact chunk_ok 78735 17050 50 130 m (Nat.le_of_not_lt g90) g91 h0
  by_cases g92 : m < 17100 + 50
  · exact chunk_ok 78735 17100 50 130 m (Nat.le_of_not_lt g91) g92 h0
  by_cases g93 : m < 17150 + 50
  · exact chunk_ok 78735 17150 50 131 m (Nat.le_of_not_lt g92) g93 h0
  by_cases g94 : m < 17200 + 50
  · exact chunk_ok 78735 17200 50 131 m (Nat.le_of_not_lt g93) g94 h0
  by_cases g95 : m < 17250 + 50
  · exact chunk_ok 78735 17250 50 131 m (Nat.le_of_not_lt g94) g95 h0
  by_cases g96 : m < 17300 + 50
  · exact chunk_ok 78735 17300 50 131 m (Nat.le_of_not_lt g95) g96 h0
  by_cases g97 : m < 17350 + 50
  · exact chunk_ok 78735 17350 50 131 m (Nat.le_of_not_lt g96) g97 h0
  by_cases g98 : m < 17400 + 50
  · exact chunk_ok 78735 17400 50 132 m (Nat.le_of_not_lt g97) g98 h0
  by_cases g99 : m < 17450 + 50
  · exact chunk_ok 78735 17450 50 132 m (Nat.le_of_not_lt g98) g99 h0
  by_cases g100 : m < 17500 + 50
  · exact chunk_ok 78735 17500 50 132 m (Nat.le_of_not_lt g99) g100 h0
  by_cases g101 : m < 17550 + 50
  · exact chunk_ok 78735 17550 50 132 m (Nat.le_of_not_lt g100) g101 h0
  by_cases g102 : m < 17600 + 50
  · exact chunk_ok 78735 17600 50 132 m (Nat.le_of_not_lt g101) g102 h0
  by_cases g103 : m < 17650 + 50
  · exact chunk_ok 78735 17650 50 133 m (Nat.le_of_not_lt g102) g103 h0
  by_cases g104 : m < 17700 + 50
  · exact chunk_ok 78735 17700 50 133 m (Nat.le_of_not_lt g103) g104 h0
  by_cases g105 : m < 17750 + 50
  · exact chunk_ok 78735 17750 50 133 m (Nat.le_of_not_lt g104) g105 h0
  by_cases g106 : m < 17800 + 50
  · exact chunk_ok 78735 17800 50 133 m (Nat.le_of_not_lt g105) g106 h0
  by_cases g107 : m < 17850 + 50
  · exact chunk_ok 78735 17850 50 133 m (Nat.le_of_not_lt g106) g107 h0
  by_cases g108 : m < 17900 + 50
  · exact chunk_ok 78735 17900 50 133 m (Nat.le_of_not_lt g107) g108 h0
  by_cases g109 : m < 17950 + 50
  · exact chunk_ok 78735 17950 50 134 m (Nat.le_of_not_lt g108) g109 h0
  by_cases g110 : m < 18000 + 50
  · exact chunk_ok 78735 18000 50 134 m (Nat.le_of_not_lt g109) g110 h0
  by_cases g111 : m < 18050 + 50
  · exact chunk_ok 78735 18050 50 134 m (Nat.le_of_not_lt g110) g111 h0
  by_cases g112 : m < 18100 + 50
  · exact chunk_ok 78735 18100 50 134 m (Nat.le_of_not_lt g111) g112 h0
  by_cases g113 : m < 18150 + 50
  · exact chunk_ok 78735 18150 50 134 m (Nat.le_of_not_lt g112) g113 h0
  by_cases g114 : m < 18200 + 50
  · exact chunk_ok 78735 18200 50 135 m (Nat.le_of_not_lt g113) g114 h0
  by_cases g115 : m < 18250 + 50
  · exact chunk_ok 78735 18250 50 135 m (Nat.le_of_not_lt g114) g115 h0
  by_cases g116 : m < 18300 + 50
  · exact chunk_ok 78735 18300 50 135 m (Nat.le_of_not_lt g115) g116 h0
  by_cases g117 : m < 18350 + 50
  · exact chunk_ok 78735 18350 50 135 m (Nat.le_of_not_lt g116) g117 h0
  by_cases g118 : m < 18400 + 50
  · exact chunk_ok 78735 18400 50 135 m (Nat.le_of_not_lt g117) g118 h0
  by_cases g119 : m < 18450 + 50
  · exact chunk_ok 78735 18450 50 136 m (Nat.le_of_not_lt g118) g119 h0
  by_cases g120 : m < 18500 + 50
  · exact chunk_ok 78735 18500 50 136 m (Nat.le_of_not_lt g119) g120 h0
  by_cases g121 : m < 18550 + 50
  · exact chunk_ok 78735 18550 50 136 m (Nat.le_of_not_lt g120) g121 h0
  by_cases g122 : m < 18600 + 50
  · exact chunk_ok 78735 18600 50 136 m (Nat.le_of_not_lt g121) g122 h0
  by_cases g123 : m < 18650 + 50
  · exact chunk_ok 78735 18650 50 136 m (Nat.le_of_not_lt g122) g123 h0
  by_cases g124 : m < 18700 + 50
  · exact chunk_ok 78735 18700 50 136 m (Nat.le_of_not_lt g123) g124 h0
  by_cases g125 : m < 18750 + 50
  · exact chunk_ok 78735 18750 50 137 m (Nat.le_of_not_lt g124) g125 h0
  by_cases g126 : m < 18800 + 50
  · exact chunk_ok 78735 18800 50 137 m (Nat.le_of_not_lt g125) g126 h0
  by_cases g127 : m < 18850 + 50
  · exact chunk_ok 78735 18850 50 137 m (Nat.le_of_not_lt g126) g127 h0
  by_cases g128 : m < 18900 + 50
  · exact chunk_ok 78735 18900 50 137 m (Nat.le_of_not_lt g127) g128 h0
  by_cases g129 : m < 18950 + 50
  · exact chunk_ok 78735 18950 50 137 m (Nat.le_of_not_lt g128) g129 h0
  by_cases g130 : m < 19000 + 50
  · exact chunk_ok 78735 19000 50 138 m (Nat.le_of_not_lt g129) g130 h0
  by_cases g131 : m < 19050 + 50
  · exact chunk_ok 78735 19050 50 138 m (Nat.le_of_not_lt g130) g131 h0
  by_cases g132 : m < 19100 + 50
  · exact chunk_ok 78735 19100 50 138 m (Nat.le_of_not_lt g131) g132 h0
  by_cases g133 : m < 19150 + 50
  · exact chunk_ok 78735 19150 50 138 m (Nat.le_of_not_lt g132) g133 h0
  by_cases g134 : m < 19200 + 50
  · exact chunk_ok 78735 19200 50 138 m (Nat.le_of_not_lt g133) g134 h0
  by_cases g135 : m < 19250 + 50
  · exact chunk_ok 78735 19250 50 138 m (Nat.le_of_not_lt g134) g135 h0
  by_cases g136 : m < 19300 + 50
  · exact chunk_ok 78735 19300 50 139 m (Nat.le_of_not_lt g135) g136 h0
  by_cases g137 : m < 19350 + 50
  · exact chunk_ok 78735 19350 50 139 m (Nat.le_of_not_lt g136) g137 h0
  by_cases g138 : m < 19400 + 50
  · exact chunk_ok 78735 19400 50 139 m (Nat.le_of_not_lt g137) g138 h0
  by_cases g139 : m < 19450 + 50
  · exact chunk_ok 78735 19450 50 139 m (Nat.le_of_not_lt g138) g139 h0
  by_cases g140 : m < 19500 + 50
  · exact chunk_ok 78735 19500 50 139 m (Nat.le_of_not_lt g139) g140 h0
  by_cases g141 : m < 19550 + 50
  · exact chunk_ok 78735 19550 50 139 m (Nat.le_of_not_lt g140) g141 h0
  by_cases g142 : m < 19600 + 50
  · exact chunk_ok 78735 19600 50 140 m (Nat.le_of_not_lt g141) g142 h0
  by_cases g143 : m < 19650 + 50
  · exact chunk_ok 78735 19650 50 140 m (Nat.le_of_not_lt g142) g143 h0
  by_cases g144 : m < 19700 + 50
  · exact chunk_ok 78735 19700 50 140 m (Nat.le_of_not_lt g143) g144 h0
  by_cases g145 : m < 19750 + 50
  · exact chunk_ok 78735 19750 50 140 m (Nat.le_of_not_lt g144) g145 h0
  by_cases g146 : m < 19800 + 50
  · exact chunk_ok 78735 19800 50 140 m (Nat.le_of_not_lt g145) g146 h0
  by_cases g147 : m < 19850 + 50
  · exact chunk_ok 78735 19850 50 141 m (Nat.le_of_not_lt g146) g147 h0
  by_cases g148 : m < 19900 + 50
  · exact chunk_ok 78735 19900 50 141 m (Nat.le_of_not_lt g147) g148 h0
  by_cases g149 : m < 19950 + 50
  · exact chunk_ok 78735 19950 50 141 m (Nat.le_of_not_lt g148) g149 h0
  by_cases g150 : m < 20000 + 50
  · exact chunk_ok 78735 20000 50 141 m (Nat.le_of_not_lt g149) g150 h0
  by_cases g151 : m < 20050 + 50
  · exact chunk_ok 78735 20050 50 141 m (Nat.le_of_not_lt g150) g151 h0
  by_cases g152 : m < 20100 + 50
  · exact chunk_ok 78735 20100 50 141 m (Nat.le_of_not_lt g151) g152 h0
  by_cases g153 : m < 20150 + 50
  · exact chunk_ok 78735 20150 50 142 m (Nat.le_of_not_lt g152) g153 h0
  by_cases g154 : m < 20200 + 50
  · exact chunk_ok 78735 20200 50 142 m (Nat.le_of_not_lt g153) g154 h0
  by_cases g155 : m < 20250 + 50
  · exact chunk_ok 78735 20250 50 142 m (Nat.le_of_not_lt g154) g155 h0
  by_cases g156 : m < 20300 + 50
  · exact chunk_ok 78735 20300 50 142 m (Nat.le_of_not_lt g155) g156 h0
  by_cases g157 : m < 20350 + 50
  · exact chunk_ok 78735 20350 50 142 m (Nat.le_of_not_lt g156) g157 h0
  by_cases g158 : m < 20400 + 50
  · exact chunk_ok 78735 20400 50 143 m (Nat.le_of_not_lt g157) g158 h0
  by_cases g159 : m < 20450 + 50
  · exact chunk_ok 78735 20450 50 143 m (Nat.le_of_not_lt g158) g159 h0
  by_cases g160 : m < 20500 + 50
  · exact chunk_ok 78735 20500 50 143 m (Nat.le_of_not_lt g159) g160 h0
  by_cases g161 : m < 20550 + 50
  · exact chunk_ok 78735 20550 50 143 m (Nat.le_of_not_lt g160) g161 h0
  by_cases g162 : m < 20600 + 50
  · exact chunk_ok 78735 20600 50 143 m (Nat.le_of_not_lt g161) g162 h0
  by_cases g163 : m < 20650 + 50
  · exact chunk_ok 78735 20650 50 143 m (Nat.le_of_not_lt g162) g163 h0
  by_cases g164 : m < 20700 + 50
  · exact chunk_ok 78735 20700 50 144 m (Nat.le_of_not_lt g163) g164 h0
  by_cases g165 : m < 20750 + 50
  · exact chunk_ok 78735 20750 50 144 m (Nat.le_of_not_lt g164) g165 h0
  by_cases g166 : m < 20800 + 50
  · exact chunk_ok 78735 20800 50 144 m (Nat.le_of_not_lt g165) g166 h0
  by_cases g167 : m < 20850 + 50
  · exact chunk_ok 78735 20850 50 144 m (Nat.le_of_not_lt g166) g167 h0
  by_cases g168 : m < 20900 + 50
  · exact chunk_ok 78735 20900 50 144 m (Nat.le_of_not_lt g167) g168 h0
  by_cases g169 : m < 20950 + 50
  · exact chunk_ok 78735 20950 50 144 m (Nat.le_of_not_lt g168) g169 h0
  by_cases g170 : m < 21000 + 50
  · exact chunk_ok 78735 21000 50 145 m (Nat.le_of_not_lt g169) g170 h0
  by_cases g171 : m < 21050 + 50
  · exact chunk_ok 78735 21050 50 145 m (Nat.le_of_not_lt g170) g171 h0
  by_cases g172 : m < 21100 + 50
  · exact chunk_ok 78735 21100 50 145 m (Nat.le_of_not_lt g171) g172 h0
  by_cases g173 : m < 21150 + 50
  · exact chunk_ok 78735 21150 50 145 m (Nat.le_of_not_lt g172) g173 h0
  by_cases g174 : m < 21200 + 50
  · exact chunk_ok 78735 21200 50 145 m (Nat.le_of_not_lt g173) g174 h0
  by_cases g175 : m < 21250 + 50
  · exact chunk_ok 78735 21250 50 145 m (Nat.le_of_not_lt g174) g175 h0
  by_cases g176 : m < 21300 + 50
  · exact chunk_ok 78735 21300 50 146 m (Nat.le_of_not_lt g175) g176 h0
  by_cases g177 : m < 21350 + 50
  · exact chunk_ok 78735 21350 50 146 m (Nat.le_of_not_lt g176) g177 h0
  by_cases g178 : m < 21400 + 50
  · exact chunk_ok 78735 21400 50 146 m (Nat.le_of_not_lt g177) g178 h0
  by_cases g179 : m < 21450 + 50
  · exact chunk_ok 78735 21450 50 146 m (Nat.le_of_not_lt g178) g179 h0
  by_cases g180 : m < 21500 + 50
  · exact chunk_ok 78735 21500 50 146 m (Nat.le_of_not_lt g179) g180 h0
  by_cases g181 : m < 21550 + 50
  · exact chunk_ok 78735 21550 50 146 m (Nat.le_of_not_lt g180) g181 h0
  by_cases g182 : m < 21600 + 50
  · exact chunk_ok 78735 21600 50 147 m (Nat.le_of_not_lt g181) g182 h0
  by_cases g183 : m < 21650 + 50
  · exact chunk_ok 78735 21650 50 147 m (Nat.le_of_not_lt g182) g183 h0
  by_cases g184 : m < 21700 + 50
  · exact chunk_ok 78735 21700 50 147 m (Nat.le_of_not_lt g183) g184 h0
  by_cases g185 : m < 21750 + 50
  · exact chunk_ok 78735 21750 50 147 m (Nat.le_of_not_lt g184) g185 h0
  by_cases g186 : m < 21800 + 50
  · exact chunk_ok 78735 21800 50 147 m (Nat.le_of_not_lt g185) g186 h0
  by_cases g187 : m < 21850 + 50
  · exact chunk_ok 78735 21850 50 147 m (Nat.le_of_not_lt g186) g187 h0
  by_cases g188 : m < 21900 + 50
  · exact chunk_ok 78735 21900 50 148 m (Nat.le_of_not_lt g187) g188 h0
  by_cases g189 : m < 21950 + 50
  · exact chunk_ok 78735 21950 50 148 m (Nat.le_of_not_lt g188) g189 h0
  by_cases g190 : m < 22000 + 50
  · exact chunk_ok 78735 22000 50 148 m (Nat.le_of_not_lt g189) g190 h0
  by_cases g191 : m < 22050 + 50
  · exact chunk_ok 78735 22050 50 148 m (Nat.le_of_not_lt g190) g191 h0
  by_cases g192 : m < 22100 + 50
  · exact chunk_ok 78735 22100 50 148 m (Nat.le_of_not_lt g191) g192 h0
  by_cases g193 : m < 22150 + 50
  · exact chunk_ok 78735 22150 50 148 m (Nat.le_of_not_lt g192) g193 h0
  by_cases g194 : m < 22200 + 50
  · exact chunk_ok 78735 22200 50 149 m (Nat.le_of_not_lt g193) g194 h0
  by_cases g195 : m < 22250 + 50
  · exact chunk_ok 78735 22250 50 149 m (Nat.le_of_not_lt g194) g195 h0
  by_cases g196 : m < 22300 + 50
  · exact chunk_ok 78735 22300 50 149 m (Nat.le_of_not_lt g195) g196 h0
  by_cases g197 : m < 22350 + 50
  · exact chunk_ok 78735 22350 50 149 m (Nat.le_of_not_lt g196) g197 h0
  by_cases g198 : m < 22400 + 50
  · exact chunk_ok 78735 22400 50 149 m (Nat.le_of_not_lt g197) g198 h0
  by_cases g199 : m < 22450 + 50
  · exact chunk_ok 78735 22450 50 149 m (Nat.le_of_not_lt g198) g199 h0
  by_cases g200 : m < 22500 + 50
  · exact chunk_ok 78735 22500 50 150 m (Nat.le_of_not_lt g199) g200 h0
  by_cases g201 : m < 22550 + 50
  · exact chunk_ok 78735 22550 50 150 m (Nat.le_of_not_lt g200) g201 h0
  by_cases g202 : m < 22600 + 50
  · exact chunk_ok 78735 22600 50 150 m (Nat.le_of_not_lt g201) g202 h0
  by_cases g203 : m < 22650 + 50
  · exact chunk_ok 78735 22650 50 150 m (Nat.le_of_not_lt g202) g203 h0
  by_cases g204 : m < 22700 + 50
  · exact chunk_ok 78735 22700 50 150 m (Nat.le_of_not_lt g203) g204 h0
  by_cases g205 : m < 22750 + 50
  · exact chunk_ok 78735 22750 50 150 m (Nat.le_of_not_lt g204) g205 h0
  by_cases g206 : m < 22800 + 50
  · exact chunk_ok 78735 22800 50 151 m (Nat.le_of_not_lt g205) g206 h0
  by_cases g207 : m < 22850 + 50
  · exact chunk_ok 78735 22850 50 151 m (Nat.le_of_not_lt g206) g207 h0
  by_cases g208 : m < 22900 + 50
  · exact chunk_ok 78735 22900 50 151 m (Nat.le_of_not_lt g207) g208 h0
  by_cases g209 : m < 22950 + 50
  · exact chunk_ok 78735 22950 50 151 m (Nat.le_of_not_lt g208) g209 h0
  by_cases g210 : m < 23000 + 50
  · exact chunk_ok 78735 23000 50 151 m (Nat.le_of_not_lt g209) g210 h0
  by_cases g211 : m < 23050 + 50
  · exact chunk_ok 78735 23050 50 151 m (Nat.le_of_not_lt g210) g211 h0
  by_cases g212 : m < 23100 + 50
  · exact chunk_ok 78735 23100 50 152 m (Nat.le_of_not_lt g211) g212 h0
  by_cases g213 : m < 23150 + 50
  · exact chunk_ok 78735 23150 50 152 m (Nat.le_of_not_lt g212) g213 h0
  by_cases g214 : m < 23200 + 50
  · exact chunk_ok 78735 23200 50 152 m (Nat.le_of_not_lt g213) g214 h0
  by_cases g215 : m < 23250 + 50
  · exact chunk_ok 78735 23250 50 152 m (Nat.le_of_not_lt g214) g215 h0
  by_cases g216 : m < 23300 + 50
  · exact chunk_ok 78735 23300 50 152 m (Nat.le_of_not_lt g215) g216 h0
  by_cases g217 : m < 23350 + 50
  · exact chunk_ok 78735 23350 50 152 m (Nat.le_of_not_lt g216) g217 h0
  by_cases g218 : m < 23400 + 50
  · exact chunk_ok 78735 23400 50 153 m (Nat.le_of_not_lt g217) g218 h0
  by_cases g219 : m < 23450 + 50
  · exact chunk_ok 78735 23450 50 153 m (Nat.le_of_not_lt g218) g219 h0
  by_cases g220 : m < 23500 + 50
  · exact chunk_ok 78735 23500 50 153 m (Nat.le_of_not_lt g219) g220 h0
  by_cases g221 : m < 23550 + 50
  · exact chunk_ok 78735 23550 50 153 m (Nat.le_of_not_lt g220) g221 h0
  by_cases g222 : m < 23600 + 50
  · exact chunk_ok 78735 23600 50 153 m (Nat.le_of_not_lt g221) g222 h0
  by_cases g223 : m < 23650 + 50
  · exact chunk_ok 78735 23650 50 153 m (Nat.le_of_not_lt g222) g223 h0
  by_cases g224 : m < 23700 + 50
  · exact chunk_ok 78735 23700 50 154 m (Nat.le_of_not_lt g223) g224 h0
  by_cases g225 : m < 23750 + 50
  · exact chunk_ok 78735 23750 50 154 m (Nat.le_of_not_lt g224) g225 h0
  by_cases g226 : m < 23800 + 50
  · exact chunk_ok 78735 23800 50 154 m (Nat.le_of_not_lt g225) g226 h0
  by_cases g227 : m < 23850 + 50
  · exact chunk_ok 78735 23850 50 154 m (Nat.le_of_not_lt g226) g227 h0
  by_cases g228 : m < 23900 + 50
  · exact chunk_ok 78735 23900 50 154 m (Nat.le_of_not_lt g227) g228 h0
  by_cases g229 : m < 23950 + 50
  · exact chunk_ok 78735 23950 50 154 m (Nat.le_of_not_lt g228) g229 h0
  by_cases g230 : m < 24000 + 50
  · exact chunk_ok 78735 24000 50 155 m (Nat.le_of_not_lt g229) g230 h0
  by_cases g231 : m < 24050 + 50
  · exact chunk_ok 78735 24050 50 155 m (Nat.le_of_not_lt g230) g231 h0
  by_cases g232 : m < 24100 + 50
  · exact chunk_ok 78735 24100 50 155 m (Nat.le_of_not_lt g231) g232 h0
  by_cases g233 : m < 24150 + 50
  · exact chunk_ok 78735 24150 50 155 m (Nat.le_of_not_lt g232) g233 h0
  by_cases g234 : m < 24200 + 50
  · exact chunk_ok 78735 24200 50 155 m (Nat.le_of_not_lt g233) g234 h0
  by_cases g235 : m < 24250 + 50
  · exact chunk_ok 78735 24250 50 155 m (Nat.le_of_not_lt g234) g235 h0
  by_cases g236 : m < 24300 + 50
  · exact chunk_ok 78735 24300 50 156 m (Nat.le_of_not_lt g235) g236 h0
  by_cases g237 : m < 24350 + 50
  · exact chunk_ok 78735 24350 50 156 m (Nat.le_of_not_lt g236) g237 h0
  by_cases g238 : m < 24400 + 50
  · exact chunk_ok 78735 24400 50 156 m (Nat.le_of_not_lt g237) g238 h0
  by_cases g239 : m < 24450 + 50
  · exact chunk_ok 78735 24450 50 156 m (Nat.le_of_not_lt g238) g239 h0
  by_cases g240 : m < 24500 + 50
  · exact chunk_ok 78735 24500 50 156 m (Nat.le_of_not_lt g239) g240 h0
  by_cases g241 : m < 24550 + 50
  · exact chunk_ok 78735 24550 50 156 m (Nat.le_of_not_lt g240) g241 h0
  by_cases g242 : m < 24600 + 50
  · exact chunk_ok 78735 24600 50 157 m (Nat.le_of_not_lt g241) g242 h0
  by_cases g243 : m < 24650 + 50
  · exact chunk_ok 78735 24650 50 157 m (Nat.le_of_not_lt g242) g243 h0
  by_cases g244 : m < 24700 + 50
  · exact chunk_ok 78735 24700 50 157 m (Nat.le_of_not_lt g243) g244 h0
  by_cases g245 : m < 24750 + 50
  · exact chunk_ok 78735 24750 50 157 m (Nat.le_of_not_lt g244) g245 h0
  by_cases g246 : m < 24800 + 50
  · exact chunk_ok 78735 24800 50 157 m (Nat.le_of_not_lt g245) g246 h0
  by_cases g247 : m < 24850 + 50
  · exact chunk_ok 78735 24850 50 157 m (Nat.le_of_not_lt g246) g247 h0
  by_cases g248 : m < 24900 + 50
  · exact chunk_ok 78735 24900 50 157 m (Nat.le_of_not_lt g247) g248 h0
  exact chunk_ok 78735 24950 50 158 m (Nat.le_of_not_lt g248) (lt_of_lt_of_eq hhi (by norm_num)) h0

set_option maxHeartbeats 0 in
/-- `[25000, 37500)`, one kernel-evaluated chunk per branch, checked one after another. -/
theorem part2 (m : ℕ) (h0 : 0 < m) (hlo : 25000 ≤ m) (hhi : m < 37500) :
    digitProductSum m < 78735 := by
  by_cases g0 : m < 25000 + 50
  · exact chunk_ok 78735 25000 50 158 m hlo g0 h0
  by_cases g1 : m < 25050 + 50
  · exact chunk_ok 78735 25050 50 158 m (Nat.le_of_not_lt g0) g1 h0
  by_cases g2 : m < 25100 + 50
  · exact chunk_ok 78735 25100 50 158 m (Nat.le_of_not_lt g1) g2 h0
  by_cases g3 : m < 25150 + 50
  · exact chunk_ok 78735 25150 50 158 m (Nat.le_of_not_lt g2) g3 h0
  by_cases g4 : m < 25200 + 50
  · exact chunk_ok 78735 25200 50 158 m (Nat.le_of_not_lt g3) g4 h0
  by_cases g5 : m < 25250 + 50
  · exact chunk_ok 78735 25250 50 159 m (Nat.le_of_not_lt g4) g5 h0
  by_cases g6 : m < 25300 + 50
  · exact chunk_ok 78735 25300 50 159 m (Nat.le_of_not_lt g5) g6 h0
  by_cases g7 : m < 25350 + 50
  · exact chunk_ok 78735 25350 50 159 m (Nat.le_of_not_lt g6) g7 h0
  by_cases g8 : m < 25400 + 50
  · exact chunk_ok 78735 25400 50 159 m (Nat.le_of_not_lt g7) g8 h0
  by_cases g9 : m < 25450 + 50
  · exact chunk_ok 78735 25450 50 159 m (Nat.le_of_not_lt g8) g9 h0
  by_cases g10 : m < 25500 + 50
  · exact chunk_ok 78735 25500 50 159 m (Nat.le_of_not_lt g9) g10 h0
  by_cases g11 : m < 25550 + 50
  · exact chunk_ok 78735 25550 50 159 m (Nat.le_of_not_lt g10) g11 h0
  by_cases g12 : m < 25600 + 50
  · exact chunk_ok 78735 25600 50 160 m (Nat.le_of_not_lt g11) g12 h0
  by_cases g13 : m < 25650 + 50
  · exact chunk_ok 78735 25650 50 160 m (Nat.le_of_not_lt g12) g13 h0
  by_cases g14 : m < 25700 + 50
  · exact chunk_ok 78735 25700 50 160 m (Nat.le_of_not_lt g13) g14 h0
  by_cases g15 : m < 25750 + 50
  · exact chunk_ok 78735 25750 50 160 m (Nat.le_of_not_lt g14) g15 h0
  by_cases g16 : m < 25800 + 50
  · exact chunk_ok 78735 25800 50 160 m (Nat.le_of_not_lt g15) g16 h0
  by_cases g17 : m < 25850 + 50
  · exact chunk_ok 78735 25850 50 160 m (Nat.le_of_not_lt g16) g17 h0
  by_cases g18 : m < 25900 + 50
  · exact chunk_ok 78735 25900 50 161 m (Nat.le_of_not_lt g17) g18 h0
  by_cases g19 : m < 25950 + 50
  · exact chunk_ok 78735 25950 50 161 m (Nat.le_of_not_lt g18) g19 h0
  by_cases g20 : m < 26000 + 50
  · exact chunk_ok 78735 26000 50 161 m (Nat.le_of_not_lt g19) g20 h0
  by_cases g21 : m < 26050 + 50
  · exact chunk_ok 78735 26050 50 161 m (Nat.le_of_not_lt g20) g21 h0
  by_cases g22 : m < 26100 + 50
  · exact chunk_ok 78735 26100 50 161 m (Nat.le_of_not_lt g21) g22 h0
  by_cases g23 : m < 26150 + 50
  · exact chunk_ok 78735 26150 50 161 m (Nat.le_of_not_lt g22) g23 h0
  by_cases g24 : m < 26200 + 50
  · exact chunk_ok 78735 26200 50 162 m (Nat.le_of_not_lt g23) g24 h0
  by_cases g25 : m < 26250 + 50
  · exact chunk_ok 78735 26250 50 162 m (Nat.le_of_not_lt g24) g25 h0
  by_cases g26 : m < 26300 + 50
  · exact chunk_ok 78735 26300 50 162 m (Nat.le_of_not_lt g25) g26 h0
  by_cases g27 : m < 26350 + 50
  · exact chunk_ok 78735 26350 50 162 m (Nat.le_of_not_lt g26) g27 h0
  by_cases g28 : m < 26400 + 50
  · exact chunk_ok 78735 26400 50 162 m (Nat.le_of_not_lt g27) g28 h0
  by_cases g29 : m < 26450 + 50
  · exact chunk_ok 78735 26450 50 162 m (Nat.le_of_not_lt g28) g29 h0
  by_cases g30 : m < 26500 + 50
  · exact chunk_ok 78735 26500 50 162 m (Nat.le_of_not_lt g29) g30 h0
  by_cases g31 : m < 26550 + 50
  · exact chunk_ok 78735 26550 50 163 m (Nat.le_of_not_lt g30) g31 h0
  by_cases g32 : m < 26600 + 50
  · exact chunk_ok 78735 26600 50 163 m (Nat.le_of_not_lt g31) g32 h0
  by_cases g33 : m < 26650 + 50
  · exact chunk_ok 78735 26650 50 163 m (Nat.le_of_not_lt g32) g33 h0
  by_cases g34 : m < 26700 + 50
  · exact chunk_ok 78735 26700 50 163 m (Nat.le_of_not_lt g33) g34 h0
  by_cases g35 : m < 26750 + 50
  · exact chunk_ok 78735 26750 50 163 m (Nat.le_of_not_lt g34) g35 h0
  by_cases g36 : m < 26800 + 50
  · exact chunk_ok 78735 26800 50 163 m (Nat.le_of_not_lt g35) g36 h0
  by_cases g37 : m < 26850 + 50
  · exact chunk_ok 78735 26850 50 164 m (Nat.le_of_not_lt g36) g37 h0
  by_cases g38 : m < 26900 + 50
  · exact chunk_ok 78735 26900 50 164 m (Nat.le_of_not_lt g37) g38 h0
  by_cases g39 : m < 26950 + 50
  · exact chunk_ok 78735 26950 50 164 m (Nat.le_of_not_lt g38) g39 h0
  by_cases g40 : m < 27000 + 50
  · exact chunk_ok 78735 27000 50 164 m (Nat.le_of_not_lt g39) g40 h0
  by_cases g41 : m < 27050 + 50
  · exact chunk_ok 78735 27050 50 164 m (Nat.le_of_not_lt g40) g41 h0
  by_cases g42 : m < 27100 + 50
  · exact chunk_ok 78735 27100 50 164 m (Nat.le_of_not_lt g41) g42 h0
  by_cases g43 : m < 27150 + 50
  · exact chunk_ok 78735 27150 50 164 m (Nat.le_of_not_lt g42) g43 h0
  by_cases g44 : m < 27200 + 50
  · exact chunk_ok 78735 27200 50 165 m (Nat.le_of_not_lt g43) g44 h0
  by_cases g45 : m < 27250 + 50
  · exact chunk_ok 78735 27250 50 165 m (Nat.le_of_not_lt g44) g45 h0
  by_cases g46 : m < 27300 + 50
  · exact chunk_ok 78735 27300 50 165 m (Nat.le_of_not_lt g45) g46 h0
  by_cases g47 : m < 27350 + 50
  · exact chunk_ok 78735 27350 50 165 m (Nat.le_of_not_lt g46) g47 h0
  by_cases g48 : m < 27400 + 50
  · exact chunk_ok 78735 27400 50 165 m (Nat.le_of_not_lt g47) g48 h0
  by_cases g49 : m < 27450 + 50
  · exact chunk_ok 78735 27450 50 165 m (Nat.le_of_not_lt g48) g49 h0
  by_cases g50 : m < 27500 + 50
  · exact chunk_ok 78735 27500 50 165 m (Nat.le_of_not_lt g49) g50 h0
  by_cases g51 : m < 27550 + 50
  · exact chunk_ok 78735 27550 50 166 m (Nat.le_of_not_lt g50) g51 h0
  by_cases g52 : m < 27600 + 50
  · exact chunk_ok 78735 27600 50 166 m (Nat.le_of_not_lt g51) g52 h0
  by_cases g53 : m < 27650 + 50
  · exact chunk_ok 78735 27650 50 166 m (Nat.le_of_not_lt g52) g53 h0
  by_cases g54 : m < 27700 + 50
  · exact chunk_ok 78735 27700 50 166 m (Nat.le_of_not_lt g53) g54 h0
  by_cases g55 : m < 27750 + 50
  · exact chunk_ok 78735 27750 50 166 m (Nat.le_of_not_lt g54) g55 h0
  by_cases g56 : m < 27800 + 50
  · exact chunk_ok 78735 27800 50 166 m (Nat.le_of_not_lt g55) g56 h0
  by_cases g57 : m < 27850 + 50
  · exact chunk_ok 78735 27850 50 167 m (Nat.le_of_not_lt g56) g57 h0
  by_cases g58 : m < 27900 + 50
  · exact chunk_ok 78735 27900 50 167 m (Nat.le_of_not_lt g57) g58 h0
  by_cases g59 : m < 27950 + 50
  · exact chunk_ok 78735 27950 50 167 m (Nat.le_of_not_lt g58) g59 h0
  by_cases g60 : m < 28000 + 50
  · exact chunk_ok 78735 28000 50 167 m (Nat.le_of_not_lt g59) g60 h0
  by_cases g61 : m < 28050 + 50
  · exact chunk_ok 78735 28050 50 167 m (Nat.le_of_not_lt g60) g61 h0
  by_cases g62 : m < 28100 + 50
  · exact chunk_ok 78735 28100 50 167 m (Nat.le_of_not_lt g61) g62 h0
  by_cases g63 : m < 28150 + 50
  · exact chunk_ok 78735 28150 50 167 m (Nat.le_of_not_lt g62) g63 h0
  by_cases g64 : m < 28200 + 50
  · exact chunk_ok 78735 28200 50 168 m (Nat.le_of_not_lt g63) g64 h0
  by_cases g65 : m < 28250 + 50
  · exact chunk_ok 78735 28250 50 168 m (Nat.le_of_not_lt g64) g65 h0
  by_cases g66 : m < 28300 + 50
  · exact chunk_ok 78735 28300 50 168 m (Nat.le_of_not_lt g65) g66 h0
  by_cases g67 : m < 28350 + 50
  · exact chunk_ok 78735 28350 50 168 m (Nat.le_of_not_lt g66) g67 h0
  by_cases g68 : m < 28400 + 50
  · exact chunk_ok 78735 28400 50 168 m (Nat.le_of_not_lt g67) g68 h0
  by_cases g69 : m < 28450 + 50
  · exact chunk_ok 78735 28450 50 168 m (Nat.le_of_not_lt g68) g69 h0
  by_cases g70 : m < 28500 + 50
  · exact chunk_ok 78735 28500 50 168 m (Nat.le_of_not_lt g69) g70 h0
  by_cases g71 : m < 28550 + 50
  · exact chunk_ok 78735 28550 50 169 m (Nat.le_of_not_lt g70) g71 h0
  by_cases g72 : m < 28600 + 50
  · exact chunk_ok 78735 28600 50 169 m (Nat.le_of_not_lt g71) g72 h0
  by_cases g73 : m < 28650 + 50
  · exact chunk_ok 78735 28650 50 169 m (Nat.le_of_not_lt g72) g73 h0
  by_cases g74 : m < 28700 + 50
  · exact chunk_ok 78735 28700 50 169 m (Nat.le_of_not_lt g73) g74 h0
  by_cases g75 : m < 28750 + 50
  · exact chunk_ok 78735 28750 50 169 m (Nat.le_of_not_lt g74) g75 h0
  by_cases g76 : m < 28800 + 50
  · exact chunk_ok 78735 28800 50 169 m (Nat.le_of_not_lt g75) g76 h0
  by_cases g77 : m < 28850 + 50
  · exact chunk_ok 78735 28850 50 169 m (Nat.le_of_not_lt g76) g77 h0
  by_cases g78 : m < 28900 + 50
  · exact chunk_ok 78735 28900 50 170 m (Nat.le_of_not_lt g77) g78 h0
  by_cases g79 : m < 28950 + 50
  · exact chunk_ok 78735 28950 50 170 m (Nat.le_of_not_lt g78) g79 h0
  by_cases g80 : m < 29000 + 50
  · exact chunk_ok 78735 29000 50 170 m (Nat.le_of_not_lt g79) g80 h0
  by_cases g81 : m < 29050 + 50
  · exact chunk_ok 78735 29050 50 170 m (Nat.le_of_not_lt g80) g81 h0
  by_cases g82 : m < 29100 + 50
  · exact chunk_ok 78735 29100 50 170 m (Nat.le_of_not_lt g81) g82 h0
  by_cases g83 : m < 29150 + 50
  · exact chunk_ok 78735 29150 50 170 m (Nat.le_of_not_lt g82) g83 h0
  by_cases g84 : m < 29200 + 50
  · exact chunk_ok 78735 29200 50 171 m (Nat.le_of_not_lt g83) g84 h0
  by_cases g85 : m < 29250 + 50
  · exact chunk_ok 78735 29250 50 171 m (Nat.le_of_not_lt g84) g85 h0
  by_cases g86 : m < 29300 + 50
  · exact chunk_ok 78735 29300 50 171 m (Nat.le_of_not_lt g85) g86 h0
  by_cases g87 : m < 29350 + 50
  · exact chunk_ok 78735 29350 50 171 m (Nat.le_of_not_lt g86) g87 h0
  by_cases g88 : m < 29400 + 50
  · exact chunk_ok 78735 29400 50 171 m (Nat.le_of_not_lt g87) g88 h0
  by_cases g89 : m < 29450 + 50
  · exact chunk_ok 78735 29450 50 171 m (Nat.le_of_not_lt g88) g89 h0
  by_cases g90 : m < 29500 + 50
  · exact chunk_ok 78735 29500 50 171 m (Nat.le_of_not_lt g89) g90 h0
  by_cases g91 : m < 29550 + 50
  · exact chunk_ok 78735 29550 50 172 m (Nat.le_of_not_lt g90) g91 h0
  by_cases g92 : m < 29600 + 50
  · exact chunk_ok 78735 29600 50 172 m (Nat.le_of_not_lt g91) g92 h0
  by_cases g93 : m < 29650 + 50
  · exact chunk_ok 78735 29650 50 172 m (Nat.le_of_not_lt g92) g93 h0
  by_cases g94 : m < 29700 + 50
  · exact chunk_ok 78735 29700 50 172 m (Nat.le_of_not_lt g93) g94 h0
  by_cases g95 : m < 29750 + 50
  · exact chunk_ok 78735 29750 50 172 m (Nat.le_of_not_lt g94) g95 h0
  by_cases g96 : m < 29800 + 50
  · exact chunk_ok 78735 29800 50 172 m (Nat.le_of_not_lt g95) g96 h0
  by_cases g97 : m < 29850 + 50
  · exact chunk_ok 78735 29850 50 172 m (Nat.le_of_not_lt g96) g97 h0
  by_cases g98 : m < 29900 + 50
  · exact chunk_ok 78735 29900 50 173 m (Nat.le_of_not_lt g97) g98 h0
  by_cases g99 : m < 29950 + 50
  · exact chunk_ok 78735 29950 50 173 m (Nat.le_of_not_lt g98) g99 h0
  by_cases g100 : m < 30000 + 50
  · exact chunk_ok 78735 30000 50 173 m (Nat.le_of_not_lt g99) g100 h0
  by_cases g101 : m < 30050 + 50
  · exact chunk_ok 78735 30050 50 173 m (Nat.le_of_not_lt g100) g101 h0
  by_cases g102 : m < 30100 + 50
  · exact chunk_ok 78735 30100 50 173 m (Nat.le_of_not_lt g101) g102 h0
  by_cases g103 : m < 30150 + 50
  · exact chunk_ok 78735 30150 50 173 m (Nat.le_of_not_lt g102) g103 h0
  by_cases g104 : m < 30200 + 50
  · exact chunk_ok 78735 30200 50 173 m (Nat.le_of_not_lt g103) g104 h0
  by_cases g105 : m < 30250 + 50
  · exact chunk_ok 78735 30250 50 174 m (Nat.le_of_not_lt g104) g105 h0
  by_cases g106 : m < 30300 + 50
  · exact chunk_ok 78735 30300 50 174 m (Nat.le_of_not_lt g105) g106 h0
  by_cases g107 : m < 30350 + 50
  · exact chunk_ok 78735 30350 50 174 m (Nat.le_of_not_lt g106) g107 h0
  by_cases g108 : m < 30400 + 50
  · exact chunk_ok 78735 30400 50 174 m (Nat.le_of_not_lt g107) g108 h0
  by_cases g109 : m < 30450 + 50
  · exact chunk_ok 78735 30450 50 174 m (Nat.le_of_not_lt g108) g109 h0
  by_cases g110 : m < 30500 + 50
  · exact chunk_ok 78735 30500 50 174 m (Nat.le_of_not_lt g109) g110 h0
  by_cases g111 : m < 30550 + 50
  · exact chunk_ok 78735 30550 50 174 m (Nat.le_of_not_lt g110) g111 h0
  by_cases g112 : m < 30600 + 50
  · exact chunk_ok 78735 30600 50 175 m (Nat.le_of_not_lt g111) g112 h0
  by_cases g113 : m < 30650 + 50
  · exact chunk_ok 78735 30650 50 175 m (Nat.le_of_not_lt g112) g113 h0
  by_cases g114 : m < 30700 + 50
  · exact chunk_ok 78735 30700 50 175 m (Nat.le_of_not_lt g113) g114 h0
  by_cases g115 : m < 30750 + 50
  · exact chunk_ok 78735 30750 50 175 m (Nat.le_of_not_lt g114) g115 h0
  by_cases g116 : m < 30800 + 50
  · exact chunk_ok 78735 30800 50 175 m (Nat.le_of_not_lt g115) g116 h0
  by_cases g117 : m < 30850 + 50
  · exact chunk_ok 78735 30850 50 175 m (Nat.le_of_not_lt g116) g117 h0
  by_cases g118 : m < 30900 + 50
  · exact chunk_ok 78735 30900 50 175 m (Nat.le_of_not_lt g117) g118 h0
  by_cases g119 : m < 30950 + 50
  · exact chunk_ok 78735 30950 50 176 m (Nat.le_of_not_lt g118) g119 h0
  by_cases g120 : m < 31000 + 50
  · exact chunk_ok 78735 31000 50 176 m (Nat.le_of_not_lt g119) g120 h0
  by_cases g121 : m < 31050 + 50
  · exact chunk_ok 78735 31050 50 176 m (Nat.le_of_not_lt g120) g121 h0
  by_cases g122 : m < 31100 + 50
  · exact chunk_ok 78735 31100 50 176 m (Nat.le_of_not_lt g121) g122 h0
  by_cases g123 : m < 31150 + 50
  · exact chunk_ok 78735 31150 50 176 m (Nat.le_of_not_lt g122) g123 h0
  by_cases g124 : m < 31200 + 50
  · exact chunk_ok 78735 31200 50 176 m (Nat.le_of_not_lt g123) g124 h0
  by_cases g125 : m < 31250 + 50
  · exact chunk_ok 78735 31250 50 176 m (Nat.le_of_not_lt g124) g125 h0
  by_cases g126 : m < 31300 + 50
  · exact chunk_ok 78735 31300 50 177 m (Nat.le_of_not_lt g125) g126 h0
  by_cases g127 : m < 31350 + 50
  · exact chunk_ok 78735 31350 50 177 m (Nat.le_of_not_lt g126) g127 h0
  by_cases g128 : m < 31400 + 50
  · exact chunk_ok 78735 31400 50 177 m (Nat.le_of_not_lt g127) g128 h0
  by_cases g129 : m < 31450 + 50
  · exact chunk_ok 78735 31450 50 177 m (Nat.le_of_not_lt g128) g129 h0
  by_cases g130 : m < 31500 + 50
  · exact chunk_ok 78735 31500 50 177 m (Nat.le_of_not_lt g129) g130 h0
  by_cases g131 : m < 31550 + 50
  · exact chunk_ok 78735 31550 50 177 m (Nat.le_of_not_lt g130) g131 h0
  by_cases g132 : m < 31600 + 50
  · exact chunk_ok 78735 31600 50 177 m (Nat.le_of_not_lt g131) g132 h0
  by_cases g133 : m < 31650 + 50
  · exact chunk_ok 78735 31650 50 178 m (Nat.le_of_not_lt g132) g133 h0
  by_cases g134 : m < 31700 + 50
  · exact chunk_ok 78735 31700 50 178 m (Nat.le_of_not_lt g133) g134 h0
  by_cases g135 : m < 31750 + 50
  · exact chunk_ok 78735 31750 50 178 m (Nat.le_of_not_lt g134) g135 h0
  by_cases g136 : m < 31800 + 50
  · exact chunk_ok 78735 31800 50 178 m (Nat.le_of_not_lt g135) g136 h0
  by_cases g137 : m < 31850 + 50
  · exact chunk_ok 78735 31850 50 178 m (Nat.le_of_not_lt g136) g137 h0
  by_cases g138 : m < 31900 + 50
  · exact chunk_ok 78735 31900 50 178 m (Nat.le_of_not_lt g137) g138 h0
  by_cases g139 : m < 31950 + 50
  · exact chunk_ok 78735 31950 50 178 m (Nat.le_of_not_lt g138) g139 h0
  by_cases g140 : m < 32000 + 50
  · exact chunk_ok 78735 32000 50 179 m (Nat.le_of_not_lt g139) g140 h0
  by_cases g141 : m < 32050 + 50
  · exact chunk_ok 78735 32050 50 179 m (Nat.le_of_not_lt g140) g141 h0
  by_cases g142 : m < 32100 + 50
  · exact chunk_ok 78735 32100 50 179 m (Nat.le_of_not_lt g141) g142 h0
  by_cases g143 : m < 32150 + 50
  · exact chunk_ok 78735 32150 50 179 m (Nat.le_of_not_lt g142) g143 h0
  by_cases g144 : m < 32200 + 50
  · exact chunk_ok 78735 32200 50 179 m (Nat.le_of_not_lt g143) g144 h0
  by_cases g145 : m < 32250 + 50
  · exact chunk_ok 78735 32250 50 179 m (Nat.le_of_not_lt g144) g145 h0
  by_cases g146 : m < 32300 + 50
  · exact chunk_ok 78735 32300 50 179 m (Nat.le_of_not_lt g145) g146 h0
  by_cases g147 : m < 32350 + 50
  · exact chunk_ok 78735 32350 50 179 m (Nat.le_of_not_lt g146) g147 h0
  by_cases g148 : m < 32400 + 50
  · exact chunk_ok 78735 32400 50 180 m (Nat.le_of_not_lt g147) g148 h0
  by_cases g149 : m < 32450 + 50
  · exact chunk_ok 78735 32450 50 180 m (Nat.le_of_not_lt g148) g149 h0
  by_cases g150 : m < 32500 + 50
  · exact chunk_ok 78735 32500 50 180 m (Nat.le_of_not_lt g149) g150 h0
  by_cases g151 : m < 32550 + 50
  · exact chunk_ok 78735 32550 50 180 m (Nat.le_of_not_lt g150) g151 h0
  by_cases g152 : m < 32600 + 50
  · exact chunk_ok 78735 32600 50 180 m (Nat.le_of_not_lt g151) g152 h0
  by_cases g153 : m < 32650 + 50
  · exact chunk_ok 78735 32650 50 180 m (Nat.le_of_not_lt g152) g153 h0
  by_cases g154 : m < 32700 + 50
  · exact chunk_ok 78735 32700 50 180 m (Nat.le_of_not_lt g153) g154 h0
  by_cases g155 : m < 32750 + 50
  · exact chunk_ok 78735 32750 50 181 m (Nat.le_of_not_lt g154) g155 h0
  by_cases g156 : m < 32800 + 50
  · exact chunk_ok 78735 32800 50 181 m (Nat.le_of_not_lt g155) g156 h0
  by_cases g157 : m < 32850 + 50
  · exact chunk_ok 78735 32850 50 181 m (Nat.le_of_not_lt g156) g157 h0
  by_cases g158 : m < 32900 + 50
  · exact chunk_ok 78735 32900 50 181 m (Nat.le_of_not_lt g157) g158 h0
  by_cases g159 : m < 32950 + 50
  · exact chunk_ok 78735 32950 50 181 m (Nat.le_of_not_lt g158) g159 h0
  by_cases g160 : m < 33000 + 50
  · exact chunk_ok 78735 33000 50 181 m (Nat.le_of_not_lt g159) g160 h0
  by_cases g161 : m < 33050 + 50
  · exact chunk_ok 78735 33050 50 181 m (Nat.le_of_not_lt g160) g161 h0
  by_cases g162 : m < 33100 + 50
  · exact chunk_ok 78735 33100 50 182 m (Nat.le_of_not_lt g161) g162 h0
  by_cases g163 : m < 33150 + 50
  · exact chunk_ok 78735 33150 50 182 m (Nat.le_of_not_lt g162) g163 h0
  by_cases g164 : m < 33200 + 50
  · exact chunk_ok 78735 33200 50 182 m (Nat.le_of_not_lt g163) g164 h0
  by_cases g165 : m < 33250 + 50
  · exact chunk_ok 78735 33250 50 182 m (Nat.le_of_not_lt g164) g165 h0
  by_cases g166 : m < 33300 + 50
  · exact chunk_ok 78735 33300 50 182 m (Nat.le_of_not_lt g165) g166 h0
  by_cases g167 : m < 33350 + 50
  · exact chunk_ok 78735 33350 50 182 m (Nat.le_of_not_lt g166) g167 h0
  by_cases g168 : m < 33400 + 50
  · exact chunk_ok 78735 33400 50 182 m (Nat.le_of_not_lt g167) g168 h0
  by_cases g169 : m < 33450 + 50
  · exact chunk_ok 78735 33450 50 183 m (Nat.le_of_not_lt g168) g169 h0
  by_cases g170 : m < 33500 + 50
  · exact chunk_ok 78735 33500 50 183 m (Nat.le_of_not_lt g169) g170 h0
  by_cases g171 : m < 33550 + 50
  · exact chunk_ok 78735 33550 50 183 m (Nat.le_of_not_lt g170) g171 h0
  by_cases g172 : m < 33600 + 50
  · exact chunk_ok 78735 33600 50 183 m (Nat.le_of_not_lt g171) g172 h0
  by_cases g173 : m < 33650 + 50
  · exact chunk_ok 78735 33650 50 183 m (Nat.le_of_not_lt g172) g173 h0
  by_cases g174 : m < 33700 + 50
  · exact chunk_ok 78735 33700 50 183 m (Nat.le_of_not_lt g173) g174 h0
  by_cases g175 : m < 33750 + 50
  · exact chunk_ok 78735 33750 50 183 m (Nat.le_of_not_lt g174) g175 h0
  by_cases g176 : m < 33800 + 50
  · exact chunk_ok 78735 33800 50 183 m (Nat.le_of_not_lt g175) g176 h0
  by_cases g177 : m < 33850 + 50
  · exact chunk_ok 78735 33850 50 184 m (Nat.le_of_not_lt g176) g177 h0
  by_cases g178 : m < 33900 + 50
  · exact chunk_ok 78735 33900 50 184 m (Nat.le_of_not_lt g177) g178 h0
  by_cases g179 : m < 33950 + 50
  · exact chunk_ok 78735 33950 50 184 m (Nat.le_of_not_lt g178) g179 h0
  by_cases g180 : m < 34000 + 50
  · exact chunk_ok 78735 34000 50 184 m (Nat.le_of_not_lt g179) g180 h0
  by_cases g181 : m < 34050 + 50
  · exact chunk_ok 78735 34050 50 184 m (Nat.le_of_not_lt g180) g181 h0
  by_cases g182 : m < 34100 + 50
  · exact chunk_ok 78735 34100 50 184 m (Nat.le_of_not_lt g181) g182 h0
  by_cases g183 : m < 34150 + 50
  · exact chunk_ok 78735 34150 50 184 m (Nat.le_of_not_lt g182) g183 h0
  by_cases g184 : m < 34200 + 50
  · exact chunk_ok 78735 34200 50 185 m (Nat.le_of_not_lt g183) g184 h0
  by_cases g185 : m < 34250 + 50
  · exact chunk_ok 78735 34250 50 185 m (Nat.le_of_not_lt g184) g185 h0
  by_cases g186 : m < 34300 + 50
  · exact chunk_ok 78735 34300 50 185 m (Nat.le_of_not_lt g185) g186 h0
  by_cases g187 : m < 34350 + 50
  · exact chunk_ok 78735 34350 50 185 m (Nat.le_of_not_lt g186) g187 h0
  by_cases g188 : m < 34400 + 50
  · exact chunk_ok 78735 34400 50 185 m (Nat.le_of_not_lt g187) g188 h0
  by_cases g189 : m < 34450 + 50
  · exact chunk_ok 78735 34450 50 185 m (Nat.le_of_not_lt g188) g189 h0
  by_cases g190 : m < 34500 + 50
  · exact chunk_ok 78735 34500 50 185 m (Nat.le_of_not_lt g189) g190 h0
  by_cases g191 : m < 34550 + 50
  · exact chunk_ok 78735 34550 50 186 m (Nat.le_of_not_lt g190) g191 h0
  by_cases g192 : m < 34600 + 50
  · exact chunk_ok 78735 34600 50 186 m (Nat.le_of_not_lt g191) g192 h0
  by_cases g193 : m < 34650 + 50
  · exact chunk_ok 78735 34650 50 186 m (Nat.le_of_not_lt g192) g193 h0
  by_cases g194 : m < 34700 + 50
  · exact chunk_ok 78735 34700 50 186 m (Nat.le_of_not_lt g193) g194 h0
  by_cases g195 : m < 34750 + 50
  · exact chunk_ok 78735 34750 50 186 m (Nat.le_of_not_lt g194) g195 h0
  by_cases g196 : m < 34800 + 50
  · exact chunk_ok 78735 34800 50 186 m (Nat.le_of_not_lt g195) g196 h0
  by_cases g197 : m < 34850 + 50
  · exact chunk_ok 78735 34850 50 186 m (Nat.le_of_not_lt g196) g197 h0
  by_cases g198 : m < 34900 + 50
  · exact chunk_ok 78735 34900 50 186 m (Nat.le_of_not_lt g197) g198 h0
  by_cases g199 : m < 34950 + 50
  · exact chunk_ok 78735 34950 50 187 m (Nat.le_of_not_lt g198) g199 h0
  by_cases g200 : m < 35000 + 50
  · exact chunk_ok 78735 35000 50 187 m (Nat.le_of_not_lt g199) g200 h0
  by_cases g201 : m < 35050 + 50
  · exact chunk_ok 78735 35050 50 187 m (Nat.le_of_not_lt g200) g201 h0
  by_cases g202 : m < 35100 + 50
  · exact chunk_ok 78735 35100 50 187 m (Nat.le_of_not_lt g201) g202 h0
  by_cases g203 : m < 35150 + 50
  · exact chunk_ok 78735 35150 50 187 m (Nat.le_of_not_lt g202) g203 h0
  by_cases g204 : m < 35200 + 50
  · exact chunk_ok 78735 35200 50 187 m (Nat.le_of_not_lt g203) g204 h0
  by_cases g205 : m < 35250 + 50
  · exact chunk_ok 78735 35250 50 187 m (Nat.le_of_not_lt g204) g205 h0
  by_cases g206 : m < 35300 + 50
  · exact chunk_ok 78735 35300 50 188 m (Nat.le_of_not_lt g205) g206 h0
  by_cases g207 : m < 35350 + 50
  · exact chunk_ok 78735 35350 50 188 m (Nat.le_of_not_lt g206) g207 h0
  by_cases g208 : m < 35400 + 50
  · exact chunk_ok 78735 35400 50 188 m (Nat.le_of_not_lt g207) g208 h0
  by_cases g209 : m < 35450 + 50
  · exact chunk_ok 78735 35450 50 188 m (Nat.le_of_not_lt g208) g209 h0
  by_cases g210 : m < 35500 + 50
  · exact chunk_ok 78735 35500 50 188 m (Nat.le_of_not_lt g209) g210 h0
  by_cases g211 : m < 35550 + 50
  · exact chunk_ok 78735 35550 50 188 m (Nat.le_of_not_lt g210) g211 h0
  by_cases g212 : m < 35600 + 50
  · exact chunk_ok 78735 35600 50 188 m (Nat.le_of_not_lt g211) g212 h0
  by_cases g213 : m < 35650 + 50
  · exact chunk_ok 78735 35650 50 188 m (Nat.le_of_not_lt g212) g213 h0
  by_cases g214 : m < 35700 + 50
  · exact chunk_ok 78735 35700 50 189 m (Nat.le_of_not_lt g213) g214 h0
  by_cases g215 : m < 35750 + 50
  · exact chunk_ok 78735 35750 50 189 m (Nat.le_of_not_lt g214) g215 h0
  by_cases g216 : m < 35800 + 50
  · exact chunk_ok 78735 35800 50 189 m (Nat.le_of_not_lt g215) g216 h0
  by_cases g217 : m < 35850 + 50
  · exact chunk_ok 78735 35850 50 189 m (Nat.le_of_not_lt g216) g217 h0
  by_cases g218 : m < 35900 + 50
  · exact chunk_ok 78735 35900 50 189 m (Nat.le_of_not_lt g217) g218 h0
  by_cases g219 : m < 35950 + 50
  · exact chunk_ok 78735 35950 50 189 m (Nat.le_of_not_lt g218) g219 h0
  by_cases g220 : m < 36000 + 50
  · exact chunk_ok 78735 36000 50 189 m (Nat.le_of_not_lt g219) g220 h0
  by_cases g221 : m < 36050 + 50
  · exact chunk_ok 78735 36050 50 189 m (Nat.le_of_not_lt g220) g221 h0
  by_cases g222 : m < 36100 + 50
  · exact chunk_ok 78735 36100 50 190 m (Nat.le_of_not_lt g221) g222 h0
  by_cases g223 : m < 36150 + 50
  · exact chunk_ok 78735 36150 50 190 m (Nat.le_of_not_lt g222) g223 h0
  by_cases g224 : m < 36200 + 50
  · exact chunk_ok 78735 36200 50 190 m (Nat.le_of_not_lt g223) g224 h0
  by_cases g225 : m < 36250 + 50
  · exact chunk_ok 78735 36250 50 190 m (Nat.le_of_not_lt g224) g225 h0
  by_cases g226 : m < 36300 + 50
  · exact chunk_ok 78735 36300 50 190 m (Nat.le_of_not_lt g225) g226 h0
  by_cases g227 : m < 36350 + 50
  · exact chunk_ok 78735 36350 50 190 m (Nat.le_of_not_lt g226) g227 h0
  by_cases g228 : m < 36400 + 50
  · exact chunk_ok 78735 36400 50 190 m (Nat.le_of_not_lt g227) g228 h0
  by_cases g229 : m < 36450 + 50
  · exact chunk_ok 78735 36450 50 191 m (Nat.le_of_not_lt g228) g229 h0
  by_cases g230 : m < 36500 + 50
  · exact chunk_ok 78735 36500 50 191 m (Nat.le_of_not_lt g229) g230 h0
  by_cases g231 : m < 36550 + 50
  · exact chunk_ok 78735 36550 50 191 m (Nat.le_of_not_lt g230) g231 h0
  by_cases g232 : m < 36600 + 50
  · exact chunk_ok 78735 36600 50 191 m (Nat.le_of_not_lt g231) g232 h0
  by_cases g233 : m < 36650 + 50
  · exact chunk_ok 78735 36650 50 191 m (Nat.le_of_not_lt g232) g233 h0
  by_cases g234 : m < 36700 + 50
  · exact chunk_ok 78735 36700 50 191 m (Nat.le_of_not_lt g233) g234 h0
  by_cases g235 : m < 36750 + 50
  · exact chunk_ok 78735 36750 50 191 m (Nat.le_of_not_lt g234) g235 h0
  by_cases g236 : m < 36800 + 50
  · exact chunk_ok 78735 36800 50 191 m (Nat.le_of_not_lt g235) g236 h0
  by_cases g237 : m < 36850 + 50
  · exact chunk_ok 78735 36850 50 192 m (Nat.le_of_not_lt g236) g237 h0
  by_cases g238 : m < 36900 + 50
  · exact chunk_ok 78735 36900 50 192 m (Nat.le_of_not_lt g237) g238 h0
  by_cases g239 : m < 36950 + 50
  · exact chunk_ok 78735 36950 50 192 m (Nat.le_of_not_lt g238) g239 h0
  by_cases g240 : m < 37000 + 50
  · exact chunk_ok 78735 37000 50 192 m (Nat.le_of_not_lt g239) g240 h0
  by_cases g241 : m < 37050 + 50
  · exact chunk_ok 78735 37050 50 192 m (Nat.le_of_not_lt g240) g241 h0
  by_cases g242 : m < 37100 + 50
  · exact chunk_ok 78735 37100 50 192 m (Nat.le_of_not_lt g241) g242 h0
  by_cases g243 : m < 37150 + 50
  · exact chunk_ok 78735 37150 50 192 m (Nat.le_of_not_lt g242) g243 h0
  by_cases g244 : m < 37200 + 50
  · exact chunk_ok 78735 37200 50 193 m (Nat.le_of_not_lt g243) g244 h0
  by_cases g245 : m < 37250 + 50
  · exact chunk_ok 78735 37250 50 193 m (Nat.le_of_not_lt g244) g245 h0
  by_cases g246 : m < 37300 + 50
  · exact chunk_ok 78735 37300 50 193 m (Nat.le_of_not_lt g245) g246 h0
  by_cases g247 : m < 37350 + 50
  · exact chunk_ok 78735 37350 50 193 m (Nat.le_of_not_lt g246) g247 h0
  by_cases g248 : m < 37400 + 50
  · exact chunk_ok 78735 37400 50 193 m (Nat.le_of_not_lt g247) g248 h0
  exact chunk_ok 78735 37450 50 193 m (Nat.le_of_not_lt g248) (lt_of_lt_of_eq hhi (by norm_num)) h0

set_option maxHeartbeats 0 in
/-- `[37500, 50000)`, one kernel-evaluated chunk per branch, checked one after another. -/
theorem part3 (m : ℕ) (h0 : 0 < m) (hlo : 37500 ≤ m) (hhi : m < 50000) :
    digitProductSum m < 78735 := by
  by_cases g0 : m < 37500 + 50
  · exact chunk_ok 78735 37500 50 193 m hlo g0 h0
  by_cases g1 : m < 37550 + 50
  · exact chunk_ok 78735 37550 50 193 m (Nat.le_of_not_lt g0) g1 h0
  by_cases g2 : m < 37600 + 50
  · exact chunk_ok 78735 37600 50 194 m (Nat.le_of_not_lt g1) g2 h0
  by_cases g3 : m < 37650 + 50
  · exact chunk_ok 78735 37650 50 194 m (Nat.le_of_not_lt g2) g3 h0
  by_cases g4 : m < 37700 + 50
  · exact chunk_ok 78735 37700 50 194 m (Nat.le_of_not_lt g3) g4 h0
  by_cases g5 : m < 37750 + 50
  · exact chunk_ok 78735 37750 50 194 m (Nat.le_of_not_lt g4) g5 h0
  by_cases g6 : m < 37800 + 50
  · exact chunk_ok 78735 37800 50 194 m (Nat.le_of_not_lt g5) g6 h0
  by_cases g7 : m < 37850 + 50
  · exact chunk_ok 78735 37850 50 194 m (Nat.le_of_not_lt g6) g7 h0
  by_cases g8 : m < 37900 + 50
  · exact chunk_ok 78735 37900 50 194 m (Nat.le_of_not_lt g7) g8 h0
  by_cases g9 : m < 37950 + 50
  · exact chunk_ok 78735 37950 50 194 m (Nat.le_of_not_lt g8) g9 h0
  by_cases g10 : m < 38000 + 50
  · exact chunk_ok 78735 38000 50 195 m (Nat.le_of_not_lt g9) g10 h0
  by_cases g11 : m < 38050 + 50
  · exact chunk_ok 78735 38050 50 195 m (Nat.le_of_not_lt g10) g11 h0
  by_cases g12 : m < 38100 + 50
  · exact chunk_ok 78735 38100 50 195 m (Nat.le_of_not_lt g11) g12 h0
  by_cases g13 : m < 38150 + 50
  · exact chunk_ok 78735 38150 50 195 m (Nat.le_of_not_lt g12) g13 h0
  by_cases g14 : m < 38200 + 50
  · exact chunk_ok 78735 38200 50 195 m (Nat.le_of_not_lt g13) g14 h0
  by_cases g15 : m < 38250 + 50
  · exact chunk_ok 78735 38250 50 195 m (Nat.le_of_not_lt g14) g15 h0
  by_cases g16 : m < 38300 + 50
  · exact chunk_ok 78735 38300 50 195 m (Nat.le_of_not_lt g15) g16 h0
  by_cases g17 : m < 38350 + 50
  · exact chunk_ok 78735 38350 50 195 m (Nat.le_of_not_lt g16) g17 h0
  by_cases g18 : m < 38400 + 50
  · exact chunk_ok 78735 38400 50 196 m (Nat.le_of_not_lt g17) g18 h0
  by_cases g19 : m < 38450 + 50
  · exact chunk_ok 78735 38450 50 196 m (Nat.le_of_not_lt g18) g19 h0
  by_cases g20 : m < 38500 + 50
  · exact chunk_ok 78735 38500 50 196 m (Nat.le_of_not_lt g19) g20 h0
  by_cases g21 : m < 38550 + 50
  · exact chunk_ok 78735 38550 50 196 m (Nat.le_of_not_lt g20) g21 h0
  by_cases g22 : m < 38600 + 50
  · exact chunk_ok 78735 38600 50 196 m (Nat.le_of_not_lt g21) g22 h0
  by_cases g23 : m < 38650 + 50
  · exact chunk_ok 78735 38650 50 196 m (Nat.le_of_not_lt g22) g23 h0
  by_cases g24 : m < 38700 + 50
  · exact chunk_ok 78735 38700 50 196 m (Nat.le_of_not_lt g23) g24 h0
  by_cases g25 : m < 38750 + 50
  · exact chunk_ok 78735 38750 50 196 m (Nat.le_of_not_lt g24) g25 h0
  by_cases g26 : m < 38800 + 50
  · exact chunk_ok 78735 38800 50 197 m (Nat.le_of_not_lt g25) g26 h0
  by_cases g27 : m < 38850 + 50
  · exact chunk_ok 78735 38850 50 197 m (Nat.le_of_not_lt g26) g27 h0
  by_cases g28 : m < 38900 + 50
  · exact chunk_ok 78735 38900 50 197 m (Nat.le_of_not_lt g27) g28 h0
  by_cases g29 : m < 38950 + 50
  · exact chunk_ok 78735 38950 50 197 m (Nat.le_of_not_lt g28) g29 h0
  by_cases g30 : m < 39000 + 50
  · exact chunk_ok 78735 39000 50 197 m (Nat.le_of_not_lt g29) g30 h0
  by_cases g31 : m < 39050 + 50
  · exact chunk_ok 78735 39050 50 197 m (Nat.le_of_not_lt g30) g31 h0
  by_cases g32 : m < 39100 + 50
  · exact chunk_ok 78735 39100 50 197 m (Nat.le_of_not_lt g31) g32 h0
  by_cases g33 : m < 39150 + 50
  · exact chunk_ok 78735 39150 50 197 m (Nat.le_of_not_lt g32) g33 h0
  by_cases g34 : m < 39200 + 50
  · exact chunk_ok 78735 39200 50 198 m (Nat.le_of_not_lt g33) g34 h0
  by_cases g35 : m < 39250 + 50
  · exact chunk_ok 78735 39250 50 198 m (Nat.le_of_not_lt g34) g35 h0
  by_cases g36 : m < 39300 + 50
  · exact chunk_ok 78735 39300 50 198 m (Nat.le_of_not_lt g35) g36 h0
  by_cases g37 : m < 39350 + 50
  · exact chunk_ok 78735 39350 50 198 m (Nat.le_of_not_lt g36) g37 h0
  by_cases g38 : m < 39400 + 50
  · exact chunk_ok 78735 39400 50 198 m (Nat.le_of_not_lt g37) g38 h0
  by_cases g39 : m < 39450 + 50
  · exact chunk_ok 78735 39450 50 198 m (Nat.le_of_not_lt g38) g39 h0
  by_cases g40 : m < 39500 + 50
  · exact chunk_ok 78735 39500 50 198 m (Nat.le_of_not_lt g39) g40 h0
  by_cases g41 : m < 39550 + 50
  · exact chunk_ok 78735 39550 50 198 m (Nat.le_of_not_lt g40) g41 h0
  by_cases g42 : m < 39600 + 50
  · exact chunk_ok 78735 39600 50 199 m (Nat.le_of_not_lt g41) g42 h0
  by_cases g43 : m < 39650 + 50
  · exact chunk_ok 78735 39650 50 199 m (Nat.le_of_not_lt g42) g43 h0
  by_cases g44 : m < 39700 + 50
  · exact chunk_ok 78735 39700 50 199 m (Nat.le_of_not_lt g43) g44 h0
  by_cases g45 : m < 39750 + 50
  · exact chunk_ok 78735 39750 50 199 m (Nat.le_of_not_lt g44) g45 h0
  by_cases g46 : m < 39800 + 50
  · exact chunk_ok 78735 39800 50 199 m (Nat.le_of_not_lt g45) g46 h0
  by_cases g47 : m < 39850 + 50
  · exact chunk_ok 78735 39850 50 199 m (Nat.le_of_not_lt g46) g47 h0
  by_cases g48 : m < 39900 + 50
  · exact chunk_ok 78735 39900 50 199 m (Nat.le_of_not_lt g47) g48 h0
  by_cases g49 : m < 39950 + 50
  · exact chunk_ok 78735 39950 50 199 m (Nat.le_of_not_lt g48) g49 h0
  by_cases g50 : m < 40000 + 50
  · exact chunk_ok 78735 40000 50 200 m (Nat.le_of_not_lt g49) g50 h0
  by_cases g51 : m < 40050 + 50
  · exact chunk_ok 78735 40050 50 200 m (Nat.le_of_not_lt g50) g51 h0
  by_cases g52 : m < 40100 + 50
  · exact chunk_ok 78735 40100 50 200 m (Nat.le_of_not_lt g51) g52 h0
  by_cases g53 : m < 40150 + 50
  · exact chunk_ok 78735 40150 50 200 m (Nat.le_of_not_lt g52) g53 h0
  by_cases g54 : m < 40200 + 50
  · exact chunk_ok 78735 40200 50 200 m (Nat.le_of_not_lt g53) g54 h0
  by_cases g55 : m < 40250 + 50
  · exact chunk_ok 78735 40250 50 200 m (Nat.le_of_not_lt g54) g55 h0
  by_cases g56 : m < 40300 + 50
  · exact chunk_ok 78735 40300 50 200 m (Nat.le_of_not_lt g55) g56 h0
  by_cases g57 : m < 40350 + 50
  · exact chunk_ok 78735 40350 50 200 m (Nat.le_of_not_lt g56) g57 h0
  by_cases g58 : m < 40400 + 50
  · exact chunk_ok 78735 40400 50 201 m (Nat.le_of_not_lt g57) g58 h0
  by_cases g59 : m < 40450 + 50
  · exact chunk_ok 78735 40450 50 201 m (Nat.le_of_not_lt g58) g59 h0
  by_cases g60 : m < 40500 + 50
  · exact chunk_ok 78735 40500 50 201 m (Nat.le_of_not_lt g59) g60 h0
  by_cases g61 : m < 40550 + 50
  · exact chunk_ok 78735 40550 50 201 m (Nat.le_of_not_lt g60) g61 h0
  by_cases g62 : m < 40600 + 50
  · exact chunk_ok 78735 40600 50 201 m (Nat.le_of_not_lt g61) g62 h0
  by_cases g63 : m < 40650 + 50
  · exact chunk_ok 78735 40650 50 201 m (Nat.le_of_not_lt g62) g63 h0
  by_cases g64 : m < 40700 + 50
  · exact chunk_ok 78735 40700 50 201 m (Nat.le_of_not_lt g63) g64 h0
  by_cases g65 : m < 40750 + 50
  · exact chunk_ok 78735 40750 50 201 m (Nat.le_of_not_lt g64) g65 h0
  by_cases g66 : m < 40800 + 50
  · exact chunk_ok 78735 40800 50 202 m (Nat.le_of_not_lt g65) g66 h0
  by_cases g67 : m < 40850 + 50
  · exact chunk_ok 78735 40850 50 202 m (Nat.le_of_not_lt g66) g67 h0
  by_cases g68 : m < 40900 + 50
  · exact chunk_ok 78735 40900 50 202 m (Nat.le_of_not_lt g67) g68 h0
  by_cases g69 : m < 40950 + 50
  · exact chunk_ok 78735 40950 50 202 m (Nat.le_of_not_lt g68) g69 h0
  by_cases g70 : m < 41000 + 50
  · exact chunk_ok 78735 41000 50 202 m (Nat.le_of_not_lt g69) g70 h0
  by_cases g71 : m < 41050 + 50
  · exact chunk_ok 78735 41050 50 202 m (Nat.le_of_not_lt g70) g71 h0
  by_cases g72 : m < 41100 + 50
  · exact chunk_ok 78735 41100 50 202 m (Nat.le_of_not_lt g71) g72 h0
  by_cases g73 : m < 41150 + 50
  · exact chunk_ok 78735 41150 50 202 m (Nat.le_of_not_lt g72) g73 h0
  by_cases g74 : m < 41200 + 50
  · exact chunk_ok 78735 41200 50 203 m (Nat.le_of_not_lt g73) g74 h0
  by_cases g75 : m < 41250 + 50
  · exact chunk_ok 78735 41250 50 203 m (Nat.le_of_not_lt g74) g75 h0
  by_cases g76 : m < 41300 + 50
  · exact chunk_ok 78735 41300 50 203 m (Nat.le_of_not_lt g75) g76 h0
  by_cases g77 : m < 41350 + 50
  · exact chunk_ok 78735 41350 50 203 m (Nat.le_of_not_lt g76) g77 h0
  by_cases g78 : m < 41400 + 50
  · exact chunk_ok 78735 41400 50 203 m (Nat.le_of_not_lt g77) g78 h0
  by_cases g79 : m < 41450 + 50
  · exact chunk_ok 78735 41450 50 203 m (Nat.le_of_not_lt g78) g79 h0
  by_cases g80 : m < 41500 + 50
  · exact chunk_ok 78735 41500 50 203 m (Nat.le_of_not_lt g79) g80 h0
  by_cases g81 : m < 41550 + 50
  · exact chunk_ok 78735 41550 50 203 m (Nat.le_of_not_lt g80) g81 h0
  by_cases g82 : m < 41600 + 50
  · exact chunk_ok 78735 41600 50 204 m (Nat.le_of_not_lt g81) g82 h0
  by_cases g83 : m < 41650 + 50
  · exact chunk_ok 78735 41650 50 204 m (Nat.le_of_not_lt g82) g83 h0
  by_cases g84 : m < 41700 + 50
  · exact chunk_ok 78735 41700 50 204 m (Nat.le_of_not_lt g83) g84 h0
  by_cases g85 : m < 41750 + 50
  · exact chunk_ok 78735 41750 50 204 m (Nat.le_of_not_lt g84) g85 h0
  by_cases g86 : m < 41800 + 50
  · exact chunk_ok 78735 41800 50 204 m (Nat.le_of_not_lt g85) g86 h0
  by_cases g87 : m < 41850 + 50
  · exact chunk_ok 78735 41850 50 204 m (Nat.le_of_not_lt g86) g87 h0
  by_cases g88 : m < 41900 + 50
  · exact chunk_ok 78735 41900 50 204 m (Nat.le_of_not_lt g87) g88 h0
  by_cases g89 : m < 41950 + 50
  · exact chunk_ok 78735 41950 50 204 m (Nat.le_of_not_lt g88) g89 h0
  by_cases g90 : m < 42000 + 50
  · exact chunk_ok 78735 42000 50 205 m (Nat.le_of_not_lt g89) g90 h0
  by_cases g91 : m < 42050 + 50
  · exact chunk_ok 78735 42050 50 205 m (Nat.le_of_not_lt g90) g91 h0
  by_cases g92 : m < 42100 + 50
  · exact chunk_ok 78735 42100 50 205 m (Nat.le_of_not_lt g91) g92 h0
  by_cases g93 : m < 42150 + 50
  · exact chunk_ok 78735 42150 50 205 m (Nat.le_of_not_lt g92) g93 h0
  by_cases g94 : m < 42200 + 50
  · exact chunk_ok 78735 42200 50 205 m (Nat.le_of_not_lt g93) g94 h0
  by_cases g95 : m < 42250 + 50
  · exact chunk_ok 78735 42250 50 205 m (Nat.le_of_not_lt g94) g95 h0
  by_cases g96 : m < 42300 + 50
  · exact chunk_ok 78735 42300 50 205 m (Nat.le_of_not_lt g95) g96 h0
  by_cases g97 : m < 42350 + 50
  · exact chunk_ok 78735 42350 50 205 m (Nat.le_of_not_lt g96) g97 h0
  by_cases g98 : m < 42400 + 50
  · exact chunk_ok 78735 42400 50 206 m (Nat.le_of_not_lt g97) g98 h0
  by_cases g99 : m < 42450 + 50
  · exact chunk_ok 78735 42450 50 206 m (Nat.le_of_not_lt g98) g99 h0
  by_cases g100 : m < 42500 + 50
  · exact chunk_ok 78735 42500 50 206 m (Nat.le_of_not_lt g99) g100 h0
  by_cases g101 : m < 42550 + 50
  · exact chunk_ok 78735 42550 50 206 m (Nat.le_of_not_lt g100) g101 h0
  by_cases g102 : m < 42600 + 50
  · exact chunk_ok 78735 42600 50 206 m (Nat.le_of_not_lt g101) g102 h0
  by_cases g103 : m < 42650 + 50
  · exact chunk_ok 78735 42650 50 206 m (Nat.le_of_not_lt g102) g103 h0
  by_cases g104 : m < 42700 + 50
  · exact chunk_ok 78735 42700 50 206 m (Nat.le_of_not_lt g103) g104 h0
  by_cases g105 : m < 42750 + 50
  · exact chunk_ok 78735 42750 50 206 m (Nat.le_of_not_lt g104) g105 h0
  by_cases g106 : m < 42800 + 50
  · exact chunk_ok 78735 42800 50 207 m (Nat.le_of_not_lt g105) g106 h0
  by_cases g107 : m < 42850 + 50
  · exact chunk_ok 78735 42850 50 207 m (Nat.le_of_not_lt g106) g107 h0
  by_cases g108 : m < 42900 + 50
  · exact chunk_ok 78735 42900 50 207 m (Nat.le_of_not_lt g107) g108 h0
  by_cases g109 : m < 42950 + 50
  · exact chunk_ok 78735 42950 50 207 m (Nat.le_of_not_lt g108) g109 h0
  by_cases g110 : m < 43000 + 50
  · exact chunk_ok 78735 43000 50 207 m (Nat.le_of_not_lt g109) g110 h0
  by_cases g111 : m < 43050 + 50
  · exact chunk_ok 78735 43050 50 207 m (Nat.le_of_not_lt g110) g111 h0
  by_cases g112 : m < 43100 + 50
  · exact chunk_ok 78735 43100 50 207 m (Nat.le_of_not_lt g111) g112 h0
  by_cases g113 : m < 43150 + 50
  · exact chunk_ok 78735 43150 50 207 m (Nat.le_of_not_lt g112) g113 h0
  by_cases g114 : m < 43200 + 50
  · exact chunk_ok 78735 43200 50 207 m (Nat.le_of_not_lt g113) g114 h0
  by_cases g115 : m < 43250 + 50
  · exact chunk_ok 78735 43250 50 208 m (Nat.le_of_not_lt g114) g115 h0
  by_cases g116 : m < 43300 + 50
  · exact chunk_ok 78735 43300 50 208 m (Nat.le_of_not_lt g115) g116 h0
  by_cases g117 : m < 43350 + 50
  · exact chunk_ok 78735 43350 50 208 m (Nat.le_of_not_lt g116) g117 h0
  by_cases g118 : m < 43400 + 50
  · exact chunk_ok 78735 43400 50 208 m (Nat.le_of_not_lt g117) g118 h0
  by_cases g119 : m < 43450 + 50
  · exact chunk_ok 78735 43450 50 208 m (Nat.le_of_not_lt g118) g119 h0
  by_cases g120 : m < 43500 + 50
  · exact chunk_ok 78735 43500 50 208 m (Nat.le_of_not_lt g119) g120 h0
  by_cases g121 : m < 43550 + 50
  · exact chunk_ok 78735 43550 50 208 m (Nat.le_of_not_lt g120) g121 h0
  by_cases g122 : m < 43600 + 50
  · exact chunk_ok 78735 43600 50 208 m (Nat.le_of_not_lt g121) g122 h0
  by_cases g123 : m < 43650 + 50
  · exact chunk_ok 78735 43650 50 209 m (Nat.le_of_not_lt g122) g123 h0
  by_cases g124 : m < 43700 + 50
  · exact chunk_ok 78735 43700 50 209 m (Nat.le_of_not_lt g123) g124 h0
  by_cases g125 : m < 43750 + 50
  · exact chunk_ok 78735 43750 50 209 m (Nat.le_of_not_lt g124) g125 h0
  by_cases g126 : m < 43800 + 50
  · exact chunk_ok 78735 43800 50 209 m (Nat.le_of_not_lt g125) g126 h0
  by_cases g127 : m < 43850 + 50
  · exact chunk_ok 78735 43850 50 209 m (Nat.le_of_not_lt g126) g127 h0
  by_cases g128 : m < 43900 + 50
  · exact chunk_ok 78735 43900 50 209 m (Nat.le_of_not_lt g127) g128 h0
  by_cases g129 : m < 43950 + 50
  · exact chunk_ok 78735 43950 50 209 m (Nat.le_of_not_lt g128) g129 h0
  by_cases g130 : m < 44000 + 50
  · exact chunk_ok 78735 44000 50 209 m (Nat.le_of_not_lt g129) g130 h0
  by_cases g131 : m < 44050 + 50
  · exact chunk_ok 78735 44050 50 209 m (Nat.le_of_not_lt g130) g131 h0
  by_cases g132 : m < 44100 + 50
  · exact chunk_ok 78735 44100 50 210 m (Nat.le_of_not_lt g131) g132 h0
  by_cases g133 : m < 44150 + 50
  · exact chunk_ok 78735 44150 50 210 m (Nat.le_of_not_lt g132) g133 h0
  by_cases g134 : m < 44200 + 50
  · exact chunk_ok 78735 44200 50 210 m (Nat.le_of_not_lt g133) g134 h0
  by_cases g135 : m < 44250 + 50
  · exact chunk_ok 78735 44250 50 210 m (Nat.le_of_not_lt g134) g135 h0
  by_cases g136 : m < 44300 + 50
  · exact chunk_ok 78735 44300 50 210 m (Nat.le_of_not_lt g135) g136 h0
  by_cases g137 : m < 44350 + 50
  · exact chunk_ok 78735 44350 50 210 m (Nat.le_of_not_lt g136) g137 h0
  by_cases g138 : m < 44400 + 50
  · exact chunk_ok 78735 44400 50 210 m (Nat.le_of_not_lt g137) g138 h0
  by_cases g139 : m < 44450 + 50
  · exact chunk_ok 78735 44450 50 210 m (Nat.le_of_not_lt g138) g139 h0
  by_cases g140 : m < 44500 + 50
  · exact chunk_ok 78735 44500 50 211 m (Nat.le_of_not_lt g139) g140 h0
  by_cases g141 : m < 44550 + 50
  · exact chunk_ok 78735 44550 50 211 m (Nat.le_of_not_lt g140) g141 h0
  by_cases g142 : m < 44600 + 50
  · exact chunk_ok 78735 44600 50 211 m (Nat.le_of_not_lt g141) g142 h0
  by_cases g143 : m < 44650 + 50
  · exact chunk_ok 78735 44650 50 211 m (Nat.le_of_not_lt g142) g143 h0
  by_cases g144 : m < 44700 + 50
  · exact chunk_ok 78735 44700 50 211 m (Nat.le_of_not_lt g143) g144 h0
  by_cases g145 : m < 44750 + 50
  · exact chunk_ok 78735 44750 50 211 m (Nat.le_of_not_lt g144) g145 h0
  by_cases g146 : m < 44800 + 50
  · exact chunk_ok 78735 44800 50 211 m (Nat.le_of_not_lt g145) g146 h0
  by_cases g147 : m < 44850 + 50
  · exact chunk_ok 78735 44850 50 211 m (Nat.le_of_not_lt g146) g147 h0
  by_cases g148 : m < 44900 + 50
  · exact chunk_ok 78735 44900 50 212 m (Nat.le_of_not_lt g147) g148 h0
  by_cases g149 : m < 44950 + 50
  · exact chunk_ok 78735 44950 50 212 m (Nat.le_of_not_lt g148) g149 h0
  by_cases g150 : m < 45000 + 50
  · exact chunk_ok 78735 45000 50 212 m (Nat.le_of_not_lt g149) g150 h0
  by_cases g151 : m < 45050 + 50
  · exact chunk_ok 78735 45050 50 212 m (Nat.le_of_not_lt g150) g151 h0
  by_cases g152 : m < 45100 + 50
  · exact chunk_ok 78735 45100 50 212 m (Nat.le_of_not_lt g151) g152 h0
  by_cases g153 : m < 45150 + 50
  · exact chunk_ok 78735 45150 50 212 m (Nat.le_of_not_lt g152) g153 h0
  by_cases g154 : m < 45200 + 50
  · exact chunk_ok 78735 45200 50 212 m (Nat.le_of_not_lt g153) g154 h0
  by_cases g155 : m < 45250 + 50
  · exact chunk_ok 78735 45250 50 212 m (Nat.le_of_not_lt g154) g155 h0
  by_cases g156 : m < 45300 + 50
  · exact chunk_ok 78735 45300 50 212 m (Nat.le_of_not_lt g155) g156 h0
  by_cases g157 : m < 45350 + 50
  · exact chunk_ok 78735 45350 50 213 m (Nat.le_of_not_lt g156) g157 h0
  by_cases g158 : m < 45400 + 50
  · exact chunk_ok 78735 45400 50 213 m (Nat.le_of_not_lt g157) g158 h0
  by_cases g159 : m < 45450 + 50
  · exact chunk_ok 78735 45450 50 213 m (Nat.le_of_not_lt g158) g159 h0
  by_cases g160 : m < 45500 + 50
  · exact chunk_ok 78735 45500 50 213 m (Nat.le_of_not_lt g159) g160 h0
  by_cases g161 : m < 45550 + 50
  · exact chunk_ok 78735 45550 50 213 m (Nat.le_of_not_lt g160) g161 h0
  by_cases g162 : m < 45600 + 50
  · exact chunk_ok 78735 45600 50 213 m (Nat.le_of_not_lt g161) g162 h0
  by_cases g163 : m < 45650 + 50
  · exact chunk_ok 78735 45650 50 213 m (Nat.le_of_not_lt g162) g163 h0
  by_cases g164 : m < 45700 + 50
  · exact chunk_ok 78735 45700 50 213 m (Nat.le_of_not_lt g163) g164 h0
  by_cases g165 : m < 45750 + 50
  · exact chunk_ok 78735 45750 50 214 m (Nat.le_of_not_lt g164) g165 h0
  by_cases g166 : m < 45800 + 50
  · exact chunk_ok 78735 45800 50 214 m (Nat.le_of_not_lt g165) g166 h0
  by_cases g167 : m < 45850 + 50
  · exact chunk_ok 78735 45850 50 214 m (Nat.le_of_not_lt g166) g167 h0
  by_cases g168 : m < 45900 + 50
  · exact chunk_ok 78735 45900 50 214 m (Nat.le_of_not_lt g167) g168 h0
  by_cases g169 : m < 45950 + 50
  · exact chunk_ok 78735 45950 50 214 m (Nat.le_of_not_lt g168) g169 h0
  by_cases g170 : m < 46000 + 50
  · exact chunk_ok 78735 46000 50 214 m (Nat.le_of_not_lt g169) g170 h0
  by_cases g171 : m < 46050 + 50
  · exact chunk_ok 78735 46050 50 214 m (Nat.le_of_not_lt g170) g171 h0
  by_cases g172 : m < 46100 + 50
  · exact chunk_ok 78735 46100 50 214 m (Nat.le_of_not_lt g171) g172 h0
  by_cases g173 : m < 46150 + 50
  · exact chunk_ok 78735 46150 50 214 m (Nat.le_of_not_lt g172) g173 h0
  by_cases g174 : m < 46200 + 50
  · exact chunk_ok 78735 46200 50 215 m (Nat.le_of_not_lt g173) g174 h0
  by_cases g175 : m < 46250 + 50
  · exact chunk_ok 78735 46250 50 215 m (Nat.le_of_not_lt g174) g175 h0
  by_cases g176 : m < 46300 + 50
  · exact chunk_ok 78735 46300 50 215 m (Nat.le_of_not_lt g175) g176 h0
  by_cases g177 : m < 46350 + 50
  · exact chunk_ok 78735 46350 50 215 m (Nat.le_of_not_lt g176) g177 h0
  by_cases g178 : m < 46400 + 50
  · exact chunk_ok 78735 46400 50 215 m (Nat.le_of_not_lt g177) g178 h0
  by_cases g179 : m < 46450 + 50
  · exact chunk_ok 78735 46450 50 215 m (Nat.le_of_not_lt g178) g179 h0
  by_cases g180 : m < 46500 + 50
  · exact chunk_ok 78735 46500 50 215 m (Nat.le_of_not_lt g179) g180 h0
  by_cases g181 : m < 46550 + 50
  · exact chunk_ok 78735 46550 50 215 m (Nat.le_of_not_lt g180) g181 h0
  by_cases g182 : m < 46600 + 50
  · exact chunk_ok 78735 46600 50 215 m (Nat.le_of_not_lt g181) g182 h0
  by_cases g183 : m < 46650 + 50
  · exact chunk_ok 78735 46650 50 216 m (Nat.le_of_not_lt g182) g183 h0
  by_cases g184 : m < 46700 + 50
  · exact chunk_ok 78735 46700 50 216 m (Nat.le_of_not_lt g183) g184 h0
  by_cases g185 : m < 46750 + 50
  · exact chunk_ok 78735 46750 50 216 m (Nat.le_of_not_lt g184) g185 h0
  by_cases g186 : m < 46800 + 50
  · exact chunk_ok 78735 46800 50 216 m (Nat.le_of_not_lt g185) g186 h0
  by_cases g187 : m < 46850 + 50
  · exact chunk_ok 78735 46850 50 216 m (Nat.le_of_not_lt g186) g187 h0
  by_cases g188 : m < 46900 + 50
  · exact chunk_ok 78735 46900 50 216 m (Nat.le_of_not_lt g187) g188 h0
  by_cases g189 : m < 46950 + 50
  · exact chunk_ok 78735 46950 50 216 m (Nat.le_of_not_lt g188) g189 h0
  by_cases g190 : m < 47000 + 50
  · exact chunk_ok 78735 47000 50 216 m (Nat.le_of_not_lt g189) g190 h0
  by_cases g191 : m < 47050 + 50
  · exact chunk_ok 78735 47050 50 217 m (Nat.le_of_not_lt g190) g191 h0
  by_cases g192 : m < 47100 + 50
  · exact chunk_ok 78735 47100 50 217 m (Nat.le_of_not_lt g191) g192 h0
  by_cases g193 : m < 47150 + 50
  · exact chunk_ok 78735 47150 50 217 m (Nat.le_of_not_lt g192) g193 h0
  by_cases g194 : m < 47200 + 50
  · exact chunk_ok 78735 47200 50 217 m (Nat.le_of_not_lt g193) g194 h0
  by_cases g195 : m < 47250 + 50
  · exact chunk_ok 78735 47250 50 217 m (Nat.le_of_not_lt g194) g195 h0
  by_cases g196 : m < 47300 + 50
  · exact chunk_ok 78735 47300 50 217 m (Nat.le_of_not_lt g195) g196 h0
  by_cases g197 : m < 47350 + 50
  · exact chunk_ok 78735 47350 50 217 m (Nat.le_of_not_lt g196) g197 h0
  by_cases g198 : m < 47400 + 50
  · exact chunk_ok 78735 47400 50 217 m (Nat.le_of_not_lt g197) g198 h0
  by_cases g199 : m < 47450 + 50
  · exact chunk_ok 78735 47450 50 217 m (Nat.le_of_not_lt g198) g199 h0
  by_cases g200 : m < 47500 + 50
  · exact chunk_ok 78735 47500 50 218 m (Nat.le_of_not_lt g199) g200 h0
  by_cases g201 : m < 47550 + 50
  · exact chunk_ok 78735 47550 50 218 m (Nat.le_of_not_lt g200) g201 h0
  by_cases g202 : m < 47600 + 50
  · exact chunk_ok 78735 47600 50 218 m (Nat.le_of_not_lt g201) g202 h0
  by_cases g203 : m < 47650 + 50
  · exact chunk_ok 78735 47650 50 218 m (Nat.le_of_not_lt g202) g203 h0
  by_cases g204 : m < 47700 + 50
  · exact chunk_ok 78735 47700 50 218 m (Nat.le_of_not_lt g203) g204 h0
  by_cases g205 : m < 47750 + 50
  · exact chunk_ok 78735 47750 50 218 m (Nat.le_of_not_lt g204) g205 h0
  by_cases g206 : m < 47800 + 50
  · exact chunk_ok 78735 47800 50 218 m (Nat.le_of_not_lt g205) g206 h0
  by_cases g207 : m < 47850 + 50
  · exact chunk_ok 78735 47850 50 218 m (Nat.le_of_not_lt g206) g207 h0
  by_cases g208 : m < 47900 + 50
  · exact chunk_ok 78735 47900 50 218 m (Nat.le_of_not_lt g207) g208 h0
  by_cases g209 : m < 47950 + 50
  · exact chunk_ok 78735 47950 50 219 m (Nat.le_of_not_lt g208) g209 h0
  by_cases g210 : m < 48000 + 50
  · exact chunk_ok 78735 48000 50 219 m (Nat.le_of_not_lt g209) g210 h0
  by_cases g211 : m < 48050 + 50
  · exact chunk_ok 78735 48050 50 219 m (Nat.le_of_not_lt g210) g211 h0
  by_cases g212 : m < 48100 + 50
  · exact chunk_ok 78735 48100 50 219 m (Nat.le_of_not_lt g211) g212 h0
  by_cases g213 : m < 48150 + 50
  · exact chunk_ok 78735 48150 50 219 m (Nat.le_of_not_lt g212) g213 h0
  by_cases g214 : m < 48200 + 50
  · exact chunk_ok 78735 48200 50 219 m (Nat.le_of_not_lt g213) g214 h0
  by_cases g215 : m < 48250 + 50
  · exact chunk_ok 78735 48250 50 219 m (Nat.le_of_not_lt g214) g215 h0
  by_cases g216 : m < 48300 + 50
  · exact chunk_ok 78735 48300 50 219 m (Nat.le_of_not_lt g215) g216 h0
  by_cases g217 : m < 48350 + 50
  · exact chunk_ok 78735 48350 50 219 m (Nat.le_of_not_lt g216) g217 h0
  by_cases g218 : m < 48400 + 50
  · exact chunk_ok 78735 48400 50 220 m (Nat.le_of_not_lt g217) g218 h0
  by_cases g219 : m < 48450 + 50
  · exact chunk_ok 78735 48450 50 220 m (Nat.le_of_not_lt g218) g219 h0
  by_cases g220 : m < 48500 + 50
  · exact chunk_ok 78735 48500 50 220 m (Nat.le_of_not_lt g219) g220 h0
  by_cases g221 : m < 48550 + 50
  · exact chunk_ok 78735 48550 50 220 m (Nat.le_of_not_lt g220) g221 h0
  by_cases g222 : m < 48600 + 50
  · exact chunk_ok 78735 48600 50 220 m (Nat.le_of_not_lt g221) g222 h0
  by_cases g223 : m < 48650 + 50
  · exact chunk_ok 78735 48650 50 220 m (Nat.le_of_not_lt g222) g223 h0
  by_cases g224 : m < 48700 + 50
  · exact chunk_ok 78735 48700 50 220 m (Nat.le_of_not_lt g223) g224 h0
  by_cases g225 : m < 48750 + 50
  · exact chunk_ok 78735 48750 50 220 m (Nat.le_of_not_lt g224) g225 h0
  by_cases g226 : m < 48800 + 50
  · exact chunk_ok 78735 48800 50 221 m (Nat.le_of_not_lt g225) g226 h0
  by_cases g227 : m < 48850 + 50
  · exact chunk_ok 78735 48850 50 221 m (Nat.le_of_not_lt g226) g227 h0
  by_cases g228 : m < 48900 + 50
  · exact chunk_ok 78735 48900 50 221 m (Nat.le_of_not_lt g227) g228 h0
  by_cases g229 : m < 48950 + 50
  · exact chunk_ok 78735 48950 50 221 m (Nat.le_of_not_lt g228) g229 h0
  by_cases g230 : m < 49000 + 50
  · exact chunk_ok 78735 49000 50 221 m (Nat.le_of_not_lt g229) g230 h0
  by_cases g231 : m < 49050 + 50
  · exact chunk_ok 78735 49050 50 221 m (Nat.le_of_not_lt g230) g231 h0
  by_cases g232 : m < 49100 + 50
  · exact chunk_ok 78735 49100 50 221 m (Nat.le_of_not_lt g231) g232 h0
  by_cases g233 : m < 49150 + 50
  · exact chunk_ok 78735 49150 50 221 m (Nat.le_of_not_lt g232) g233 h0
  by_cases g234 : m < 49200 + 50
  · exact chunk_ok 78735 49200 50 221 m (Nat.le_of_not_lt g233) g234 h0
  by_cases g235 : m < 49250 + 50
  · exact chunk_ok 78735 49250 50 222 m (Nat.le_of_not_lt g234) g235 h0
  by_cases g236 : m < 49300 + 50
  · exact chunk_ok 78735 49300 50 222 m (Nat.le_of_not_lt g235) g236 h0
  by_cases g237 : m < 49350 + 50
  · exact chunk_ok 78735 49350 50 222 m (Nat.le_of_not_lt g236) g237 h0
  by_cases g238 : m < 49400 + 50
  · exact chunk_ok 78735 49400 50 222 m (Nat.le_of_not_lt g237) g238 h0
  by_cases g239 : m < 49450 + 50
  · exact chunk_ok 78735 49450 50 222 m (Nat.le_of_not_lt g238) g239 h0
  by_cases g240 : m < 49500 + 50
  · exact chunk_ok 78735 49500 50 222 m (Nat.le_of_not_lt g239) g240 h0
  by_cases g241 : m < 49550 + 50
  · exact chunk_ok 78735 49550 50 222 m (Nat.le_of_not_lt g240) g241 h0
  by_cases g242 : m < 49600 + 50
  · exact chunk_ok 78735 49600 50 222 m (Nat.le_of_not_lt g241) g242 h0
  by_cases g243 : m < 49650 + 50
  · exact chunk_ok 78735 49650 50 222 m (Nat.le_of_not_lt g242) g243 h0
  by_cases g244 : m < 49700 + 50
  · exact chunk_ok 78735 49700 50 223 m (Nat.le_of_not_lt g243) g244 h0
  by_cases g245 : m < 49750 + 50
  · exact chunk_ok 78735 49750 50 223 m (Nat.le_of_not_lt g244) g245 h0
  by_cases g246 : m < 49800 + 50
  · exact chunk_ok 78735 49800 50 223 m (Nat.le_of_not_lt g245) g246 h0
  by_cases g247 : m < 49850 + 50
  · exact chunk_ok 78735 49850 50 223 m (Nat.le_of_not_lt g246) g247 h0
  by_cases g248 : m < 49900 + 50
  · exact chunk_ok 78735 49900 50 223 m (Nat.le_of_not_lt g247) g248 h0
  exact chunk_ok 78735 49950 50 223 m (Nat.le_of_not_lt g248) (lt_of_lt_of_eq hhi (by norm_num)) h0

set_option maxHeartbeats 0 in
/-- `[50000, 62500)`, one kernel-evaluated chunk per branch, checked one after another. -/
theorem part4 (m : ℕ) (h0 : 0 < m) (hlo : 50000 ≤ m) (hhi : m < 62500) :
    digitProductSum m < 78735 := by
  by_cases g0 : m < 50000 + 50
  · exact chunk_ok 78735 50000 50 223 m hlo g0 h0
  by_cases g1 : m < 50050 + 50
  · exact chunk_ok 78735 50050 50 223 m (Nat.le_of_not_lt g0) g1 h0
  by_cases g2 : m < 50100 + 50
  · exact chunk_ok 78735 50100 50 223 m (Nat.le_of_not_lt g1) g2 h0
  by_cases g3 : m < 50150 + 50
  · exact chunk_ok 78735 50150 50 224 m (Nat.le_of_not_lt g2) g3 h0
  by_cases g4 : m < 50200 + 50
  · exact chunk_ok 78735 50200 50 224 m (Nat.le_of_not_lt g3) g4 h0
  by_cases g5 : m < 50250 + 50
  · exact chunk_ok 78735 50250 50 224 m (Nat.le_of_not_lt g4) g5 h0
  by_cases g6 : m < 50300 + 50
  · exact chunk_ok 78735 50300 50 224 m (Nat.le_of_not_lt g5) g6 h0
  by_cases g7 : m < 50350 + 50
  · exact chunk_ok 78735 50350 50 224 m (Nat.le_of_not_lt g6) g7 h0
  by_cases g8 : m < 50400 + 50
  · exact chunk_ok 78735 50400 50 224 m (Nat.le_of_not_lt g7) g8 h0
  by_cases g9 : m < 50450 + 50
  · exact chunk_ok 78735 50450 50 224 m (Nat.le_of_not_lt g8) g9 h0
  by_cases g10 : m < 50500 + 50
  · exact chunk_ok 78735 50500 50 224 m (Nat.le_of_not_lt g9) g10 h0
  by_cases g11 : m < 50550 + 50
  · exact chunk_ok 78735 50550 50 224 m (Nat.le_of_not_lt g10) g11 h0
  by_cases g12 : m < 50600 + 50
  · exact chunk_ok 78735 50600 50 225 m (Nat.le_of_not_lt g11) g12 h0
  by_cases g13 : m < 50650 + 50
  · exact chunk_ok 78735 50650 50 225 m (Nat.le_of_not_lt g12) g13 h0
  by_cases g14 : m < 50700 + 50
  · exact chunk_ok 78735 50700 50 225 m (Nat.le_of_not_lt g13) g14 h0
  by_cases g15 : m < 50750 + 50
  · exact chunk_ok 78735 50750 50 225 m (Nat.le_of_not_lt g14) g15 h0
  by_cases g16 : m < 50800 + 50
  · exact chunk_ok 78735 50800 50 225 m (Nat.le_of_not_lt g15) g16 h0
  by_cases g17 : m < 50850 + 50
  · exact chunk_ok 78735 50850 50 225 m (Nat.le_of_not_lt g16) g17 h0
  by_cases g18 : m < 50900 + 50
  · exact chunk_ok 78735 50900 50 225 m (Nat.le_of_not_lt g17) g18 h0
  by_cases g19 : m < 50950 + 50
  · exact chunk_ok 78735 50950 50 225 m (Nat.le_of_not_lt g18) g19 h0
  by_cases g20 : m < 51000 + 50
  · exact chunk_ok 78735 51000 50 225 m (Nat.le_of_not_lt g19) g20 h0
  by_cases g21 : m < 51050 + 50
  · exact chunk_ok 78735 51050 50 226 m (Nat.le_of_not_lt g20) g21 h0
  by_cases g22 : m < 51100 + 50
  · exact chunk_ok 78735 51100 50 226 m (Nat.le_of_not_lt g21) g22 h0
  by_cases g23 : m < 51150 + 50
  · exact chunk_ok 78735 51150 50 226 m (Nat.le_of_not_lt g22) g23 h0
  by_cases g24 : m < 51200 + 50
  · exact chunk_ok 78735 51200 50 226 m (Nat.le_of_not_lt g23) g24 h0
  by_cases g25 : m < 51250 + 50
  · exact chunk_ok 78735 51250 50 226 m (Nat.le_of_not_lt g24) g25 h0
  by_cases g26 : m < 51300 + 50
  · exact chunk_ok 78735 51300 50 226 m (Nat.le_of_not_lt g25) g26 h0
  by_cases g27 : m < 51350 + 50
  · exact chunk_ok 78735 51350 50 226 m (Nat.le_of_not_lt g26) g27 h0
  by_cases g28 : m < 51400 + 50
  · exact chunk_ok 78735 51400 50 226 m (Nat.le_of_not_lt g27) g28 h0
  by_cases g29 : m < 51450 + 50
  · exact chunk_ok 78735 51450 50 226 m (Nat.le_of_not_lt g28) g29 h0
  by_cases g30 : m < 51500 + 50
  · exact chunk_ok 78735 51500 50 227 m (Nat.le_of_not_lt g29) g30 h0
  by_cases g31 : m < 51550 + 50
  · exact chunk_ok 78735 51550 50 227 m (Nat.le_of_not_lt g30) g31 h0
  by_cases g32 : m < 51600 + 50
  · exact chunk_ok 78735 51600 50 227 m (Nat.le_of_not_lt g31) g32 h0
  by_cases g33 : m < 51650 + 50
  · exact chunk_ok 78735 51650 50 227 m (Nat.le_of_not_lt g32) g33 h0
  by_cases g34 : m < 51700 + 50
  · exact chunk_ok 78735 51700 50 227 m (Nat.le_of_not_lt g33) g34 h0
  by_cases g35 : m < 51750 + 50
  · exact chunk_ok 78735 51750 50 227 m (Nat.le_of_not_lt g34) g35 h0
  by_cases g36 : m < 51800 + 50
  · exact chunk_ok 78735 51800 50 227 m (Nat.le_of_not_lt g35) g36 h0
  by_cases g37 : m < 51850 + 50
  · exact chunk_ok 78735 51850 50 227 m (Nat.le_of_not_lt g36) g37 h0
  by_cases g38 : m < 51900 + 50
  · exact chunk_ok 78735 51900 50 227 m (Nat.le_of_not_lt g37) g38 h0
  by_cases g39 : m < 51950 + 50
  · exact chunk_ok 78735 51950 50 228 m (Nat.le_of_not_lt g38) g39 h0
  by_cases g40 : m < 52000 + 50
  · exact chunk_ok 78735 52000 50 228 m (Nat.le_of_not_lt g39) g40 h0
  by_cases g41 : m < 52050 + 50
  · exact chunk_ok 78735 52050 50 228 m (Nat.le_of_not_lt g40) g41 h0
  by_cases g42 : m < 52100 + 50
  · exact chunk_ok 78735 52100 50 228 m (Nat.le_of_not_lt g41) g42 h0
  by_cases g43 : m < 52150 + 50
  · exact chunk_ok 78735 52150 50 228 m (Nat.le_of_not_lt g42) g43 h0
  by_cases g44 : m < 52200 + 50
  · exact chunk_ok 78735 52200 50 228 m (Nat.le_of_not_lt g43) g44 h0
  by_cases g45 : m < 52250 + 50
  · exact chunk_ok 78735 52250 50 228 m (Nat.le_of_not_lt g44) g45 h0
  by_cases g46 : m < 52300 + 50
  · exact chunk_ok 78735 52300 50 228 m (Nat.le_of_not_lt g45) g46 h0
  by_cases g47 : m < 52350 + 50
  · exact chunk_ok 78735 52350 50 228 m (Nat.le_of_not_lt g46) g47 h0
  by_cases g48 : m < 52400 + 50
  · exact chunk_ok 78735 52400 50 229 m (Nat.le_of_not_lt g47) g48 h0
  by_cases g49 : m < 52450 + 50
  · exact chunk_ok 78735 52450 50 229 m (Nat.le_of_not_lt g48) g49 h0
  by_cases g50 : m < 52500 + 50
  · exact chunk_ok 78735 52500 50 229 m (Nat.le_of_not_lt g49) g50 h0
  by_cases g51 : m < 52550 + 50
  · exact chunk_ok 78735 52550 50 229 m (Nat.le_of_not_lt g50) g51 h0
  by_cases g52 : m < 52600 + 50
  · exact chunk_ok 78735 52600 50 229 m (Nat.le_of_not_lt g51) g52 h0
  by_cases g53 : m < 52650 + 50
  · exact chunk_ok 78735 52650 50 229 m (Nat.le_of_not_lt g52) g53 h0
  by_cases g54 : m < 52700 + 50
  · exact chunk_ok 78735 52700 50 229 m (Nat.le_of_not_lt g53) g54 h0
  by_cases g55 : m < 52750 + 50
  · exact chunk_ok 78735 52750 50 229 m (Nat.le_of_not_lt g54) g55 h0
  by_cases g56 : m < 52800 + 50
  · exact chunk_ok 78735 52800 50 229 m (Nat.le_of_not_lt g55) g56 h0
  by_cases g57 : m < 52850 + 50
  · exact chunk_ok 78735 52850 50 229 m (Nat.le_of_not_lt g56) g57 h0
  by_cases g58 : m < 52900 + 50
  · exact chunk_ok 78735 52900 50 230 m (Nat.le_of_not_lt g57) g58 h0
  by_cases g59 : m < 52950 + 50
  · exact chunk_ok 78735 52950 50 230 m (Nat.le_of_not_lt g58) g59 h0
  by_cases g60 : m < 53000 + 50
  · exact chunk_ok 78735 53000 50 230 m (Nat.le_of_not_lt g59) g60 h0
  by_cases g61 : m < 53050 + 50
  · exact chunk_ok 78735 53050 50 230 m (Nat.le_of_not_lt g60) g61 h0
  by_cases g62 : m < 53100 + 50
  · exact chunk_ok 78735 53100 50 230 m (Nat.le_of_not_lt g61) g62 h0
  by_cases g63 : m < 53150 + 50
  · exact chunk_ok 78735 53150 50 230 m (Nat.le_of_not_lt g62) g63 h0
  by_cases g64 : m < 53200 + 50
  · exact chunk_ok 78735 53200 50 230 m (Nat.le_of_not_lt g63) g64 h0
  by_cases g65 : m < 53250 + 50
  · exact chunk_ok 78735 53250 50 230 m (Nat.le_of_not_lt g64) g65 h0
  by_cases g66 : m < 53300 + 50
  · exact chunk_ok 78735 53300 50 230 m (Nat.le_of_not_lt g65) g66 h0
  by_cases g67 : m < 53350 + 50
  · exact chunk_ok 78735 53350 50 231 m (Nat.le_of_not_lt g66) g67 h0
  by_cases g68 : m < 53400 + 50
  · exact chunk_ok 78735 53400 50 231 m (Nat.le_of_not_lt g67) g68 h0
  by_cases g69 : m < 53450 + 50
  · exact chunk_ok 78735 53450 50 231 m (Nat.le_of_not_lt g68) g69 h0
  by_cases g70 : m < 53500 + 50
  · exact chunk_ok 78735 53500 50 231 m (Nat.le_of_not_lt g69) g70 h0
  by_cases g71 : m < 53550 + 50
  · exact chunk_ok 78735 53550 50 231 m (Nat.le_of_not_lt g70) g71 h0
  by_cases g72 : m < 53600 + 50
  · exact chunk_ok 78735 53600 50 231 m (Nat.le_of_not_lt g71) g72 h0
  by_cases g73 : m < 53650 + 50
  · exact chunk_ok 78735 53650 50 231 m (Nat.le_of_not_lt g72) g73 h0
  by_cases g74 : m < 53700 + 50
  · exact chunk_ok 78735 53700 50 231 m (Nat.le_of_not_lt g73) g74 h0
  by_cases g75 : m < 53750 + 50
  · exact chunk_ok 78735 53750 50 231 m (Nat.le_of_not_lt g74) g75 h0
  by_cases g76 : m < 53800 + 50
  · exact chunk_ok 78735 53800 50 232 m (Nat.le_of_not_lt g75) g76 h0
  by_cases g77 : m < 53850 + 50
  · exact chunk_ok 78735 53850 50 232 m (Nat.le_of_not_lt g76) g77 h0
  by_cases g78 : m < 53900 + 50
  · exact chunk_ok 78735 53900 50 232 m (Nat.le_of_not_lt g77) g78 h0
  by_cases g79 : m < 53950 + 50
  · exact chunk_ok 78735 53950 50 232 m (Nat.le_of_not_lt g78) g79 h0
  by_cases g80 : m < 54000 + 50
  · exact chunk_ok 78735 54000 50 232 m (Nat.le_of_not_lt g79) g80 h0
  by_cases g81 : m < 54050 + 50
  · exact chunk_ok 78735 54050 50 232 m (Nat.le_of_not_lt g80) g81 h0
  by_cases g82 : m < 54100 + 50
  · exact chunk_ok 78735 54100 50 232 m (Nat.le_of_not_lt g81) g82 h0
  by_cases g83 : m < 54150 + 50
  · exact chunk_ok 78735 54150 50 232 m (Nat.le_of_not_lt g82) g83 h0
  by_cases g84 : m < 54200 + 50
  · exact chunk_ok 78735 54200 50 232 m (Nat.le_of_not_lt g83) g84 h0
  by_cases g85 : m < 54250 + 50
  · exact chunk_ok 78735 54250 50 233 m (Nat.le_of_not_lt g84) g85 h0
  by_cases g86 : m < 54300 + 50
  · exact chunk_ok 78735 54300 50 233 m (Nat.le_of_not_lt g85) g86 h0
  by_cases g87 : m < 54350 + 50
  · exact chunk_ok 78735 54350 50 233 m (Nat.le_of_not_lt g86) g87 h0
  by_cases g88 : m < 54400 + 50
  · exact chunk_ok 78735 54400 50 233 m (Nat.le_of_not_lt g87) g88 h0
  by_cases g89 : m < 54450 + 50
  · exact chunk_ok 78735 54450 50 233 m (Nat.le_of_not_lt g88) g89 h0
  by_cases g90 : m < 54500 + 50
  · exact chunk_ok 78735 54500 50 233 m (Nat.le_of_not_lt g89) g90 h0
  by_cases g91 : m < 54550 + 50
  · exact chunk_ok 78735 54550 50 233 m (Nat.le_of_not_lt g90) g91 h0
  by_cases g92 : m < 54600 + 50
  · exact chunk_ok 78735 54600 50 233 m (Nat.le_of_not_lt g91) g92 h0
  by_cases g93 : m < 54650 + 50
  · exact chunk_ok 78735 54650 50 233 m (Nat.le_of_not_lt g92) g93 h0
  by_cases g94 : m < 54700 + 50
  · exact chunk_ok 78735 54700 50 233 m (Nat.le_of_not_lt g93) g94 h0
  by_cases g95 : m < 54750 + 50
  · exact chunk_ok 78735 54750 50 234 m (Nat.le_of_not_lt g94) g95 h0
  by_cases g96 : m < 54800 + 50
  · exact chunk_ok 78735 54800 50 234 m (Nat.le_of_not_lt g95) g96 h0
  by_cases g97 : m < 54850 + 50
  · exact chunk_ok 78735 54850 50 234 m (Nat.le_of_not_lt g96) g97 h0
  by_cases g98 : m < 54900 + 50
  · exact chunk_ok 78735 54900 50 234 m (Nat.le_of_not_lt g97) g98 h0
  by_cases g99 : m < 54950 + 50
  · exact chunk_ok 78735 54950 50 234 m (Nat.le_of_not_lt g98) g99 h0
  by_cases g100 : m < 55000 + 50
  · exact chunk_ok 78735 55000 50 234 m (Nat.le_of_not_lt g99) g100 h0
  by_cases g101 : m < 55050 + 50
  · exact chunk_ok 78735 55050 50 234 m (Nat.le_of_not_lt g100) g101 h0
  by_cases g102 : m < 55100 + 50
  · exact chunk_ok 78735 55100 50 234 m (Nat.le_of_not_lt g101) g102 h0
  by_cases g103 : m < 55150 + 50
  · exact chunk_ok 78735 55150 50 234 m (Nat.le_of_not_lt g102) g103 h0
  by_cases g104 : m < 55200 + 50
  · exact chunk_ok 78735 55200 50 235 m (Nat.le_of_not_lt g103) g104 h0
  by_cases g105 : m < 55250 + 50
  · exact chunk_ok 78735 55250 50 235 m (Nat.le_of_not_lt g104) g105 h0
  by_cases g106 : m < 55300 + 50
  · exact chunk_ok 78735 55300 50 235 m (Nat.le_of_not_lt g105) g106 h0
  by_cases g107 : m < 55350 + 50
  · exact chunk_ok 78735 55350 50 235 m (Nat.le_of_not_lt g106) g107 h0
  by_cases g108 : m < 55400 + 50
  · exact chunk_ok 78735 55400 50 235 m (Nat.le_of_not_lt g107) g108 h0
  by_cases g109 : m < 55450 + 50
  · exact chunk_ok 78735 55450 50 235 m (Nat.le_of_not_lt g108) g109 h0
  by_cases g110 : m < 55500 + 50
  · exact chunk_ok 78735 55500 50 235 m (Nat.le_of_not_lt g109) g110 h0
  by_cases g111 : m < 55550 + 50
  · exact chunk_ok 78735 55550 50 235 m (Nat.le_of_not_lt g110) g111 h0
  by_cases g112 : m < 55600 + 50
  · exact chunk_ok 78735 55600 50 235 m (Nat.le_of_not_lt g111) g112 h0
  by_cases g113 : m < 55650 + 50
  · exact chunk_ok 78735 55650 50 236 m (Nat.le_of_not_lt g112) g113 h0
  by_cases g114 : m < 55700 + 50
  · exact chunk_ok 78735 55700 50 236 m (Nat.le_of_not_lt g113) g114 h0
  by_cases g115 : m < 55750 + 50
  · exact chunk_ok 78735 55750 50 236 m (Nat.le_of_not_lt g114) g115 h0
  by_cases g116 : m < 55800 + 50
  · exact chunk_ok 78735 55800 50 236 m (Nat.le_of_not_lt g115) g116 h0
  by_cases g117 : m < 55850 + 50
  · exact chunk_ok 78735 55850 50 236 m (Nat.le_of_not_lt g116) g117 h0
  by_cases g118 : m < 55900 + 50
  · exact chunk_ok 78735 55900 50 236 m (Nat.le_of_not_lt g117) g118 h0
  by_cases g119 : m < 55950 + 50
  · exact chunk_ok 78735 55950 50 236 m (Nat.le_of_not_lt g118) g119 h0
  by_cases g120 : m < 56000 + 50
  · exact chunk_ok 78735 56000 50 236 m (Nat.le_of_not_lt g119) g120 h0
  by_cases g121 : m < 56050 + 50
  · exact chunk_ok 78735 56050 50 236 m (Nat.le_of_not_lt g120) g121 h0
  by_cases g122 : m < 56100 + 50
  · exact chunk_ok 78735 56100 50 236 m (Nat.le_of_not_lt g121) g122 h0
  by_cases g123 : m < 56150 + 50
  · exact chunk_ok 78735 56150 50 237 m (Nat.le_of_not_lt g122) g123 h0
  by_cases g124 : m < 56200 + 50
  · exact chunk_ok 78735 56200 50 237 m (Nat.le_of_not_lt g123) g124 h0
  by_cases g125 : m < 56250 + 50
  · exact chunk_ok 78735 56250 50 237 m (Nat.le_of_not_lt g124) g125 h0
  by_cases g126 : m < 56300 + 50
  · exact chunk_ok 78735 56300 50 237 m (Nat.le_of_not_lt g125) g126 h0
  by_cases g127 : m < 56350 + 50
  · exact chunk_ok 78735 56350 50 237 m (Nat.le_of_not_lt g126) g127 h0
  by_cases g128 : m < 56400 + 50
  · exact chunk_ok 78735 56400 50 237 m (Nat.le_of_not_lt g127) g128 h0
  by_cases g129 : m < 56450 + 50
  · exact chunk_ok 78735 56450 50 237 m (Nat.le_of_not_lt g128) g129 h0
  by_cases g130 : m < 56500 + 50
  · exact chunk_ok 78735 56500 50 237 m (Nat.le_of_not_lt g129) g130 h0
  by_cases g131 : m < 56550 + 50
  · exact chunk_ok 78735 56550 50 237 m (Nat.le_of_not_lt g130) g131 h0
  by_cases g132 : m < 56600 + 50
  · exact chunk_ok 78735 56600 50 238 m (Nat.le_of_not_lt g131) g132 h0
  by_cases g133 : m < 56650 + 50
  · exact chunk_ok 78735 56650 50 238 m (Nat.le_of_not_lt g132) g133 h0
  by_cases g134 : m < 56700 + 50
  · exact chunk_ok 78735 56700 50 238 m (Nat.le_of_not_lt g133) g134 h0
  by_cases g135 : m < 56750 + 50
  · exact chunk_ok 78735 56750 50 238 m (Nat.le_of_not_lt g134) g135 h0
  by_cases g136 : m < 56800 + 50
  · exact chunk_ok 78735 56800 50 238 m (Nat.le_of_not_lt g135) g136 h0
  by_cases g137 : m < 56850 + 50
  · exact chunk_ok 78735 56850 50 238 m (Nat.le_of_not_lt g136) g137 h0
  by_cases g138 : m < 56900 + 50
  · exact chunk_ok 78735 56900 50 238 m (Nat.le_of_not_lt g137) g138 h0
  by_cases g139 : m < 56950 + 50
  · exact chunk_ok 78735 56950 50 238 m (Nat.le_of_not_lt g138) g139 h0
  by_cases g140 : m < 57000 + 50
  · exact chunk_ok 78735 57000 50 238 m (Nat.le_of_not_lt g139) g140 h0
  by_cases g141 : m < 57050 + 50
  · exact chunk_ok 78735 57050 50 238 m (Nat.le_of_not_lt g140) g141 h0
  by_cases g142 : m < 57100 + 50
  · exact chunk_ok 78735 57100 50 239 m (Nat.le_of_not_lt g141) g142 h0
  by_cases g143 : m < 57150 + 50
  · exact chunk_ok 78735 57150 50 239 m (Nat.le_of_not_lt g142) g143 h0
  by_cases g144 : m < 57200 + 50
  · exact chunk_ok 78735 57200 50 239 m (Nat.le_of_not_lt g143) g144 h0
  by_cases g145 : m < 57250 + 50
  · exact chunk_ok 78735 57250 50 239 m (Nat.le_of_not_lt g144) g145 h0
  by_cases g146 : m < 57300 + 50
  · exact chunk_ok 78735 57300 50 239 m (Nat.le_of_not_lt g145) g146 h0
  by_cases g147 : m < 57350 + 50
  · exact chunk_ok 78735 57350 50 239 m (Nat.le_of_not_lt g146) g147 h0
  by_cases g148 : m < 57400 + 50
  · exact chunk_ok 78735 57400 50 239 m (Nat.le_of_not_lt g147) g148 h0
  by_cases g149 : m < 57450 + 50
  · exact chunk_ok 78735 57450 50 239 m (Nat.le_of_not_lt g148) g149 h0
  by_cases g150 : m < 57500 + 50
  · exact chunk_ok 78735 57500 50 239 m (Nat.le_of_not_lt g149) g150 h0
  by_cases g151 : m < 57550 + 50
  · exact chunk_ok 78735 57550 50 239 m (Nat.le_of_not_lt g150) g151 h0
  by_cases g152 : m < 57600 + 50
  · exact chunk_ok 78735 57600 50 240 m (Nat.le_of_not_lt g151) g152 h0
  by_cases g153 : m < 57650 + 50
  · exact chunk_ok 78735 57650 50 240 m (Nat.le_of_not_lt g152) g153 h0
  by_cases g154 : m < 57700 + 50
  · exact chunk_ok 78735 57700 50 240 m (Nat.le_of_not_lt g153) g154 h0
  by_cases g155 : m < 57750 + 50
  · exact chunk_ok 78735 57750 50 240 m (Nat.le_of_not_lt g154) g155 h0
  by_cases g156 : m < 57800 + 50
  · exact chunk_ok 78735 57800 50 240 m (Nat.le_of_not_lt g155) g156 h0
  by_cases g157 : m < 57850 + 50
  · exact chunk_ok 78735 57850 50 240 m (Nat.le_of_not_lt g156) g157 h0
  by_cases g158 : m < 57900 + 50
  · exact chunk_ok 78735 57900 50 240 m (Nat.le_of_not_lt g157) g158 h0
  by_cases g159 : m < 57950 + 50
  · exact chunk_ok 78735 57950 50 240 m (Nat.le_of_not_lt g158) g159 h0
  by_cases g160 : m < 58000 + 50
  · exact chunk_ok 78735 58000 50 240 m (Nat.le_of_not_lt g159) g160 h0
  by_cases g161 : m < 58050 + 50
  · exact chunk_ok 78735 58050 50 241 m (Nat.le_of_not_lt g160) g161 h0
  by_cases g162 : m < 58100 + 50
  · exact chunk_ok 78735 58100 50 241 m (Nat.le_of_not_lt g161) g162 h0
  by_cases g163 : m < 58150 + 50
  · exact chunk_ok 78735 58150 50 241 m (Nat.le_of_not_lt g162) g163 h0
  by_cases g164 : m < 58200 + 50
  · exact chunk_ok 78735 58200 50 241 m (Nat.le_of_not_lt g163) g164 h0
  by_cases g165 : m < 58250 + 50
  · exact chunk_ok 78735 58250 50 241 m (Nat.le_of_not_lt g164) g165 h0
  by_cases g166 : m < 58300 + 50
  · exact chunk_ok 78735 58300 50 241 m (Nat.le_of_not_lt g165) g166 h0
  by_cases g167 : m < 58350 + 50
  · exact chunk_ok 78735 58350 50 241 m (Nat.le_of_not_lt g166) g167 h0
  by_cases g168 : m < 58400 + 50
  · exact chunk_ok 78735 58400 50 241 m (Nat.le_of_not_lt g167) g168 h0
  by_cases g169 : m < 58450 + 50
  · exact chunk_ok 78735 58450 50 241 m (Nat.le_of_not_lt g168) g169 h0
  by_cases g170 : m < 58500 + 50
  · exact chunk_ok 78735 58500 50 241 m (Nat.le_of_not_lt g169) g170 h0
  by_cases g171 : m < 58550 + 50
  · exact chunk_ok 78735 58550 50 242 m (Nat.le_of_not_lt g170) g171 h0
  by_cases g172 : m < 58600 + 50
  · exact chunk_ok 78735 58600 50 242 m (Nat.le_of_not_lt g171) g172 h0
  by_cases g173 : m < 58650 + 50
  · exact chunk_ok 78735 58650 50 242 m (Nat.le_of_not_lt g172) g173 h0
  by_cases g174 : m < 58700 + 50
  · exact chunk_ok 78735 58700 50 242 m (Nat.le_of_not_lt g173) g174 h0
  by_cases g175 : m < 58750 + 50
  · exact chunk_ok 78735 58750 50 242 m (Nat.le_of_not_lt g174) g175 h0
  by_cases g176 : m < 58800 + 50
  · exact chunk_ok 78735 58800 50 242 m (Nat.le_of_not_lt g175) g176 h0
  by_cases g177 : m < 58850 + 50
  · exact chunk_ok 78735 58850 50 242 m (Nat.le_of_not_lt g176) g177 h0
  by_cases g178 : m < 58900 + 50
  · exact chunk_ok 78735 58900 50 242 m (Nat.le_of_not_lt g177) g178 h0
  by_cases g179 : m < 58950 + 50
  · exact chunk_ok 78735 58950 50 242 m (Nat.le_of_not_lt g178) g179 h0
  by_cases g180 : m < 59000 + 50
  · exact chunk_ok 78735 59000 50 243 m (Nat.le_of_not_lt g179) g180 h0
  by_cases g181 : m < 59050 + 50
  · exact chunk_ok 78735 59050 50 243 m (Nat.le_of_not_lt g180) g181 h0
  by_cases g182 : m < 59100 + 50
  · exact chunk_ok 78735 59100 50 243 m (Nat.le_of_not_lt g181) g182 h0
  by_cases g183 : m < 59150 + 50
  · exact chunk_ok 78735 59150 50 243 m (Nat.le_of_not_lt g182) g183 h0
  by_cases g184 : m < 59200 + 50
  · exact chunk_ok 78735 59200 50 243 m (Nat.le_of_not_lt g183) g184 h0
  by_cases g185 : m < 59250 + 50
  · exact chunk_ok 78735 59250 50 243 m (Nat.le_of_not_lt g184) g185 h0
  by_cases g186 : m < 59300 + 50
  · exact chunk_ok 78735 59300 50 243 m (Nat.le_of_not_lt g185) g186 h0
  by_cases g187 : m < 59350 + 50
  · exact chunk_ok 78735 59350 50 243 m (Nat.le_of_not_lt g186) g187 h0
  by_cases g188 : m < 59400 + 50
  · exact chunk_ok 78735 59400 50 243 m (Nat.le_of_not_lt g187) g188 h0
  by_cases g189 : m < 59450 + 50
  · exact chunk_ok 78735 59450 50 243 m (Nat.le_of_not_lt g188) g189 h0
  by_cases g190 : m < 59500 + 50
  · exact chunk_ok 78735 59500 50 244 m (Nat.le_of_not_lt g189) g190 h0
  by_cases g191 : m < 59550 + 50
  · exact chunk_ok 78735 59550 50 244 m (Nat.le_of_not_lt g190) g191 h0
  by_cases g192 : m < 59600 + 50
  · exact chunk_ok 78735 59600 50 244 m (Nat.le_of_not_lt g191) g192 h0
  by_cases g193 : m < 59650 + 50
  · exact chunk_ok 78735 59650 50 244 m (Nat.le_of_not_lt g192) g193 h0
  by_cases g194 : m < 59700 + 50
  · exact chunk_ok 78735 59700 50 244 m (Nat.le_of_not_lt g193) g194 h0
  by_cases g195 : m < 59750 + 50
  · exact chunk_ok 78735 59750 50 244 m (Nat.le_of_not_lt g194) g195 h0
  by_cases g196 : m < 59800 + 50
  · exact chunk_ok 78735 59800 50 244 m (Nat.le_of_not_lt g195) g196 h0
  by_cases g197 : m < 59850 + 50
  · exact chunk_ok 78735 59850 50 244 m (Nat.le_of_not_lt g196) g197 h0
  by_cases g198 : m < 59900 + 50
  · exact chunk_ok 78735 59900 50 244 m (Nat.le_of_not_lt g197) g198 h0
  by_cases g199 : m < 59950 + 50
  · exact chunk_ok 78735 59950 50 244 m (Nat.le_of_not_lt g198) g199 h0
  by_cases g200 : m < 60000 + 50
  · exact chunk_ok 78735 60000 50 245 m (Nat.le_of_not_lt g199) g200 h0
  by_cases g201 : m < 60050 + 50
  · exact chunk_ok 78735 60050 50 245 m (Nat.le_of_not_lt g200) g201 h0
  by_cases g202 : m < 60100 + 50
  · exact chunk_ok 78735 60100 50 245 m (Nat.le_of_not_lt g201) g202 h0
  by_cases g203 : m < 60150 + 50
  · exact chunk_ok 78735 60150 50 245 m (Nat.le_of_not_lt g202) g203 h0
  by_cases g204 : m < 60200 + 50
  · exact chunk_ok 78735 60200 50 245 m (Nat.le_of_not_lt g203) g204 h0
  by_cases g205 : m < 60250 + 50
  · exact chunk_ok 78735 60250 50 245 m (Nat.le_of_not_lt g204) g205 h0
  by_cases g206 : m < 60300 + 50
  · exact chunk_ok 78735 60300 50 245 m (Nat.le_of_not_lt g205) g206 h0
  by_cases g207 : m < 60350 + 50
  · exact chunk_ok 78735 60350 50 245 m (Nat.le_of_not_lt g206) g207 h0
  by_cases g208 : m < 60400 + 50
  · exact chunk_ok 78735 60400 50 245 m (Nat.le_of_not_lt g207) g208 h0
  by_cases g209 : m < 60450 + 50
  · exact chunk_ok 78735 60450 50 245 m (Nat.le_of_not_lt g208) g209 h0
  by_cases g210 : m < 60500 + 50
  · exact chunk_ok 78735 60500 50 246 m (Nat.le_of_not_lt g209) g210 h0
  by_cases g211 : m < 60550 + 50
  · exact chunk_ok 78735 60550 50 246 m (Nat.le_of_not_lt g210) g211 h0
  by_cases g212 : m < 60600 + 50
  · exact chunk_ok 78735 60600 50 246 m (Nat.le_of_not_lt g211) g212 h0
  by_cases g213 : m < 60650 + 50
  · exact chunk_ok 78735 60650 50 246 m (Nat.le_of_not_lt g212) g213 h0
  by_cases g214 : m < 60700 + 50
  · exact chunk_ok 78735 60700 50 246 m (Nat.le_of_not_lt g213) g214 h0
  by_cases g215 : m < 60750 + 50
  · exact chunk_ok 78735 60750 50 246 m (Nat.le_of_not_lt g214) g215 h0
  by_cases g216 : m < 60800 + 50
  · exact chunk_ok 78735 60800 50 246 m (Nat.le_of_not_lt g215) g216 h0
  by_cases g217 : m < 60850 + 50
  · exact chunk_ok 78735 60850 50 246 m (Nat.le_of_not_lt g216) g217 h0
  by_cases g218 : m < 60900 + 50
  · exact chunk_ok 78735 60900 50 246 m (Nat.le_of_not_lt g217) g218 h0
  by_cases g219 : m < 60950 + 50
  · exact chunk_ok 78735 60950 50 246 m (Nat.le_of_not_lt g218) g219 h0
  by_cases g220 : m < 61000 + 50
  · exact chunk_ok 78735 61000 50 247 m (Nat.le_of_not_lt g219) g220 h0
  by_cases g221 : m < 61050 + 50
  · exact chunk_ok 78735 61050 50 247 m (Nat.le_of_not_lt g220) g221 h0
  by_cases g222 : m < 61100 + 50
  · exact chunk_ok 78735 61100 50 247 m (Nat.le_of_not_lt g221) g222 h0
  by_cases g223 : m < 61150 + 50
  · exact chunk_ok 78735 61150 50 247 m (Nat.le_of_not_lt g222) g223 h0
  by_cases g224 : m < 61200 + 50
  · exact chunk_ok 78735 61200 50 247 m (Nat.le_of_not_lt g223) g224 h0
  by_cases g225 : m < 61250 + 50
  · exact chunk_ok 78735 61250 50 247 m (Nat.le_of_not_lt g224) g225 h0
  by_cases g226 : m < 61300 + 50
  · exact chunk_ok 78735 61300 50 247 m (Nat.le_of_not_lt g225) g226 h0
  by_cases g227 : m < 61350 + 50
  · exact chunk_ok 78735 61350 50 247 m (Nat.le_of_not_lt g226) g227 h0
  by_cases g228 : m < 61400 + 50
  · exact chunk_ok 78735 61400 50 247 m (Nat.le_of_not_lt g227) g228 h0
  by_cases g229 : m < 61450 + 50
  · exact chunk_ok 78735 61450 50 247 m (Nat.le_of_not_lt g228) g229 h0
  by_cases g230 : m < 61500 + 50
  · exact chunk_ok 78735 61500 50 248 m (Nat.le_of_not_lt g229) g230 h0
  by_cases g231 : m < 61550 + 50
  · exact chunk_ok 78735 61550 50 248 m (Nat.le_of_not_lt g230) g231 h0
  by_cases g232 : m < 61600 + 50
  · exact chunk_ok 78735 61600 50 248 m (Nat.le_of_not_lt g231) g232 h0
  by_cases g233 : m < 61650 + 50
  · exact chunk_ok 78735 61650 50 248 m (Nat.le_of_not_lt g232) g233 h0
  by_cases g234 : m < 61700 + 50
  · exact chunk_ok 78735 61700 50 248 m (Nat.le_of_not_lt g233) g234 h0
  by_cases g235 : m < 61750 + 50
  · exact chunk_ok 78735 61750 50 248 m (Nat.le_of_not_lt g234) g235 h0
  by_cases g236 : m < 61800 + 50
  · exact chunk_ok 78735 61800 50 248 m (Nat.le_of_not_lt g235) g236 h0
  by_cases g237 : m < 61850 + 50
  · exact chunk_ok 78735 61850 50 248 m (Nat.le_of_not_lt g236) g237 h0
  by_cases g238 : m < 61900 + 50
  · exact chunk_ok 78735 61900 50 248 m (Nat.le_of_not_lt g237) g238 h0
  by_cases g239 : m < 61950 + 50
  · exact chunk_ok 78735 61950 50 248 m (Nat.le_of_not_lt g238) g239 h0
  by_cases g240 : m < 62000 + 50
  · exact chunk_ok 78735 62000 50 249 m (Nat.le_of_not_lt g239) g240 h0
  by_cases g241 : m < 62050 + 50
  · exact chunk_ok 78735 62050 50 249 m (Nat.le_of_not_lt g240) g241 h0
  by_cases g242 : m < 62100 + 50
  · exact chunk_ok 78735 62100 50 249 m (Nat.le_of_not_lt g241) g242 h0
  by_cases g243 : m < 62150 + 50
  · exact chunk_ok 78735 62150 50 249 m (Nat.le_of_not_lt g242) g243 h0
  by_cases g244 : m < 62200 + 50
  · exact chunk_ok 78735 62200 50 249 m (Nat.le_of_not_lt g243) g244 h0
  by_cases g245 : m < 62250 + 50
  · exact chunk_ok 78735 62250 50 249 m (Nat.le_of_not_lt g244) g245 h0
  by_cases g246 : m < 62300 + 50
  · exact chunk_ok 78735 62300 50 249 m (Nat.le_of_not_lt g245) g246 h0
  by_cases g247 : m < 62350 + 50
  · exact chunk_ok 78735 62350 50 249 m (Nat.le_of_not_lt g246) g247 h0
  by_cases g248 : m < 62400 + 50
  · exact chunk_ok 78735 62400 50 249 m (Nat.le_of_not_lt g247) g248 h0
  exact chunk_ok 78735 62450 50 249 m (Nat.le_of_not_lt g248) (lt_of_lt_of_eq hhi (by norm_num)) h0

set_option maxHeartbeats 0 in
/-- `[62500, 75000)`, one kernel-evaluated chunk per branch, checked one after another. -/
theorem part5 (m : ℕ) (h0 : 0 < m) (hlo : 62500 ≤ m) (hhi : m < 75000) :
    digitProductSum m < 78735 := by
  by_cases g0 : m < 62500 + 50
  · exact chunk_ok 78735 62500 50 250 m hlo g0 h0
  by_cases g1 : m < 62550 + 50
  · exact chunk_ok 78735 62550 50 250 m (Nat.le_of_not_lt g0) g1 h0
  by_cases g2 : m < 62600 + 50
  · exact chunk_ok 78735 62600 50 250 m (Nat.le_of_not_lt g1) g2 h0
  by_cases g3 : m < 62650 + 50
  · exact chunk_ok 78735 62650 50 250 m (Nat.le_of_not_lt g2) g3 h0
  by_cases g4 : m < 62700 + 50
  · exact chunk_ok 78735 62700 50 250 m (Nat.le_of_not_lt g3) g4 h0
  by_cases g5 : m < 62750 + 50
  · exact chunk_ok 78735 62750 50 250 m (Nat.le_of_not_lt g4) g5 h0
  by_cases g6 : m < 62800 + 50
  · exact chunk_ok 78735 62800 50 250 m (Nat.le_of_not_lt g5) g6 h0
  by_cases g7 : m < 62850 + 50
  · exact chunk_ok 78735 62850 50 250 m (Nat.le_of_not_lt g6) g7 h0
  by_cases g8 : m < 62900 + 50
  · exact chunk_ok 78735 62900 50 250 m (Nat.le_of_not_lt g7) g8 h0
  by_cases g9 : m < 62950 + 50
  · exact chunk_ok 78735 62950 50 250 m (Nat.le_of_not_lt g8) g9 h0
  by_cases g10 : m < 63000 + 50
  · exact chunk_ok 78735 63000 50 251 m (Nat.le_of_not_lt g9) g10 h0
  by_cases g11 : m < 63050 + 50
  · exact chunk_ok 78735 63050 50 251 m (Nat.le_of_not_lt g10) g11 h0
  by_cases g12 : m < 63100 + 50
  · exact chunk_ok 78735 63100 50 251 m (Nat.le_of_not_lt g11) g12 h0
  by_cases g13 : m < 63150 + 50
  · exact chunk_ok 78735 63150 50 251 m (Nat.le_of_not_lt g12) g13 h0
  by_cases g14 : m < 63200 + 50
  · exact chunk_ok 78735 63200 50 251 m (Nat.le_of_not_lt g13) g14 h0
  by_cases g15 : m < 63250 + 50
  · exact chunk_ok 78735 63250 50 251 m (Nat.le_of_not_lt g14) g15 h0
  by_cases g16 : m < 63300 + 50
  · exact chunk_ok 78735 63300 50 251 m (Nat.le_of_not_lt g15) g16 h0
  by_cases g17 : m < 63350 + 50
  · exact chunk_ok 78735 63350 50 251 m (Nat.le_of_not_lt g16) g17 h0
  by_cases g18 : m < 63400 + 50
  · exact chunk_ok 78735 63400 50 251 m (Nat.le_of_not_lt g17) g18 h0
  by_cases g19 : m < 63450 + 50
  · exact chunk_ok 78735 63450 50 251 m (Nat.le_of_not_lt g18) g19 h0
  by_cases g20 : m < 63500 + 50
  · exact chunk_ok 78735 63500 50 252 m (Nat.le_of_not_lt g19) g20 h0
  by_cases g21 : m < 63550 + 50
  · exact chunk_ok 78735 63550 50 252 m (Nat.le_of_not_lt g20) g21 h0
  by_cases g22 : m < 63600 + 50
  · exact chunk_ok 78735 63600 50 252 m (Nat.le_of_not_lt g21) g22 h0
  by_cases g23 : m < 63650 + 50
  · exact chunk_ok 78735 63650 50 252 m (Nat.le_of_not_lt g22) g23 h0
  by_cases g24 : m < 63700 + 50
  · exact chunk_ok 78735 63700 50 252 m (Nat.le_of_not_lt g23) g24 h0
  by_cases g25 : m < 63750 + 50
  · exact chunk_ok 78735 63750 50 252 m (Nat.le_of_not_lt g24) g25 h0
  by_cases g26 : m < 63800 + 50
  · exact chunk_ok 78735 63800 50 252 m (Nat.le_of_not_lt g25) g26 h0
  by_cases g27 : m < 63850 + 50
  · exact chunk_ok 78735 63850 50 252 m (Nat.le_of_not_lt g26) g27 h0
  by_cases g28 : m < 63900 + 50
  · exact chunk_ok 78735 63900 50 252 m (Nat.le_of_not_lt g27) g28 h0
  by_cases g29 : m < 63950 + 50
  · exact chunk_ok 78735 63950 50 252 m (Nat.le_of_not_lt g28) g29 h0
  by_cases g30 : m < 64000 + 50
  · exact chunk_ok 78735 64000 50 253 m (Nat.le_of_not_lt g29) g30 h0
  by_cases g31 : m < 64050 + 50
  · exact chunk_ok 78735 64050 50 253 m (Nat.le_of_not_lt g30) g31 h0
  by_cases g32 : m < 64100 + 50
  · exact chunk_ok 78735 64100 50 253 m (Nat.le_of_not_lt g31) g32 h0
  by_cases g33 : m < 64150 + 50
  · exact chunk_ok 78735 64150 50 253 m (Nat.le_of_not_lt g32) g33 h0
  by_cases g34 : m < 64200 + 50
  · exact chunk_ok 78735 64200 50 253 m (Nat.le_of_not_lt g33) g34 h0
  by_cases g35 : m < 64250 + 50
  · exact chunk_ok 78735 64250 50 253 m (Nat.le_of_not_lt g34) g35 h0
  by_cases g36 : m < 64300 + 50
  · exact chunk_ok 78735 64300 50 253 m (Nat.le_of_not_lt g35) g36 h0
  by_cases g37 : m < 64350 + 50
  · exact chunk_ok 78735 64350 50 253 m (Nat.le_of_not_lt g36) g37 h0
  by_cases g38 : m < 64400 + 50
  · exact chunk_ok 78735 64400 50 253 m (Nat.le_of_not_lt g37) g38 h0
  by_cases g39 : m < 64450 + 50
  · exact chunk_ok 78735 64450 50 253 m (Nat.le_of_not_lt g38) g39 h0
  by_cases g40 : m < 64500 + 50
  · exact chunk_ok 78735 64500 50 254 m (Nat.le_of_not_lt g39) g40 h0
  by_cases g41 : m < 64550 + 50
  · exact chunk_ok 78735 64550 50 254 m (Nat.le_of_not_lt g40) g41 h0
  by_cases g42 : m < 64600 + 50
  · exact chunk_ok 78735 64600 50 254 m (Nat.le_of_not_lt g41) g42 h0
  by_cases g43 : m < 64650 + 50
  · exact chunk_ok 78735 64650 50 254 m (Nat.le_of_not_lt g42) g43 h0
  by_cases g44 : m < 64700 + 50
  · exact chunk_ok 78735 64700 50 254 m (Nat.le_of_not_lt g43) g44 h0
  by_cases g45 : m < 64750 + 50
  · exact chunk_ok 78735 64750 50 254 m (Nat.le_of_not_lt g44) g45 h0
  by_cases g46 : m < 64800 + 50
  · exact chunk_ok 78735 64800 50 254 m (Nat.le_of_not_lt g45) g46 h0
  by_cases g47 : m < 64850 + 50
  · exact chunk_ok 78735 64850 50 254 m (Nat.le_of_not_lt g46) g47 h0
  by_cases g48 : m < 64900 + 50
  · exact chunk_ok 78735 64900 50 254 m (Nat.le_of_not_lt g47) g48 h0
  by_cases g49 : m < 64950 + 50
  · exact chunk_ok 78735 64950 50 254 m (Nat.le_of_not_lt g48) g49 h0
  by_cases g50 : m < 65000 + 50
  · exact chunk_ok 78735 65000 50 255 m (Nat.le_of_not_lt g49) g50 h0
  by_cases g51 : m < 65050 + 50
  · exact chunk_ok 78735 65050 50 255 m (Nat.le_of_not_lt g50) g51 h0
  by_cases g52 : m < 65100 + 50
  · exact chunk_ok 78735 65100 50 255 m (Nat.le_of_not_lt g51) g52 h0
  by_cases g53 : m < 65150 + 50
  · exact chunk_ok 78735 65150 50 255 m (Nat.le_of_not_lt g52) g53 h0
  by_cases g54 : m < 65200 + 50
  · exact chunk_ok 78735 65200 50 255 m (Nat.le_of_not_lt g53) g54 h0
  by_cases g55 : m < 65250 + 50
  · exact chunk_ok 78735 65250 50 255 m (Nat.le_of_not_lt g54) g55 h0
  by_cases g56 : m < 65300 + 50
  · exact chunk_ok 78735 65300 50 255 m (Nat.le_of_not_lt g55) g56 h0
  by_cases g57 : m < 65350 + 50
  · exact chunk_ok 78735 65350 50 255 m (Nat.le_of_not_lt g56) g57 h0
  by_cases g58 : m < 65400 + 50
  · exact chunk_ok 78735 65400 50 255 m (Nat.le_of_not_lt g57) g58 h0
  by_cases g59 : m < 65450 + 50
  · exact chunk_ok 78735 65450 50 255 m (Nat.le_of_not_lt g58) g59 h0
  by_cases g60 : m < 65500 + 50
  · exact chunk_ok 78735 65500 50 256 m (Nat.le_of_not_lt g59) g60 h0
  by_cases g61 : m < 65550 + 50
  · exact chunk_ok 78735 65550 50 256 m (Nat.le_of_not_lt g60) g61 h0
  by_cases g62 : m < 65600 + 50
  · exact chunk_ok 78735 65600 50 256 m (Nat.le_of_not_lt g61) g62 h0
  by_cases g63 : m < 65650 + 50
  · exact chunk_ok 78735 65650 50 256 m (Nat.le_of_not_lt g62) g63 h0
  by_cases g64 : m < 65700 + 50
  · exact chunk_ok 78735 65700 50 256 m (Nat.le_of_not_lt g63) g64 h0
  by_cases g65 : m < 65750 + 50
  · exact chunk_ok 78735 65750 50 256 m (Nat.le_of_not_lt g64) g65 h0
  by_cases g66 : m < 65800 + 50
  · exact chunk_ok 78735 65800 50 256 m (Nat.le_of_not_lt g65) g66 h0
  by_cases g67 : m < 65850 + 50
  · exact chunk_ok 78735 65850 50 256 m (Nat.le_of_not_lt g66) g67 h0
  by_cases g68 : m < 65900 + 50
  · exact chunk_ok 78735 65900 50 256 m (Nat.le_of_not_lt g67) g68 h0
  by_cases g69 : m < 65950 + 50
  · exact chunk_ok 78735 65950 50 256 m (Nat.le_of_not_lt g68) g69 h0
  by_cases g70 : m < 66000 + 50
  · exact chunk_ok 78735 66000 50 257 m (Nat.le_of_not_lt g69) g70 h0
  by_cases g71 : m < 66050 + 50
  · exact chunk_ok 78735 66050 50 257 m (Nat.le_of_not_lt g70) g71 h0
  by_cases g72 : m < 66100 + 50
  · exact chunk_ok 78735 66100 50 257 m (Nat.le_of_not_lt g71) g72 h0
  by_cases g73 : m < 66150 + 50
  · exact chunk_ok 78735 66150 50 257 m (Nat.le_of_not_lt g72) g73 h0
  by_cases g74 : m < 66200 + 50
  · exact chunk_ok 78735 66200 50 257 m (Nat.le_of_not_lt g73) g74 h0
  by_cases g75 : m < 66250 + 50
  · exact chunk_ok 78735 66250 50 257 m (Nat.le_of_not_lt g74) g75 h0
  by_cases g76 : m < 66300 + 50
  · exact chunk_ok 78735 66300 50 257 m (Nat.le_of_not_lt g75) g76 h0
  by_cases g77 : m < 66350 + 50
  · exact chunk_ok 78735 66350 50 257 m (Nat.le_of_not_lt g76) g77 h0
  by_cases g78 : m < 66400 + 50
  · exact chunk_ok 78735 66400 50 257 m (Nat.le_of_not_lt g77) g78 h0
  by_cases g79 : m < 66450 + 50
  · exact chunk_ok 78735 66450 50 257 m (Nat.le_of_not_lt g78) g79 h0
  by_cases g80 : m < 66500 + 50
  · exact chunk_ok 78735 66500 50 257 m (Nat.le_of_not_lt g79) g80 h0
  by_cases g81 : m < 66550 + 50
  · exact chunk_ok 78735 66550 50 258 m (Nat.le_of_not_lt g80) g81 h0
  by_cases g82 : m < 66600 + 50
  · exact chunk_ok 78735 66600 50 258 m (Nat.le_of_not_lt g81) g82 h0
  by_cases g83 : m < 66650 + 50
  · exact chunk_ok 78735 66650 50 258 m (Nat.le_of_not_lt g82) g83 h0
  by_cases g84 : m < 66700 + 50
  · exact chunk_ok 78735 66700 50 258 m (Nat.le_of_not_lt g83) g84 h0
  by_cases g85 : m < 66750 + 50
  · exact chunk_ok 78735 66750 50 258 m (Nat.le_of_not_lt g84) g85 h0
  by_cases g86 : m < 66800 + 50
  · exact chunk_ok 78735 66800 50 258 m (Nat.le_of_not_lt g85) g86 h0
  by_cases g87 : m < 66850 + 50
  · exact chunk_ok 78735 66850 50 258 m (Nat.le_of_not_lt g86) g87 h0
  by_cases g88 : m < 66900 + 50
  · exact chunk_ok 78735 66900 50 258 m (Nat.le_of_not_lt g87) g88 h0
  by_cases g89 : m < 66950 + 50
  · exact chunk_ok 78735 66950 50 258 m (Nat.le_of_not_lt g88) g89 h0
  by_cases g90 : m < 67000 + 50
  · exact chunk_ok 78735 67000 50 258 m (Nat.le_of_not_lt g89) g90 h0
  by_cases g91 : m < 67050 + 50
  · exact chunk_ok 78735 67050 50 259 m (Nat.le_of_not_lt g90) g91 h0
  by_cases g92 : m < 67100 + 50
  · exact chunk_ok 78735 67100 50 259 m (Nat.le_of_not_lt g91) g92 h0
  by_cases g93 : m < 67150 + 50
  · exact chunk_ok 78735 67150 50 259 m (Nat.le_of_not_lt g92) g93 h0
  by_cases g94 : m < 67200 + 50
  · exact chunk_ok 78735 67200 50 259 m (Nat.le_of_not_lt g93) g94 h0
  by_cases g95 : m < 67250 + 50
  · exact chunk_ok 78735 67250 50 259 m (Nat.le_of_not_lt g94) g95 h0
  by_cases g96 : m < 67300 + 50
  · exact chunk_ok 78735 67300 50 259 m (Nat.le_of_not_lt g95) g96 h0
  by_cases g97 : m < 67350 + 50
  · exact chunk_ok 78735 67350 50 259 m (Nat.le_of_not_lt g96) g97 h0
  by_cases g98 : m < 67400 + 50
  · exact chunk_ok 78735 67400 50 259 m (Nat.le_of_not_lt g97) g98 h0
  by_cases g99 : m < 67450 + 50
  · exact chunk_ok 78735 67450 50 259 m (Nat.le_of_not_lt g98) g99 h0
  by_cases g100 : m < 67500 + 50
  · exact chunk_ok 78735 67500 50 259 m (Nat.le_of_not_lt g99) g100 h0
  by_cases g101 : m < 67550 + 50
  · exact chunk_ok 78735 67550 50 259 m (Nat.le_of_not_lt g100) g101 h0
  by_cases g102 : m < 67600 + 50
  · exact chunk_ok 78735 67600 50 260 m (Nat.le_of_not_lt g101) g102 h0
  by_cases g103 : m < 67650 + 50
  · exact chunk_ok 78735 67650 50 260 m (Nat.le_of_not_lt g102) g103 h0
  by_cases g104 : m < 67700 + 50
  · exact chunk_ok 78735 67700 50 260 m (Nat.le_of_not_lt g103) g104 h0
  by_cases g105 : m < 67750 + 50
  · exact chunk_ok 78735 67750 50 260 m (Nat.le_of_not_lt g104) g105 h0
  by_cases g106 : m < 67800 + 50
  · exact chunk_ok 78735 67800 50 260 m (Nat.le_of_not_lt g105) g106 h0
  by_cases g107 : m < 67850 + 50
  · exact chunk_ok 78735 67850 50 260 m (Nat.le_of_not_lt g106) g107 h0
  by_cases g108 : m < 67900 + 50
  · exact chunk_ok 78735 67900 50 260 m (Nat.le_of_not_lt g107) g108 h0
  by_cases g109 : m < 67950 + 50
  · exact chunk_ok 78735 67950 50 260 m (Nat.le_of_not_lt g108) g109 h0
  by_cases g110 : m < 68000 + 50
  · exact chunk_ok 78735 68000 50 260 m (Nat.le_of_not_lt g109) g110 h0
  by_cases g111 : m < 68050 + 50
  · exact chunk_ok 78735 68050 50 260 m (Nat.le_of_not_lt g110) g111 h0
  by_cases g112 : m < 68100 + 50
  · exact chunk_ok 78735 68100 50 261 m (Nat.le_of_not_lt g111) g112 h0
  by_cases g113 : m < 68150 + 50
  · exact chunk_ok 78735 68150 50 261 m (Nat.le_of_not_lt g112) g113 h0
  by_cases g114 : m < 68200 + 50
  · exact chunk_ok 78735 68200 50 261 m (Nat.le_of_not_lt g113) g114 h0
  by_cases g115 : m < 68250 + 50
  · exact chunk_ok 78735 68250 50 261 m (Nat.le_of_not_lt g114) g115 h0
  by_cases g116 : m < 68300 + 50
  · exact chunk_ok 78735 68300 50 261 m (Nat.le_of_not_lt g115) g116 h0
  by_cases g117 : m < 68350 + 50
  · exact chunk_ok 78735 68350 50 261 m (Nat.le_of_not_lt g116) g117 h0
  by_cases g118 : m < 68400 + 50
  · exact chunk_ok 78735 68400 50 261 m (Nat.le_of_not_lt g117) g118 h0
  by_cases g119 : m < 68450 + 50
  · exact chunk_ok 78735 68450 50 261 m (Nat.le_of_not_lt g118) g119 h0
  by_cases g120 : m < 68500 + 50
  · exact chunk_ok 78735 68500 50 261 m (Nat.le_of_not_lt g119) g120 h0
  by_cases g121 : m < 68550 + 50
  · exact chunk_ok 78735 68550 50 261 m (Nat.le_of_not_lt g120) g121 h0
  by_cases g122 : m < 68600 + 50
  · exact chunk_ok 78735 68600 50 262 m (Nat.le_of_not_lt g121) g122 h0
  by_cases g123 : m < 68650 + 50
  · exact chunk_ok 78735 68650 50 262 m (Nat.le_of_not_lt g122) g123 h0
  by_cases g124 : m < 68700 + 50
  · exact chunk_ok 78735 68700 50 262 m (Nat.le_of_not_lt g123) g124 h0
  by_cases g125 : m < 68750 + 50
  · exact chunk_ok 78735 68750 50 262 m (Nat.le_of_not_lt g124) g125 h0
  by_cases g126 : m < 68800 + 50
  · exact chunk_ok 78735 68800 50 262 m (Nat.le_of_not_lt g125) g126 h0
  by_cases g127 : m < 68850 + 50
  · exact chunk_ok 78735 68850 50 262 m (Nat.le_of_not_lt g126) g127 h0
  by_cases g128 : m < 68900 + 50
  · exact chunk_ok 78735 68900 50 262 m (Nat.le_of_not_lt g127) g128 h0
  by_cases g129 : m < 68950 + 50
  · exact chunk_ok 78735 68950 50 262 m (Nat.le_of_not_lt g128) g129 h0
  by_cases g130 : m < 69000 + 50
  · exact chunk_ok 78735 69000 50 262 m (Nat.le_of_not_lt g129) g130 h0
  by_cases g131 : m < 69050 + 50
  · exact chunk_ok 78735 69050 50 262 m (Nat.le_of_not_lt g130) g131 h0
  by_cases g132 : m < 69100 + 50
  · exact chunk_ok 78735 69100 50 262 m (Nat.le_of_not_lt g131) g132 h0
  by_cases g133 : m < 69150 + 50
  · exact chunk_ok 78735 69150 50 263 m (Nat.le_of_not_lt g132) g133 h0
  by_cases g134 : m < 69200 + 50
  · exact chunk_ok 78735 69200 50 263 m (Nat.le_of_not_lt g133) g134 h0
  by_cases g135 : m < 69250 + 50
  · exact chunk_ok 78735 69250 50 263 m (Nat.le_of_not_lt g134) g135 h0
  by_cases g136 : m < 69300 + 50
  · exact chunk_ok 78735 69300 50 263 m (Nat.le_of_not_lt g135) g136 h0
  by_cases g137 : m < 69350 + 50
  · exact chunk_ok 78735 69350 50 263 m (Nat.le_of_not_lt g136) g137 h0
  by_cases g138 : m < 69400 + 50
  · exact chunk_ok 78735 69400 50 263 m (Nat.le_of_not_lt g137) g138 h0
  by_cases g139 : m < 69450 + 50
  · exact chunk_ok 78735 69450 50 263 m (Nat.le_of_not_lt g138) g139 h0
  by_cases g140 : m < 69500 + 50
  · exact chunk_ok 78735 69500 50 263 m (Nat.le_of_not_lt g139) g140 h0
  by_cases g141 : m < 69550 + 50
  · exact chunk_ok 78735 69550 50 263 m (Nat.le_of_not_lt g140) g141 h0
  by_cases g142 : m < 69600 + 50
  · exact chunk_ok 78735 69600 50 263 m (Nat.le_of_not_lt g141) g142 h0
  by_cases g143 : m < 69650 + 50
  · exact chunk_ok 78735 69650 50 264 m (Nat.le_of_not_lt g142) g143 h0
  by_cases g144 : m < 69700 + 50
  · exact chunk_ok 78735 69700 50 264 m (Nat.le_of_not_lt g143) g144 h0
  by_cases g145 : m < 69750 + 50
  · exact chunk_ok 78735 69750 50 264 m (Nat.le_of_not_lt g144) g145 h0
  by_cases g146 : m < 69800 + 50
  · exact chunk_ok 78735 69800 50 264 m (Nat.le_of_not_lt g145) g146 h0
  by_cases g147 : m < 69850 + 50
  · exact chunk_ok 78735 69850 50 264 m (Nat.le_of_not_lt g146) g147 h0
  by_cases g148 : m < 69900 + 50
  · exact chunk_ok 78735 69900 50 264 m (Nat.le_of_not_lt g147) g148 h0
  by_cases g149 : m < 69950 + 50
  · exact chunk_ok 78735 69950 50 264 m (Nat.le_of_not_lt g148) g149 h0
  by_cases g150 : m < 70000 + 50
  · exact chunk_ok 78735 70000 50 264 m (Nat.le_of_not_lt g149) g150 h0
  by_cases g151 : m < 70050 + 50
  · exact chunk_ok 78735 70050 50 264 m (Nat.le_of_not_lt g150) g151 h0
  by_cases g152 : m < 70100 + 50
  · exact chunk_ok 78735 70100 50 264 m (Nat.le_of_not_lt g151) g152 h0
  by_cases g153 : m < 70150 + 50
  · exact chunk_ok 78735 70150 50 264 m (Nat.le_of_not_lt g152) g153 h0
  by_cases g154 : m < 70200 + 50
  · exact chunk_ok 78735 70200 50 265 m (Nat.le_of_not_lt g153) g154 h0
  by_cases g155 : m < 70250 + 50
  · exact chunk_ok 78735 70250 50 265 m (Nat.le_of_not_lt g154) g155 h0
  by_cases g156 : m < 70300 + 50
  · exact chunk_ok 78735 70300 50 265 m (Nat.le_of_not_lt g155) g156 h0
  by_cases g157 : m < 70350 + 50
  · exact chunk_ok 78735 70350 50 265 m (Nat.le_of_not_lt g156) g157 h0
  by_cases g158 : m < 70400 + 50
  · exact chunk_ok 78735 70400 50 265 m (Nat.le_of_not_lt g157) g158 h0
  by_cases g159 : m < 70450 + 50
  · exact chunk_ok 78735 70450 50 265 m (Nat.le_of_not_lt g158) g159 h0
  by_cases g160 : m < 70500 + 50
  · exact chunk_ok 78735 70500 50 265 m (Nat.le_of_not_lt g159) g160 h0
  by_cases g161 : m < 70550 + 50
  · exact chunk_ok 78735 70550 50 265 m (Nat.le_of_not_lt g160) g161 h0
  by_cases g162 : m < 70600 + 50
  · exact chunk_ok 78735 70600 50 265 m (Nat.le_of_not_lt g161) g162 h0
  by_cases g163 : m < 70650 + 50
  · exact chunk_ok 78735 70650 50 265 m (Nat.le_of_not_lt g162) g163 h0
  by_cases g164 : m < 70700 + 50
  · exact chunk_ok 78735 70700 50 265 m (Nat.le_of_not_lt g163) g164 h0
  by_cases g165 : m < 70750 + 50
  · exact chunk_ok 78735 70750 50 266 m (Nat.le_of_not_lt g164) g165 h0
  by_cases g166 : m < 70800 + 50
  · exact chunk_ok 78735 70800 50 266 m (Nat.le_of_not_lt g165) g166 h0
  by_cases g167 : m < 70850 + 50
  · exact chunk_ok 78735 70850 50 266 m (Nat.le_of_not_lt g166) g167 h0
  by_cases g168 : m < 70900 + 50
  · exact chunk_ok 78735 70900 50 266 m (Nat.le_of_not_lt g167) g168 h0
  by_cases g169 : m < 70950 + 50
  · exact chunk_ok 78735 70950 50 266 m (Nat.le_of_not_lt g168) g169 h0
  by_cases g170 : m < 71000 + 50
  · exact chunk_ok 78735 71000 50 266 m (Nat.le_of_not_lt g169) g170 h0
  by_cases g171 : m < 71050 + 50
  · exact chunk_ok 78735 71050 50 266 m (Nat.le_of_not_lt g170) g171 h0
  by_cases g172 : m < 71100 + 50
  · exact chunk_ok 78735 71100 50 266 m (Nat.le_of_not_lt g171) g172 h0
  by_cases g173 : m < 71150 + 50
  · exact chunk_ok 78735 71150 50 266 m (Nat.le_of_not_lt g172) g173 h0
  by_cases g174 : m < 71200 + 50
  · exact chunk_ok 78735 71200 50 266 m (Nat.le_of_not_lt g173) g174 h0
  by_cases g175 : m < 71250 + 50
  · exact chunk_ok 78735 71250 50 267 m (Nat.le_of_not_lt g174) g175 h0
  by_cases g176 : m < 71300 + 50
  · exact chunk_ok 78735 71300 50 267 m (Nat.le_of_not_lt g175) g176 h0
  by_cases g177 : m < 71350 + 50
  · exact chunk_ok 78735 71350 50 267 m (Nat.le_of_not_lt g176) g177 h0
  by_cases g178 : m < 71400 + 50
  · exact chunk_ok 78735 71400 50 267 m (Nat.le_of_not_lt g177) g178 h0
  by_cases g179 : m < 71450 + 50
  · exact chunk_ok 78735 71450 50 267 m (Nat.le_of_not_lt g178) g179 h0
  by_cases g180 : m < 71500 + 50
  · exact chunk_ok 78735 71500 50 267 m (Nat.le_of_not_lt g179) g180 h0
  by_cases g181 : m < 71550 + 50
  · exact chunk_ok 78735 71550 50 267 m (Nat.le_of_not_lt g180) g181 h0
  by_cases g182 : m < 71600 + 50
  · exact chunk_ok 78735 71600 50 267 m (Nat.le_of_not_lt g181) g182 h0
  by_cases g183 : m < 71650 + 50
  · exact chunk_ok 78735 71650 50 267 m (Nat.le_of_not_lt g182) g183 h0
  by_cases g184 : m < 71700 + 50
  · exact chunk_ok 78735 71700 50 267 m (Nat.le_of_not_lt g183) g184 h0
  by_cases g185 : m < 71750 + 50
  · exact chunk_ok 78735 71750 50 267 m (Nat.le_of_not_lt g184) g185 h0
  by_cases g186 : m < 71800 + 50
  · exact chunk_ok 78735 71800 50 268 m (Nat.le_of_not_lt g185) g186 h0
  by_cases g187 : m < 71850 + 50
  · exact chunk_ok 78735 71850 50 268 m (Nat.le_of_not_lt g186) g187 h0
  by_cases g188 : m < 71900 + 50
  · exact chunk_ok 78735 71900 50 268 m (Nat.le_of_not_lt g187) g188 h0
  by_cases g189 : m < 71950 + 50
  · exact chunk_ok 78735 71950 50 268 m (Nat.le_of_not_lt g188) g189 h0
  by_cases g190 : m < 72000 + 50
  · exact chunk_ok 78735 72000 50 268 m (Nat.le_of_not_lt g189) g190 h0
  by_cases g191 : m < 72050 + 50
  · exact chunk_ok 78735 72050 50 268 m (Nat.le_of_not_lt g190) g191 h0
  by_cases g192 : m < 72100 + 50
  · exact chunk_ok 78735 72100 50 268 m (Nat.le_of_not_lt g191) g192 h0
  by_cases g193 : m < 72150 + 50
  · exact chunk_ok 78735 72150 50 268 m (Nat.le_of_not_lt g192) g193 h0
  by_cases g194 : m < 72200 + 50
  · exact chunk_ok 78735 72200 50 268 m (Nat.le_of_not_lt g193) g194 h0
  by_cases g195 : m < 72250 + 50
  · exact chunk_ok 78735 72250 50 268 m (Nat.le_of_not_lt g194) g195 h0
  by_cases g196 : m < 72300 + 50
  · exact chunk_ok 78735 72300 50 268 m (Nat.le_of_not_lt g195) g196 h0
  by_cases g197 : m < 72350 + 50
  · exact chunk_ok 78735 72350 50 269 m (Nat.le_of_not_lt g196) g197 h0
  by_cases g198 : m < 72400 + 50
  · exact chunk_ok 78735 72400 50 269 m (Nat.le_of_not_lt g197) g198 h0
  by_cases g199 : m < 72450 + 50
  · exact chunk_ok 78735 72450 50 269 m (Nat.le_of_not_lt g198) g199 h0
  by_cases g200 : m < 72500 + 50
  · exact chunk_ok 78735 72500 50 269 m (Nat.le_of_not_lt g199) g200 h0
  by_cases g201 : m < 72550 + 50
  · exact chunk_ok 78735 72550 50 269 m (Nat.le_of_not_lt g200) g201 h0
  by_cases g202 : m < 72600 + 50
  · exact chunk_ok 78735 72600 50 269 m (Nat.le_of_not_lt g201) g202 h0
  by_cases g203 : m < 72650 + 50
  · exact chunk_ok 78735 72650 50 269 m (Nat.le_of_not_lt g202) g203 h0
  by_cases g204 : m < 72700 + 50
  · exact chunk_ok 78735 72700 50 269 m (Nat.le_of_not_lt g203) g204 h0
  by_cases g205 : m < 72750 + 50
  · exact chunk_ok 78735 72750 50 269 m (Nat.le_of_not_lt g204) g205 h0
  by_cases g206 : m < 72800 + 50
  · exact chunk_ok 78735 72800 50 269 m (Nat.le_of_not_lt g205) g206 h0
  by_cases g207 : m < 72850 + 50
  · exact chunk_ok 78735 72850 50 269 m (Nat.le_of_not_lt g206) g207 h0
  by_cases g208 : m < 72900 + 50
  · exact chunk_ok 78735 72900 50 270 m (Nat.le_of_not_lt g207) g208 h0
  by_cases g209 : m < 72950 + 50
  · exact chunk_ok 78735 72950 50 270 m (Nat.le_of_not_lt g208) g209 h0
  by_cases g210 : m < 73000 + 50
  · exact chunk_ok 78735 73000 50 270 m (Nat.le_of_not_lt g209) g210 h0
  by_cases g211 : m < 73050 + 50
  · exact chunk_ok 78735 73050 50 270 m (Nat.le_of_not_lt g210) g211 h0
  by_cases g212 : m < 73100 + 50
  · exact chunk_ok 78735 73100 50 270 m (Nat.le_of_not_lt g211) g212 h0
  by_cases g213 : m < 73150 + 50
  · exact chunk_ok 78735 73150 50 270 m (Nat.le_of_not_lt g212) g213 h0
  by_cases g214 : m < 73200 + 50
  · exact chunk_ok 78735 73200 50 270 m (Nat.le_of_not_lt g213) g214 h0
  by_cases g215 : m < 73250 + 50
  · exact chunk_ok 78735 73250 50 270 m (Nat.le_of_not_lt g214) g215 h0
  by_cases g216 : m < 73300 + 50
  · exact chunk_ok 78735 73300 50 270 m (Nat.le_of_not_lt g215) g216 h0
  by_cases g217 : m < 73350 + 50
  · exact chunk_ok 78735 73350 50 270 m (Nat.le_of_not_lt g216) g217 h0
  by_cases g218 : m < 73400 + 50
  · exact chunk_ok 78735 73400 50 271 m (Nat.le_of_not_lt g217) g218 h0
  by_cases g219 : m < 73450 + 50
  · exact chunk_ok 78735 73450 50 271 m (Nat.le_of_not_lt g218) g219 h0
  by_cases g220 : m < 73500 + 50
  · exact chunk_ok 78735 73500 50 271 m (Nat.le_of_not_lt g219) g220 h0
  by_cases g221 : m < 73550 + 50
  · exact chunk_ok 78735 73550 50 271 m (Nat.le_of_not_lt g220) g221 h0
  by_cases g222 : m < 73600 + 50
  · exact chunk_ok 78735 73600 50 271 m (Nat.le_of_not_lt g221) g222 h0
  by_cases g223 : m < 73650 + 50
  · exact chunk_ok 78735 73650 50 271 m (Nat.le_of_not_lt g222) g223 h0
  by_cases g224 : m < 73700 + 50
  · exact chunk_ok 78735 73700 50 271 m (Nat.le_of_not_lt g223) g224 h0
  by_cases g225 : m < 73750 + 50
  · exact chunk_ok 78735 73750 50 271 m (Nat.le_of_not_lt g224) g225 h0
  by_cases g226 : m < 73800 + 50
  · exact chunk_ok 78735 73800 50 271 m (Nat.le_of_not_lt g225) g226 h0
  by_cases g227 : m < 73850 + 50
  · exact chunk_ok 78735 73850 50 271 m (Nat.le_of_not_lt g226) g227 h0
  by_cases g228 : m < 73900 + 50
  · exact chunk_ok 78735 73900 50 271 m (Nat.le_of_not_lt g227) g228 h0
  by_cases g229 : m < 73950 + 50
  · exact chunk_ok 78735 73950 50 272 m (Nat.le_of_not_lt g228) g229 h0
  by_cases g230 : m < 74000 + 50
  · exact chunk_ok 78735 74000 50 272 m (Nat.le_of_not_lt g229) g230 h0
  by_cases g231 : m < 74050 + 50
  · exact chunk_ok 78735 74050 50 272 m (Nat.le_of_not_lt g230) g231 h0
  by_cases g232 : m < 74100 + 50
  · exact chunk_ok 78735 74100 50 272 m (Nat.le_of_not_lt g231) g232 h0
  by_cases g233 : m < 74150 + 50
  · exact chunk_ok 78735 74150 50 272 m (Nat.le_of_not_lt g232) g233 h0
  by_cases g234 : m < 74200 + 50
  · exact chunk_ok 78735 74200 50 272 m (Nat.le_of_not_lt g233) g234 h0
  by_cases g235 : m < 74250 + 50
  · exact chunk_ok 78735 74250 50 272 m (Nat.le_of_not_lt g234) g235 h0
  by_cases g236 : m < 74300 + 50
  · exact chunk_ok 78735 74300 50 272 m (Nat.le_of_not_lt g235) g236 h0
  by_cases g237 : m < 74350 + 50
  · exact chunk_ok 78735 74350 50 272 m (Nat.le_of_not_lt g236) g237 h0
  by_cases g238 : m < 74400 + 50
  · exact chunk_ok 78735 74400 50 272 m (Nat.le_of_not_lt g237) g238 h0
  by_cases g239 : m < 74450 + 50
  · exact chunk_ok 78735 74450 50 272 m (Nat.le_of_not_lt g238) g239 h0
  by_cases g240 : m < 74500 + 50
  · exact chunk_ok 78735 74500 50 273 m (Nat.le_of_not_lt g239) g240 h0
  by_cases g241 : m < 74550 + 50
  · exact chunk_ok 78735 74550 50 273 m (Nat.le_of_not_lt g240) g241 h0
  by_cases g242 : m < 74600 + 50
  · exact chunk_ok 78735 74600 50 273 m (Nat.le_of_not_lt g241) g242 h0
  by_cases g243 : m < 74650 + 50
  · exact chunk_ok 78735 74650 50 273 m (Nat.le_of_not_lt g242) g243 h0
  by_cases g244 : m < 74700 + 50
  · exact chunk_ok 78735 74700 50 273 m (Nat.le_of_not_lt g243) g244 h0
  by_cases g245 : m < 74750 + 50
  · exact chunk_ok 78735 74750 50 273 m (Nat.le_of_not_lt g244) g245 h0
  by_cases g246 : m < 74800 + 50
  · exact chunk_ok 78735 74800 50 273 m (Nat.le_of_not_lt g245) g246 h0
  by_cases g247 : m < 74850 + 50
  · exact chunk_ok 78735 74850 50 273 m (Nat.le_of_not_lt g246) g247 h0
  by_cases g248 : m < 74900 + 50
  · exact chunk_ok 78735 74900 50 273 m (Nat.le_of_not_lt g247) g248 h0
  exact chunk_ok 78735 74950 50 273 m (Nat.le_of_not_lt g248) (lt_of_lt_of_eq hhi (by norm_num)) h0

set_option maxHeartbeats 0 in
/-- `[75000, 87500)`, one kernel-evaluated chunk per branch, checked one after another. -/
theorem part6 (m : ℕ) (h0 : 0 < m) (hlo : 75000 ≤ m) (hhi : m < 87500) :
    digitProductSum m < 78735 := by
  by_cases g0 : m < 75000 + 50
  · exact chunk_ok 78735 75000 50 273 m hlo g0 h0
  by_cases g1 : m < 75050 + 50
  · exact chunk_ok 78735 75050 50 274 m (Nat.le_of_not_lt g0) g1 h0
  by_cases g2 : m < 75100 + 50
  · exact chunk_ok 78735 75100 50 274 m (Nat.le_of_not_lt g1) g2 h0
  by_cases g3 : m < 75150 + 50
  · exact chunk_ok 78735 75150 50 274 m (Nat.le_of_not_lt g2) g3 h0
  by_cases g4 : m < 75200 + 50
  · exact chunk_ok 78735 75200 50 274 m (Nat.le_of_not_lt g3) g4 h0
  by_cases g5 : m < 75250 + 50
  · exact chunk_ok 78735 75250 50 274 m (Nat.le_of_not_lt g4) g5 h0
  by_cases g6 : m < 75300 + 50
  · exact chunk_ok 78735 75300 50 274 m (Nat.le_of_not_lt g5) g6 h0
  by_cases g7 : m < 75350 + 50
  · exact chunk_ok 78735 75350 50 274 m (Nat.le_of_not_lt g6) g7 h0
  by_cases g8 : m < 75400 + 50
  · exact chunk_ok 78735 75400 50 274 m (Nat.le_of_not_lt g7) g8 h0
  by_cases g9 : m < 75450 + 50
  · exact chunk_ok 78735 75450 50 274 m (Nat.le_of_not_lt g8) g9 h0
  by_cases g10 : m < 75500 + 50
  · exact chunk_ok 78735 75500 50 274 m (Nat.le_of_not_lt g9) g10 h0
  by_cases g11 : m < 75550 + 50
  · exact chunk_ok 78735 75550 50 274 m (Nat.le_of_not_lt g10) g11 h0
  by_cases g12 : m < 75600 + 50
  · exact chunk_ok 78735 75600 50 275 m (Nat.le_of_not_lt g11) g12 h0
  by_cases g13 : m < 75650 + 50
  · exact chunk_ok 78735 75650 50 275 m (Nat.le_of_not_lt g12) g13 h0
  by_cases g14 : m < 75700 + 50
  · exact chunk_ok 78735 75700 50 275 m (Nat.le_of_not_lt g13) g14 h0
  by_cases g15 : m < 75750 + 50
  · exact chunk_ok 78735 75750 50 275 m (Nat.le_of_not_lt g14) g15 h0
  by_cases g16 : m < 75800 + 50
  · exact chunk_ok 78735 75800 50 275 m (Nat.le_of_not_lt g15) g16 h0
  by_cases g17 : m < 75850 + 50
  · exact chunk_ok 78735 75850 50 275 m (Nat.le_of_not_lt g16) g17 h0
  by_cases g18 : m < 75900 + 50
  · exact chunk_ok 78735 75900 50 275 m (Nat.le_of_not_lt g17) g18 h0
  by_cases g19 : m < 75950 + 50
  · exact chunk_ok 78735 75950 50 275 m (Nat.le_of_not_lt g18) g19 h0
  by_cases g20 : m < 76000 + 50
  · exact chunk_ok 78735 76000 50 275 m (Nat.le_of_not_lt g19) g20 h0
  by_cases g21 : m < 76050 + 50
  · exact chunk_ok 78735 76050 50 275 m (Nat.le_of_not_lt g20) g21 h0
  by_cases g22 : m < 76100 + 50
  · exact chunk_ok 78735 76100 50 275 m (Nat.le_of_not_lt g21) g22 h0
  by_cases g23 : m < 76150 + 50
  · exact chunk_ok 78735 76150 50 276 m (Nat.le_of_not_lt g22) g23 h0
  by_cases g24 : m < 76200 + 50
  · exact chunk_ok 78735 76200 50 276 m (Nat.le_of_not_lt g23) g24 h0
  by_cases g25 : m < 76250 + 50
  · exact chunk_ok 78735 76250 50 276 m (Nat.le_of_not_lt g24) g25 h0
  by_cases g26 : m < 76300 + 50
  · exact chunk_ok 78735 76300 50 276 m (Nat.le_of_not_lt g25) g26 h0
  by_cases g27 : m < 76350 + 50
  · exact chunk_ok 78735 76350 50 276 m (Nat.le_of_not_lt g26) g27 h0
  by_cases g28 : m < 76400 + 50
  · exact chunk_ok 78735 76400 50 276 m (Nat.le_of_not_lt g27) g28 h0
  by_cases g29 : m < 76450 + 50
  · exact chunk_ok 78735 76450 50 276 m (Nat.le_of_not_lt g28) g29 h0
  by_cases g30 : m < 76500 + 50
  · exact chunk_ok 78735 76500 50 276 m (Nat.le_of_not_lt g29) g30 h0
  by_cases g31 : m < 76550 + 50
  · exact chunk_ok 78735 76550 50 276 m (Nat.le_of_not_lt g30) g31 h0
  by_cases g32 : m < 76600 + 50
  · exact chunk_ok 78735 76600 50 276 m (Nat.le_of_not_lt g31) g32 h0
  by_cases g33 : m < 76650 + 50
  · exact chunk_ok 78735 76650 50 276 m (Nat.le_of_not_lt g32) g33 h0
  by_cases g34 : m < 76700 + 50
  · exact chunk_ok 78735 76700 50 277 m (Nat.le_of_not_lt g33) g34 h0
  by_cases g35 : m < 76750 + 50
  · exact chunk_ok 78735 76750 50 277 m (Nat.le_of_not_lt g34) g35 h0
  by_cases g36 : m < 76800 + 50
  · exact chunk_ok 78735 76800 50 277 m (Nat.le_of_not_lt g35) g36 h0
  by_cases g37 : m < 76850 + 50
  · exact chunk_ok 78735 76850 50 277 m (Nat.le_of_not_lt g36) g37 h0
  by_cases g38 : m < 76900 + 50
  · exact chunk_ok 78735 76900 50 277 m (Nat.le_of_not_lt g37) g38 h0
  by_cases g39 : m < 76950 + 50
  · exact chunk_ok 78735 76950 50 277 m (Nat.le_of_not_lt g38) g39 h0
  by_cases g40 : m < 77000 + 50
  · exact chunk_ok 78735 77000 50 277 m (Nat.le_of_not_lt g39) g40 h0
  by_cases g41 : m < 77050 + 50
  · exact chunk_ok 78735 77050 50 277 m (Nat.le_of_not_lt g40) g41 h0
  by_cases g42 : m < 77100 + 50
  · exact chunk_ok 78735 77100 50 277 m (Nat.le_of_not_lt g41) g42 h0
  by_cases g43 : m < 77150 + 50
  · exact chunk_ok 78735 77150 50 277 m (Nat.le_of_not_lt g42) g43 h0
  by_cases g44 : m < 77200 + 50
  · exact chunk_ok 78735 77200 50 277 m (Nat.le_of_not_lt g43) g44 h0
  by_cases g45 : m < 77250 + 50
  · exact chunk_ok 78735 77250 50 278 m (Nat.le_of_not_lt g44) g45 h0
  by_cases g46 : m < 77300 + 50
  · exact chunk_ok 78735 77300 50 278 m (Nat.le_of_not_lt g45) g46 h0
  by_cases g47 : m < 77350 + 50
  · exact chunk_ok 78735 77350 50 278 m (Nat.le_of_not_lt g46) g47 h0
  by_cases g48 : m < 77400 + 50
  · exact chunk_ok 78735 77400 50 278 m (Nat.le_of_not_lt g47) g48 h0
  by_cases g49 : m < 77450 + 50
  · exact chunk_ok 78735 77450 50 278 m (Nat.le_of_not_lt g48) g49 h0
  by_cases g50 : m < 77500 + 50
  · exact chunk_ok 78735 77500 50 278 m (Nat.le_of_not_lt g49) g50 h0
  by_cases g51 : m < 77550 + 50
  · exact chunk_ok 78735 77550 50 278 m (Nat.le_of_not_lt g50) g51 h0
  by_cases g52 : m < 77600 + 50
  · exact chunk_ok 78735 77600 50 278 m (Nat.le_of_not_lt g51) g52 h0
  by_cases g53 : m < 77650 + 50
  · exact chunk_ok 78735 77650 50 278 m (Nat.le_of_not_lt g52) g53 h0
  by_cases g54 : m < 77700 + 50
  · exact chunk_ok 78735 77700 50 278 m (Nat.le_of_not_lt g53) g54 h0
  by_cases g55 : m < 77750 + 50
  · exact chunk_ok 78735 77750 50 278 m (Nat.le_of_not_lt g54) g55 h0
  by_cases g56 : m < 77800 + 50
  · exact chunk_ok 78735 77800 50 279 m (Nat.le_of_not_lt g55) g56 h0
  by_cases g57 : m < 77850 + 50
  · exact chunk_ok 78735 77850 50 279 m (Nat.le_of_not_lt g56) g57 h0
  by_cases g58 : m < 77900 + 50
  · exact chunk_ok 78735 77900 50 279 m (Nat.le_of_not_lt g57) g58 h0
  by_cases g59 : m < 77950 + 50
  · exact chunk_ok 78735 77950 50 279 m (Nat.le_of_not_lt g58) g59 h0
  by_cases g60 : m < 78000 + 50
  · exact chunk_ok 78735 78000 50 279 m (Nat.le_of_not_lt g59) g60 h0
  by_cases g61 : m < 78050 + 50
  · exact chunk_ok 78735 78050 50 279 m (Nat.le_of_not_lt g60) g61 h0
  by_cases g62 : m < 78100 + 50
  · exact chunk_ok 78735 78100 50 279 m (Nat.le_of_not_lt g61) g62 h0
  by_cases g63 : m < 78150 + 50
  · exact chunk_ok 78735 78150 50 279 m (Nat.le_of_not_lt g62) g63 h0
  by_cases g64 : m < 78200 + 50
  · exact chunk_ok 78735 78200 50 279 m (Nat.le_of_not_lt g63) g64 h0
  by_cases g65 : m < 78250 + 50
  · exact chunk_ok 78735 78250 50 279 m (Nat.le_of_not_lt g64) g65 h0
  by_cases g66 : m < 78300 + 50
  · exact chunk_ok 78735 78300 50 279 m (Nat.le_of_not_lt g65) g66 h0
  by_cases g67 : m < 78350 + 50
  · exact chunk_ok 78735 78350 50 279 m (Nat.le_of_not_lt g66) g67 h0
  by_cases g68 : m < 78400 + 50
  · exact chunk_ok 78735 78400 50 280 m (Nat.le_of_not_lt g67) g68 h0
  by_cases g69 : m < 78450 + 50
  · exact chunk_ok 78735 78450 50 280 m (Nat.le_of_not_lt g68) g69 h0
  by_cases g70 : m < 78500 + 50
  · exact chunk_ok 78735 78500 50 280 m (Nat.le_of_not_lt g69) g70 h0
  by_cases g71 : m < 78550 + 50
  · exact chunk_ok 78735 78550 50 280 m (Nat.le_of_not_lt g70) g71 h0
  by_cases g72 : m < 78600 + 50
  · exact chunk_ok 78735 78600 50 280 m (Nat.le_of_not_lt g71) g72 h0
  by_cases g73 : m < 78650 + 50
  · exact chunk_ok 78735 78650 50 280 m (Nat.le_of_not_lt g72) g73 h0
  by_cases g74 : m < 78700 + 50
  · exact chunk_ok 78735 78700 50 280 m (Nat.le_of_not_lt g73) g74 h0
  by_cases g75 : m < 78750 + 50
  · exact chunk_ok 78735 78750 50 280 m (Nat.le_of_not_lt g74) g75 h0
  by_cases g76 : m < 78800 + 50
  · exact chunk_ok 78735 78800 50 280 m (Nat.le_of_not_lt g75) g76 h0
  by_cases g77 : m < 78850 + 50
  · exact chunk_ok 78735 78850 50 280 m (Nat.le_of_not_lt g76) g77 h0
  by_cases g78 : m < 78900 + 50
  · exact chunk_ok 78735 78900 50 280 m (Nat.le_of_not_lt g77) g78 h0
  by_cases g79 : m < 78950 + 50
  · exact chunk_ok 78735 78950 50 281 m (Nat.le_of_not_lt g78) g79 h0
  by_cases g80 : m < 79000 + 50
  · exact chunk_ok 78735 79000 50 281 m (Nat.le_of_not_lt g79) g80 h0
  by_cases g81 : m < 79050 + 50
  · exact chunk_ok 78735 79050 50 281 m (Nat.le_of_not_lt g80) g81 h0
  by_cases g82 : m < 79100 + 50
  · exact chunk_ok 78735 79100 50 281 m (Nat.le_of_not_lt g81) g82 h0
  by_cases g83 : m < 79150 + 50
  · exact chunk_ok 78735 79150 50 281 m (Nat.le_of_not_lt g82) g83 h0
  by_cases g84 : m < 79200 + 50
  · exact chunk_ok 78735 79200 50 281 m (Nat.le_of_not_lt g83) g84 h0
  by_cases g85 : m < 79250 + 50
  · exact chunk_ok 78735 79250 50 281 m (Nat.le_of_not_lt g84) g85 h0
  by_cases g86 : m < 79300 + 50
  · exact chunk_ok 78735 79300 50 281 m (Nat.le_of_not_lt g85) g86 h0
  by_cases g87 : m < 79350 + 50
  · exact chunk_ok 78735 79350 50 281 m (Nat.le_of_not_lt g86) g87 h0
  by_cases g88 : m < 79400 + 50
  · exact chunk_ok 78735 79400 50 281 m (Nat.le_of_not_lt g87) g88 h0
  by_cases g89 : m < 79450 + 50
  · exact chunk_ok 78735 79450 50 281 m (Nat.le_of_not_lt g88) g89 h0
  by_cases g90 : m < 79500 + 50
  · exact chunk_ok 78735 79500 50 282 m (Nat.le_of_not_lt g89) g90 h0
  by_cases g91 : m < 79550 + 50
  · exact chunk_ok 78735 79550 50 282 m (Nat.le_of_not_lt g90) g91 h0
  by_cases g92 : m < 79600 + 50
  · exact chunk_ok 78735 79600 50 282 m (Nat.le_of_not_lt g91) g92 h0
  by_cases g93 : m < 79650 + 50
  · exact chunk_ok 78735 79650 50 282 m (Nat.le_of_not_lt g92) g93 h0
  by_cases g94 : m < 79700 + 50
  · exact chunk_ok 78735 79700 50 282 m (Nat.le_of_not_lt g93) g94 h0
  by_cases g95 : m < 79750 + 50
  · exact chunk_ok 78735 79750 50 282 m (Nat.le_of_not_lt g94) g95 h0
  by_cases g96 : m < 79800 + 50
  · exact chunk_ok 78735 79800 50 282 m (Nat.le_of_not_lt g95) g96 h0
  by_cases g97 : m < 79850 + 50
  · exact chunk_ok 78735 79850 50 282 m (Nat.le_of_not_lt g96) g97 h0
  by_cases g98 : m < 79900 + 50
  · exact chunk_ok 78735 79900 50 282 m (Nat.le_of_not_lt g97) g98 h0
  by_cases g99 : m < 79950 + 50
  · exact chunk_ok 78735 79950 50 282 m (Nat.le_of_not_lt g98) g99 h0
  by_cases g100 : m < 80000 + 50
  · exact chunk_ok 78735 80000 50 282 m (Nat.le_of_not_lt g99) g100 h0
  by_cases g101 : m < 80050 + 50
  · exact chunk_ok 78735 80050 50 283 m (Nat.le_of_not_lt g100) g101 h0
  by_cases g102 : m < 80100 + 50
  · exact chunk_ok 78735 80100 50 283 m (Nat.le_of_not_lt g101) g102 h0
  by_cases g103 : m < 80150 + 50
  · exact chunk_ok 78735 80150 50 283 m (Nat.le_of_not_lt g102) g103 h0
  by_cases g104 : m < 80200 + 50
  · exact chunk_ok 78735 80200 50 283 m (Nat.le_of_not_lt g103) g104 h0
  by_cases g105 : m < 80250 + 50
  · exact chunk_ok 78735 80250 50 283 m (Nat.le_of_not_lt g104) g105 h0
  by_cases g106 : m < 80300 + 50
  · exact chunk_ok 78735 80300 50 283 m (Nat.le_of_not_lt g105) g106 h0
  by_cases g107 : m < 80350 + 50
  · exact chunk_ok 78735 80350 50 283 m (Nat.le_of_not_lt g106) g107 h0
  by_cases g108 : m < 80400 + 50
  · exact chunk_ok 78735 80400 50 283 m (Nat.le_of_not_lt g107) g108 h0
  by_cases g109 : m < 80450 + 50
  · exact chunk_ok 78735 80450 50 283 m (Nat.le_of_not_lt g108) g109 h0
  by_cases g110 : m < 80500 + 50
  · exact chunk_ok 78735 80500 50 283 m (Nat.le_of_not_lt g109) g110 h0
  by_cases g111 : m < 80550 + 50
  · exact chunk_ok 78735 80550 50 283 m (Nat.le_of_not_lt g110) g111 h0
  by_cases g112 : m < 80600 + 50
  · exact chunk_ok 78735 80600 50 283 m (Nat.le_of_not_lt g111) g112 h0
  by_cases g113 : m < 80650 + 50
  · exact chunk_ok 78735 80650 50 284 m (Nat.le_of_not_lt g112) g113 h0
  by_cases g114 : m < 80700 + 50
  · exact chunk_ok 78735 80700 50 284 m (Nat.le_of_not_lt g113) g114 h0
  by_cases g115 : m < 80750 + 50
  · exact chunk_ok 78735 80750 50 284 m (Nat.le_of_not_lt g114) g115 h0
  by_cases g116 : m < 80800 + 50
  · exact chunk_ok 78735 80800 50 284 m (Nat.le_of_not_lt g115) g116 h0
  by_cases g117 : m < 80850 + 50
  · exact chunk_ok 78735 80850 50 284 m (Nat.le_of_not_lt g116) g117 h0
  by_cases g118 : m < 80900 + 50
  · exact chunk_ok 78735 80900 50 284 m (Nat.le_of_not_lt g117) g118 h0
  by_cases g119 : m < 80950 + 50
  · exact chunk_ok 78735 80950 50 284 m (Nat.le_of_not_lt g118) g119 h0
  by_cases g120 : m < 81000 + 50
  · exact chunk_ok 78735 81000 50 284 m (Nat.le_of_not_lt g119) g120 h0
  by_cases g121 : m < 81050 + 50
  · exact chunk_ok 78735 81050 50 284 m (Nat.le_of_not_lt g120) g121 h0
  by_cases g122 : m < 81100 + 50
  · exact chunk_ok 78735 81100 50 284 m (Nat.le_of_not_lt g121) g122 h0
  by_cases g123 : m < 81150 + 50
  · exact chunk_ok 78735 81150 50 284 m (Nat.le_of_not_lt g122) g123 h0
  by_cases g124 : m < 81200 + 50
  · exact chunk_ok 78735 81200 50 285 m (Nat.le_of_not_lt g123) g124 h0
  by_cases g125 : m < 81250 + 50
  · exact chunk_ok 78735 81250 50 285 m (Nat.le_of_not_lt g124) g125 h0
  by_cases g126 : m < 81300 + 50
  · exact chunk_ok 78735 81300 50 285 m (Nat.le_of_not_lt g125) g126 h0
  by_cases g127 : m < 81350 + 50
  · exact chunk_ok 78735 81350 50 285 m (Nat.le_of_not_lt g126) g127 h0
  by_cases g128 : m < 81400 + 50
  · exact chunk_ok 78735 81400 50 285 m (Nat.le_of_not_lt g127) g128 h0
  by_cases g129 : m < 81450 + 50
  · exact chunk_ok 78735 81450 50 285 m (Nat.le_of_not_lt g128) g129 h0
  by_cases g130 : m < 81500 + 50
  · exact chunk_ok 78735 81500 50 285 m (Nat.le_of_not_lt g129) g130 h0
  by_cases g131 : m < 81550 + 50
  · exact chunk_ok 78735 81550 50 285 m (Nat.le_of_not_lt g130) g131 h0
  by_cases g132 : m < 81600 + 50
  · exact chunk_ok 78735 81600 50 285 m (Nat.le_of_not_lt g131) g132 h0
  by_cases g133 : m < 81650 + 50
  · exact chunk_ok 78735 81650 50 285 m (Nat.le_of_not_lt g132) g133 h0
  by_cases g134 : m < 81700 + 50
  · exact chunk_ok 78735 81700 50 285 m (Nat.le_of_not_lt g133) g134 h0
  by_cases g135 : m < 81750 + 50
  · exact chunk_ok 78735 81750 50 286 m (Nat.le_of_not_lt g134) g135 h0
  by_cases g136 : m < 81800 + 50
  · exact chunk_ok 78735 81800 50 286 m (Nat.le_of_not_lt g135) g136 h0
  by_cases g137 : m < 81850 + 50
  · exact chunk_ok 78735 81850 50 286 m (Nat.le_of_not_lt g136) g137 h0
  by_cases g138 : m < 81900 + 50
  · exact chunk_ok 78735 81900 50 286 m (Nat.le_of_not_lt g137) g138 h0
  by_cases g139 : m < 81950 + 50
  · exact chunk_ok 78735 81950 50 286 m (Nat.le_of_not_lt g138) g139 h0
  by_cases g140 : m < 82000 + 50
  · exact chunk_ok 78735 82000 50 286 m (Nat.le_of_not_lt g139) g140 h0
  by_cases g141 : m < 82050 + 50
  · exact chunk_ok 78735 82050 50 286 m (Nat.le_of_not_lt g140) g141 h0
  by_cases g142 : m < 82100 + 50
  · exact chunk_ok 78735 82100 50 286 m (Nat.le_of_not_lt g141) g142 h0
  by_cases g143 : m < 82150 + 50
  · exact chunk_ok 78735 82150 50 286 m (Nat.le_of_not_lt g142) g143 h0
  by_cases g144 : m < 82200 + 50
  · exact chunk_ok 78735 82200 50 286 m (Nat.le_of_not_lt g143) g144 h0
  by_cases g145 : m < 82250 + 50
  · exact chunk_ok 78735 82250 50 286 m (Nat.le_of_not_lt g144) g145 h0
  by_cases g146 : m < 82300 + 50
  · exact chunk_ok 78735 82300 50 286 m (Nat.le_of_not_lt g145) g146 h0
  by_cases g147 : m < 82350 + 50
  · exact chunk_ok 78735 82350 50 287 m (Nat.le_of_not_lt g146) g147 h0
  by_cases g148 : m < 82400 + 50
  · exact chunk_ok 78735 82400 50 287 m (Nat.le_of_not_lt g147) g148 h0
  by_cases g149 : m < 82450 + 50
  · exact chunk_ok 78735 82450 50 287 m (Nat.le_of_not_lt g148) g149 h0
  by_cases g150 : m < 82500 + 50
  · exact chunk_ok 78735 82500 50 287 m (Nat.le_of_not_lt g149) g150 h0
  by_cases g151 : m < 82550 + 50
  · exact chunk_ok 78735 82550 50 287 m (Nat.le_of_not_lt g150) g151 h0
  by_cases g152 : m < 82600 + 50
  · exact chunk_ok 78735 82600 50 287 m (Nat.le_of_not_lt g151) g152 h0
  by_cases g153 : m < 82650 + 50
  · exact chunk_ok 78735 82650 50 287 m (Nat.le_of_not_lt g152) g153 h0
  by_cases g154 : m < 82700 + 50
  · exact chunk_ok 78735 82700 50 287 m (Nat.le_of_not_lt g153) g154 h0
  by_cases g155 : m < 82750 + 50
  · exact chunk_ok 78735 82750 50 287 m (Nat.le_of_not_lt g154) g155 h0
  by_cases g156 : m < 82800 + 50
  · exact chunk_ok 78735 82800 50 287 m (Nat.le_of_not_lt g155) g156 h0
  by_cases g157 : m < 82850 + 50
  · exact chunk_ok 78735 82850 50 287 m (Nat.le_of_not_lt g156) g157 h0
  by_cases g158 : m < 82900 + 50
  · exact chunk_ok 78735 82900 50 288 m (Nat.le_of_not_lt g157) g158 h0
  by_cases g159 : m < 82950 + 50
  · exact chunk_ok 78735 82950 50 288 m (Nat.le_of_not_lt g158) g159 h0
  by_cases g160 : m < 83000 + 50
  · exact chunk_ok 78735 83000 50 288 m (Nat.le_of_not_lt g159) g160 h0
  by_cases g161 : m < 83050 + 50
  · exact chunk_ok 78735 83050 50 288 m (Nat.le_of_not_lt g160) g161 h0
  by_cases g162 : m < 83100 + 50
  · exact chunk_ok 78735 83100 50 288 m (Nat.le_of_not_lt g161) g162 h0
  by_cases g163 : m < 83150 + 50
  · exact chunk_ok 78735 83150 50 288 m (Nat.le_of_not_lt g162) g163 h0
  by_cases g164 : m < 83200 + 50
  · exact chunk_ok 78735 83200 50 288 m (Nat.le_of_not_lt g163) g164 h0
  by_cases g165 : m < 83250 + 50
  · exact chunk_ok 78735 83250 50 288 m (Nat.le_of_not_lt g164) g165 h0
  by_cases g166 : m < 83300 + 50
  · exact chunk_ok 78735 83300 50 288 m (Nat.le_of_not_lt g165) g166 h0
  by_cases g167 : m < 83350 + 50
  · exact chunk_ok 78735 83350 50 288 m (Nat.le_of_not_lt g166) g167 h0
  by_cases g168 : m < 83400 + 50
  · exact chunk_ok 78735 83400 50 288 m (Nat.le_of_not_lt g167) g168 h0
  by_cases g169 : m < 83450 + 50
  · exact chunk_ok 78735 83450 50 288 m (Nat.le_of_not_lt g168) g169 h0
  by_cases g170 : m < 83500 + 50
  · exact chunk_ok 78735 83500 50 289 m (Nat.le_of_not_lt g169) g170 h0
  by_cases g171 : m < 83550 + 50
  · exact chunk_ok 78735 83550 50 289 m (Nat.le_of_not_lt g170) g171 h0
  by_cases g172 : m < 83600 + 50
  · exact chunk_ok 78735 83600 50 289 m (Nat.le_of_not_lt g171) g172 h0
  by_cases g173 : m < 83650 + 50
  · exact chunk_ok 78735 83650 50 289 m (Nat.le_of_not_lt g172) g173 h0
  by_cases g174 : m < 83700 + 50
  · exact chunk_ok 78735 83700 50 289 m (Nat.le_of_not_lt g173) g174 h0
  by_cases g175 : m < 83750 + 50
  · exact chunk_ok 78735 83750 50 289 m (Nat.le_of_not_lt g174) g175 h0
  by_cases g176 : m < 83800 + 50
  · exact chunk_ok 78735 83800 50 289 m (Nat.le_of_not_lt g175) g176 h0
  by_cases g177 : m < 83850 + 50
  · exact chunk_ok 78735 83850 50 289 m (Nat.le_of_not_lt g176) g177 h0
  by_cases g178 : m < 83900 + 50
  · exact chunk_ok 78735 83900 50 289 m (Nat.le_of_not_lt g177) g178 h0
  by_cases g179 : m < 83950 + 50
  · exact chunk_ok 78735 83950 50 289 m (Nat.le_of_not_lt g178) g179 h0
  by_cases g180 : m < 84000 + 50
  · exact chunk_ok 78735 84000 50 289 m (Nat.le_of_not_lt g179) g180 h0
  by_cases g181 : m < 84050 + 50
  · exact chunk_ok 78735 84050 50 289 m (Nat.le_of_not_lt g180) g181 h0
  by_cases g182 : m < 84100 + 50
  · exact chunk_ok 78735 84100 50 290 m (Nat.le_of_not_lt g181) g182 h0
  by_cases g183 : m < 84150 + 50
  · exact chunk_ok 78735 84150 50 290 m (Nat.le_of_not_lt g182) g183 h0
  by_cases g184 : m < 84200 + 50
  · exact chunk_ok 78735 84200 50 290 m (Nat.le_of_not_lt g183) g184 h0
  by_cases g185 : m < 84250 + 50
  · exact chunk_ok 78735 84250 50 290 m (Nat.le_of_not_lt g184) g185 h0
  by_cases g186 : m < 84300 + 50
  · exact chunk_ok 78735 84300 50 290 m (Nat.le_of_not_lt g185) g186 h0
  by_cases g187 : m < 84350 + 50
  · exact chunk_ok 78735 84350 50 290 m (Nat.le_of_not_lt g186) g187 h0
  by_cases g188 : m < 84400 + 50
  · exact chunk_ok 78735 84400 50 290 m (Nat.le_of_not_lt g187) g188 h0
  by_cases g189 : m < 84450 + 50
  · exact chunk_ok 78735 84450 50 290 m (Nat.le_of_not_lt g188) g189 h0
  by_cases g190 : m < 84500 + 50
  · exact chunk_ok 78735 84500 50 290 m (Nat.le_of_not_lt g189) g190 h0
  by_cases g191 : m < 84550 + 50
  · exact chunk_ok 78735 84550 50 290 m (Nat.le_of_not_lt g190) g191 h0
  by_cases g192 : m < 84600 + 50
  · exact chunk_ok 78735 84600 50 290 m (Nat.le_of_not_lt g191) g192 h0
  by_cases g193 : m < 84650 + 50
  · exact chunk_ok 78735 84650 50 291 m (Nat.le_of_not_lt g192) g193 h0
  by_cases g194 : m < 84700 + 50
  · exact chunk_ok 78735 84700 50 291 m (Nat.le_of_not_lt g193) g194 h0
  by_cases g195 : m < 84750 + 50
  · exact chunk_ok 78735 84750 50 291 m (Nat.le_of_not_lt g194) g195 h0
  by_cases g196 : m < 84800 + 50
  · exact chunk_ok 78735 84800 50 291 m (Nat.le_of_not_lt g195) g196 h0
  by_cases g197 : m < 84850 + 50
  · exact chunk_ok 78735 84850 50 291 m (Nat.le_of_not_lt g196) g197 h0
  by_cases g198 : m < 84900 + 50
  · exact chunk_ok 78735 84900 50 291 m (Nat.le_of_not_lt g197) g198 h0
  by_cases g199 : m < 84950 + 50
  · exact chunk_ok 78735 84950 50 291 m (Nat.le_of_not_lt g198) g199 h0
  by_cases g200 : m < 85000 + 50
  · exact chunk_ok 78735 85000 50 291 m (Nat.le_of_not_lt g199) g200 h0
  by_cases g201 : m < 85050 + 50
  · exact chunk_ok 78735 85050 50 291 m (Nat.le_of_not_lt g200) g201 h0
  by_cases g202 : m < 85100 + 50
  · exact chunk_ok 78735 85100 50 291 m (Nat.le_of_not_lt g201) g202 h0
  by_cases g203 : m < 85150 + 50
  · exact chunk_ok 78735 85150 50 291 m (Nat.le_of_not_lt g202) g203 h0
  by_cases g204 : m < 85200 + 50
  · exact chunk_ok 78735 85200 50 291 m (Nat.le_of_not_lt g203) g204 h0
  by_cases g205 : m < 85250 + 50
  · exact chunk_ok 78735 85250 50 292 m (Nat.le_of_not_lt g204) g205 h0
  by_cases g206 : m < 85300 + 50
  · exact chunk_ok 78735 85300 50 292 m (Nat.le_of_not_lt g205) g206 h0
  by_cases g207 : m < 85350 + 50
  · exact chunk_ok 78735 85350 50 292 m (Nat.le_of_not_lt g206) g207 h0
  by_cases g208 : m < 85400 + 50
  · exact chunk_ok 78735 85400 50 292 m (Nat.le_of_not_lt g207) g208 h0
  by_cases g209 : m < 85450 + 50
  · exact chunk_ok 78735 85450 50 292 m (Nat.le_of_not_lt g208) g209 h0
  by_cases g210 : m < 85500 + 50
  · exact chunk_ok 78735 85500 50 292 m (Nat.le_of_not_lt g209) g210 h0
  by_cases g211 : m < 85550 + 50
  · exact chunk_ok 78735 85550 50 292 m (Nat.le_of_not_lt g210) g211 h0
  by_cases g212 : m < 85600 + 50
  · exact chunk_ok 78735 85600 50 292 m (Nat.le_of_not_lt g211) g212 h0
  by_cases g213 : m < 85650 + 50
  · exact chunk_ok 78735 85650 50 292 m (Nat.le_of_not_lt g212) g213 h0
  by_cases g214 : m < 85700 + 50
  · exact chunk_ok 78735 85700 50 292 m (Nat.le_of_not_lt g213) g214 h0
  by_cases g215 : m < 85750 + 50
  · exact chunk_ok 78735 85750 50 292 m (Nat.le_of_not_lt g214) g215 h0
  by_cases g216 : m < 85800 + 50
  · exact chunk_ok 78735 85800 50 293 m (Nat.le_of_not_lt g215) g216 h0
  by_cases g217 : m < 85850 + 50
  · exact chunk_ok 78735 85850 50 293 m (Nat.le_of_not_lt g216) g217 h0
  by_cases g218 : m < 85900 + 50
  · exact chunk_ok 78735 85900 50 293 m (Nat.le_of_not_lt g217) g218 h0
  by_cases g219 : m < 85950 + 50
  · exact chunk_ok 78735 85950 50 293 m (Nat.le_of_not_lt g218) g219 h0
  by_cases g220 : m < 86000 + 50
  · exact chunk_ok 78735 86000 50 293 m (Nat.le_of_not_lt g219) g220 h0
  by_cases g221 : m < 86050 + 50
  · exact chunk_ok 78735 86050 50 293 m (Nat.le_of_not_lt g220) g221 h0
  by_cases g222 : m < 86100 + 50
  · exact chunk_ok 78735 86100 50 293 m (Nat.le_of_not_lt g221) g222 h0
  by_cases g223 : m < 86150 + 50
  · exact chunk_ok 78735 86150 50 293 m (Nat.le_of_not_lt g222) g223 h0
  by_cases g224 : m < 86200 + 50
  · exact chunk_ok 78735 86200 50 293 m (Nat.le_of_not_lt g223) g224 h0
  by_cases g225 : m < 86250 + 50
  · exact chunk_ok 78735 86250 50 293 m (Nat.le_of_not_lt g224) g225 h0
  by_cases g226 : m < 86300 + 50
  · exact chunk_ok 78735 86300 50 293 m (Nat.le_of_not_lt g225) g226 h0
  by_cases g227 : m < 86350 + 50
  · exact chunk_ok 78735 86350 50 293 m (Nat.le_of_not_lt g226) g227 h0
  by_cases g228 : m < 86400 + 50
  · exact chunk_ok 78735 86400 50 294 m (Nat.le_of_not_lt g227) g228 h0
  by_cases g229 : m < 86450 + 50
  · exact chunk_ok 78735 86450 50 294 m (Nat.le_of_not_lt g228) g229 h0
  by_cases g230 : m < 86500 + 50
  · exact chunk_ok 78735 86500 50 294 m (Nat.le_of_not_lt g229) g230 h0
  by_cases g231 : m < 86550 + 50
  · exact chunk_ok 78735 86550 50 294 m (Nat.le_of_not_lt g230) g231 h0
  by_cases g232 : m < 86600 + 50
  · exact chunk_ok 78735 86600 50 294 m (Nat.le_of_not_lt g231) g232 h0
  by_cases g233 : m < 86650 + 50
  · exact chunk_ok 78735 86650 50 294 m (Nat.le_of_not_lt g232) g233 h0
  by_cases g234 : m < 86700 + 50
  · exact chunk_ok 78735 86700 50 294 m (Nat.le_of_not_lt g233) g234 h0
  by_cases g235 : m < 86750 + 50
  · exact chunk_ok 78735 86750 50 294 m (Nat.le_of_not_lt g234) g235 h0
  by_cases g236 : m < 86800 + 50
  · exact chunk_ok 78735 86800 50 294 m (Nat.le_of_not_lt g235) g236 h0
  by_cases g237 : m < 86850 + 50
  · exact chunk_ok 78735 86850 50 294 m (Nat.le_of_not_lt g236) g237 h0
  by_cases g238 : m < 86900 + 50
  · exact chunk_ok 78735 86900 50 294 m (Nat.le_of_not_lt g237) g238 h0
  by_cases g239 : m < 86950 + 50
  · exact chunk_ok 78735 86950 50 294 m (Nat.le_of_not_lt g238) g239 h0
  by_cases g240 : m < 87000 + 50
  · exact chunk_ok 78735 87000 50 295 m (Nat.le_of_not_lt g239) g240 h0
  by_cases g241 : m < 87050 + 50
  · exact chunk_ok 78735 87050 50 295 m (Nat.le_of_not_lt g240) g241 h0
  by_cases g242 : m < 87100 + 50
  · exact chunk_ok 78735 87100 50 295 m (Nat.le_of_not_lt g241) g242 h0
  by_cases g243 : m < 87150 + 50
  · exact chunk_ok 78735 87150 50 295 m (Nat.le_of_not_lt g242) g243 h0
  by_cases g244 : m < 87200 + 50
  · exact chunk_ok 78735 87200 50 295 m (Nat.le_of_not_lt g243) g244 h0
  by_cases g245 : m < 87250 + 50
  · exact chunk_ok 78735 87250 50 295 m (Nat.le_of_not_lt g244) g245 h0
  by_cases g246 : m < 87300 + 50
  · exact chunk_ok 78735 87300 50 295 m (Nat.le_of_not_lt g245) g246 h0
  by_cases g247 : m < 87350 + 50
  · exact chunk_ok 78735 87350 50 295 m (Nat.le_of_not_lt g246) g247 h0
  by_cases g248 : m < 87400 + 50
  · exact chunk_ok 78735 87400 50 295 m (Nat.le_of_not_lt g247) g248 h0
  exact chunk_ok 78735 87450 50 295 m (Nat.le_of_not_lt g248) (lt_of_lt_of_eq hhi (by norm_num)) h0

set_option maxHeartbeats 0 in
/-- `[87500, 99998)`, one kernel-evaluated chunk per branch, checked one after another. -/
theorem part7 (m : ℕ) (h0 : 0 < m) (hlo : 87500 ≤ m) (hhi : m < 99998) :
    digitProductSum m < 78735 := by
  by_cases g0 : m < 87500 + 50
  · exact chunk_ok 78735 87500 50 295 m hlo g0 h0
  by_cases g1 : m < 87550 + 50
  · exact chunk_ok 78735 87550 50 295 m (Nat.le_of_not_lt g0) g1 h0
  by_cases g2 : m < 87600 + 50
  · exact chunk_ok 78735 87600 50 296 m (Nat.le_of_not_lt g1) g2 h0
  by_cases g3 : m < 87650 + 50
  · exact chunk_ok 78735 87650 50 296 m (Nat.le_of_not_lt g2) g3 h0
  by_cases g4 : m < 87700 + 50
  · exact chunk_ok 78735 87700 50 296 m (Nat.le_of_not_lt g3) g4 h0
  by_cases g5 : m < 87750 + 50
  · exact chunk_ok 78735 87750 50 296 m (Nat.le_of_not_lt g4) g5 h0
  by_cases g6 : m < 87800 + 50
  · exact chunk_ok 78735 87800 50 296 m (Nat.le_of_not_lt g5) g6 h0
  by_cases g7 : m < 87850 + 50
  · exact chunk_ok 78735 87850 50 296 m (Nat.le_of_not_lt g6) g7 h0
  by_cases g8 : m < 87900 + 50
  · exact chunk_ok 78735 87900 50 296 m (Nat.le_of_not_lt g7) g8 h0
  by_cases g9 : m < 87950 + 50
  · exact chunk_ok 78735 87950 50 296 m (Nat.le_of_not_lt g8) g9 h0
  by_cases g10 : m < 88000 + 50
  · exact chunk_ok 78735 88000 50 296 m (Nat.le_of_not_lt g9) g10 h0
  by_cases g11 : m < 88050 + 50
  · exact chunk_ok 78735 88050 50 296 m (Nat.le_of_not_lt g10) g11 h0
  by_cases g12 : m < 88100 + 50
  · exact chunk_ok 78735 88100 50 296 m (Nat.le_of_not_lt g11) g12 h0
  by_cases g13 : m < 88150 + 50
  · exact chunk_ok 78735 88150 50 296 m (Nat.le_of_not_lt g12) g13 h0
  by_cases g14 : m < 88200 + 50
  · exact chunk_ok 78735 88200 50 297 m (Nat.le_of_not_lt g13) g14 h0
  by_cases g15 : m < 88250 + 50
  · exact chunk_ok 78735 88250 50 297 m (Nat.le_of_not_lt g14) g15 h0
  by_cases g16 : m < 88300 + 50
  · exact chunk_ok 78735 88300 50 297 m (Nat.le_of_not_lt g15) g16 h0
  by_cases g17 : m < 88350 + 50
  · exact chunk_ok 78735 88350 50 297 m (Nat.le_of_not_lt g16) g17 h0
  by_cases g18 : m < 88400 + 50
  · exact chunk_ok 78735 88400 50 297 m (Nat.le_of_not_lt g17) g18 h0
  by_cases g19 : m < 88450 + 50
  · exact chunk_ok 78735 88450 50 297 m (Nat.le_of_not_lt g18) g19 h0
  by_cases g20 : m < 88500 + 50
  · exact chunk_ok 78735 88500 50 297 m (Nat.le_of_not_lt g19) g20 h0
  by_cases g21 : m < 88550 + 50
  · exact chunk_ok 78735 88550 50 297 m (Nat.le_of_not_lt g20) g21 h0
  by_cases g22 : m < 88600 + 50
  · exact chunk_ok 78735 88600 50 297 m (Nat.le_of_not_lt g21) g22 h0
  by_cases g23 : m < 88650 + 50
  · exact chunk_ok 78735 88650 50 297 m (Nat.le_of_not_lt g22) g23 h0
  by_cases g24 : m < 88700 + 50
  · exact chunk_ok 78735 88700 50 297 m (Nat.le_of_not_lt g23) g24 h0
  by_cases g25 : m < 88750 + 50
  · exact chunk_ok 78735 88750 50 297 m (Nat.le_of_not_lt g24) g25 h0
  by_cases g26 : m < 88800 + 50
  · exact chunk_ok 78735 88800 50 298 m (Nat.le_of_not_lt g25) g26 h0
  by_cases g27 : m < 88850 + 50
  · exact chunk_ok 78735 88850 50 298 m (Nat.le_of_not_lt g26) g27 h0
  by_cases g28 : m < 88900 + 50
  · exact chunk_ok 78735 88900 50 298 m (Nat.le_of_not_lt g27) g28 h0
  by_cases g29 : m < 88950 + 50
  · exact chunk_ok 78735 88950 50 298 m (Nat.le_of_not_lt g28) g29 h0
  by_cases g30 : m < 89000 + 50
  · exact chunk_ok 78735 89000 50 298 m (Nat.le_of_not_lt g29) g30 h0
  by_cases g31 : m < 89050 + 50
  · exact chunk_ok 78735 89050 50 298 m (Nat.le_of_not_lt g30) g31 h0
  by_cases g32 : m < 89100 + 50
  · exact chunk_ok 78735 89100 50 298 m (Nat.le_of_not_lt g31) g32 h0
  by_cases g33 : m < 89150 + 50
  · exact chunk_ok 78735 89150 50 298 m (Nat.le_of_not_lt g32) g33 h0
  by_cases g34 : m < 89200 + 50
  · exact chunk_ok 78735 89200 50 298 m (Nat.le_of_not_lt g33) g34 h0
  by_cases g35 : m < 89250 + 50
  · exact chunk_ok 78735 89250 50 298 m (Nat.le_of_not_lt g34) g35 h0
  by_cases g36 : m < 89300 + 50
  · exact chunk_ok 78735 89300 50 298 m (Nat.le_of_not_lt g35) g36 h0
  by_cases g37 : m < 89350 + 50
  · exact chunk_ok 78735 89350 50 298 m (Nat.le_of_not_lt g36) g37 h0
  by_cases g38 : m < 89400 + 50
  · exact chunk_ok 78735 89400 50 299 m (Nat.le_of_not_lt g37) g38 h0
  by_cases g39 : m < 89450 + 50
  · exact chunk_ok 78735 89450 50 299 m (Nat.le_of_not_lt g38) g39 h0
  by_cases g40 : m < 89500 + 50
  · exact chunk_ok 78735 89500 50 299 m (Nat.le_of_not_lt g39) g40 h0
  by_cases g41 : m < 89550 + 50
  · exact chunk_ok 78735 89550 50 299 m (Nat.le_of_not_lt g40) g41 h0
  by_cases g42 : m < 89600 + 50
  · exact chunk_ok 78735 89600 50 299 m (Nat.le_of_not_lt g41) g42 h0
  by_cases g43 : m < 89650 + 50
  · exact chunk_ok 78735 89650 50 299 m (Nat.le_of_not_lt g42) g43 h0
  by_cases g44 : m < 89700 + 50
  · exact chunk_ok 78735 89700 50 299 m (Nat.le_of_not_lt g43) g44 h0
  by_cases g45 : m < 89750 + 50
  · exact chunk_ok 78735 89750 50 299 m (Nat.le_of_not_lt g44) g45 h0
  by_cases g46 : m < 89800 + 50
  · exact chunk_ok 78735 89800 50 299 m (Nat.le_of_not_lt g45) g46 h0
  by_cases g47 : m < 89850 + 50
  · exact chunk_ok 78735 89850 50 299 m (Nat.le_of_not_lt g46) g47 h0
  by_cases g48 : m < 89900 + 50
  · exact chunk_ok 78735 89900 50 299 m (Nat.le_of_not_lt g47) g48 h0
  by_cases g49 : m < 89950 + 50
  · exact chunk_ok 78735 89950 50 299 m (Nat.le_of_not_lt g48) g49 h0
  by_cases g50 : m < 90000 + 50
  · exact chunk_ok 78735 90000 50 300 m (Nat.le_of_not_lt g49) g50 h0
  by_cases g51 : m < 90050 + 50
  · exact chunk_ok 78735 90050 50 300 m (Nat.le_of_not_lt g50) g51 h0
  by_cases g52 : m < 90100 + 50
  · exact chunk_ok 78735 90100 50 300 m (Nat.le_of_not_lt g51) g52 h0
  by_cases g53 : m < 90150 + 50
  · exact chunk_ok 78735 90150 50 300 m (Nat.le_of_not_lt g52) g53 h0
  by_cases g54 : m < 90200 + 50
  · exact chunk_ok 78735 90200 50 300 m (Nat.le_of_not_lt g53) g54 h0
  by_cases g55 : m < 90250 + 50
  · exact chunk_ok 78735 90250 50 300 m (Nat.le_of_not_lt g54) g55 h0
  by_cases g56 : m < 90300 + 50
  · exact chunk_ok 78735 90300 50 300 m (Nat.le_of_not_lt g55) g56 h0
  by_cases g57 : m < 90350 + 50
  · exact chunk_ok 78735 90350 50 300 m (Nat.le_of_not_lt g56) g57 h0
  by_cases g58 : m < 90400 + 50
  · exact chunk_ok 78735 90400 50 300 m (Nat.le_of_not_lt g57) g58 h0
  by_cases g59 : m < 90450 + 50
  · exact chunk_ok 78735 90450 50 300 m (Nat.le_of_not_lt g58) g59 h0
  by_cases g60 : m < 90500 + 50
  · exact chunk_ok 78735 90500 50 300 m (Nat.le_of_not_lt g59) g60 h0
  by_cases g61 : m < 90550 + 50
  · exact chunk_ok 78735 90550 50 300 m (Nat.le_of_not_lt g60) g61 h0
  by_cases g62 : m < 90600 + 50
  · exact chunk_ok 78735 90600 50 301 m (Nat.le_of_not_lt g61) g62 h0
  by_cases g63 : m < 90650 + 50
  · exact chunk_ok 78735 90650 50 301 m (Nat.le_of_not_lt g62) g63 h0
  by_cases g64 : m < 90700 + 50
  · exact chunk_ok 78735 90700 50 301 m (Nat.le_of_not_lt g63) g64 h0
  by_cases g65 : m < 90750 + 50
  · exact chunk_ok 78735 90750 50 301 m (Nat.le_of_not_lt g64) g65 h0
  by_cases g66 : m < 90800 + 50
  · exact chunk_ok 78735 90800 50 301 m (Nat.le_of_not_lt g65) g66 h0
  by_cases g67 : m < 90850 + 50
  · exact chunk_ok 78735 90850 50 301 m (Nat.le_of_not_lt g66) g67 h0
  by_cases g68 : m < 90900 + 50
  · exact chunk_ok 78735 90900 50 301 m (Nat.le_of_not_lt g67) g68 h0
  by_cases g69 : m < 90950 + 50
  · exact chunk_ok 78735 90950 50 301 m (Nat.le_of_not_lt g68) g69 h0
  by_cases g70 : m < 91000 + 50
  · exact chunk_ok 78735 91000 50 301 m (Nat.le_of_not_lt g69) g70 h0
  by_cases g71 : m < 91050 + 50
  · exact chunk_ok 78735 91050 50 301 m (Nat.le_of_not_lt g70) g71 h0
  by_cases g72 : m < 91100 + 50
  · exact chunk_ok 78735 91100 50 301 m (Nat.le_of_not_lt g71) g72 h0
  by_cases g73 : m < 91150 + 50
  · exact chunk_ok 78735 91150 50 301 m (Nat.le_of_not_lt g72) g73 h0
  by_cases g74 : m < 91200 + 50
  · exact chunk_ok 78735 91200 50 302 m (Nat.le_of_not_lt g73) g74 h0
  by_cases g75 : m < 91250 + 50
  · exact chunk_ok 78735 91250 50 302 m (Nat.le_of_not_lt g74) g75 h0
  by_cases g76 : m < 91300 + 50
  · exact chunk_ok 78735 91300 50 302 m (Nat.le_of_not_lt g75) g76 h0
  by_cases g77 : m < 91350 + 50
  · exact chunk_ok 78735 91350 50 302 m (Nat.le_of_not_lt g76) g77 h0
  by_cases g78 : m < 91400 + 50
  · exact chunk_ok 78735 91400 50 302 m (Nat.le_of_not_lt g77) g78 h0
  by_cases g79 : m < 91450 + 50
  · exact chunk_ok 78735 91450 50 302 m (Nat.le_of_not_lt g78) g79 h0
  by_cases g80 : m < 91500 + 50
  · exact chunk_ok 78735 91500 50 302 m (Nat.le_of_not_lt g79) g80 h0
  by_cases g81 : m < 91550 + 50
  · exact chunk_ok 78735 91550 50 302 m (Nat.le_of_not_lt g80) g81 h0
  by_cases g82 : m < 91600 + 50
  · exact chunk_ok 78735 91600 50 302 m (Nat.le_of_not_lt g81) g82 h0
  by_cases g83 : m < 91650 + 50
  · exact chunk_ok 78735 91650 50 302 m (Nat.le_of_not_lt g82) g83 h0
  by_cases g84 : m < 91700 + 50
  · exact chunk_ok 78735 91700 50 302 m (Nat.le_of_not_lt g83) g84 h0
  by_cases g85 : m < 91750 + 50
  · exact chunk_ok 78735 91750 50 302 m (Nat.le_of_not_lt g84) g85 h0
  by_cases g86 : m < 91800 + 50
  · exact chunk_ok 78735 91800 50 303 m (Nat.le_of_not_lt g85) g86 h0
  by_cases g87 : m < 91850 + 50
  · exact chunk_ok 78735 91850 50 303 m (Nat.le_of_not_lt g86) g87 h0
  by_cases g88 : m < 91900 + 50
  · exact chunk_ok 78735 91900 50 303 m (Nat.le_of_not_lt g87) g88 h0
  by_cases g89 : m < 91950 + 50
  · exact chunk_ok 78735 91950 50 303 m (Nat.le_of_not_lt g88) g89 h0
  by_cases g90 : m < 92000 + 50
  · exact chunk_ok 78735 92000 50 303 m (Nat.le_of_not_lt g89) g90 h0
  by_cases g91 : m < 92050 + 50
  · exact chunk_ok 78735 92050 50 303 m (Nat.le_of_not_lt g90) g91 h0
  by_cases g92 : m < 92100 + 50
  · exact chunk_ok 78735 92100 50 303 m (Nat.le_of_not_lt g91) g92 h0
  by_cases g93 : m < 92150 + 50
  · exact chunk_ok 78735 92150 50 303 m (Nat.le_of_not_lt g92) g93 h0
  by_cases g94 : m < 92200 + 50
  · exact chunk_ok 78735 92200 50 303 m (Nat.le_of_not_lt g93) g94 h0
  by_cases g95 : m < 92250 + 50
  · exact chunk_ok 78735 92250 50 303 m (Nat.le_of_not_lt g94) g95 h0
  by_cases g96 : m < 92300 + 50
  · exact chunk_ok 78735 92300 50 303 m (Nat.le_of_not_lt g95) g96 h0
  by_cases g97 : m < 92350 + 50
  · exact chunk_ok 78735 92350 50 303 m (Nat.le_of_not_lt g96) g97 h0
  by_cases g98 : m < 92400 + 50
  · exact chunk_ok 78735 92400 50 304 m (Nat.le_of_not_lt g97) g98 h0
  by_cases g99 : m < 92450 + 50
  · exact chunk_ok 78735 92450 50 304 m (Nat.le_of_not_lt g98) g99 h0
  by_cases g100 : m < 92500 + 50
  · exact chunk_ok 78735 92500 50 304 m (Nat.le_of_not_lt g99) g100 h0
  by_cases g101 : m < 92550 + 50
  · exact chunk_ok 78735 92550 50 304 m (Nat.le_of_not_lt g100) g101 h0
  by_cases g102 : m < 92600 + 50
  · exact chunk_ok 78735 92600 50 304 m (Nat.le_of_not_lt g101) g102 h0
  by_cases g103 : m < 92650 + 50
  · exact chunk_ok 78735 92650 50 304 m (Nat.le_of_not_lt g102) g103 h0
  by_cases g104 : m < 92700 + 50
  · exact chunk_ok 78735 92700 50 304 m (Nat.le_of_not_lt g103) g104 h0
  by_cases g105 : m < 92750 + 50
  · exact chunk_ok 78735 92750 50 304 m (Nat.le_of_not_lt g104) g105 h0
  by_cases g106 : m < 92800 + 50
  · exact chunk_ok 78735 92800 50 304 m (Nat.le_of_not_lt g105) g106 h0
  by_cases g107 : m < 92850 + 50
  · exact chunk_ok 78735 92850 50 304 m (Nat.le_of_not_lt g106) g107 h0
  by_cases g108 : m < 92900 + 50
  · exact chunk_ok 78735 92900 50 304 m (Nat.le_of_not_lt g107) g108 h0
  by_cases g109 : m < 92950 + 50
  · exact chunk_ok 78735 92950 50 304 m (Nat.le_of_not_lt g108) g109 h0
  by_cases g110 : m < 93000 + 50
  · exact chunk_ok 78735 93000 50 305 m (Nat.le_of_not_lt g109) g110 h0
  by_cases g111 : m < 93050 + 50
  · exact chunk_ok 78735 93050 50 305 m (Nat.le_of_not_lt g110) g111 h0
  by_cases g112 : m < 93100 + 50
  · exact chunk_ok 78735 93100 50 305 m (Nat.le_of_not_lt g111) g112 h0
  by_cases g113 : m < 93150 + 50
  · exact chunk_ok 78735 93150 50 305 m (Nat.le_of_not_lt g112) g113 h0
  by_cases g114 : m < 93200 + 50
  · exact chunk_ok 78735 93200 50 305 m (Nat.le_of_not_lt g113) g114 h0
  by_cases g115 : m < 93250 + 50
  · exact chunk_ok 78735 93250 50 305 m (Nat.le_of_not_lt g114) g115 h0
  by_cases g116 : m < 93300 + 50
  · exact chunk_ok 78735 93300 50 305 m (Nat.le_of_not_lt g115) g116 h0
  by_cases g117 : m < 93350 + 50
  · exact chunk_ok 78735 93350 50 305 m (Nat.le_of_not_lt g116) g117 h0
  by_cases g118 : m < 93400 + 50
  · exact chunk_ok 78735 93400 50 305 m (Nat.le_of_not_lt g117) g118 h0
  by_cases g119 : m < 93450 + 50
  · exact chunk_ok 78735 93450 50 305 m (Nat.le_of_not_lt g118) g119 h0
  by_cases g120 : m < 93500 + 50
  · exact chunk_ok 78735 93500 50 305 m (Nat.le_of_not_lt g119) g120 h0
  by_cases g121 : m < 93550 + 50
  · exact chunk_ok 78735 93550 50 305 m (Nat.le_of_not_lt g120) g121 h0
  by_cases g122 : m < 93600 + 50
  · exact chunk_ok 78735 93600 50 306 m (Nat.le_of_not_lt g121) g122 h0
  by_cases g123 : m < 93650 + 50
  · exact chunk_ok 78735 93650 50 306 m (Nat.le_of_not_lt g122) g123 h0
  by_cases g124 : m < 93700 + 50
  · exact chunk_ok 78735 93700 50 306 m (Nat.le_of_not_lt g123) g124 h0
  by_cases g125 : m < 93750 + 50
  · exact chunk_ok 78735 93750 50 306 m (Nat.le_of_not_lt g124) g125 h0
  by_cases g126 : m < 93800 + 50
  · exact chunk_ok 78735 93800 50 306 m (Nat.le_of_not_lt g125) g126 h0
  by_cases g127 : m < 93850 + 50
  · exact chunk_ok 78735 93850 50 306 m (Nat.le_of_not_lt g126) g127 h0
  by_cases g128 : m < 93900 + 50
  · exact chunk_ok 78735 93900 50 306 m (Nat.le_of_not_lt g127) g128 h0
  by_cases g129 : m < 93950 + 50
  · exact chunk_ok 78735 93950 50 306 m (Nat.le_of_not_lt g128) g129 h0
  by_cases g130 : m < 94000 + 50
  · exact chunk_ok 78735 94000 50 306 m (Nat.le_of_not_lt g129) g130 h0
  by_cases g131 : m < 94050 + 50
  · exact chunk_ok 78735 94050 50 306 m (Nat.le_of_not_lt g130) g131 h0
  by_cases g132 : m < 94100 + 50
  · exact chunk_ok 78735 94100 50 306 m (Nat.le_of_not_lt g131) g132 h0
  by_cases g133 : m < 94150 + 50
  · exact chunk_ok 78735 94150 50 306 m (Nat.le_of_not_lt g132) g133 h0
  by_cases g134 : m < 94200 + 50
  · exact chunk_ok 78735 94200 50 307 m (Nat.le_of_not_lt g133) g134 h0
  by_cases g135 : m < 94250 + 50
  · exact chunk_ok 78735 94250 50 307 m (Nat.le_of_not_lt g134) g135 h0
  by_cases g136 : m < 94300 + 50
  · exact chunk_ok 78735 94300 50 307 m (Nat.le_of_not_lt g135) g136 h0
  by_cases g137 : m < 94350 + 50
  · exact chunk_ok 78735 94350 50 307 m (Nat.le_of_not_lt g136) g137 h0
  by_cases g138 : m < 94400 + 50
  · exact chunk_ok 78735 94400 50 307 m (Nat.le_of_not_lt g137) g138 h0
  by_cases g139 : m < 94450 + 50
  · exact chunk_ok 78735 94450 50 307 m (Nat.le_of_not_lt g138) g139 h0
  by_cases g140 : m < 94500 + 50
  · exact chunk_ok 78735 94500 50 307 m (Nat.le_of_not_lt g139) g140 h0
  by_cases g141 : m < 94550 + 50
  · exact chunk_ok 78735 94550 50 307 m (Nat.le_of_not_lt g140) g141 h0
  by_cases g142 : m < 94600 + 50
  · exact chunk_ok 78735 94600 50 307 m (Nat.le_of_not_lt g141) g142 h0
  by_cases g143 : m < 94650 + 50
  · exact chunk_ok 78735 94650 50 307 m (Nat.le_of_not_lt g142) g143 h0
  by_cases g144 : m < 94700 + 50
  · exact chunk_ok 78735 94700 50 307 m (Nat.le_of_not_lt g143) g144 h0
  by_cases g145 : m < 94750 + 50
  · exact chunk_ok 78735 94750 50 307 m (Nat.le_of_not_lt g144) g145 h0
  by_cases g146 : m < 94800 + 50
  · exact chunk_ok 78735 94800 50 307 m (Nat.le_of_not_lt g145) g146 h0
  by_cases g147 : m < 94850 + 50
  · exact chunk_ok 78735 94850 50 308 m (Nat.le_of_not_lt g146) g147 h0
  by_cases g148 : m < 94900 + 50
  · exact chunk_ok 78735 94900 50 308 m (Nat.le_of_not_lt g147) g148 h0
  by_cases g149 : m < 94950 + 50
  · exact chunk_ok 78735 94950 50 308 m (Nat.le_of_not_lt g148) g149 h0
  by_cases g150 : m < 95000 + 50
  · exact chunk_ok 78735 95000 50 308 m (Nat.le_of_not_lt g149) g150 h0
  by_cases g151 : m < 95050 + 50
  · exact chunk_ok 78735 95050 50 308 m (Nat.le_of_not_lt g150) g151 h0
  by_cases g152 : m < 95100 + 50
  · exact chunk_ok 78735 95100 50 308 m (Nat.le_of_not_lt g151) g152 h0
  by_cases g153 : m < 95150 + 50
  · exact chunk_ok 78735 95150 50 308 m (Nat.le_of_not_lt g152) g153 h0
  by_cases g154 : m < 95200 + 50
  · exact chunk_ok 78735 95200 50 308 m (Nat.le_of_not_lt g153) g154 h0
  by_cases g155 : m < 95250 + 50
  · exact chunk_ok 78735 95250 50 308 m (Nat.le_of_not_lt g154) g155 h0
  by_cases g156 : m < 95300 + 50
  · exact chunk_ok 78735 95300 50 308 m (Nat.le_of_not_lt g155) g156 h0
  by_cases g157 : m < 95350 + 50
  · exact chunk_ok 78735 95350 50 308 m (Nat.le_of_not_lt g156) g157 h0
  by_cases g158 : m < 95400 + 50
  · exact chunk_ok 78735 95400 50 308 m (Nat.le_of_not_lt g157) g158 h0
  by_cases g159 : m < 95450 + 50
  · exact chunk_ok 78735 95450 50 309 m (Nat.le_of_not_lt g158) g159 h0
  by_cases g160 : m < 95500 + 50
  · exact chunk_ok 78735 95500 50 309 m (Nat.le_of_not_lt g159) g160 h0
  by_cases g161 : m < 95550 + 50
  · exact chunk_ok 78735 95550 50 309 m (Nat.le_of_not_lt g160) g161 h0
  by_cases g162 : m < 95600 + 50
  · exact chunk_ok 78735 95600 50 309 m (Nat.le_of_not_lt g161) g162 h0
  by_cases g163 : m < 95650 + 50
  · exact chunk_ok 78735 95650 50 309 m (Nat.le_of_not_lt g162) g163 h0
  by_cases g164 : m < 95700 + 50
  · exact chunk_ok 78735 95700 50 309 m (Nat.le_of_not_lt g163) g164 h0
  by_cases g165 : m < 95750 + 50
  · exact chunk_ok 78735 95750 50 309 m (Nat.le_of_not_lt g164) g165 h0
  by_cases g166 : m < 95800 + 50
  · exact chunk_ok 78735 95800 50 309 m (Nat.le_of_not_lt g165) g166 h0
  by_cases g167 : m < 95850 + 50
  · exact chunk_ok 78735 95850 50 309 m (Nat.le_of_not_lt g166) g167 h0
  by_cases g168 : m < 95900 + 50
  · exact chunk_ok 78735 95900 50 309 m (Nat.le_of_not_lt g167) g168 h0
  by_cases g169 : m < 95950 + 50
  · exact chunk_ok 78735 95950 50 309 m (Nat.le_of_not_lt g168) g169 h0
  by_cases g170 : m < 96000 + 50
  · exact chunk_ok 78735 96000 50 309 m (Nat.le_of_not_lt g169) g170 h0
  by_cases g171 : m < 96050 + 50
  · exact chunk_ok 78735 96050 50 309 m (Nat.le_of_not_lt g170) g171 h0
  by_cases g172 : m < 96100 + 50
  · exact chunk_ok 78735 96100 50 310 m (Nat.le_of_not_lt g171) g172 h0
  by_cases g173 : m < 96150 + 50
  · exact chunk_ok 78735 96150 50 310 m (Nat.le_of_not_lt g172) g173 h0
  by_cases g174 : m < 96200 + 50
  · exact chunk_ok 78735 96200 50 310 m (Nat.le_of_not_lt g173) g174 h0
  by_cases g175 : m < 96250 + 50
  · exact chunk_ok 78735 96250 50 310 m (Nat.le_of_not_lt g174) g175 h0
  by_cases g176 : m < 96300 + 50
  · exact chunk_ok 78735 96300 50 310 m (Nat.le_of_not_lt g175) g176 h0
  by_cases g177 : m < 96350 + 50
  · exact chunk_ok 78735 96350 50 310 m (Nat.le_of_not_lt g176) g177 h0
  by_cases g178 : m < 96400 + 50
  · exact chunk_ok 78735 96400 50 310 m (Nat.le_of_not_lt g177) g178 h0
  by_cases g179 : m < 96450 + 50
  · exact chunk_ok 78735 96450 50 310 m (Nat.le_of_not_lt g178) g179 h0
  by_cases g180 : m < 96500 + 50
  · exact chunk_ok 78735 96500 50 310 m (Nat.le_of_not_lt g179) g180 h0
  by_cases g181 : m < 96550 + 50
  · exact chunk_ok 78735 96550 50 310 m (Nat.le_of_not_lt g180) g181 h0
  by_cases g182 : m < 96600 + 50
  · exact chunk_ok 78735 96600 50 310 m (Nat.le_of_not_lt g181) g182 h0
  by_cases g183 : m < 96650 + 50
  · exact chunk_ok 78735 96650 50 310 m (Nat.le_of_not_lt g182) g183 h0
  by_cases g184 : m < 96700 + 50
  · exact chunk_ok 78735 96700 50 311 m (Nat.le_of_not_lt g183) g184 h0
  by_cases g185 : m < 96750 + 50
  · exact chunk_ok 78735 96750 50 311 m (Nat.le_of_not_lt g184) g185 h0
  by_cases g186 : m < 96800 + 50
  · exact chunk_ok 78735 96800 50 311 m (Nat.le_of_not_lt g185) g186 h0
  by_cases g187 : m < 96850 + 50
  · exact chunk_ok 78735 96850 50 311 m (Nat.le_of_not_lt g186) g187 h0
  by_cases g188 : m < 96900 + 50
  · exact chunk_ok 78735 96900 50 311 m (Nat.le_of_not_lt g187) g188 h0
  by_cases g189 : m < 96950 + 50
  · exact chunk_ok 78735 96950 50 311 m (Nat.le_of_not_lt g188) g189 h0
  by_cases g190 : m < 97000 + 50
  · exact chunk_ok 78735 97000 50 311 m (Nat.le_of_not_lt g189) g190 h0
  by_cases g191 : m < 97050 + 50
  · exact chunk_ok 78735 97050 50 311 m (Nat.le_of_not_lt g190) g191 h0
  by_cases g192 : m < 97100 + 50
  · exact chunk_ok 78735 97100 50 311 m (Nat.le_of_not_lt g191) g192 h0
  by_cases g193 : m < 97150 + 50
  · exact chunk_ok 78735 97150 50 311 m (Nat.le_of_not_lt g192) g193 h0
  by_cases g194 : m < 97200 + 50
  · exact chunk_ok 78735 97200 50 311 m (Nat.le_of_not_lt g193) g194 h0
  by_cases g195 : m < 97250 + 50
  · exact chunk_ok 78735 97250 50 311 m (Nat.le_of_not_lt g194) g195 h0
  by_cases g196 : m < 97300 + 50
  · exact chunk_ok 78735 97300 50 312 m (Nat.le_of_not_lt g195) g196 h0
  by_cases g197 : m < 97350 + 50
  · exact chunk_ok 78735 97350 50 312 m (Nat.le_of_not_lt g196) g197 h0
  by_cases g198 : m < 97400 + 50
  · exact chunk_ok 78735 97400 50 312 m (Nat.le_of_not_lt g197) g198 h0
  by_cases g199 : m < 97450 + 50
  · exact chunk_ok 78735 97450 50 312 m (Nat.le_of_not_lt g198) g199 h0
  by_cases g200 : m < 97500 + 50
  · exact chunk_ok 78735 97500 50 312 m (Nat.le_of_not_lt g199) g200 h0
  by_cases g201 : m < 97550 + 50
  · exact chunk_ok 78735 97550 50 312 m (Nat.le_of_not_lt g200) g201 h0
  by_cases g202 : m < 97600 + 50
  · exact chunk_ok 78735 97600 50 312 m (Nat.le_of_not_lt g201) g202 h0
  by_cases g203 : m < 97650 + 50
  · exact chunk_ok 78735 97650 50 312 m (Nat.le_of_not_lt g202) g203 h0
  by_cases g204 : m < 97700 + 50
  · exact chunk_ok 78735 97700 50 312 m (Nat.le_of_not_lt g203) g204 h0
  by_cases g205 : m < 97750 + 50
  · exact chunk_ok 78735 97750 50 312 m (Nat.le_of_not_lt g204) g205 h0
  by_cases g206 : m < 97800 + 50
  · exact chunk_ok 78735 97800 50 312 m (Nat.le_of_not_lt g205) g206 h0
  by_cases g207 : m < 97850 + 50
  · exact chunk_ok 78735 97850 50 312 m (Nat.le_of_not_lt g206) g207 h0
  by_cases g208 : m < 97900 + 50
  · exact chunk_ok 78735 97900 50 312 m (Nat.le_of_not_lt g207) g208 h0
  by_cases g209 : m < 97950 + 50
  · exact chunk_ok 78735 97950 50 313 m (Nat.le_of_not_lt g208) g209 h0
  by_cases g210 : m < 98000 + 50
  · exact chunk_ok 78735 98000 50 313 m (Nat.le_of_not_lt g209) g210 h0
  by_cases g211 : m < 98050 + 50
  · exact chunk_ok 78735 98050 50 313 m (Nat.le_of_not_lt g210) g211 h0
  by_cases g212 : m < 98100 + 50
  · exact chunk_ok 78735 98100 50 313 m (Nat.le_of_not_lt g211) g212 h0
  by_cases g213 : m < 98150 + 50
  · exact chunk_ok 78735 98150 50 313 m (Nat.le_of_not_lt g212) g213 h0
  by_cases g214 : m < 98200 + 50
  · exact chunk_ok 78735 98200 50 313 m (Nat.le_of_not_lt g213) g214 h0
  by_cases g215 : m < 98250 + 50
  · exact chunk_ok 78735 98250 50 313 m (Nat.le_of_not_lt g214) g215 h0
  by_cases g216 : m < 98300 + 50
  · exact chunk_ok 78735 98300 50 313 m (Nat.le_of_not_lt g215) g216 h0
  by_cases g217 : m < 98350 + 50
  · exact chunk_ok 78735 98350 50 313 m (Nat.le_of_not_lt g216) g217 h0
  by_cases g218 : m < 98400 + 50
  · exact chunk_ok 78735 98400 50 313 m (Nat.le_of_not_lt g217) g218 h0
  by_cases g219 : m < 98450 + 50
  · exact chunk_ok 78735 98450 50 313 m (Nat.le_of_not_lt g218) g219 h0
  by_cases g220 : m < 98500 + 50
  · exact chunk_ok 78735 98500 50 313 m (Nat.le_of_not_lt g219) g220 h0
  by_cases g221 : m < 98550 + 50
  · exact chunk_ok 78735 98550 50 314 m (Nat.le_of_not_lt g220) g221 h0
  by_cases g222 : m < 98600 + 50
  · exact chunk_ok 78735 98600 50 314 m (Nat.le_of_not_lt g221) g222 h0
  by_cases g223 : m < 98650 + 50
  · exact chunk_ok 78735 98650 50 314 m (Nat.le_of_not_lt g222) g223 h0
  by_cases g224 : m < 98700 + 50
  · exact chunk_ok 78735 98700 50 314 m (Nat.le_of_not_lt g223) g224 h0
  by_cases g225 : m < 98750 + 50
  · exact chunk_ok 78735 98750 50 314 m (Nat.le_of_not_lt g224) g225 h0
  by_cases g226 : m < 98800 + 50
  · exact chunk_ok 78735 98800 50 314 m (Nat.le_of_not_lt g225) g226 h0
  by_cases g227 : m < 98850 + 50
  · exact chunk_ok 78735 98850 50 314 m (Nat.le_of_not_lt g226) g227 h0
  by_cases g228 : m < 98900 + 50
  · exact chunk_ok 78735 98900 50 314 m (Nat.le_of_not_lt g227) g228 h0
  by_cases g229 : m < 98950 + 50
  · exact chunk_ok 78735 98950 50 314 m (Nat.le_of_not_lt g228) g229 h0
  by_cases g230 : m < 99000 + 50
  · exact chunk_ok 78735 99000 50 314 m (Nat.le_of_not_lt g229) g230 h0
  by_cases g231 : m < 99050 + 50
  · exact chunk_ok 78735 99050 50 314 m (Nat.le_of_not_lt g230) g231 h0
  by_cases g232 : m < 99100 + 50
  · exact chunk_ok 78735 99100 50 314 m (Nat.le_of_not_lt g231) g232 h0
  by_cases g233 : m < 99150 + 50
  · exact chunk_ok 78735 99150 50 314 m (Nat.le_of_not_lt g232) g233 h0
  by_cases g234 : m < 99200 + 50
  · exact chunk_ok 78735 99200 50 315 m (Nat.le_of_not_lt g233) g234 h0
  by_cases g235 : m < 99250 + 50
  · exact chunk_ok 78735 99250 50 315 m (Nat.le_of_not_lt g234) g235 h0
  by_cases g236 : m < 99300 + 50
  · exact chunk_ok 78735 99300 50 315 m (Nat.le_of_not_lt g235) g236 h0
  by_cases g237 : m < 99350 + 50
  · exact chunk_ok 78735 99350 50 315 m (Nat.le_of_not_lt g236) g237 h0
  by_cases g238 : m < 99400 + 50
  · exact chunk_ok 78735 99400 50 315 m (Nat.le_of_not_lt g237) g238 h0
  by_cases g239 : m < 99450 + 50
  · exact chunk_ok 78735 99450 50 315 m (Nat.le_of_not_lt g238) g239 h0
  by_cases g240 : m < 99500 + 50
  · exact chunk_ok 78735 99500 50 315 m (Nat.le_of_not_lt g239) g240 h0
  by_cases g241 : m < 99550 + 50
  · exact chunk_ok 78735 99550 50 315 m (Nat.le_of_not_lt g240) g241 h0
  by_cases g242 : m < 99600 + 50
  · exact chunk_ok 78735 99600 50 315 m (Nat.le_of_not_lt g241) g242 h0
  by_cases g243 : m < 99650 + 50
  · exact chunk_ok 78735 99650 50 315 m (Nat.le_of_not_lt g242) g243 h0
  by_cases g244 : m < 99700 + 50
  · exact chunk_ok 78735 99700 50 315 m (Nat.le_of_not_lt g243) g244 h0
  by_cases g245 : m < 99750 + 50
  · exact chunk_ok 78735 99750 50 315 m (Nat.le_of_not_lt g244) g245 h0
  by_cases g246 : m < 99800 + 50
  · exact chunk_ok 78735 99800 50 315 m (Nat.le_of_not_lt g245) g246 h0
  by_cases g247 : m < 99850 + 50
  · exact chunk_ok 78735 99850 50 316 m (Nat.le_of_not_lt g246) g247 h0
  by_cases g248 : m < 99900 + 50
  · exact chunk_ok 78735 99900 50 316 m (Nat.le_of_not_lt g247) g248 h0
  exact chunk_ok 78735 99950 48 316 m (Nat.le_of_not_lt g248) (lt_of_lt_of_eq hhi (by norm_num)) h0

theorem below_99998 (m : ℕ) (h0 : 0 < m) (hm : m < 99998) : digitProductSum m < 78735 := by
  by_cases q0 : m < 12500
  · exact part0 m h0 (Nat.zero_le m) q0
  by_cases q1 : m < 25000
  · exact part1 m h0 (Nat.le_of_not_lt q0) q1
  by_cases q2 : m < 37500
  · exact part2 m h0 (Nat.le_of_not_lt q1) q2
  by_cases q3 : m < 50000
  · exact part3 m h0 (Nat.le_of_not_lt q2) q3
  by_cases q4 : m < 62500
  · exact part4 m h0 (Nat.le_of_not_lt q3) q4
  by_cases q5 : m < 75000
  · exact part5 m h0 (Nat.le_of_not_lt q4) q5
  by_cases q6 : m < 87500
  · exact part6 m h0 (Nat.le_of_not_lt q5) q6
  exact part7 m h0 (Nat.le_of_not_lt q6) hm

end A093811Record99998

theorem OMA.solution : OMA.R_oeis_a093811_R2_H3_R1.H1 := by
  show OMA.S_oeis_a093811.recordAt (10 ^ 5 - 2)
  rw [show (10 : ℕ) ^ 5 - 2 = 99998 by norm_num]
  refine ⟨by norm_num, fun m hm hlt => ?_⟩
  rw [A093811Record99998.value_99998]
  exact A093811Record99998.below_99998 m hm hlt
