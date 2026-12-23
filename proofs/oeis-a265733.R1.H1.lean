import OMAReductions.R_oeis_a265733_R1

/-!
# A265733: the complete finite H1 bound

Formalizes the known finite inequality for lengths 4 through 719.
Digit classification and the image-cardinality argument are adapted from
the accepted reduction reductions/oeis-a265733.R1.lean (upstream PR 175412).
The small-prime sieve certificate uses independently checked divisor data.
Source: https://oeis.org/A265733
This closes H1 only; the unbounded H2 tail is a separate obligation.
-/

/-!
# A prime sieve for nearly repunit primes

For lengths at least four, every prime counted by OEIS A265733 exceeds all
primes through 251. Its decimal expansion is either a repunit or a repunit
with one digit replaced. Count the latter possibilities after sieving by the
full product of all primes through 251. The image has at most as many elements as the
surviving pairs, and leading-zero changes are included.

The digit classification and the image-cardinality argument are adapted from
`reductions/oeis-a265733.R1.lean` in `lefttosolve2/open-math-agents`, blob
`98999fa5c80049f5c64c68126e25370ff4d65bf1`. The strengthened modulus and
unrestricted digit-position sieve here do not use the reduction's private lemmas.
https://github.com/lefttosolve2/open-math-agents/blob/a863f1f4d19cd28d108a7c9d19934c556da2caff/reductions/oeis-a265733.R1.lean
-/

namespace A265733Sieve
open Finset

def rep : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + 10 * rep n

def raw (n i d : ℕ) : ℤ :=
  (rep n : ℤ) + ((d : ℤ) - 1) * (10 : ℤ)^i

private lemma ofDigits_all_ones (l : List ℕ) (hl : l.length ≤ l.count 1) :
    @Nat.ofDigits ℕ _ 10 l = rep l.length := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    by_cases hd : d = 1
    · subst d
      simp only [List.length_cons, List.count_cons_self] at hl
      simp only [Nat.ofDigits, List.length_cons, rep]
      rw [ih (by omega)]
      rfl
    · rw [List.length_cons, List.count_cons_of_ne hd] at hl
      have h := List.count_le_length (a := 1) (l := l)
      omega

private lemma ofDigits_almost_ones (l : List ℕ) (hl : l.length ≤ l.count 1 + 1)
    (hr : ∀ d ∈ l, d < 10) :
    (@Nat.ofDigits ℕ _ 10 l : ℤ) = rep l.length ∨
      ∃ i d : ℕ, i < l.length ∧ d < 10 ∧ d ≠ 1 ∧
        (@Nat.ofDigits ℕ _ 10 l : ℤ) = raw l.length i d := by
  induction l with
  | nil => exact Or.inl rfl
  | cons d l ih =>
    by_cases hd : d = 1
    · subst d
      simp only [List.length_cons, List.count_cons_self] at hl
      rcases ih (by omega) (fun x hx => hr x (List.mem_cons_of_mem _ hx)) with h | ⟨i,v,hi,hv,hv1,h⟩
      · left
        simp only [Nat.ofDigits, List.length_cons, rep, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one, h]
      · right
        refine ⟨i+1,v,by simp; omega,hv,hv1,?_⟩
        simp only [Nat.ofDigits, List.length_cons, raw, rep, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one, h, pow_succ]
        ring
    · right
      rw [List.length_cons, List.count_cons_of_ne hd] at hl
      refine ⟨0,d,by simp,hr d (List.mem_cons_self),hd,?_⟩
      simp only [Nat.ofDigits, List.length_cons, raw, rep, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one, pow_zero, mul_one]
      have ht := congrArg (fun x : ℕ => (x : ℤ)) (ofDigits_all_ones l (by omega))
      change (d : ℤ) + 10 * (@Nat.ofDigits ℕ _ 10 l : ℤ) = _
      rw [ht]
      ring

/-- The product of all primes up to and including 251. -/
def modulus : ℕ := 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230

def ok (n i d : ℕ) : Bool :=
  ((raw n i d).gcd (modulus : ℤ)) == 1

def surviving (n : ℕ) : ℕ :=
  ∑ i ∈ range n, ((range 10).filter (fun d => d ≠ 1 ∧ ok n i d)).card

private lemma prime_coprime_modulus {p : ℕ} (hp : p.Prime) (h : 251 < p) :
    p.Coprime modulus := by
  have hq (q : ℕ) (hqp : q < p) (hq : 0 < q) : p.Coprime q := by
    apply (hp.coprime_iff_not_dvd).2
    exact Nat.not_dvd_of_pos_of_lt hq hqp
  change p.Coprime (2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 *
    41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 * 79 * 83 * 89 *
    97 * 101 * 103 * 107 * 109 * 113 * 127 * 131 * 137 * 139 * 149 * 151 *
    157 * 163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 *
    227 * 229 * 233 * 239 * 241 * 251)
  repeat' apply Nat.Coprime.mul_right
  all_goals apply hq <;> omega

theorem card_bound (n : ℕ) (hn : 4 ≤ n) :
    OMA.S_oeis_a265733.a n ≤ 1 + surviving n := by
  let good := ((range n) ×ˢ range 10).filter (fun (i,d) => d ≠ 1 ∧ ok n i d)
  let image := good.image (fun (i,d) => (raw n i d).toNat)
  have hcard : good.card = surviving n := by
    unfold good surviving
    rw [card_filter, sum_product]
    simp_rw [card_filter]
  unfold OMA.S_oeis_a265733.a
  calc
    _ ≤ (insert (rep n) image).card := by
      apply card_le_card
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpm,hprime,hcount⟩
      obtain ⟨hlo,hhi⟩ := mem_Ico.mp hpm
      have hd : (Nat.digits 10 p).length = n := by
        have h1 := (Nat.digits_length_le_iff (by decide : 1 < 10) p).2 hhi
        have h2 := (Nat.lt_digits_length_iff (by decide : 1 < 10) p).2 hlo
        omega
      have hdl : (Nat.digits 10 p).length ≤ (Nat.digits 10 p).count 1 + 1 := by omega
      rcases ofDigits_almost_ones (Nat.digits 10 p) hdl
        (fun d hm => Nat.digits_lt_base (by decide : 1 < 10) hm) with h | ⟨i,d,hi,hd',hd1,he⟩
      · change (@Nat.ofDigits ℕ _ 10 (Nat.digits 10 p) : ℤ) = _ at h
        rw [Nat.ofDigits_digits, hd] at h
        exact mem_insert.mpr (Or.inl (by exact_mod_cast h))
      · change (@Nat.ofDigits ℕ _ 10 (Nat.digits 10 p) : ℤ) = _ at he
        rw [Nat.ofDigits_digits, hd] at he
        have hpbig : 251 < p := by
          have hpow : 10^3 ≤ 10^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hc := (prime_coprime_modulus hprime hpbig).gcd_eq_one
        have hok : ok n i d := by
          simp [ok, ← he, Int.gcd_natCast_natCast, hc]
        apply mem_insert_of_mem
        apply mem_image.mpr
        refine ⟨(i,d), ?_, ?_⟩
        · simpa [good,mem_filter,mem_product,mem_range,hd] using
            (show (i < n ∧ d < 10) ∧ d ≠ 1 ∧ ok n i d from ⟨⟨by omega,hd'⟩,hd1,hok⟩)
        · simp [← he]
    _ ≤ image.card + 1 := card_insert_le _ _
    _ ≤ 1 + surviving n := by
      have h := card_image_le (s := good) (f := fun (i,d) => (raw n i d).toNat)
      change image.card ≤ good.card at h
      omega

end A265733Sieve

namespace A265733Sieve
open Finset

private def hit (m r power digit : ℕ) : Bool :=
  digit != 1 && (((r : ℤ) + ((digit : ℤ) - 1) * (power : ℤ)).gcd (m : ℤ) == 1)

private def digitCount (m r power : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => digitCount m r power d + if hit m r power d then 1 else 0

private def positionCount (m r : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => positionCount m r i + digitCount m r (10^i) 10

private theorem digitCount_eq (m r power k : ℕ) :
    digitCount m r power k = ((range k).filter (fun d => hit m r power d)).card := by
  induction k with
  | zero => simp [digitCount]
  | succ k ih =>
    rw [digitCount, ih, range_add_one]
    by_cases h : hit m r power k = true <;> simp [h, filter_insert]

private theorem positions_eq (m r i : ℕ) :
    positionCount m r i = ∑ j ∈ range i, ((range 10).filter (fun d => hit m r (10^j) d)).card := by
  induction i with
  | zero => simp [positionCount]
  | succ i ih => rw [positionCount, ih, digitCount_eq, sum_range_succ]

private theorem bound_by_smaller_sieve (m n : ℕ) (hm : m ∣ modulus) :
    surviving n ≤ positionCount m (rep n) n := by
  rw [positions_eq, surviving]
  apply sum_le_sum
  intro i _
  apply card_le_card
  intro d hd
  rcases mem_filter.mp hd with ⟨hd, hne, hok⟩
  apply mem_filter.mpr
  refine ⟨hd, ?_⟩
  have hfull : (raw n i d).natAbs.Coprime modulus := by simpa [ok, Int.gcd, Nat.Coprime] using hok
  have hsmall := hfull.of_dvd_right hm
  simpa [hit, raw, hne, Nat.Coprime, Int.gcd] using hsmall

private def passes (n m : ℕ) : Bool :=
  modulus % m == 0 && decide (1 + positionCount m (rep n) n ≤ 4*n)

private theorem checked_row {n m : ℕ} (h : passes n m = true) :
    1 + surviving n ≤ 4*n := by
  have hh := Bool.and_eq_true_iff.mp h
  have hm := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hh.1)
  exact (Nat.add_le_add_left (bound_by_smaller_sieve m n hm) 1).trans (of_decide_eq_true hh.2)

private theorem at_length {n : ℕ} (k m : ℕ) (e : n = k := by omega)
    (h : passes k m = true := by decide +kernel) :
    1 + surviving n ≤ 4*n := by
  subst n
  exact checked_row h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
/-- Every length from 4 through 719 has at most 4n candidate codes left
by the primorial sieve. Each case supplies a divisor; the kernel checks
both divisibility and the count. -/
theorem finite_bound (n : Fin 720) (hn : 4 ≤ n.val) : 1 + surviving n.val ≤ 4*n.val := by
  have ht := n.isLt
  by_cases h362 : n.val < 362
  · by_cases h183 : n.val < 183
    · by_cases h93 : n.val < 93
      · by_cases h48 : n.val < 48
        · by_cases h26 : n.val < 26
          · by_cases h15 : n.val < 15
            · by_cases h9 : n.val < 9
              · by_cases h6 : n.val < 6
                · by_cases h5 : n.val < 5
                  · exact at_length 4 42
                  · exact at_length 5 7854
                · by_cases h7 : n.val < 7
                  · exact at_length 6 85263598770
                  · by_cases h8 : n.val < 8
                    · exact at_length 7 42
                    · exact at_length 8 436254
              · by_cases h12 : n.val < 12
                · by_cases h10 : n.val < 10
                  · exact at_length 9 570570
                  · by_cases h11 : n.val < 11
                    · exact at_length 10 966
                    · exact at_length 11 156009
                · by_cases h13 : n.val < 13
                  · exact at_length 12 38670220976744490
                  · by_cases h14 : n.val < 14
                    · exact at_length 13 462
                    · exact at_length 14 213486
            · by_cases h20 : n.val < 20
              · by_cases h17 : n.val < 17
                · by_cases h16 : n.val < 16
                  · exact at_length 15 969969
                  · exact at_length 16 546
                · by_cases h18 : n.val < 18
                  · exact at_length 17 2163777
                  · by_cases h19 : n.val < 19
                    · exact at_length 18 391486783059920619419681865
                    · exact at_length 19 462
              · by_cases h23 : n.val < 23
                · by_cases h21 : n.val < 21
                  · exact at_length 20 88179
                  · by_cases h22 : n.val < 22
                    · exact at_length 21 969969
                    · exact at_length 22 546
                · by_cases h24 : n.val < 24
                  · exact at_length 23 969969
                  · by_cases h25 : n.val < 25
                    · exact at_length 24 112812891412578
                    · exact at_length 25 462
          · by_cases h37 : n.val < 37
            · by_cases h31 : n.val < 31
              · by_cases h28 : n.val < 28
                · by_cases h27 : n.val < 27
                  · exact at_length 26 269178
                  · exact at_length 27 1582581
                · by_cases h29 : n.val < 29
                  · exact at_length 28 546
                  · by_cases h30 : n.val < 30
                    · exact at_length 29 3208359
                    · exact at_length 30 3297875611326201342318
              · by_cases h34 : n.val < 34
                · by_cases h32 : n.val < 32
                  · exact at_length 31 462
                  · by_cases h33 : n.val < 33
                    · exact at_length 32 3698331
                    · exact at_length 33 1939938
                · by_cases h35 : n.val < 35
                  · exact at_length 34 4641
                  · by_cases h36 : n.val < 36
                    · exact at_length 35 1716099
                    · exact at_length 36 21773635051343727237
            · by_cases h42 : n.val < 42
              · by_cases h39 : n.val < 39
                · by_cases h38 : n.val < 38
                  · exact at_length 37 3003
                  · exact at_length 38 88179
                · by_cases h40 : n.val < 40
                  · exact at_length 39 3537534
                  · by_cases h41 : n.val < 41
                    · exact at_length 40 5187
                    · exact at_length 41 1716099
              · by_cases h45 : n.val < 45
                · by_cases h43 : n.val < 43
                  · exact at_length 42 252422971388624483958
                  · by_cases h44 : n.val < 44
                    · exact at_length 43 3003
                    · exact at_length 44 176358
                · by_cases h46 : n.val < 46
                  · exact at_length 45 969969
                  · by_cases h47 : n.val < 47
                    · exact at_length 46 4641
                    · exact at_length 47 1716099
        · by_cases h70 : n.val < 70
          · by_cases h59 : n.val < 59
            · by_cases h53 : n.val < 53
              · by_cases h50 : n.val < 50
                · by_cases h49 : n.val < 49
                  · exact at_length 48 26591345100707007262197657030801130329017010
                  · exact at_length 49 3003
                · by_cases h51 : n.val < 51
                  · exact at_length 50 2028117
                  · by_cases h52 : n.val < 52
                    · exact at_length 51 22309287
                    · exact at_length 52 4641
              · by_cases h56 : n.val < 56
                · by_cases h54 : n.val < 54
                  · exact at_length 53 969969
                  · by_cases h55 : n.val < 55
                    · exact at_length 54 34090864355745133570582914
                    · exact at_length 55 3003
                · by_cases h57 : n.val < 57
                  · exact at_length 56 88179
                  · by_cases h58 : n.val < 58
                    · exact at_length 57 969969
                    · exact at_length 58 5187
            · by_cases h64 : n.val < 64
              · by_cases h61 : n.val < 61
                · by_cases h60 : n.val < 60
                  · exact at_length 59 1716099
                  · exact at_length 60 31063115213853497719191219
                · by_cases h62 : n.val < 62
                  · exact at_length 61 3003
                  · by_cases h63 : n.val < 63
                    · exact at_length 62 2028117
                    · exact at_length 63 969969
              · by_cases h67 : n.val < 67
                · by_cases h65 : n.val < 65
                  · exact at_length 64 5187
                  · by_cases h66 : n.val < 66
                    · exact at_length 65 2163777
                    · exact at_length 66 3100083498861522427149
                · by_cases h68 : n.val < 68
                  · exact at_length 67 3003
                  · by_cases h69 : n.val < 69
                    · exact at_length 68 2028117
                    · exact at_length 69 969969
          · by_cases h81 : n.val < 81
            · by_cases h75 : n.val < 75
              · by_cases h72 : n.val < 72
                · by_cases h71 : n.val < 71
                  · exact at_length 70 5187
                  · exact at_length 71 969969
                · by_cases h73 : n.val < 73
                  · exact at_length 72 51663669202358898011657862
                  · by_cases h74 : n.val < 74
                    · exact at_length 73 3003
                    · exact at_length 74 88179
              · by_cases h78 : n.val < 78
                · by_cases h76 : n.val < 76
                  · exact at_length 75 22309287
                  · by_cases h77 : n.val < 77
                    · exact at_length 76 4641
                    · exact at_length 77 1716099
                · by_cases h79 : n.val < 79
                  · exact at_length 78 6425088123147062534571
                  · by_cases h80 : n.val < 80
                    · exact at_length 79 3003
                    · exact at_length 80 3698331
            · by_cases h87 : n.val < 87
              · by_cases h84 : n.val < 84
                · by_cases h82 : n.val < 82
                  · exact at_length 81 22309287
                  · by_cases h83 : n.val < 83
                    · exact at_length 82 4641
                    · exact at_length 83 2163777
                · by_cases h85 : n.val < 85
                  · exact at_length 84 8344888597483134950295596001
                  · by_cases h86 : n.val < 86
                    · exact at_length 85 3003
                    · exact at_length 86 88179
              · by_cases h90 : n.val < 90
                · by_cases h88 : n.val < 88
                  · exact at_length 87 1768767
                  · by_cases h89 : n.val < 89
                    · exact at_length 88 5187
                    · exact at_length 89 969969
                · by_cases h91 : n.val < 91
                  · exact at_length 90 276926032383097556233456626
                  · by_cases h92 : n.val < 92
                    · exact at_length 91 3003
                    · exact at_length 92 88179
      · by_cases h138 : n.val < 138
        · by_cases h115 : n.val < 115
          · by_cases h104 : n.val < 104
            · by_cases h98 : n.val < 98
              · by_cases h95 : n.val < 95
                · by_cases h94 : n.val < 94
                  · exact at_length 93 969969
                  · exact at_length 94 4641
                · by_cases h96 : n.val < 96
                  · exact at_length 95 969969
                  · by_cases h97 : n.val < 97
                    · exact at_length 96 123984385310737852529699058639
                    · exact at_length 97 3003
              · by_cases h101 : n.val < 101
                · by_cases h99 : n.val < 99
                  · exact at_length 98 2557191
                  · by_cases h100 : n.val < 100
                    · exact at_length 99 30069039
                    · exact at_length 100 4641
                · by_cases h102 : n.val < 102
                  · exact at_length 101 1716099
                  · by_cases h103 : n.val < 103
                    · exact at_length 102 13987659635165461602
                    · exact at_length 103 3003
            · by_cases h109 : n.val < 109
              · by_cases h106 : n.val < 106
                · by_cases h105 : n.val < 105
                  · exact at_length 104 88179
                  · exact at_length 105 969969
                · by_cases h107 : n.val < 107
                  · exact at_length 106 5187
                  · by_cases h108 : n.val < 108
                    · exact at_length 107 1716099
                    · exact at_length 108 553612680614717049716026860610957286413473196938
              · by_cases h112 : n.val < 112
                · by_cases h110 : n.val < 110
                  · exact at_length 109 3003
                  · by_cases h111 : n.val < 111
                    · exact at_length 110 88179
                    · exact at_length 111 969969
                · by_cases h113 : n.val < 113
                  · exact at_length 112 861
                  · by_cases h114 : n.val < 114
                    · exact at_length 113 1716099
                    · exact at_length 114 77217469060352271
          · by_cases h126 : n.val < 126
            · by_cases h120 : n.val < 120
              · by_cases h117 : n.val < 117
                · by_cases h116 : n.val < 116
                  · exact at_length 115 3003
                  · exact at_length 116 2028117
                · by_cases h118 : n.val < 118
                  · exact at_length 117 969969
                  · by_cases h119 : n.val < 119
                    · exact at_length 118 4641
                    · exact at_length 119 1716099
              · by_cases h123 : n.val < 123
                · by_cases h121 : n.val < 121
                  · exact at_length 120 4087102279141544168959009212054
                  · by_cases h122 : n.val < 122
                    · exact at_length 121 3003
                    · exact at_length 122 88179
                · by_cases h124 : n.val < 124
                  · exact at_length 123 22309287
                  · by_cases h125 : n.val < 125
                    · exact at_length 124 4641
                    · exact at_length 125 969969
            · by_cases h132 : n.val < 132
              · by_cases h129 : n.val < 129
                · by_cases h127 : n.val < 127
                  · exact at_length 126 185562916012217063526717
                  · by_cases h128 : n.val < 128
                    · exact at_length 127 3003
                    · exact at_length 128 119301
                · by_cases h130 : n.val < 130
                  · exact at_length 129 30069039
                  · by_cases h131 : n.val < 131
                    · exact at_length 130 4641
                    · exact at_length 131 969969
              · by_cases h135 : n.val < 135
                · by_cases h133 : n.val < 133
                  · exact at_length 132 1894126205446659045435705924891
                  · by_cases h134 : n.val < 134
                    · exact at_length 133 3003
                    · exact at_length 134 88179
                · by_cases h136 : n.val < 136
                  · exact at_length 135 22309287
                  · by_cases h137 : n.val < 137
                    · exact at_length 136 4641
                    · exact at_length 137 2163777
        · by_cases h160 : n.val < 160
          · by_cases h149 : n.val < 149
            · by_cases h143 : n.val < 143
              · by_cases h140 : n.val < 140
                · by_cases h139 : n.val < 139
                  · exact at_length 138 20922350679144309818332014
                  · exact at_length 139 3003
                · by_cases h141 : n.val < 141
                  · exact at_length 140 2028117
                  · by_cases h142 : n.val < 142
                    · exact at_length 141 969969
                    · exact at_length 142 4641
              · by_cases h146 : n.val < 146
                · by_cases h144 : n.val < 144
                  · exact at_length 143 1716099
                  · by_cases h145 : n.val < 145
                    · exact at_length 144 28029458559196512995257988922235905820473
                    · exact at_length 145 3003
                · by_cases h147 : n.val < 147
                  · exact at_length 146 88179
                  · by_cases h148 : n.val < 148
                    · exact at_length 147 1582581
                    · exact at_length 148 4641
            · by_cases h154 : n.val < 154
              · by_cases h151 : n.val < 151
                · by_cases h150 : n.val < 150
                  · exact at_length 149 969969
                  · exact at_length 150 4010446470205040182719588606
                · by_cases h152 : n.val < 152
                  · exact at_length 151 3003
                  · by_cases h153 : n.val < 153
                    · exact at_length 152 88179
                    · exact at_length 153 969969
              · by_cases h157 : n.val < 157
                · by_cases h155 : n.val < 155
                  · exact at_length 154 4641
                  · by_cases h156 : n.val < 156
                    · exact at_length 155 2163777
                    · exact at_length 156 15887659792737331473
                · by_cases h158 : n.val < 158
                  · exact at_length 157 3003
                  · by_cases h159 : n.val < 159
                    · exact at_length 158 2028117
                    · exact at_length 159 969969
          · by_cases h171 : n.val < 171
            · by_cases h165 : n.val < 165
              · by_cases h162 : n.val < 162
                · by_cases h161 : n.val < 161
                  · exact at_length 160 5187
                  · exact at_length 161 969969
                · by_cases h163 : n.val < 163
                  · exact at_length 162 610489759911536356367313
                  · by_cases h164 : n.val < 164
                    · exact at_length 163 3003
                    · exact at_length 164 88179
              · by_cases h168 : n.val < 168
                · by_cases h166 : n.val < 166
                  · exact at_length 165 969969
                  · by_cases h167 : n.val < 167
                    · exact at_length 166 5187
                    · exact at_length 167 1716099
                · by_cases h169 : n.val < 169
                  · exact at_length 168 40660033373656379350863166429618062
                  · by_cases h170 : n.val < 170
                    · exact at_length 169 3003
                    · exact at_length 170 88179
            · by_cases h177 : n.val < 177
              · by_cases h174 : n.val < 174
                · by_cases h172 : n.val < 172
                  · exact at_length 171 2339337
                  · by_cases h173 : n.val < 173
                    · exact at_length 172 4641
                    · exact at_length 173 1716099
                · by_cases h175 : n.val < 175
                  · exact at_length 174 67732637212823765154
                  · by_cases h176 : n.val < 176
                    · exact at_length 175 3003
                    · exact at_length 176 6592677
              · by_cases h180 : n.val < 180
                · by_cases h178 : n.val < 178
                  · exact at_length 177 1768767
                  · by_cases h179 : n.val < 179
                    · exact at_length 178 4641
                    · exact at_length 179 1716099
                · by_cases h181 : n.val < 181
                  · exact at_length 180 14555724235195388720262244497161018562
                  · by_cases h182 : n.val < 182
                    · exact at_length 181 3003
                    · exact at_length 182 88179
    · by_cases h272 : n.val < 272
      · by_cases h227 : n.val < 227
        · by_cases h205 : n.val < 205
          · by_cases h194 : n.val < 194
            · by_cases h188 : n.val < 188
              · by_cases h185 : n.val < 185
                · by_cases h184 : n.val < 184
                  · exact at_length 183 22309287
                  · exact at_length 184 5187
                · by_cases h186 : n.val < 186
                  · exact at_length 185 1716099
                  · by_cases h187 : n.val < 187
                    · exact at_length 186 271740411340035264753
                    · exact at_length 187 3003
              · by_cases h191 : n.val < 191
                · by_cases h189 : n.val < 189
                  · exact at_length 188 2028117
                  · by_cases h190 : n.val < 190
                    · exact at_length 189 969969
                    · exact at_length 190 4641
                · by_cases h192 : n.val < 192
                  · exact at_length 191 2163777
                  · by_cases h193 : n.val < 193
                    · exact at_length 192 479101347548929145740413
                    · exact at_length 193 3003
            · by_cases h199 : n.val < 199
              · by_cases h196 : n.val < 196
                · by_cases h195 : n.val < 195
                  · exact at_length 194 2557191
                  · exact at_length 195 22309287
                · by_cases h197 : n.val < 197
                  · exact at_length 196 4641
                  · by_cases h198 : n.val < 198
                    · exact at_length 197 969969
                    · exact at_length 198 8245530666800665167954482353618572477383473677157118276194062
              · by_cases h202 : n.val < 202
                · by_cases h200 : n.val < 200
                  · exact at_length 199 3003
                  · by_cases h201 : n.val < 201
                    · exact at_length 200 88179
                    · exact at_length 201 969969
                · by_cases h203 : n.val < 203
                  · exact at_length 202 861
                  · by_cases h204 : n.val < 204
                    · exact at_length 203 969969
                    · exact at_length 204 48658921181213637
          · by_cases h216 : n.val < 216
            · by_cases h210 : n.val < 210
              · by_cases h207 : n.val < 207
                · by_cases h206 : n.val < 206
                  · exact at_length 205 3003
                  · exact at_length 206 2028117
                · by_cases h208 : n.val < 208
                  · exact at_length 207 969969
                  · by_cases h209 : n.val < 209
                    · exact at_length 208 6279
                    · exact at_length 209 1716099
              · by_cases h213 : n.val < 213
                · by_cases h211 : n.val < 211
                  · exact at_length 210 4859418074775885444149408229
                  · by_cases h212 : n.val < 212
                    · exact at_length 211 3003
                    · exact at_length 212 2028117
                · by_cases h214 : n.val < 214
                  · exact at_length 213 969969
                  · by_cases h215 : n.val < 215
                    · exact at_length 214 5187
                    · exact at_length 215 969969
            · by_cases h221 : n.val < 221
              · by_cases h218 : n.val < 218
                · by_cases h217 : n.val < 217
                  · exact at_length 216 156403681444890901489713
                  · exact at_length 217 3003
                · by_cases h219 : n.val < 219
                  · exact at_length 218 88179
                  · by_cases h220 : n.val < 220
                    · exact at_length 219 22309287
                    · exact at_length 220 4641
              · by_cases h224 : n.val < 224
                · by_cases h222 : n.val < 222
                  · exact at_length 221 969969
                  · by_cases h223 : n.val < 223
                    · exact at_length 222 8726864685468409767
                    · exact at_length 223 3003
                · by_cases h225 : n.val < 225
                  · exact at_length 224 5129943
                  · by_cases h226 : n.val < 226
                    · exact at_length 225 22309287
                    · exact at_length 226 4641
        · by_cases h249 : n.val < 249
          · by_cases h238 : n.val < 238
            · by_cases h232 : n.val < 232
              · by_cases h229 : n.val < 229
                · by_cases h228 : n.val < 228
                  · exact at_length 227 7535913
                  · exact at_length 228 1159840727829733752990004908597423
                · by_cases h230 : n.val < 230
                  · exact at_length 229 3003
                  · by_cases h231 : n.val < 231
                    · exact at_length 230 88179
                    · exact at_length 231 39768729
              · by_cases h235 : n.val < 235
                · by_cases h233 : n.val < 233
                  · exact at_length 232 5187
                  · by_cases h234 : n.val < 234
                    · exact at_length 233 1716099
                    · exact at_length 234 129738128581712247593703
                · by_cases h236 : n.val < 236
                  · exact at_length 235 3003
                  · by_cases h237 : n.val < 237
                    · exact at_length 236 88179
                    · exact at_length 237 969969
            · by_cases h243 : n.val < 243
              · by_cases h240 : n.val < 240
                · by_cases h239 : n.val < 239
                  · exact at_length 238 4641
                  · exact at_length 239 1716099
                · by_cases h241 : n.val < 241
                  · exact at_length 240 863349364182435512734104615355183379490486356982025196439
                  · by_cases h242 : n.val < 242
                    · exact at_length 241 3003
                    · exact at_length 242 2733549
              · by_cases h246 : n.val < 246
                · by_cases h244 : n.val < 244
                  · exact at_length 243 22309287
                  · by_cases h245 : n.val < 245
                    · exact at_length 244 4641
                    · exact at_length 245 1716099
                · by_cases h247 : n.val < 247
                  · exact at_length 246 8835932923515684609
                  · by_cases h248 : n.val < 248
                    · exact at_length 247 3003
                    · exact at_length 248 88179
          · by_cases h260 : n.val < 260
            · by_cases h254 : n.val < 254
              · by_cases h251 : n.val < 251
                · by_cases h250 : n.val < 250
                  · exact at_length 249 969969
                  · exact at_length 250 5187
                · by_cases h252 : n.val < 252
                  · exact at_length 251 1716099
                  · by_cases h253 : n.val < 253
                    · exact at_length 252 5966632122280034448003371663023189084334289754007077989
                    · exact at_length 253 3003
              · by_cases h257 : n.val < 257
                · by_cases h255 : n.val < 255
                  · exact at_length 254 88179
                  · by_cases h256 : n.val < 256
                    · exact at_length 255 969969
                    · exact at_length 256 5187
                · by_cases h258 : n.val < 258
                  · exact at_length 257 969969
                  · by_cases h259 : n.val < 259
                    · exact at_length 258 681650333192649361594641
                    · exact at_length 259 3003
            · by_cases h266 : n.val < 266
              · by_cases h263 : n.val < 263
                · by_cases h261 : n.val < 261
                  · exact at_length 260 2028117
                  · by_cases h262 : n.val < 262
                    · exact at_length 261 969969
                    · exact at_length 262 861
                · by_cases h264 : n.val < 264
                  · exact at_length 263 7535913
                  · by_cases h265 : n.val < 265
                    · exact at_length 264 41043513746197647867955351886727
                    · exact at_length 265 3003
              · by_cases h269 : n.val < 269
                · by_cases h267 : n.val < 267
                  · exact at_length 266 88179
                  · by_cases h268 : n.val < 268
                    · exact at_length 267 1768767
                    · exact at_length 268 4641
                · by_cases h270 : n.val < 270
                  · exact at_length 269 969969
                  · by_cases h271 : n.val < 271
                    · exact at_length 270 639681175166871932254424477283
                    · exact at_length 271 3003
      · by_cases h317 : n.val < 317
        · by_cases h294 : n.val < 294
          · by_cases h283 : n.val < 283
            · by_cases h277 : n.val < 277
              · by_cases h274 : n.val < 274
                · by_cases h273 : n.val < 273
                  · exact at_length 272 119301
                  · exact at_length 273 22309287
                · by_cases h275 : n.val < 275
                  · exact at_length 274 4641
                  · by_cases h276 : n.val < 276
                    · exact at_length 275 1716099
                    · exact at_length 276 3962679719966592467871
              · by_cases h280 : n.val < 280
                · by_cases h278 : n.val < 278
                  · exact at_length 277 3003
                  · by_cases h279 : n.val < 279
                    · exact at_length 278 88179
                    · exact at_length 279 22309287
                · by_cases h281 : n.val < 281
                  · exact at_length 280 4641
                  · by_cases h282 : n.val < 282
                    · exact at_length 281 1716099
                    · exact at_length 282 11544032349504025539
            · by_cases h288 : n.val < 288
              · by_cases h285 : n.val < 285
                · by_cases h284 : n.val < 284
                  · exact at_length 283 3003
                  · exact at_length 284 2028117
                · by_cases h286 : n.val < 286
                  · exact at_length 285 969969
                  · by_cases h287 : n.val < 287
                    · exact at_length 286 4641
                    · exact at_length 287 969969
              · by_cases h291 : n.val < 291
                · by_cases h289 : n.val < 289
                  · exact at_length 288 150728662848636234874221779254305507914641152486573624796355226
                  · by_cases h290 : n.val < 290
                    · exact at_length 289 3003
                    · exact at_length 290 88179
                · by_cases h292 : n.val < 292
                  · exact at_length 291 22309287
                  · by_cases h293 : n.val < 293
                    · exact at_length 292 4641
                    · exact at_length 293 969969
          · by_cases h305 : n.val < 305
            · by_cases h299 : n.val < 299
              · by_cases h296 : n.val < 296
                · by_cases h295 : n.val < 295
                  · exact at_length 294 4133487261213317049
                  · exact at_length 295 3003
                · by_cases h297 : n.val < 297
                  · exact at_length 296 88179
                  · by_cases h298 : n.val < 298
                    · exact at_length 297 969969
                    · exact at_length 298 4641
              · by_cases h302 : n.val < 302
                · by_cases h300 : n.val < 300
                  · exact at_length 299 1716099
                  · by_cases h301 : n.val < 301
                    · exact at_length 300 25693589120538552315008109
                    · exact at_length 301 3003
                · by_cases h303 : n.val < 303
                  · exact at_length 302 2028117
                  · by_cases h304 : n.val < 304
                    · exact at_length 303 969969
                    · exact at_length 304 5187
            · by_cases h311 : n.val < 311
              · by_cases h308 : n.val < 308
                · by_cases h306 : n.val < 306
                  · exact at_length 305 1716099
                  · by_cases h307 : n.val < 307
                    · exact at_length 306 124969318464353006309883
                    · exact at_length 307 3003
                · by_cases h309 : n.val < 309
                  · exact at_length 308 88179
                  · by_cases h310 : n.val < 310
                    · exact at_length 309 969969
                    · exact at_length 310 5187
              · by_cases h314 : n.val < 314
                · by_cases h312 : n.val < 312
                  · exact at_length 311 1716099
                  · by_cases h313 : n.val < 313
                    · exact at_length 312 58674970182779770396143
                    · exact at_length 313 3003
                · by_cases h315 : n.val < 315
                  · exact at_length 314 88179
                  · by_cases h316 : n.val < 316
                    · exact at_length 315 22309287
                    · exact at_length 316 4641
        · by_cases h339 : n.val < 339
          · by_cases h328 : n.val < 328
            · by_cases h322 : n.val < 322
              · by_cases h319 : n.val < 319
                · by_cases h318 : n.val < 318
                  · exact at_length 317 1716099
                  · exact at_length 318 13072081929878844577888449
                · by_cases h320 : n.val < 320
                  · exact at_length 319 3003
                  · by_cases h321 : n.val < 321
                    · exact at_length 320 3459729
                    · exact at_length 321 39768729
              · by_cases h325 : n.val < 325
                · by_cases h323 : n.val < 323
                  · exact at_length 322 4641
                  · by_cases h324 : n.val < 324
                    · exact at_length 323 969969
                    · exact at_length 324 11255982657835020810158811
                · by_cases h326 : n.val < 326
                  · exact at_length 325 3003
                  · by_cases h327 : n.val < 327
                    · exact at_length 326 88179
                    · exact at_length 327 1768767
            · by_cases h333 : n.val < 333
              · by_cases h330 : n.val < 330
                · by_cases h329 : n.val < 329
                  · exact at_length 328 5187
                  · exact at_length 329 969969
                · by_cases h331 : n.val < 331
                  · exact at_length 330 3553245589744537643774264964951
                  · by_cases h332 : n.val < 332
                    · exact at_length 331 3003
                    · exact at_length 332 2028117
              · by_cases h336 : n.val < 336
                · by_cases h334 : n.val < 334
                  · exact at_length 333 969969
                  · by_cases h335 : n.val < 335
                    · exact at_length 334 4641
                    · exact at_length 335 2163777
                · by_cases h337 : n.val < 337
                  · exact at_length 336 23309872251216390054851322907763319
                  · by_cases h338 : n.val < 338
                    · exact at_length 337 3003
                    · exact at_length 338 2028117
          · by_cases h350 : n.val < 350
            · by_cases h344 : n.val < 344
              · by_cases h341 : n.val < 341
                · by_cases h340 : n.val < 340
                  · exact at_length 339 30069039
                  · exact at_length 340 4641
                · by_cases h342 : n.val < 342
                  · exact at_length 341 1716099
                  · by_cases h343 : n.val < 343
                    · exact at_length 342 99545479902655552298462811
                    · exact at_length 343 3003
              · by_cases h347 : n.val < 347
                · by_cases h345 : n.val < 345
                  · exact at_length 344 88179
                  · by_cases h346 : n.val < 346
                    · exact at_length 345 969969
                    · exact at_length 346 5187
                · by_cases h348 : n.val < 348
                  · exact at_length 347 969969
                  · by_cases h349 : n.val < 349
                    · exact at_length 348 16753395908536918970026934003289
                    · exact at_length 349 3003
            · by_cases h356 : n.val < 356
              · by_cases h353 : n.val < 353
                · by_cases h351 : n.val < 351
                  · exact at_length 350 2028117
                  · by_cases h352 : n.val < 352
                    · exact at_length 351 969969
                    · exact at_length 352 861
                · by_cases h354 : n.val < 354
                  · exact at_length 353 2163777
                  · by_cases h355 : n.val < 355
                    · exact at_length 354 16117560017900215791
                    · exact at_length 355 3003
              · by_cases h359 : n.val < 359
                · by_cases h357 : n.val < 357
                  · exact at_length 356 2028117
                  · by_cases h358 : n.val < 358
                    · exact at_length 357 969969
                    · exact at_length 358 5187
                · by_cases h360 : n.val < 360
                  · exact at_length 359 969969
                  · by_cases h361 : n.val < 361
                    · exact at_length 360 1699025116966156122121563945066642549894
                    · exact at_length 361 3003
  · by_cases h541 : n.val < 541
    · by_cases h451 : n.val < 451
      · by_cases h406 : n.val < 406
        · by_cases h384 : n.val < 384
          · by_cases h373 : n.val < 373
            · by_cases h367 : n.val < 367
              · by_cases h364 : n.val < 364
                · by_cases h363 : n.val < 363
                  · exact at_length 362 88179
                  · exact at_length 363 22309287
                · by_cases h365 : n.val < 365
                  · exact at_length 364 4641
                  · by_cases h366 : n.val < 366
                    · exact at_length 365 1716099
                    · exact at_length 366 13123769189276058033
              · by_cases h370 : n.val < 370
                · by_cases h368 : n.val < 368
                  · exact at_length 367 3003
                  · by_cases h369 : n.val < 369
                    · exact at_length 368 5129943
                    · exact at_length 369 30069039
                · by_cases h371 : n.val < 371
                  · exact at_length 370 4641
                  · by_cases h372 : n.val < 372
                    · exact at_length 371 1716099
                    · exact at_length 372 15040413948106464393
            · by_cases h378 : n.val < 378
              · by_cases h375 : n.val < 375
                · by_cases h374 : n.val < 374
                  · exact at_length 373 3003
                  · exact at_length 374 88179
                · by_cases h376 : n.val < 376
                  · exact at_length 375 22309287
                  · by_cases h377 : n.val < 377
                    · exact at_length 376 5187
                    · exact at_length 377 1716099
              · by_cases h381 : n.val < 381
                · by_cases h379 : n.val < 379
                  · exact at_length 378 8394382403645980321920426638706903
                  · by_cases h380 : n.val < 380
                    · exact at_length 379 3003
                    · exact at_length 380 88179
                · by_cases h382 : n.val < 382
                  · exact at_length 381 969969
                  · by_cases h383 : n.val < 383
                    · exact at_length 382 4641
                    · exact at_length 383 1716099
          · by_cases h395 : n.val < 395
            · by_cases h389 : n.val < 389
              · by_cases h386 : n.val < 386
                · by_cases h385 : n.val < 385
                  · exact at_length 384 2965476571292896790976085029
                  · exact at_length 385 3003
                · by_cases h387 : n.val < 387
                  · exact at_length 386 2028117
                  · by_cases h388 : n.val < 388
                    · exact at_length 387 1768767
                    · exact at_length 388 4641
              · by_cases h392 : n.val < 392
                · by_cases h390 : n.val < 390
                  · exact at_length 389 2163777
                  · by_cases h391 : n.val < 391
                    · exact at_length 390 23139494777722618189260600393957
                    · exact at_length 391 3003
                · by_cases h393 : n.val < 393
                  · exact at_length 392 88179
                  · by_cases h394 : n.val < 394
                    · exact at_length 393 969969
                    · exact at_length 394 5187
            · by_cases h400 : n.val < 400
              · by_cases h397 : n.val < 397
                · by_cases h396 : n.val < 396
                  · exact at_length 395 969969
                  · exact at_length 396 13832713217549137629322023855723567147791931
                · by_cases h398 : n.val < 398
                  · exact at_length 397 3003
                  · by_cases h399 : n.val < 399
                    · exact at_length 398 88179
                    · exact at_length 399 969969
              · by_cases h403 : n.val < 403
                · by_cases h401 : n.val < 401
                  · exact at_length 400 5187
                  · by_cases h402 : n.val < 402
                    · exact at_length 401 969969
                    · exact at_length 402 9747436599752008731
                · by_cases h404 : n.val < 404
                  · exact at_length 403 3003
                  · by_cases h405 : n.val < 405
                    · exact at_length 404 2028117
                    · exact at_length 405 969969
        · by_cases h428 : n.val < 428
          · by_cases h417 : n.val < 417
            · by_cases h411 : n.val < 411
              · by_cases h408 : n.val < 408
                · by_cases h407 : n.val < 407
                  · exact at_length 406 4641
                  · exact at_length 407 1716099
                · by_cases h409 : n.val < 409
                  · exact at_length 408 310649637821061297363047051658
                  · by_cases h410 : n.val < 410
                    · exact at_length 409 3003
                    · exact at_length 410 88179
              · by_cases h414 : n.val < 414
                · by_cases h412 : n.val < 412
                  · exact at_length 411 22309287
                  · by_cases h413 : n.val < 413
                    · exact at_length 412 4641
                    · exact at_length 413 969969
                · by_cases h415 : n.val < 415
                  · exact at_length 414 6421128066511853012913
                  · by_cases h416 : n.val < 416
                    · exact at_length 415 3003
                    · exact at_length 416 119301
            · by_cases h422 : n.val < 422
              · by_cases h419 : n.val < 419
                · by_cases h418 : n.val < 418
                  · exact at_length 417 1768767
                  · exact at_length 418 4641
                · by_cases h420 : n.val < 420
                  · exact at_length 419 969969
                  · by_cases h421 : n.val < 421
                    · exact at_length 420 2057428760687133331433998605518331676235194336420867242395727
                    · exact at_length 421 3003
              · by_cases h425 : n.val < 425
                · by_cases h423 : n.val < 423
                  · exact at_length 422 88179
                  · by_cases h424 : n.val < 424
                    · exact at_length 423 22309287
                    · exact at_length 424 4641
                · by_cases h426 : n.val < 426
                  · exact at_length 425 1716099
                  · by_cases h427 : n.val < 427
                    · exact at_length 426 45218009037699202593
                    · exact at_length 427 3003
          · by_cases h439 : n.val < 439
            · by_cases h433 : n.val < 433
              · by_cases h430 : n.val < 430
                · by_cases h429 : n.val < 429
                  · exact at_length 428 2028117
                  · exact at_length 429 969969
                · by_cases h431 : n.val < 431
                  · exact at_length 430 4641
                  · by_cases h432 : n.val < 432
                    · exact at_length 431 1716099
                    · exact at_length 432 103369221023064076487040753907828507664907502829967
              · by_cases h436 : n.val < 436
                · by_cases h434 : n.val < 434
                  · exact at_length 433 3003
                  · by_cases h435 : n.val < 435
                    · exact at_length 434 88179
                    · exact at_length 435 22309287
                · by_cases h437 : n.val < 437
                  · exact at_length 436 4641
                  · by_cases h438 : n.val < 438
                    · exact at_length 437 1716099
                    · exact at_length 438 305840035225265840718362391
            · by_cases h445 : n.val < 445
              · by_cases h442 : n.val < 442
                · by_cases h440 : n.val < 440
                  · exact at_length 439 3003
                  · by_cases h441 : n.val < 441
                    · exact at_length 440 88179
                    · exact at_length 441 969969
                · by_cases h443 : n.val < 443
                  · exact at_length 442 861
                  · by_cases h444 : n.val < 444
                    · exact at_length 443 1716099
                    · exact at_length 444 3261704990561968713
              · by_cases h448 : n.val < 448
                · by_cases h446 : n.val < 446
                  · exact at_length 445 3003
                  · by_cases h447 : n.val < 447
                    · exact at_length 446 2028117
                    · exact at_length 447 969969
                · by_cases h449 : n.val < 449
                  · exact at_length 448 5187
                  · by_cases h450 : n.val < 450
                    · exact at_length 449 1716099
                    · exact at_length 450 38372865970308471457352178885651
      · by_cases h496 : n.val < 496
        · by_cases h473 : n.val < 473
          · by_cases h462 : n.val < 462
            · by_cases h456 : n.val < 456
              · by_cases h453 : n.val < 453
                · by_cases h452 : n.val < 452
                  · exact at_length 451 3003
                  · exact at_length 452 88179
                · by_cases h454 : n.val < 454
                  · exact at_length 453 969969
                  · by_cases h455 : n.val < 455
                    · exact at_length 454 5187
                    · exact at_length 455 969969
              · by_cases h459 : n.val < 459
                · by_cases h457 : n.val < 457
                  · exact at_length 456 17090447652982402293
                  · by_cases h458 : n.val < 458
                    · exact at_length 457 3003
                    · exact at_length 458 88179
                · by_cases h460 : n.val < 460
                  · exact at_length 459 30069039
                  · by_cases h461 : n.val < 461
                    · exact at_length 460 4641
                    · exact at_length 461 1716099
            · by_cases h467 : n.val < 467
              · by_cases h464 : n.val < 464
                · by_cases h463 : n.val < 463
                  · exact at_length 462 872698011552460040387347853211
                  · exact at_length 463 3003
                · by_cases h465 : n.val < 465
                  · exact at_length 464 3459729
                  · by_cases h466 : n.val < 466
                    · exact at_length 465 22309287
                    · exact at_length 466 4641
              · by_cases h470 : n.val < 470
                · by_cases h468 : n.val < 468
                  · exact at_length 467 969969
                  · by_cases h469 : n.val < 469
                    · exact at_length 468 13396294473412220706556393119910048570731561
                    · exact at_length 469 3003
                · by_cases h471 : n.val < 471
                  · exact at_length 470 88179
                  · by_cases h472 : n.val < 472
                    · exact at_length 471 39768729
                    · exact at_length 472 861
          · by_cases h484 : n.val < 484
            · by_cases h478 : n.val < 478
              · by_cases h475 : n.val < 475
                · by_cases h474 : n.val < 474
                  · exact at_length 473 1716099
                  · exact at_length 474 16117560017900215791
                · by_cases h476 : n.val < 476
                  · exact at_length 475 3003
                  · by_cases h477 : n.val < 477
                    · exact at_length 476 2028117
                    · exact at_length 477 969969
              · by_cases h481 : n.val < 481
                · by_cases h479 : n.val < 479
                  · exact at_length 478 4641
                  · by_cases h480 : n.val < 480
                    · exact at_length 479 1716099
                    · exact at_length 480 2858129002818123897716336352020268486371192681253
                · by_cases h482 : n.val < 482
                  · exact at_length 481 3003
                  · by_cases h483 : n.val < 483
                    · exact at_length 482 2028117
                    · exact at_length 483 22309287
            · by_cases h490 : n.val < 490
              · by_cases h487 : n.val < 487
                · by_cases h485 : n.val < 485
                  · exact at_length 484 4641
                  · by_cases h486 : n.val < 486
                    · exact at_length 485 969969
                    · exact at_length 486 4215308771341190194023471
                · by_cases h488 : n.val < 488
                  · exact at_length 487 3003
                  · by_cases h489 : n.val < 489
                    · exact at_length 488 88179
                    · exact at_length 489 969969
              · by_cases h493 : n.val < 493
                · by_cases h491 : n.val < 491
                  · exact at_length 490 5187
                  · by_cases h492 : n.val < 492
                    · exact at_length 491 969969
                    · exact at_length 492 84263009850394347
                · by_cases h494 : n.val < 494
                  · exact at_length 493 3003
                  · by_cases h495 : n.val < 495
                    · exact at_length 494 2028117
                    · exact at_length 495 969969
        · by_cases h518 : n.val < 518
          · by_cases h507 : n.val < 507
            · by_cases h501 : n.val < 501
              · by_cases h498 : n.val < 498
                · by_cases h497 : n.val < 497
                  · exact at_length 496 5187
                  · exact at_length 497 1716099
                · by_cases h499 : n.val < 499
                  · exact at_length 498 943791373481267113858385589
                  · by_cases h500 : n.val < 500
                    · exact at_length 499 3003
                    · exact at_length 500 2028117
              · by_cases h504 : n.val < 504
                · by_cases h502 : n.val < 502
                  · exact at_length 501 969969
                  · by_cases h503 : n.val < 503
                    · exact at_length 502 5187
                    · exact at_length 503 1716099
                · by_cases h505 : n.val < 505
                  · exact at_length 504 51229680521520551442810789607559547
                  · by_cases h506 : n.val < 506
                    · exact at_length 505 3003
                    · exact at_length 506 88179
            · by_cases h512 : n.val < 512
              · by_cases h509 : n.val < 509
                · by_cases h508 : n.val < 508
                  · exact at_length 507 1768767
                  · exact at_length 508 4641
                · by_cases h510 : n.val < 510
                  · exact at_length 509 1716099
                  · by_cases h511 : n.val < 511
                    · exact at_length 510 1645978858811810329081818963
                    · exact at_length 511 3003
              · by_cases h515 : n.val < 515
                · by_cases h513 : n.val < 513
                  · exact at_length 512 3698331
                  · by_cases h514 : n.val < 514
                    · exact at_length 513 22309287
                    · exact at_length 514 4641
                · by_cases h516 : n.val < 516
                  · exact at_length 515 1716099
                  · by_cases h517 : n.val < 517
                    · exact at_length 516 6575232929938836303
                    · exact at_length 517 3003
          · by_cases h529 : n.val < 529
            · by_cases h523 : n.val < 523
              · by_cases h520 : n.val < 520
                · by_cases h519 : n.val < 519
                  · exact at_length 518 88179
                  · exact at_length 519 30069039
                · by_cases h521 : n.val < 521
                  · exact at_length 520 5187
                  · by_cases h522 : n.val < 522
                    · exact at_length 521 969969
                    · exact at_length 522 2625748638447467018455923891
              · by_cases h526 : n.val < 526
                · by_cases h524 : n.val < 524
                  · exact at_length 523 3003
                  · by_cases h525 : n.val < 525
                    · exact at_length 524 88179
                    · exact at_length 525 969969
                · by_cases h527 : n.val < 527
                  · exact at_length 526 4641
                  · by_cases h528 : n.val < 528
                    · exact at_length 527 969969
                    · exact at_length 528 13702289203842118248186480659165861101208293472288011609532844922000317774
            · by_cases h535 : n.val < 535
              · by_cases h532 : n.val < 532
                · by_cases h530 : n.val < 530
                  · exact at_length 529 3003
                  · by_cases h531 : n.val < 531
                    · exact at_length 530 2028117
                    · exact at_length 531 2339337
                · by_cases h533 : n.val < 533
                  · exact at_length 532 4641
                  · by_cases h534 : n.val < 534
                    · exact at_length 533 1716099
                    · exact at_length 534 3012541563257163273
              · by_cases h538 : n.val < 538
                · by_cases h536 : n.val < 536
                  · exact at_length 535 3003
                  · by_cases h537 : n.val < 537
                    · exact at_length 536 88179
                    · exact at_length 537 969969
                · by_cases h539 : n.val < 539
                  · exact at_length 538 5187
                  · by_cases h540 : n.val < 540
                    · exact at_length 539 1716099
                    · exact at_length 540 1638382936080882970002242023429281387915475507917
    · by_cases h630 : n.val < 630
      · by_cases h585 : n.val < 585
        · by_cases h563 : n.val < 563
          · by_cases h552 : n.val < 552
            · by_cases h546 : n.val < 546
              · by_cases h543 : n.val < 543
                · by_cases h542 : n.val < 542
                  · exact at_length 541 3003
                  · exact at_length 542 88179
                · by_cases h544 : n.val < 544
                  · exact at_length 543 969969
                  · by_cases h545 : n.val < 545
                    · exact at_length 544 5187
                    · exact at_length 545 969969
              · by_cases h549 : n.val < 549
                · by_cases h547 : n.val < 547
                  · exact at_length 546 971629658278491408861
                  · by_cases h548 : n.val < 548
                    · exact at_length 547 3003
                    · exact at_length 548 2028117
                · by_cases h550 : n.val < 550
                  · exact at_length 549 969969
                  · by_cases h551 : n.val < 551
                    · exact at_length 550 4641
                    · exact at_length 551 1716099
            · by_cases h557 : n.val < 557
              · by_cases h554 : n.val < 554
                · by_cases h553 : n.val < 553
                  · exact at_length 552 210962865824461728084849
                  · exact at_length 553 3003
                · by_cases h555 : n.val < 555
                  · exact at_length 554 88179
                  · by_cases h556 : n.val < 556
                    · exact at_length 555 22309287
                    · exact at_length 556 4641
              · by_cases h560 : n.val < 560
                · by_cases h558 : n.val < 558
                  · exact at_length 557 969969
                  · by_cases h559 : n.val < 559
                    · exact at_length 558 28598489982796725935771768100430980459267
                    · exact at_length 559 3003
                · by_cases h561 : n.val < 561
                  · exact at_length 560 119301
                  · by_cases h562 : n.val < 562
                    · exact at_length 561 39768729
                    · exact at_length 562 4641
          · by_cases h574 : n.val < 574
            · by_cases h568 : n.val < 568
              · by_cases h565 : n.val < 565
                · by_cases h564 : n.val < 564
                  · exact at_length 563 1716099
                  · exact at_length 564 510151718390196819111
                · by_cases h566 : n.val < 566
                  · exact at_length 565 3003
                  · by_cases h567 : n.val < 567
                    · exact at_length 566 88179
                    · exact at_length 567 1768767
              · by_cases h571 : n.val < 571
                · by_cases h569 : n.val < 569
                  · exact at_length 568 4641
                  · by_cases h570 : n.val < 570
                    · exact at_length 569 1716099
                    · exact at_length 570 2078644374674414761263
                · by_cases h572 : n.val < 572
                  · exact at_length 571 3003
                  · by_cases h573 : n.val < 573
                    · exact at_length 572 2557191
                    · exact at_length 573 969969
            · by_cases h579 : n.val < 579
              · by_cases h576 : n.val < 576
                · by_cases h575 : n.val < 575
                  · exact at_length 574 4641
                  · exact at_length 575 1716099
                · by_cases h577 : n.val < 577
                  · exact at_length 576 660942003650293119558999761336072902719
                  · by_cases h578 : n.val < 578
                    · exact at_length 577 3003
                    · exact at_length 578 88179
              · by_cases h582 : n.val < 582
                · by_cases h580 : n.val < 580
                  · exact at_length 579 22309287
                  · by_cases h581 : n.val < 581
                    · exact at_length 580 4641
                    · exact at_length 581 1716099
                · by_cases h583 : n.val < 583
                  · exact at_length 582 20138859354244248933
                  · by_cases h584 : n.val < 584
                    · exact at_length 583 3003
                    · exact at_length 584 88179
        · by_cases h607 : n.val < 607
          · by_cases h596 : n.val < 596
            · by_cases h590 : n.val < 590
              · by_cases h587 : n.val < 587
                · by_cases h586 : n.val < 586
                  · exact at_length 585 969969
                  · exact at_length 586 4641
                · by_cases h588 : n.val < 588
                  · exact at_length 587 2163777
                  · by_cases h589 : n.val < 589
                    · exact at_length 588 33334010690793901628405602468282511139175742334267
                    · exact at_length 589 3003
              · by_cases h593 : n.val < 593
                · by_cases h591 : n.val < 591
                  · exact at_length 590 2028117
                  · by_cases h592 : n.val < 592
                    · exact at_length 591 969969
                    · exact at_length 592 5187
                · by_cases h594 : n.val < 594
                  · exact at_length 593 969969
                  · by_cases h595 : n.val < 595
                    · exact at_length 594 99225371641911259883162619
                    · exact at_length 595 3003
            · by_cases h601 : n.val < 601
              · by_cases h598 : n.val < 598
                · by_cases h597 : n.val < 597
                  · exact at_length 596 88179
                  · exact at_length 597 969969
                · by_cases h599 : n.val < 599
                  · exact at_length 598 5187
                  · by_cases h600 : n.val < 600
                    · exact at_length 599 969969
                    · exact at_length 600 109271988726671024102910629598369993003
              · by_cases h604 : n.val < 604
                · by_cases h602 : n.val < 602
                  · exact at_length 601 3003
                  · by_cases h603 : n.val < 603
                    · exact at_length 602 88179
                    · exact at_length 603 22309287
                · by_cases h605 : n.val < 605
                  · exact at_length 604 4641
                  · by_cases h606 : n.val < 606
                    · exact at_length 605 1716099
                    · exact at_length 606 426403093534452154281
          · by_cases h618 : n.val < 618
            · by_cases h612 : n.val < 612
              · by_cases h609 : n.val < 609
                · by_cases h608 : n.val < 608
                  · exact at_length 607 3003
                  · exact at_length 608 3459729
                · by_cases h610 : n.val < 610
                  · exact at_length 609 22309287
                  · by_cases h611 : n.val < 611
                    · exact at_length 610 4641
                    · exact at_length 611 969969
              · by_cases h615 : n.val < 615
                · by_cases h613 : n.val < 613
                  · exact at_length 612 76864250542926145864414209581739
                  · by_cases h614 : n.val < 614
                    · exact at_length 613 3003
                    · exact at_length 614 88179
                · by_cases h616 : n.val < 616
                  · exact at_length 615 22309287
                  · by_cases h617 : n.val < 617
                    · exact at_length 616 5187
                    · exact at_length 617 969969
            · by_cases h624 : n.val < 624
              · by_cases h621 : n.val < 621
                · by_cases h619 : n.val < 619
                  · exact at_length 618 427980324649321093457031
                  · by_cases h620 : n.val < 620
                    · exact at_length 619 3003
                    · exact at_length 620 2028117
                · by_cases h622 : n.val < 622
                  · exact at_length 621 969969
                  · by_cases h623 : n.val < 623
                    · exact at_length 622 4641
                    · exact at_length 623 7535913
              · by_cases h627 : n.val < 627
                · by_cases h625 : n.val < 625
                  · exact at_length 624 291026973540211708011807
                  · by_cases h626 : n.val < 626
                    · exact at_length 625 3003
                    · exact at_length 626 2028117
                · by_cases h628 : n.val < 628
                  · exact at_length 627 1768767
                  · by_cases h629 : n.val < 629
                    · exact at_length 628 4641
                    · exact at_length 629 1716099
      · by_cases h675 : n.val < 675
        · by_cases h652 : n.val < 652
          · by_cases h641 : n.val < 641
            · by_cases h635 : n.val < 635
              · by_cases h632 : n.val < 632
                · by_cases h631 : n.val < 631
                  · exact at_length 630 2653557191284389021152811106706035956313562037
                  · exact at_length 631 3003
                · by_cases h633 : n.val < 633
                  · exact at_length 632 88179
                  · by_cases h634 : n.val < 634
                    · exact at_length 633 969969
                    · exact at_length 634 5187
              · by_cases h638 : n.val < 638
                · by_cases h636 : n.val < 636
                  · exact at_length 635 1716099
                  · by_cases h637 : n.val < 637
                    · exact at_length 636 42062448830881217403
                    · exact at_length 637 3003
                · by_cases h639 : n.val < 639
                  · exact at_length 638 2557191
                  · by_cases h640 : n.val < 640
                    · exact at_length 639 969969
                    · exact at_length 640 6279
            · by_cases h646 : n.val < 646
              · by_cases h643 : n.val < 643
                · by_cases h642 : n.val < 642
                  · exact at_length 641 1716099
                  · exact at_length 642 78715000569745065939
                · by_cases h644 : n.val < 644
                  · exact at_length 643 3003
                  · by_cases h645 : n.val < 645
                    · exact at_length 644 2028117
                    · exact at_length 645 969969
              · by_cases h649 : n.val < 649
                · by_cases h647 : n.val < 647
                  · exact at_length 646 5187
                  · by_cases h648 : n.val < 648
                    · exact at_length 647 1716099
                    · exact at_length 648 71379896938238841200024796869389913273107121313
                · by_cases h650 : n.val < 650
                  · exact at_length 649 3003
                  · by_cases h651 : n.val < 651
                    · exact at_length 650 88179
                    · exact at_length 651 39768729
          · by_cases h663 : n.val < 663
            · by_cases h657 : n.val < 657
              · by_cases h654 : n.val < 654
                · by_cases h653 : n.val < 653
                  · exact at_length 652 4641
                  · exact at_length 653 969969
                · by_cases h655 : n.val < 655
                  · exact at_length 654 4479584212942304109
                  · by_cases h656 : n.val < 656
                    · exact at_length 655 3003
                    · exact at_length 656 3459729
              · by_cases h660 : n.val < 660
                · by_cases h658 : n.val < 658
                  · exact at_length 657 1768767
                  · by_cases h659 : n.val < 659
                    · exact at_length 658 4641
                    · exact at_length 659 2163777
                · by_cases h661 : n.val < 661
                  · exact at_length 660 878529685254456335110346045995234959658905656337
                  · by_cases h662 : n.val < 662
                    · exact at_length 661 3003
                    · exact at_length 662 88179
            · by_cases h669 : n.val < 669
              · by_cases h666 : n.val < 666
                · by_cases h664 : n.val < 664
                  · exact at_length 663 22309287
                  · by_cases h665 : n.val < 665
                    · exact at_length 664 5187
                    · exact at_length 665 969969
                · by_cases h667 : n.val < 667
                  · exact at_length 666 1012120460662060956103737
                  · by_cases h668 : n.val < 668
                    · exact at_length 667 3003
                    · exact at_length 668 88179
              · by_cases h672 : n.val < 672
                · by_cases h670 : n.val < 670
                  · exact at_length 669 969969
                  · by_cases h671 : n.val < 671
                    · exact at_length 670 4641
                    · exact at_length 671 1716099
                · by_cases h673 : n.val < 673
                  · exact at_length 672 7362688316961772451200790518742289467813760861
                  · by_cases h674 : n.val < 674
                    · exact at_length 673 3003
                    · exact at_length 674 2028117
        · by_cases h697 : n.val < 697
          · by_cases h686 : n.val < 686
            · by_cases h680 : n.val < 680
              · by_cases h677 : n.val < 677
                · by_cases h676 : n.val < 676
                  · exact at_length 675 22309287
                  · exact at_length 676 4641
                · by_cases h678 : n.val < 678
                  · exact at_length 677 1716099
                  · by_cases h679 : n.val < 679
                    · exact at_length 678 28152823806009108049341060737853
                    · exact at_length 679 3003
              · by_cases h683 : n.val < 683
                · by_cases h681 : n.val < 681
                  · exact at_length 680 88179
                  · by_cases h682 : n.val < 682
                    · exact at_length 681 969969
                    · exact at_length 682 5187
                · by_cases h684 : n.val < 684
                  · exact at_length 683 969969
                  · by_cases h685 : n.val < 685
                    · exact at_length 684 1486933431004061405095572429
                    · exact at_length 685 3003
            · by_cases h691 : n.val < 691
              · by_cases h688 : n.val < 688
                · by_cases h687 : n.val < 687
                  · exact at_length 686 88179
                  · exact at_length 687 969969
                · by_cases h689 : n.val < 689
                  · exact at_length 688 5187
                  · by_cases h690 : n.val < 690
                    · exact at_length 689 969969
                    · exact at_length 690 1708987040890424986030557693
              · by_cases h694 : n.val < 694
                · by_cases h692 : n.val < 692
                  · exact at_length 691 3003
                  · by_cases h693 : n.val < 693
                    · exact at_length 692 2028117
                    · exact at_length 693 969969
                · by_cases h695 : n.val < 695
                  · exact at_length 694 4641
                  · by_cases h696 : n.val < 696
                    · exact at_length 695 1716099
                    · exact at_length 696 3343914975858339687
          · by_cases h708 : n.val < 708
            · by_cases h702 : n.val < 702
              · by_cases h699 : n.val < 699
                · by_cases h698 : n.val < 698
                  · exact at_length 697 3003
                  · exact at_length 698 88179
                · by_cases h700 : n.val < 700
                  · exact at_length 699 30069039
                  · by_cases h701 : n.val < 701
                    · exact at_length 700 4641
                    · exact at_length 701 1716099
              · by_cases h705 : n.val < 705
                · by_cases h703 : n.val < 703
                  · exact at_length 702 3570785257928094719255494941
                  · by_cases h704 : n.val < 704
                    · exact at_length 703 3003
                    · exact at_length 704 223041
                · by_cases h706 : n.val < 706
                  · exact at_length 705 22309287
                  · by_cases h707 : n.val < 707
                    · exact at_length 706 4641
                    · exact at_length 707 1716099
            · by_cases h714 : n.val < 714
              · by_cases h711 : n.val < 711
                · by_cases h709 : n.val < 709
                  · exact at_length 708 2592291514755650018214130059
                  · by_cases h710 : n.val < 710
                    · exact at_length 709 3003
                    · exact at_length 710 88179
                · by_cases h712 : n.val < 712
                  · exact at_length 711 22309287
                  · by_cases h713 : n.val < 713
                    · exact at_length 712 861
                    · exact at_length 713 1716099
              · by_cases h717 : n.val < 717
                · by_cases h715 : n.val < 715
                  · exact at_length 714 19004287185285329067
                  · by_cases h716 : n.val < 716
                    · exact at_length 715 3003
                    · exact at_length 716 2028117
                · by_cases h718 : n.val < 718
                  · exact at_length 717 969969
                  · by_cases h719 : n.val < 719
                    · exact at_length 718 4641
                    · exact at_length 719 969969

end A265733Sieve

theorem OMA.solution : OMA.R_oeis_a265733_R1.H1 := by
  intro n hn hlt _
  have hn720 : n < 720 := hlt
  exact (A265733Sieve.card_bound n hn).trans
    (A265733Sieve.finite_bound ⟨n, hn720⟩ hn)
