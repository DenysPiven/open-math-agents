import OMAReductions.R_oeis_a059965_R1

open  OMA.R_oeis_a059965_R1 in
theorem OMA.k (n p q r : ℕ) (h : p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n := by refine ⟨by norm_num, by norm_num, by norm_num, by decide⟩) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n := ⟨p, q, r, h⟩


theorem OMA.solution : OMA.R_oeis_a059965_R1.H1 := by
  intro n hhi hlo
  by_cases _hm_6_250 : n ≤ 128
  ·
    by_cases _hm_6_128 : n ≤ 67
    ·
      by_cases _hm_6_67 : n ≤ 36
      ·
        by_cases _hm_6_36 : n ≤ 21
        ·
          have _hlo : 6 ≤ n := by omega
          have _hhi : n ≤ 21 := by omega
          interval_cases n
          exacts [OMA.k _ 2 2 2, OMA.k _ 2 2 3, OMA.k _ 2 3 3, OMA.k _ 2 2 5, OMA.k _ 2 3 5,
            OMA.k _ 2 2 7, OMA.k _ 2 3 7, OMA.k _ 3 3 7, OMA.k _ 2 5 7, OMA.k _ 2 2 11,
            OMA.k _ 2 3 11, OMA.k _ 2 2 13, OMA.k _ 2 3 13, OMA.k _ 3 3 13, OMA.k _ 2 5 13,
            OMA.k _ 2 2 17]
        ·
          have _hlo : 22 ≤ n := by omega
          have _hhi : n ≤ 36 := by omega
          interval_cases n
          exacts [OMA.k _ 2 3 17, OMA.k _ 2 2 19, OMA.k _ 2 3 19, OMA.k _ 3 3 19, OMA.k _ 2 5 19,
            OMA.k _ 2 2 23, OMA.k _ 2 3 23, OMA.k _ 3 3 23, OMA.k _ 2 5 23, OMA.k _ 3 5 23,
            OMA.k _ 2 7 23, OMA.k _ 2 2 29, OMA.k _ 2 3 29, OMA.k _ 2 2 31, OMA.k _ 2 3 31]
      ·
        by_cases _hm_37_67 : n ≤ 52
        ·
          have _hlo : 37 ≤ n := by omega
          have _hhi : n ≤ 52 := by omega
          interval_cases n
          exacts [OMA.k _ 3 3 31, OMA.k _ 2 5 31, OMA.k _ 3 5 31, OMA.k _ 2 7 31, OMA.k _ 2 2 37,
            OMA.k _ 2 3 37, OMA.k _ 3 3 37, OMA.k _ 2 5 37, OMA.k _ 2 2 41, OMA.k _ 2 3 41,
            OMA.k _ 2 2 43, OMA.k _ 2 3 43, OMA.k _ 3 3 43, OMA.k _ 2 5 43, OMA.k _ 2 2 47,
            OMA.k _ 2 3 47]
        ·
          have _hlo : 53 ≤ n := by omega
          have _hhi : n ≤ 67 := by omega
          interval_cases n
          exacts [OMA.k _ 3 3 47, OMA.k _ 2 5 47, OMA.k _ 3 5 47, OMA.k _ 2 7 47, OMA.k _ 2 2 53,
            OMA.k _ 2 3 53, OMA.k _ 3 3 53, OMA.k _ 2 5 53, OMA.k _ 3 5 53, OMA.k _ 2 7 53,
            OMA.k _ 2 2 59, OMA.k _ 2 3 59, OMA.k _ 2 2 61, OMA.k _ 2 3 61, OMA.k _ 3 3 61]
    ·
      by_cases _hm_68_128 : n ≤ 98
      ·
        by_cases _hm_68_98 : n ≤ 83
        ·
          have _hlo : 68 ≤ n := by omega
          have _hhi : n ≤ 83 := by omega
          interval_cases n
          exacts [OMA.k _ 2 5 61, OMA.k _ 3 5 61, OMA.k _ 2 7 61, OMA.k _ 2 2 67, OMA.k _ 2 3 67,
            OMA.k _ 3 3 67, OMA.k _ 2 5 67, OMA.k _ 2 2 71, OMA.k _ 2 3 71, OMA.k _ 2 2 73,
            OMA.k _ 2 3 73, OMA.k _ 3 3 73, OMA.k _ 2 5 73, OMA.k _ 3 5 73, OMA.k _ 2 7 73,
            OMA.k _ 2 2 79]
        ·
          have _hlo : 84 ≤ n := by omega
          have _hhi : n ≤ 98 := by omega
          interval_cases n
          exacts [OMA.k _ 2 3 79, OMA.k _ 3 3 79, OMA.k _ 2 5 79, OMA.k _ 2 2 83, OMA.k _ 2 3 83,
            OMA.k _ 3 3 83, OMA.k _ 2 5 83, OMA.k _ 3 5 83, OMA.k _ 2 7 83, OMA.k _ 2 2 89,
            OMA.k _ 2 3 89, OMA.k _ 3 3 89, OMA.k _ 2 5 89, OMA.k _ 3 5 89, OMA.k _ 2 7 89]
      ·
        by_cases _hm_99_128 : n ≤ 113
        ·
          have _hlo : 99 ≤ n := by omega
          have _hhi : n ≤ 113 := by omega
          interval_cases n
          exacts [OMA.k _ 3 7 89, OMA.k _ 2 19 79, OMA.k _ 2 2 97, OMA.k _ 2 3 97, OMA.k _ 3 3 97,
            OMA.k _ 2 5 97, OMA.k _ 2 2 101, OMA.k _ 2 3 101, OMA.k _ 2 2 103, OMA.k _ 2 3 103,
            OMA.k _ 3 3 103, OMA.k _ 2 5 103, OMA.k _ 2 2 107, OMA.k _ 2 3 107, OMA.k _ 2 2 109]
        ·
          have _hlo : 114 ≤ n := by omega
          have _hhi : n ≤ 128 := by omega
          interval_cases n
          exacts [OMA.k _ 2 3 109, OMA.k _ 3 3 109, OMA.k _ 2 5 109, OMA.k _ 2 2 113,
            OMA.k _ 2 3 113, OMA.k _ 3 3 113, OMA.k _ 2 5 113, OMA.k _ 3 5 113, OMA.k _ 2 7 113,
            OMA.k _ 3 7 113, OMA.k _ 2 13 109, OMA.k _ 3 13 109, OMA.k _ 2 11 113,
            OMA.k _ 3 11 113, OMA.k _ 2 13 113]
  ·
    by_cases _hm_129_250 : n ≤ 189
    ·
      by_cases _hm_129_189 : n ≤ 159
      ·
        by_cases _hm_129_159 : n ≤ 144
        ·
          have _hlo : 129 ≤ n := by omega
          have _hhi : n ≤ 144 := by omega
          interval_cases n
          exacts [OMA.k _ 3 13 113, OMA.k _ 2 19 109, OMA.k _ 2 2 127, OMA.k _ 2 3 127,
            OMA.k _ 3 3 127, OMA.k _ 2 5 127, OMA.k _ 2 2 131, OMA.k _ 2 3 131, OMA.k _ 3 3 131,
            OMA.k _ 2 5 131, OMA.k _ 3 5 131, OMA.k _ 2 7 131, OMA.k _ 2 2 137, OMA.k _ 2 3 137,
            OMA.k _ 2 2 139, OMA.k _ 2 3 139]
        ·
          have _hlo : 145 ≤ n := by omega
          have _hhi : n ≤ 159 := by omega
          interval_cases n
          exacts [OMA.k _ 3 3 139, OMA.k _ 2 5 139, OMA.k _ 3 5 139, OMA.k _ 2 7 139,
            OMA.k _ 3 7 139, OMA.k _ 2 11 137, OMA.k _ 3 11 137, OMA.k _ 2 11 139, OMA.k _ 2 2 149,
            OMA.k _ 2 3 149, OMA.k _ 2 2 151, OMA.k _ 2 3 151, OMA.k _ 3 3 151, OMA.k _ 2 5 151,
            OMA.k _ 3 5 151]
      ·
        by_cases _hm_160_189 : n ≤ 174
        ·
          have _hlo : 160 ≤ n := by omega
          have _hhi : n ≤ 174 := by omega
          interval_cases n
          exacts [OMA.k _ 2 7 151, OMA.k _ 2 2 157, OMA.k _ 2 3 157, OMA.k _ 3 3 157,
            OMA.k _ 2 5 157, OMA.k _ 3 5 157, OMA.k _ 2 7 157, OMA.k _ 2 2 163, OMA.k _ 2 3 163,
            OMA.k _ 3 3 163, OMA.k _ 2 5 163, OMA.k _ 2 2 167, OMA.k _ 2 3 167, OMA.k _ 3 3 167,
            OMA.k _ 2 5 167]
        ·
          have _hlo : 175 ≤ n := by omega
          have _hhi : n ≤ 189 := by omega
          interval_cases n
          exacts [OMA.k _ 3 5 167, OMA.k _ 2 7 167, OMA.k _ 2 2 173, OMA.k _ 2 3 173,
            OMA.k _ 3 3 173, OMA.k _ 2 5 173, OMA.k _ 3 5 173, OMA.k _ 2 7 173, OMA.k _ 2 2 179,
            OMA.k _ 2 3 179, OMA.k _ 2 2 181, OMA.k _ 2 3 181, OMA.k _ 3 3 181, OMA.k _ 2 5 181,
            OMA.k _ 3 5 181]
    ·
      by_cases _hm_190_250 : n ≤ 220
      ·
        by_cases _hm_190_220 : n ≤ 205
        ·
          have _hlo : 190 ≤ n := by omega
          have _hhi : n ≤ 205 := by omega
          interval_cases n
          exacts [OMA.k _ 2 7 181, OMA.k _ 3 7 181, OMA.k _ 2 11 179, OMA.k _ 3 11 179,
            OMA.k _ 2 11 181, OMA.k _ 2 2 191, OMA.k _ 2 3 191, OMA.k _ 2 2 193, OMA.k _ 2 3 193,
            OMA.k _ 3 3 193, OMA.k _ 2 5 193, OMA.k _ 2 2 197, OMA.k _ 2 3 197, OMA.k _ 2 2 199,
            OMA.k _ 2 3 199, OMA.k _ 3 3 199]
        ·
          have _hlo : 206 ≤ n := by omega
          have _hhi : n ≤ 220 := by omega
          interval_cases n
          exacts [OMA.k _ 2 5 199, OMA.k _ 3 5 199, OMA.k _ 2 7 199, OMA.k _ 3 7 199,
            OMA.k _ 2 11 197, OMA.k _ 3 11 197, OMA.k _ 2 11 199, OMA.k _ 3 11 199,
            OMA.k _ 2 13 199, OMA.k _ 2 2 211, OMA.k _ 2 3 211, OMA.k _ 3 3 211, OMA.k _ 2 5 211,
            OMA.k _ 3 5 211, OMA.k _ 2 7 211]
      ·
        by_cases _hm_221_250 : n ≤ 235
        ·
          have _hlo : 221 ≤ n := by omega
          have _hhi : n ≤ 235 := by omega
          interval_cases n
          exacts [OMA.k _ 3 7 211, OMA.k _ 2 23 197, OMA.k _ 3 23 197, OMA.k _ 2 11 211,
            OMA.k _ 3 11 211, OMA.k _ 2 13 211, OMA.k _ 2 2 223, OMA.k _ 2 3 223, OMA.k _ 3 3 223,
            OMA.k _ 2 5 223, OMA.k _ 2 2 227, OMA.k _ 2 3 227, OMA.k _ 2 2 229, OMA.k _ 2 3 229,
            OMA.k _ 3 3 229]
        ·
          have _hlo : 236 ≤ n := by omega
          have _hhi : n ≤ 250 := by omega
          interval_cases n
          exacts [OMA.k _ 2 5 229, OMA.k _ 2 2 233, OMA.k _ 2 3 233, OMA.k _ 3 3 233,
            OMA.k _ 2 5 233, OMA.k _ 3 5 233, OMA.k _ 2 7 233, OMA.k _ 2 2 239, OMA.k _ 2 3 239,
            OMA.k _ 2 2 241, OMA.k _ 2 3 241, OMA.k _ 3 3 241, OMA.k _ 2 5 241, OMA.k _ 3 5 241,
            OMA.k _ 2 7 241]
