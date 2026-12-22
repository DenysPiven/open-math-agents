import OMAReductions.R_oeis_a185091_R2_H2_R1_H2_R1
import Mathlib

open  OMA.R_oeis_a185091_R2_H2_R1_H2_R1 in
theorem OMA.k (N p q : ℕ) (h : p.Prime ∧ q.Prime ∧ N = p + 2 * q := by refine ⟨by norm_num, by norm_num, by norm_num⟩) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := ⟨p, q, h⟩


namespace OMA.Sol_oeis_a185091_R2_H2_R1_H2_R1_H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C30001 : ∀ N : ℕ, 30001 ≤ N → N ≤ 30500 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 29989 7, OMA.k _ 29983 13, OMA.k _ 30011 2, OMA.k _ 30011 5, OMA.k _ 30013 7,
    OMA.k _ 30029 2, OMA.k _ 30029 5, OMA.k _ 30011 17, OMA.k _ 30047 2, OMA.k _ 30047 5,
    OMA.k _ 30059 2, OMA.k _ 30059 5, OMA.k _ 30071 2, OMA.k _ 30071 5, OMA.k _ 30029 29,
    OMA.k _ 30089 2, OMA.k _ 30089 5, OMA.k _ 30091 7, OMA.k _ 30097 7, OMA.k _ 30113 2,
    OMA.k _ 30119 2, OMA.k _ 30119 5, OMA.k _ 30113 11, OMA.k _ 30137 2, OMA.k _ 30137 5,
    OMA.k _ 30139 7, OMA.k _ 30137 11, OMA.k _ 30161 2, OMA.k _ 30161 5, OMA.k _ 30139 19,
    OMA.k _ 30169 7, OMA.k _ 30103 43, OMA.k _ 30181 7, OMA.k _ 30197 2, OMA.k _ 30203 2,
    OMA.k _ 30203 5, OMA.k _ 30197 11, OMA.k _ 30211 7, OMA.k _ 30197 17, OMA.k _ 30223 7,
    OMA.k _ 30197 23, OMA.k _ 30223 13, OMA.k _ 30241 7, OMA.k _ 30223 19, OMA.k _ 30253 7,
    OMA.k _ 30269 2, OMA.k _ 30269 5, OMA.k _ 30271 7, OMA.k _ 30269 11, OMA.k _ 30293 2,
    OMA.k _ 30293 5, OMA.k _ 30271 19, OMA.k _ 30293 11, OMA.k _ 30307 7, OMA.k _ 30323 2,
    OMA.k _ 30323 5, OMA.k _ 30313 13, OMA.k _ 30341 2, OMA.k _ 30347 2, OMA.k _ 30347 5,
    OMA.k _ 30341 11, OMA.k _ 30347 11, OMA.k _ 30341 17, OMA.k _ 30367 7, OMA.k _ 30341 23,
    OMA.k _ 30389 2, OMA.k _ 30389 5, OMA.k _ 30391 7, OMA.k _ 30389 11, OMA.k _ 30403 7,
    OMA.k _ 30389 17, OMA.k _ 30403 13, OMA.k _ 30431 2, OMA.k _ 30431 5, OMA.k _ 30389 29,
    OMA.k _ 30449 2, OMA.k _ 30449 5, OMA.k _ 30431 17, OMA.k _ 30467 2, OMA.k _ 30467 5,
    OMA.k _ 30469 7, OMA.k _ 30467 11, OMA.k _ 30491 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C30501 : ∀ N : ℕ, 30501 ≤ N → N ≤ 31000 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 30497 2, OMA.k _ 30497 5, OMA.k _ 30509 2, OMA.k _ 30509 5, OMA.k _ 30491 17,
    OMA.k _ 30517 7, OMA.k _ 30491 23, OMA.k _ 30539 2, OMA.k _ 30539 5, OMA.k _ 30529 13,
    OMA.k _ 30557 2, OMA.k _ 30557 5, OMA.k _ 30559 7, OMA.k _ 30557 11, OMA.k _ 30559 13,
    OMA.k _ 30577 7, OMA.k _ 30593 2, OMA.k _ 30593 5, OMA.k _ 30491 59, OMA.k _ 30593 11,
    OMA.k _ 30559 31, OMA.k _ 30593 17, OMA.k _ 30559 37, OMA.k _ 30593 23, OMA.k _ 30631 7,
    OMA.k _ 30637 7, OMA.k _ 30643 7, OMA.k _ 30649 7, OMA.k _ 30643 13, OMA.k _ 30671 2,
    OMA.k _ 30677 2, OMA.k _ 30677 5, OMA.k _ 30689 2, OMA.k _ 30689 5, OMA.k _ 30671 17,
    OMA.k _ 30707 2, OMA.k _ 30713 2, OMA.k _ 30713 5, OMA.k _ 30707 11, OMA.k _ 30713 11,
    OMA.k _ 30727 7, OMA.k _ 30713 17, OMA.k _ 30727 13, OMA.k _ 30713 23, OMA.k _ 30727 19,
    OMA.k _ 30757 7, OMA.k _ 30773 2, OMA.k _ 30773 5, OMA.k _ 30763 13, OMA.k _ 30781 7,
    OMA.k _ 30763 19, OMA.k _ 30803 2, OMA.k _ 30809 2, OMA.k _ 30809 5, OMA.k _ 30803 11,
    OMA.k _ 30817 7, OMA.k _ 30803 17, OMA.k _ 30839 2, OMA.k _ 30839 5, OMA.k _ 30851 2,
    OMA.k _ 30851 5, OMA.k _ 30853 7, OMA.k _ 30869 2, OMA.k _ 30869 5, OMA.k _ 30881 2,
    OMA.k _ 30881 5, OMA.k _ 30893 2, OMA.k _ 30893 5, OMA.k _ 30871 19, OMA.k _ 30911 2,
    OMA.k _ 30911 5, OMA.k _ 30893 17, OMA.k _ 30911 11, OMA.k _ 30893 23, OMA.k _ 30941 2,
    OMA.k _ 30941 5, OMA.k _ 30931 13, OMA.k _ 30949 7, OMA.k _ 30931 19, OMA.k _ 30971 2,
    OMA.k _ 30977 2, OMA.k _ 30983 2, OMA.k _ 30983 5, OMA.k _ 30977 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C31001 : ∀ N : ℕ, 31001 ≤ N → N ≤ 31500 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 30983 11, OMA.k _ 30977 17, OMA.k _ 31013 2, OMA.k _ 31019 2, OMA.k _ 31019 5,
    OMA.k _ 31013 11, OMA.k _ 31019 11, OMA.k _ 31033 7, OMA.k _ 31039 7, OMA.k _ 31033 13,
    OMA.k _ 31051 7, OMA.k _ 31033 19, OMA.k _ 31063 7, OMA.k _ 31079 2, OMA.k _ 31079 5,
    OMA.k _ 31091 2, OMA.k _ 31091 5, OMA.k _ 31081 13, OMA.k _ 31091 11, OMA.k _ 31081 19,
    OMA.k _ 31121 2, OMA.k _ 31121 5, OMA.k _ 31123 7, OMA.k _ 31139 2, OMA.k _ 31139 5,
    OMA.k _ 31151 2, OMA.k _ 31151 5, OMA.k _ 31153 7, OMA.k _ 31159 7, OMA.k _ 31153 13,
    OMA.k _ 31181 2, OMA.k _ 31181 5, OMA.k _ 31193 2, OMA.k _ 31193 5, OMA.k _ 31183 13,
    OMA.k _ 31193 11, OMA.k _ 31183 19, OMA.k _ 31223 2, OMA.k _ 31223 5, OMA.k _ 31193 23,
    OMA.k _ 31231 7, OMA.k _ 31247 2, OMA.k _ 31253 2, OMA.k _ 31259 2, OMA.k _ 31259 5,
    OMA.k _ 31271 2, OMA.k _ 31277 2, OMA.k _ 31277 5, OMA.k _ 31271 11, OMA.k _ 31277 11,
    OMA.k _ 31271 17, OMA.k _ 31307 2, OMA.k _ 31307 5, OMA.k _ 31319 2, OMA.k _ 31319 5,
    OMA.k _ 31321 7, OMA.k _ 31337 2, OMA.k _ 31337 5, OMA.k _ 31327 13, OMA.k _ 31337 11,
    OMA.k _ 31327 19, OMA.k _ 31357 7, OMA.k _ 31319 29, OMA.k _ 31379 2, OMA.k _ 31379 5,
    OMA.k _ 31391 2, OMA.k _ 31397 2, OMA.k _ 31397 5, OMA.k _ 31391 11, OMA.k _ 31397 11,
    OMA.k _ 31391 17, OMA.k _ 31397 17, OMA.k _ 31391 23, OMA.k _ 31397 23, OMA.k _ 31391 29,
    OMA.k _ 31397 29, OMA.k _ 31387 37, OMA.k _ 31393 37, OMA.k _ 31469 2, OMA.k _ 31469 5,
    OMA.k _ 31481 2, OMA.k _ 31481 5, OMA.k _ 31391 53]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C31501 : ∀ N : ℕ, 31501 ≤ N → N ≤ 32000 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 31489 7, OMA.k _ 31391 59, OMA.k _ 31511 2, OMA.k _ 31517 2, OMA.k _ 31517 5,
    OMA.k _ 31511 11, OMA.k _ 31517 11, OMA.k _ 31541 2, OMA.k _ 31547 2, OMA.k _ 31547 5,
    OMA.k _ 31541 11, OMA.k _ 31547 11, OMA.k _ 31541 17, OMA.k _ 31567 7, OMA.k _ 31583 2,
    OMA.k _ 31583 5, OMA.k _ 31573 13, OMA.k _ 31601 2, OMA.k _ 31607 2, OMA.k _ 31607 5,
    OMA.k _ 31601 11, OMA.k _ 31607 11, OMA.k _ 31601 17, OMA.k _ 31627 7, OMA.k _ 31643 2,
    OMA.k _ 31649 2, OMA.k _ 31649 5, OMA.k _ 31643 11, OMA.k _ 31667 2, OMA.k _ 31667 5,
    OMA.k _ 31657 13, OMA.k _ 31667 11, OMA.k _ 31657 19, OMA.k _ 31687 7, OMA.k _ 31649 29,
    OMA.k _ 31699 7, OMA.k _ 31657 31, OMA.k _ 31721 2, OMA.k _ 31727 2, OMA.k _ 31727 5,
    OMA.k _ 31729 7, OMA.k _ 31727 11, OMA.k _ 31751 2, OMA.k _ 31751 5, OMA.k _ 31741 13,
    OMA.k _ 31769 2, OMA.k _ 31769 5, OMA.k _ 31771 7, OMA.k _ 31769 11, OMA.k _ 31793 2,
    OMA.k _ 31799 2, OMA.k _ 31799 5, OMA.k _ 31793 11, OMA.k _ 31817 2, OMA.k _ 31817 5,
    OMA.k _ 31799 17, OMA.k _ 31817 11, OMA.k _ 31799 23, OMA.k _ 31847 2, OMA.k _ 31847 5,
    OMA.k _ 31859 2, OMA.k _ 31859 5, OMA.k _ 31849 13, OMA.k _ 31859 11, OMA.k _ 31883 2,
    OMA.k _ 31883 5, OMA.k _ 31873 13, OMA.k _ 31891 7, OMA.k _ 31907 2, OMA.k _ 31907 5,
    OMA.k _ 31849 37, OMA.k _ 31907 11, OMA.k _ 31873 31, OMA.k _ 31907 17, OMA.k _ 31873 37,
    OMA.k _ 31907 23, OMA.k _ 31873 43, OMA.k _ 31907 29, OMA.k _ 31957 7, OMA.k _ 31973 2,
    OMA.k _ 31973 5, OMA.k _ 31963 13, OMA.k _ 31991 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C32001 : ∀ N : ℕ, 32001 ≤ N → N ≤ 32500 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 31991 5, OMA.k _ 32003 2, OMA.k _ 32009 2, OMA.k _ 32009 5, OMA.k _ 32003 11,
    OMA.k _ 32027 2, OMA.k _ 32027 5, OMA.k _ 32029 7, OMA.k _ 32027 11, OMA.k _ 32051 2,
    OMA.k _ 32057 2, OMA.k _ 32063 2, OMA.k _ 32069 2, OMA.k _ 32069 5, OMA.k _ 32063 11,
    OMA.k _ 32077 7, OMA.k _ 32083 7, OMA.k _ 32099 2, OMA.k _ 32099 5, OMA.k _ 32089 13,
    OMA.k _ 32117 2, OMA.k _ 32117 5, OMA.k _ 32119 7, OMA.k _ 32117 11, OMA.k _ 32141 2,
    OMA.k _ 32141 5, OMA.k _ 32143 7, OMA.k _ 32159 2, OMA.k _ 32159 5, OMA.k _ 32141 17,
    OMA.k _ 32159 11, OMA.k _ 32183 2, OMA.k _ 32189 2, OMA.k _ 32189 5, OMA.k _ 32191 7,
    OMA.k _ 32189 11, OMA.k _ 32213 2, OMA.k _ 32213 5, OMA.k _ 32203 13, OMA.k _ 32213 11,
    OMA.k _ 32237 2, OMA.k _ 32237 5, OMA.k _ 32191 31, OMA.k _ 32237 11, OMA.k _ 32261 2,
    OMA.k _ 32261 5, OMA.k _ 32251 13, OMA.k _ 32261 11, OMA.k _ 32251 19, OMA.k _ 32261 17,
    OMA.k _ 32297 2, OMA.k _ 32303 2, OMA.k _ 32309 2, OMA.k _ 32309 5, OMA.k _ 32321 2,
    OMA.k _ 32327 2, OMA.k _ 32327 5, OMA.k _ 32321 11, OMA.k _ 32327 11, OMA.k _ 32341 7,
    OMA.k _ 32327 17, OMA.k _ 32363 2, OMA.k _ 32369 2, OMA.k _ 32369 5, OMA.k _ 32381 2,
    OMA.k _ 32381 5, OMA.k _ 32371 13, OMA.k _ 32381 11, OMA.k _ 32371 19, OMA.k _ 32411 2,
    OMA.k _ 32411 5, OMA.k _ 32423 2, OMA.k _ 32429 2, OMA.k _ 32429 5, OMA.k _ 32441 2,
    OMA.k _ 32441 5, OMA.k _ 32443 7, OMA.k _ 32441 11, OMA.k _ 32443 13, OMA.k _ 32441 17,
    OMA.k _ 32467 7, OMA.k _ 32441 23, OMA.k _ 32479 7, OMA.k _ 32441 29]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C32501 : ∀ N : ℕ, 32501 ≤ N → N ≤ 33000 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 32491 7, OMA.k _ 32507 2, OMA.k _ 32507 5, OMA.k _ 32497 13, OMA.k _ 32507 11,
    OMA.k _ 32531 2, OMA.k _ 32537 2, OMA.k _ 32537 5, OMA.k _ 32531 11, OMA.k _ 32537 11,
    OMA.k _ 32561 2, OMA.k _ 32561 5, OMA.k _ 32573 2, OMA.k _ 32579 2, OMA.k _ 32579 5,
    OMA.k _ 32573 11, OMA.k _ 32587 7, OMA.k _ 32603 2, OMA.k _ 32609 2, OMA.k _ 32609 5,
    OMA.k _ 32621 2, OMA.k _ 32621 5, OMA.k _ 32633 2, OMA.k _ 32633 5, OMA.k _ 32611 19,
    OMA.k _ 32633 11, OMA.k _ 32647 7, OMA.k _ 32653 7, OMA.k _ 32647 13, OMA.k _ 32653 13,
    OMA.k _ 32647 19, OMA.k _ 32687 2, OMA.k _ 32693 2, OMA.k _ 32693 5, OMA.k _ 32687 11,
    OMA.k _ 32693 11, OMA.k _ 32717 2, OMA.k _ 32717 5, OMA.k _ 32719 7, OMA.k _ 32717 11,
    OMA.k _ 32719 13, OMA.k _ 32717 17, OMA.k _ 32719 19, OMA.k _ 32749 7, OMA.k _ 32707 31,
    OMA.k _ 32771 2, OMA.k _ 32771 5, OMA.k _ 32783 2, OMA.k _ 32789 2, OMA.k _ 32789 5,
    OMA.k _ 32801 2, OMA.k _ 32801 5, OMA.k _ 32803 7, OMA.k _ 32801 11, OMA.k _ 32803 13,
    OMA.k _ 32831 2, OMA.k _ 32831 5, OMA.k _ 32843 2, OMA.k _ 32843 5, OMA.k _ 32833 13,
    OMA.k _ 32843 11, OMA.k _ 32833 19, OMA.k _ 32843 17, OMA.k _ 32869 7, OMA.k _ 32843 23,
    OMA.k _ 32869 13, OMA.k _ 32887 7, OMA.k _ 32869 19, OMA.k _ 32909 2, OMA.k _ 32909 5,
    OMA.k _ 32911 7, OMA.k _ 32917 7, OMA.k _ 32933 2, OMA.k _ 32939 2, OMA.k _ 32939 5,
    OMA.k _ 32941 7, OMA.k _ 32957 2, OMA.k _ 32957 5, OMA.k _ 32969 2, OMA.k _ 32969 5,
    OMA.k _ 32971 7, OMA.k _ 32987 2, OMA.k _ 32993 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C33001 : ∀ N : ℕ, 33001 ≤ N → N ≤ 33500 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 32999 2, OMA.k _ 32999 5, OMA.k _ 32993 11, OMA.k _ 32999 11, OMA.k _ 33023 2,
    OMA.k _ 33029 2, OMA.k _ 33029 5, OMA.k _ 33023 11, OMA.k _ 33037 7, OMA.k _ 33053 2,
    OMA.k _ 33053 5, OMA.k _ 33023 23, OMA.k _ 33071 2, OMA.k _ 33071 5, OMA.k _ 33083 2,
    OMA.k _ 33083 5, OMA.k _ 33073 13, OMA.k _ 33091 7, OMA.k _ 33107 2, OMA.k _ 33113 2,
    OMA.k _ 33119 2, OMA.k _ 33119 5, OMA.k _ 33113 11, OMA.k _ 33119 11, OMA.k _ 33113 17,
    OMA.k _ 33149 2, OMA.k _ 33149 5, OMA.k _ 33161 2, OMA.k _ 33161 5, OMA.k _ 33151 13,
    OMA.k _ 33179 2, OMA.k _ 33179 5, OMA.k _ 33191 2, OMA.k _ 33191 5, OMA.k _ 33203 2,
    OMA.k _ 33203 5, OMA.k _ 33181 19, OMA.k _ 33211 7, OMA.k _ 33149 41, OMA.k _ 33223 7,
    OMA.k _ 33181 31, OMA.k _ 33223 13, OMA.k _ 33181 37, OMA.k _ 33247 7, OMA.k _ 33181 43,
    OMA.k _ 33247 13, OMA.k _ 33161 59, OMA.k _ 33247 19, OMA.k _ 33287 2, OMA.k _ 33287 5,
    OMA.k _ 33289 7, OMA.k _ 33287 11, OMA.k _ 33311 2, OMA.k _ 33317 2, OMA.k _ 33317 5,
    OMA.k _ 33329 2, OMA.k _ 33329 5, OMA.k _ 33331 7, OMA.k _ 33347 2, OMA.k _ 33353 2,
    OMA.k _ 33359 2, OMA.k _ 33359 5, OMA.k _ 33353 11, OMA.k _ 33377 2, OMA.k _ 33377 5,
    OMA.k _ 33359 17, OMA.k _ 33377 11, OMA.k _ 33391 7, OMA.k _ 33377 17, OMA.k _ 33413 2,
    OMA.k _ 33413 5, OMA.k _ 33403 13, OMA.k _ 33413 11, OMA.k _ 33427 7, OMA.k _ 33413 17,
    OMA.k _ 33427 13, OMA.k _ 33413 23, OMA.k _ 33461 2, OMA.k _ 33461 5, OMA.k _ 33403 37,
    OMA.k _ 33479 2, OMA.k _ 33479 5, OMA.k _ 33469 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C33501 : ∀ N : ℕ, 33501 ≤ N → N ≤ 34000 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 33487 7, OMA.k _ 33503 2, OMA.k _ 33503 5, OMA.k _ 33493 13, OMA.k _ 33521 2,
    OMA.k _ 33521 5, OMA.k _ 33533 2, OMA.k _ 33533 5, OMA.k _ 33503 23, OMA.k _ 33533 11,
    OMA.k _ 33547 7, OMA.k _ 33563 2, OMA.k _ 33569 2, OMA.k _ 33569 5, OMA.k _ 33581 2,
    OMA.k _ 33587 2, OMA.k _ 33587 5, OMA.k _ 33599 2, OMA.k _ 33599 5, OMA.k _ 33601 7,
    OMA.k _ 33617 2, OMA.k _ 33623 2, OMA.k _ 33629 2, OMA.k _ 33629 5, OMA.k _ 33641 2,
    OMA.k _ 33647 2, OMA.k _ 33647 5, OMA.k _ 33641 11, OMA.k _ 33647 11, OMA.k _ 33641 17,
    OMA.k _ 33647 17, OMA.k _ 33641 23, OMA.k _ 33679 7, OMA.k _ 33641 29, OMA.k _ 33679 13,
    OMA.k _ 33637 37, OMA.k _ 33713 2, OMA.k _ 33713 5, OMA.k _ 33703 13, OMA.k _ 33721 7,
    OMA.k _ 33703 19, OMA.k _ 33721 13, OMA.k _ 33749 2, OMA.k _ 33749 5, OMA.k _ 33751 7,
    OMA.k _ 33767 2, OMA.k _ 33773 2, OMA.k _ 33773 5, OMA.k _ 33767 11, OMA.k _ 33791 2,
    OMA.k _ 33797 2, OMA.k _ 33797 5, OMA.k _ 33809 2, OMA.k _ 33809 5, OMA.k _ 33811 7,
    OMA.k _ 33827 2, OMA.k _ 33827 5, OMA.k _ 33829 7, OMA.k _ 33827 11, OMA.k _ 33851 2,
    OMA.k _ 33857 2, OMA.k _ 33863 2, OMA.k _ 33863 5, OMA.k _ 33857 11, OMA.k _ 33871 7,
    OMA.k _ 33857 17, OMA.k _ 33893 2, OMA.k _ 33893 5, OMA.k _ 33871 19, OMA.k _ 33911 2,
    OMA.k _ 33911 5, OMA.k _ 33923 2, OMA.k _ 33923 5, OMA.k _ 33893 23, OMA.k _ 33941 2,
    OMA.k _ 33941 5, OMA.k _ 33931 13, OMA.k _ 33941 11, OMA.k _ 33931 19, OMA.k _ 33961 7,
    OMA.k _ 33967 7, OMA.k _ 33961 13, OMA.k _ 33967 13, OMA.k _ 33961 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C34001 : ∀ N : ℕ, 34001 ≤ N → N ≤ 34500 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 33967 19, OMA.k _ 33997 7, OMA.k _ 33931 43, OMA.k _ 34019 2, OMA.k _ 34019 5,
    OMA.k _ 34031 2, OMA.k _ 34031 5, OMA.k _ 34033 7, OMA.k _ 34039 7, OMA.k _ 34033 13,
    OMA.k _ 34061 2, OMA.k _ 34061 5, OMA.k _ 34039 19, OMA.k _ 34061 11, OMA.k _ 34031 29,
    OMA.k _ 34061 17, OMA.k _ 34039 31, OMA.k _ 34061 23, OMA.k _ 34039 37, OMA.k _ 34061 29,
    OMA.k _ 34039 43, OMA.k _ 34127 2, OMA.k _ 34127 5, OMA.k _ 34129 7, OMA.k _ 34127 11,
    OMA.k _ 34141 7, OMA.k _ 34157 2, OMA.k _ 34157 5, OMA.k _ 34159 7, OMA.k _ 34157 11,
    OMA.k _ 34171 7, OMA.k _ 34157 17, OMA.k _ 34183 7, OMA.k _ 34157 23, OMA.k _ 34183 13,
    OMA.k _ 34211 2, OMA.k _ 34217 2, OMA.k _ 34217 5, OMA.k _ 34211 11, OMA.k _ 34217 11,
    OMA.k _ 34231 7, OMA.k _ 34217 17, OMA.k _ 34253 2, OMA.k _ 34259 2, OMA.k _ 34259 5,
    OMA.k _ 34261 7, OMA.k _ 34267 7, OMA.k _ 34283 2, OMA.k _ 34283 5, OMA.k _ 34273 13,
    OMA.k _ 34301 2, OMA.k _ 34301 5, OMA.k _ 34313 2, OMA.k _ 34319 2, OMA.k _ 34319 5,
    OMA.k _ 34313 11, OMA.k _ 34337 2, OMA.k _ 34337 5, OMA.k _ 34327 13, OMA.k _ 34337 11,
    OMA.k _ 34361 2, OMA.k _ 34367 2, OMA.k _ 34367 5, OMA.k _ 34369 7, OMA.k _ 34367 11,
    OMA.k _ 34381 7, OMA.k _ 34367 17, OMA.k _ 34403 2, OMA.k _ 34403 5, OMA.k _ 34381 19,
    OMA.k _ 34421 2, OMA.k _ 34421 5, OMA.k _ 34403 17, OMA.k _ 34439 2, OMA.k _ 34439 5,
    OMA.k _ 34429 13, OMA.k _ 34457 2, OMA.k _ 34457 5, OMA.k _ 34469 2, OMA.k _ 34469 5,
    OMA.k _ 34471 7, OMA.k _ 34487 2, OMA.k _ 34487 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C34501 : ∀ N : ℕ, 34501 ≤ N → N ≤ 35000 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 34499 2, OMA.k _ 34499 5, OMA.k _ 34511 2, OMA.k _ 34511 5, OMA.k _ 34513 7,
    OMA.k _ 34519 7, OMA.k _ 34513 13, OMA.k _ 34519 13, OMA.k _ 34537 7, OMA.k _ 34543 7,
    OMA.k _ 34549 7, OMA.k _ 34543 13, OMA.k _ 34549 13, OMA.k _ 34543 19, OMA.k _ 34583 2,
    OMA.k _ 34589 2, OMA.k _ 34589 5, OMA.k _ 34591 7, OMA.k _ 34607 2, OMA.k _ 34613 2,
    OMA.k _ 34613 5, OMA.k _ 34607 11, OMA.k _ 34631 2, OMA.k _ 34631 5, OMA.k _ 34613 17,
    OMA.k _ 34649 2, OMA.k _ 34649 5, OMA.k _ 34651 7, OMA.k _ 34667 2, OMA.k _ 34673 2,
    OMA.k _ 34679 2, OMA.k _ 34679 5, OMA.k _ 34673 11, OMA.k _ 34687 7, OMA.k _ 34703 2,
    OMA.k _ 34703 5, OMA.k _ 34693 13, OMA.k _ 34721 2, OMA.k _ 34721 5, OMA.k _ 34703 17,
    OMA.k _ 34739 2, OMA.k _ 34739 5, OMA.k _ 34729 13, OMA.k _ 34757 2, OMA.k _ 34763 2,
    OMA.k _ 34763 5, OMA.k _ 34757 11, OMA.k _ 34781 2, OMA.k _ 34781 5, OMA.k _ 34763 17,
    OMA.k _ 34781 11, OMA.k _ 34763 23, OMA.k _ 34781 17, OMA.k _ 34807 7, OMA.k _ 34781 23,
    OMA.k _ 34819 7, OMA.k _ 34781 29, OMA.k _ 34841 2, OMA.k _ 34847 2, OMA.k _ 34847 5,
    OMA.k _ 34849 7, OMA.k _ 34847 11, OMA.k _ 34871 2, OMA.k _ 34877 2, OMA.k _ 34883 2,
    OMA.k _ 34883 5, OMA.k _ 34877 11, OMA.k _ 34883 11, OMA.k _ 34897 7, OMA.k _ 34913 2,
    OMA.k _ 34919 2, OMA.k _ 34919 5, OMA.k _ 34913 11, OMA.k _ 34919 11, OMA.k _ 34913 17,
    OMA.k _ 34949 2, OMA.k _ 34949 5, OMA.k _ 34961 2, OMA.k _ 34961 5, OMA.k _ 34963 7,
    OMA.k _ 34961 11, OMA.k _ 34963 13, OMA.k _ 34981 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C35001 : ∀ N : ℕ, 35001 ≤ N → N ≤ 35500 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 34963 19, OMA.k _ 34981 13, OMA.k _ 34939 37, OMA.k _ 34981 19, OMA.k _ 34963 31,
    OMA.k _ 35027 2, OMA.k _ 35027 5, OMA.k _ 34981 31, OMA.k _ 35027 11, OMA.k _ 35051 2,
    OMA.k _ 35051 5, OMA.k _ 35053 7, OMA.k _ 35069 2, OMA.k _ 35069 5, OMA.k _ 35081 2,
    OMA.k _ 35081 5, OMA.k _ 35083 7, OMA.k _ 35099 2, OMA.k _ 35099 5, OMA.k _ 35111 2,
    OMA.k _ 35117 2, OMA.k _ 35117 5, OMA.k _ 35129 2, OMA.k _ 35129 5, OMA.k _ 35141 2,
    OMA.k _ 35141 5, OMA.k _ 35153 2, OMA.k _ 35159 2, OMA.k _ 35159 5, OMA.k _ 35171 2,
    OMA.k _ 35171 5, OMA.k _ 35153 17, OMA.k _ 35171 11, OMA.k _ 35153 23, OMA.k _ 35201 2,
    OMA.k _ 35201 5, OMA.k _ 35171 23, OMA.k _ 35201 11, OMA.k _ 35171 29, OMA.k _ 35221 7,
    OMA.k _ 35227 7, OMA.k _ 35221 13, OMA.k _ 35227 13, OMA.k _ 35221 19, OMA.k _ 35251 7,
    OMA.k _ 35267 2, OMA.k _ 35267 5, OMA.k _ 35279 2, OMA.k _ 35279 5, OMA.k _ 35291 2,
    OMA.k _ 35291 5, OMA.k _ 35281 13, OMA.k _ 35291 11, OMA.k _ 35281 19, OMA.k _ 35311 7,
    OMA.k _ 35327 2, OMA.k _ 35327 5, OMA.k _ 35339 2, OMA.k _ 35339 5, OMA.k _ 35317 19,
    OMA.k _ 35339 11, OMA.k _ 35363 2, OMA.k _ 35363 5, OMA.k _ 35353 13, OMA.k _ 35381 2,
    OMA.k _ 35381 5, OMA.k _ 35393 2, OMA.k _ 35393 5, OMA.k _ 35363 23, OMA.k _ 35401 7,
    OMA.k _ 35407 7, OMA.k _ 35423 2, OMA.k _ 35423 5, OMA.k _ 35401 19, OMA.k _ 35423 11,
    OMA.k _ 35447 2, OMA.k _ 35447 5, OMA.k _ 35449 7, OMA.k _ 35447 11, OMA.k _ 35461 7,
    OMA.k _ 35447 17, OMA.k _ 35461 13, OMA.k _ 35447 23, OMA.k _ 35461 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C35501 : ∀ N : ℕ, 35501 ≤ N → N ≤ 36000 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 35491 7, OMA.k _ 35507 2, OMA.k _ 35507 5, OMA.k _ 35509 7, OMA.k _ 35507 11,
    OMA.k _ 35531 2, OMA.k _ 35537 2, OMA.k _ 35543 2, OMA.k _ 35543 5, OMA.k _ 35537 11,
    OMA.k _ 35543 11, OMA.k _ 35537 17, OMA.k _ 35573 2, OMA.k _ 35573 5, OMA.k _ 35543 23,
    OMA.k _ 35591 2, OMA.k _ 35597 2, OMA.k _ 35603 2, OMA.k _ 35603 5, OMA.k _ 35597 11,
    OMA.k _ 35603 11, OMA.k _ 35617 7, OMA.k _ 35603 17, OMA.k _ 35617 13, OMA.k _ 35603 23,
    OMA.k _ 35617 19, OMA.k _ 35603 29, OMA.k _ 35593 37, OMA.k _ 35591 41, OMA.k _ 35617 31,
    OMA.k _ 35671 7, OMA.k _ 35677 7, OMA.k _ 35671 13, OMA.k _ 35677 13, OMA.k _ 35671 19,
    OMA.k _ 35677 19, OMA.k _ 35603 59, OMA.k _ 35593 67, OMA.k _ 35729 2, OMA.k _ 35729 5,
    OMA.k _ 35731 7, OMA.k _ 35747 2, OMA.k _ 35753 2, OMA.k _ 35759 2, OMA.k _ 35759 5,
    OMA.k _ 35771 2, OMA.k _ 35771 5, OMA.k _ 35753 17, OMA.k _ 35771 11, OMA.k _ 35753 23,
    OMA.k _ 35801 2, OMA.k _ 35801 5, OMA.k _ 35803 7, OMA.k _ 35809 7, OMA.k _ 35803 13,
    OMA.k _ 35831 2, OMA.k _ 35837 2, OMA.k _ 35837 5, OMA.k _ 35839 7, OMA.k _ 35837 11,
    OMA.k _ 35851 7, OMA.k _ 35837 17, OMA.k _ 35863 7, OMA.k _ 35879 2, OMA.k _ 35879 5,
    OMA.k _ 35869 13, OMA.k _ 35897 2, OMA.k _ 35897 5, OMA.k _ 35899 7, OMA.k _ 35897 11,
    OMA.k _ 35911 7, OMA.k _ 35897 17, OMA.k _ 35933 2, OMA.k _ 35933 5, OMA.k _ 35923 13,
    OMA.k _ 35951 2, OMA.k _ 35951 5, OMA.k _ 35963 2, OMA.k _ 35969 2, OMA.k _ 35969 5,
    OMA.k _ 35963 11, OMA.k _ 35977 7, OMA.k _ 35993 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C36001 : ∀ N : ℕ, 36001 ≤ N → N ≤ 36500 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 35999 2, OMA.k _ 35999 5, OMA.k _ 36011 2, OMA.k _ 36017 2, OMA.k _ 36017 5,
    OMA.k _ 36011 11, OMA.k _ 36017 11, OMA.k _ 36011 17, OMA.k _ 36037 7, OMA.k _ 36011 23,
    OMA.k _ 36037 13, OMA.k _ 36011 29, OMA.k _ 36061 7, OMA.k _ 36067 7, OMA.k _ 36083 2,
    OMA.k _ 36083 5, OMA.k _ 36073 13, OMA.k _ 36083 11, OMA.k _ 36107 2, OMA.k _ 36107 5,
    OMA.k _ 36109 7, OMA.k _ 36107 11, OMA.k _ 36131 2, OMA.k _ 36137 2, OMA.k _ 36137 5,
    OMA.k _ 36131 11, OMA.k _ 36137 11, OMA.k _ 36161 2, OMA.k _ 36161 5, OMA.k _ 36151 13,
    OMA.k _ 36161 11, OMA.k _ 36151 19, OMA.k _ 36191 2, OMA.k _ 36191 5, OMA.k _ 36161 23,
    OMA.k _ 36209 2, OMA.k _ 36209 5, OMA.k _ 36191 17, OMA.k _ 36217 7, OMA.k _ 36191 23,
    OMA.k _ 36229 7, OMA.k _ 36191 29, OMA.k _ 36251 2, OMA.k _ 36251 5, OMA.k _ 36263 2,
    OMA.k _ 36269 2, OMA.k _ 36269 5, OMA.k _ 36263 11, OMA.k _ 36277 7, OMA.k _ 36293 2,
    OMA.k _ 36299 2, OMA.k _ 36299 5, OMA.k _ 36293 11, OMA.k _ 36307 7, OMA.k _ 36313 7,
    OMA.k _ 36319 7, OMA.k _ 36313 13, OMA.k _ 36341 2, OMA.k _ 36341 5, OMA.k _ 36353 2,
    OMA.k _ 36353 5, OMA.k _ 36343 13, OMA.k _ 36353 11, OMA.k _ 36343 19, OMA.k _ 36383 2,
    OMA.k _ 36389 2, OMA.k _ 36389 5, OMA.k _ 36383 11, OMA.k _ 36389 11, OMA.k _ 36383 17,
    OMA.k _ 36389 17, OMA.k _ 36383 23, OMA.k _ 36389 23, OMA.k _ 36383 29, OMA.k _ 36433 7,
    OMA.k _ 36319 67, OMA.k _ 36433 13, OMA.k _ 36451 7, OMA.k _ 36467 2, OMA.k _ 36473 2,
    OMA.k _ 36479 2, OMA.k _ 36479 5, OMA.k _ 36473 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C36501 : ∀ N : ℕ, 36501 ≤ N → N ≤ 37000 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 36497 2, OMA.k _ 36497 5, OMA.k _ 36479 17, OMA.k _ 36497 11, OMA.k _ 36479 23,
    OMA.k _ 36527 2, OMA.k _ 36527 5, OMA.k _ 36529 7, OMA.k _ 36527 11, OMA.k _ 36551 2,
    OMA.k _ 36551 5, OMA.k _ 36563 2, OMA.k _ 36563 5, OMA.k _ 36541 19, OMA.k _ 36571 7,
    OMA.k _ 36587 2, OMA.k _ 36587 5, OMA.k _ 36599 2, OMA.k _ 36599 5, OMA.k _ 36541 37,
    OMA.k _ 36607 7, OMA.k _ 36541 43, OMA.k _ 36629 2, OMA.k _ 36629 5, OMA.k _ 36607 19,
    OMA.k _ 36637 7, OMA.k _ 36653 2, OMA.k _ 36653 5, OMA.k _ 36643 13, OMA.k _ 36671 2,
    OMA.k _ 36677 2, OMA.k _ 36683 2, OMA.k _ 36683 5, OMA.k _ 36677 11, OMA.k _ 36691 7,
    OMA.k _ 36697 7, OMA.k _ 36713 2, OMA.k _ 36713 5, OMA.k _ 36691 19, OMA.k _ 36721 7,
    OMA.k _ 36683 29, OMA.k _ 36721 13, OMA.k _ 36749 2, OMA.k _ 36749 5, OMA.k _ 36761 2,
    OMA.k _ 36767 2, OMA.k _ 36767 5, OMA.k _ 36779 2, OMA.k _ 36779 5, OMA.k _ 36791 2,
    OMA.k _ 36791 5, OMA.k _ 36793 7, OMA.k _ 36809 2, OMA.k _ 36809 5, OMA.k _ 36821 2,
    OMA.k _ 36821 5, OMA.k _ 36833 2, OMA.k _ 36833 5, OMA.k _ 36791 29, OMA.k _ 36833 11,
    OMA.k _ 36857 2, OMA.k _ 36857 5, OMA.k _ 36847 13, OMA.k _ 36857 11, OMA.k _ 36871 7,
    OMA.k _ 36887 2, OMA.k _ 36887 5, OMA.k _ 36899 2, OMA.k _ 36899 5, OMA.k _ 36901 7,
    OMA.k _ 36899 11, OMA.k _ 36923 2, OMA.k _ 36929 2, OMA.k _ 36929 5, OMA.k _ 36931 7,
    OMA.k _ 36947 2, OMA.k _ 36947 5, OMA.k _ 36929 17, OMA.k _ 36947 11, OMA.k _ 36929 23,
    OMA.k _ 36947 17, OMA.k _ 36973 7, OMA.k _ 36979 7, OMA.k _ 36973 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C37001 : ∀ N : ℕ, 37001 ≤ N → N ≤ 37500 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 36979 13, OMA.k _ 36997 7, OMA.k _ 37013 2, OMA.k _ 37019 2, OMA.k _ 37019 5,
    OMA.k _ 37021 7, OMA.k _ 37019 11, OMA.k _ 37021 13, OMA.k _ 37049 2, OMA.k _ 37049 5,
    OMA.k _ 37061 2, OMA.k _ 37061 5, OMA.k _ 37039 19, OMA.k _ 37061 11, OMA.k _ 37003 43,
    OMA.k _ 37061 17, OMA.k _ 37097 2, OMA.k _ 37097 5, OMA.k _ 37087 13, OMA.k _ 37097 11,
    OMA.k _ 37087 19, OMA.k _ 37117 7, OMA.k _ 37123 7, OMA.k _ 37139 2, OMA.k _ 37139 5,
    OMA.k _ 37117 19, OMA.k _ 37139 11, OMA.k _ 37061 53, OMA.k _ 37159 7, OMA.k _ 37117 31,
    OMA.k _ 37181 2, OMA.k _ 37181 5, OMA.k _ 37171 13, OMA.k _ 37199 2, OMA.k _ 37199 5,
    OMA.k _ 37201 7, OMA.k _ 37217 2, OMA.k _ 37223 2, OMA.k _ 37223 5, OMA.k _ 37217 11,
    OMA.k _ 37223 11, OMA.k _ 37217 17, OMA.k _ 37253 2, OMA.k _ 37253 5, OMA.k _ 37243 13,
    OMA.k _ 37253 11, OMA.k _ 37277 2, OMA.k _ 37277 5, OMA.k _ 37199 47, OMA.k _ 37277 11,
    OMA.k _ 37243 31, OMA.k _ 37307 2, OMA.k _ 37313 2, OMA.k _ 37313 5, OMA.k _ 37307 11,
    OMA.k _ 37321 7, OMA.k _ 37337 2, OMA.k _ 37337 5, OMA.k _ 37339 7, OMA.k _ 37337 11,
    OMA.k _ 37361 2, OMA.k _ 37361 5, OMA.k _ 37363 7, OMA.k _ 37379 2, OMA.k _ 37379 5,
    OMA.k _ 37369 13, OMA.k _ 37397 2, OMA.k _ 37397 5, OMA.k _ 37409 2, OMA.k _ 37409 5,
    OMA.k _ 37379 23, OMA.k _ 37409 11, OMA.k _ 37423 7, OMA.k _ 37409 17, OMA.k _ 37423 13,
    OMA.k _ 37441 7, OMA.k _ 37447 7, OMA.k _ 37463 2, OMA.k _ 37463 5, OMA.k _ 37441 19,
    OMA.k _ 37463 11, OMA.k _ 37409 41, OMA.k _ 37493 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C37501 : ∀ N : ℕ, 37501 ≤ N → N ≤ 38000 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 37493 5, OMA.k _ 37483 13, OMA.k _ 37511 2, OMA.k _ 37517 2, OMA.k _ 37517 5,
    OMA.k _ 37529 2, OMA.k _ 37529 5, OMA.k _ 37511 17, OMA.k _ 37547 2, OMA.k _ 37547 5,
    OMA.k _ 37549 7, OMA.k _ 37547 11, OMA.k _ 37571 2, OMA.k _ 37571 5, OMA.k _ 37573 7,
    OMA.k _ 37589 2, OMA.k _ 37589 5, OMA.k _ 37591 7, OMA.k _ 37607 2, OMA.k _ 37607 5,
    OMA.k _ 37619 2, OMA.k _ 37619 5, OMA.k _ 37589 23, OMA.k _ 37619 11, OMA.k _ 37643 2,
    OMA.k _ 37649 2, OMA.k _ 37649 5, OMA.k _ 37643 11, OMA.k _ 37657 7, OMA.k _ 37663 7,
    OMA.k _ 37657 13, OMA.k _ 37663 13, OMA.k _ 37691 2, OMA.k _ 37691 5, OMA.k _ 37693 7,
    OMA.k _ 37699 7, OMA.k _ 37693 13, OMA.k _ 37699 13, OMA.k _ 37717 7, OMA.k _ 37699 19,
    OMA.k _ 37717 13, OMA.k _ 37691 29, OMA.k _ 37717 19, OMA.k _ 37747 7, OMA.k _ 37693 37,
    OMA.k _ 37747 13, OMA.k _ 37717 31, OMA.k _ 37781 2, OMA.k _ 37781 5, OMA.k _ 37783 7,
    OMA.k _ 37799 2, OMA.k _ 37799 5, OMA.k _ 37811 2, OMA.k _ 37811 5, OMA.k _ 37813 7,
    OMA.k _ 37811 11, OMA.k _ 37813 13, OMA.k _ 37831 7, OMA.k _ 37847 2, OMA.k _ 37853 2,
    OMA.k _ 37853 5, OMA.k _ 37847 11, OMA.k _ 37871 2, OMA.k _ 37871 5, OMA.k _ 37861 13,
    OMA.k _ 37889 2, OMA.k _ 37889 5, OMA.k _ 37879 13, OMA.k _ 37907 2, OMA.k _ 37907 5,
    OMA.k _ 37897 13, OMA.k _ 37907 11, OMA.k _ 37897 19, OMA.k _ 37907 17, OMA.k _ 37889 29,
    OMA.k _ 37907 23, OMA.k _ 37897 31, OMA.k _ 37951 7, OMA.k _ 37967 2, OMA.k _ 37967 5,
    OMA.k _ 37957 13, OMA.k _ 37967 11, OMA.k _ 37991 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C38001 : ∀ N : ℕ, 38001 ≤ N → N ≤ 38500 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 37997 2, OMA.k _ 37997 5, OMA.k _ 37991 11, OMA.k _ 37997 11, OMA.k _ 38011 7,
    OMA.k _ 37997 17, OMA.k _ 38011 13, OMA.k _ 38039 2, OMA.k _ 38039 5, OMA.k _ 37997 29,
    OMA.k _ 38047 7, OMA.k _ 38053 7, OMA.k _ 38069 2, OMA.k _ 38069 5, OMA.k _ 38047 19,
    OMA.k _ 38069 11, OMA.k _ 38083 7, OMA.k _ 38069 17, OMA.k _ 38083 13, OMA.k _ 38069 23,
    OMA.k _ 38083 19, OMA.k _ 38113 7, OMA.k _ 38119 7, OMA.k _ 38113 13, OMA.k _ 38119 13,
    OMA.k _ 38113 19, OMA.k _ 38153 2, OMA.k _ 38153 5, OMA.k _ 38083 43, OMA.k _ 38153 11,
    OMA.k _ 38177 2, OMA.k _ 38183 2, OMA.k _ 38189 2, OMA.k _ 38189 5, OMA.k _ 38201 2,
    OMA.k _ 38201 5, OMA.k _ 38183 17, OMA.k _ 38219 2, OMA.k _ 38219 5, OMA.k _ 38231 2,
    OMA.k _ 38237 2, OMA.k _ 38237 5, OMA.k _ 38239 7, OMA.k _ 38237 11, OMA.k _ 38261 2,
    OMA.k _ 38261 5, OMA.k _ 38273 2, OMA.k _ 38273 5, OMA.k _ 38231 29, OMA.k _ 38281 7,
    OMA.k _ 38287 7, OMA.k _ 38303 2, OMA.k _ 38303 5, OMA.k _ 38281 19, OMA.k _ 38321 2,
    OMA.k _ 38327 2, OMA.k _ 38333 2, OMA.k _ 38333 5, OMA.k _ 38327 11, OMA.k _ 38351 2,
    OMA.k _ 38351 5, OMA.k _ 38333 17, OMA.k _ 38351 11, OMA.k _ 38333 23, OMA.k _ 38371 7,
    OMA.k _ 38377 7, OMA.k _ 38393 2, OMA.k _ 38393 5, OMA.k _ 38371 19, OMA.k _ 38393 11,
    OMA.k _ 38327 47, OMA.k _ 38393 17, OMA.k _ 38371 31, OMA.k _ 38393 23, OMA.k _ 38431 7,
    OMA.k _ 38447 2, OMA.k _ 38453 2, OMA.k _ 38459 2, OMA.k _ 38459 5, OMA.k _ 38461 7,
    OMA.k _ 38459 11, OMA.k _ 38461 13, OMA.k _ 38459 17, OMA.k _ 38461 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C38501 : ∀ N : ℕ, 38501 ≤ N → N ≤ 39000 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 38501 2, OMA.k _ 38501 5, OMA.k _ 38459 29, OMA.k _ 38501 11, OMA.k _ 38447 41,
    OMA.k _ 38501 17, OMA.k _ 38459 41, OMA.k _ 38543 2, OMA.k _ 38543 5, OMA.k _ 38501 29,
    OMA.k _ 38561 2, OMA.k _ 38567 2, OMA.k _ 38567 5, OMA.k _ 38569 7, OMA.k _ 38567 11,
    OMA.k _ 38569 13, OMA.k _ 38567 17, OMA.k _ 38603 2, OMA.k _ 38609 2, OMA.k _ 38609 5,
    OMA.k _ 38611 7, OMA.k _ 38609 11, OMA.k _ 38611 13, OMA.k _ 38639 2, OMA.k _ 38639 5,
    OMA.k _ 38651 2, OMA.k _ 38651 5, OMA.k _ 38653 7, OMA.k _ 38669 2, OMA.k _ 38669 5,
    OMA.k _ 38671 7, OMA.k _ 38677 7, OMA.k _ 38693 2, OMA.k _ 38699 2, OMA.k _ 38699 5,
    OMA.k _ 38711 2, OMA.k _ 38711 5, OMA.k _ 38723 2, OMA.k _ 38729 2, OMA.k _ 38729 5,
    OMA.k _ 38723 11, OMA.k _ 38747 2, OMA.k _ 38747 5, OMA.k _ 38749 7, OMA.k _ 38747 11,
    OMA.k _ 38749 13, OMA.k _ 38767 7, OMA.k _ 38783 2, OMA.k _ 38783 5, OMA.k _ 38737 31,
    OMA.k _ 38791 7, OMA.k _ 38749 31, OMA.k _ 38803 7, OMA.k _ 38749 37, OMA.k _ 38803 13,
    OMA.k _ 38821 7, OMA.k _ 38803 19, OMA.k _ 38833 7, OMA.k _ 38839 7, OMA.k _ 38833 13,
    OMA.k _ 38861 2, OMA.k _ 38867 2, OMA.k _ 38873 2, OMA.k _ 38873 5, OMA.k _ 38867 11,
    OMA.k _ 38891 2, OMA.k _ 38891 5, OMA.k _ 38903 2, OMA.k _ 38903 5, OMA.k _ 38873 23,
    OMA.k _ 38921 2, OMA.k _ 38921 5, OMA.k _ 38933 2, OMA.k _ 38933 5, OMA.k _ 38923 13,
    OMA.k _ 38933 11, OMA.k _ 38923 19, OMA.k _ 38953 7, OMA.k _ 38959 7, OMA.k _ 38953 13,
    OMA.k _ 38971 7, OMA.k _ 38977 7, OMA.k _ 38993 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C39001 : ∀ N : ℕ, 39001 ≤ N → N ≤ 39500 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 38993 5, OMA.k _ 38971 19, OMA.k _ 38993 11, OMA.k _ 38959 31, OMA.k _ 39023 2,
    OMA.k _ 39023 5, OMA.k _ 38993 23, OMA.k _ 39041 2, OMA.k _ 39047 2, OMA.k _ 39047 5,
    OMA.k _ 39041 11, OMA.k _ 39047 11, OMA.k _ 39041 17, OMA.k _ 39047 17, OMA.k _ 39041 23,
    OMA.k _ 39089 2, OMA.k _ 39089 5, OMA.k _ 39079 13, OMA.k _ 39107 2, OMA.k _ 39113 2,
    OMA.k _ 39119 2, OMA.k _ 39119 5, OMA.k _ 39113 11, OMA.k _ 39119 11, OMA.k _ 39133 7,
    OMA.k _ 39139 7, OMA.k _ 39133 13, OMA.k _ 39161 2, OMA.k _ 39161 5, OMA.k _ 39163 7,
    OMA.k _ 39161 11, OMA.k _ 39163 13, OMA.k _ 39191 2, OMA.k _ 39191 5, OMA.k _ 39181 13,
    OMA.k _ 39209 2, OMA.k _ 39209 5, OMA.k _ 39199 13, OMA.k _ 39227 2, OMA.k _ 39233 2,
    OMA.k _ 39239 2, OMA.k _ 39239 5, OMA.k _ 39251 2, OMA.k _ 39251 5, OMA.k _ 39241 13,
    OMA.k _ 39251 11, OMA.k _ 39241 19, OMA.k _ 39251 17, OMA.k _ 39233 29, OMA.k _ 39293 2,
    OMA.k _ 39293 5, OMA.k _ 39251 29, OMA.k _ 39301 7, OMA.k _ 39317 2, OMA.k _ 39323 2,
    OMA.k _ 39323 5, OMA.k _ 39317 11, OMA.k _ 39341 2, OMA.k _ 39341 5, OMA.k _ 39343 7,
    OMA.k _ 39359 2, OMA.k _ 39359 5, OMA.k _ 39371 2, OMA.k _ 39371 5, OMA.k _ 39383 2,
    OMA.k _ 39383 5, OMA.k _ 39373 13, OMA.k _ 39383 11, OMA.k _ 39397 7, OMA.k _ 39383 17,
    OMA.k _ 39419 2, OMA.k _ 39419 5, OMA.k _ 39409 13, OMA.k _ 39419 11, OMA.k _ 39443 2,
    OMA.k _ 39443 5, OMA.k _ 39397 31, OMA.k _ 39461 2, OMA.k _ 39461 5, OMA.k _ 39451 13,
    OMA.k _ 39461 11, OMA.k _ 39451 19, OMA.k _ 39461 17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C39501 : ∀ N : ℕ, 39501 ≤ N → N ≤ 40000 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 39443 29, OMA.k _ 39503 2, OMA.k _ 39509 2, OMA.k _ 39509 5, OMA.k _ 39521 2,
    OMA.k _ 39521 5, OMA.k _ 39511 13, OMA.k _ 39521 11, OMA.k _ 39511 19, OMA.k _ 39551 2,
    OMA.k _ 39551 5, OMA.k _ 39563 2, OMA.k _ 39569 2, OMA.k _ 39569 5, OMA.k _ 39581 2,
    OMA.k _ 39581 5, OMA.k _ 39563 17, OMA.k _ 39581 11, OMA.k _ 39563 23, OMA.k _ 39581 17,
    OMA.k _ 39607 7, OMA.k _ 39623 2, OMA.k _ 39623 5, OMA.k _ 39581 29, OMA.k _ 39631 7,
    OMA.k _ 39569 41, OMA.k _ 39631 13, OMA.k _ 39659 2, OMA.k _ 39659 5, OMA.k _ 39671 2,
    OMA.k _ 39671 5, OMA.k _ 39581 53, OMA.k _ 39679 7, OMA.k _ 39581 59, OMA.k _ 39679 13,
    OMA.k _ 39569 71, OMA.k _ 39703 7, OMA.k _ 39719 2, OMA.k _ 39719 5, OMA.k _ 39709 13,
    OMA.k _ 39727 7, OMA.k _ 39733 7, OMA.k _ 39749 2, OMA.k _ 39749 5, OMA.k _ 39761 2,
    OMA.k _ 39761 5, OMA.k _ 39719 29, OMA.k _ 39779 2, OMA.k _ 39779 5, OMA.k _ 39791 2,
    OMA.k _ 39791 5, OMA.k _ 39769 19, OMA.k _ 39799 7, OMA.k _ 39761 29, OMA.k _ 39821 2,
    OMA.k _ 39827 2, OMA.k _ 39827 5, OMA.k _ 39839 2, OMA.k _ 39839 5, OMA.k _ 39841 7,
    OMA.k _ 39857 2, OMA.k _ 39863 2, OMA.k _ 39869 2, OMA.k _ 39869 5, OMA.k _ 39863 11,
    OMA.k _ 39887 2, OMA.k _ 39887 5, OMA.k _ 39877 13, OMA.k _ 39887 11, OMA.k _ 39901 7,
    OMA.k _ 39887 17, OMA.k _ 39901 13, OMA.k _ 39929 2, OMA.k _ 39929 5, OMA.k _ 39887 29,
    OMA.k _ 39937 7, OMA.k _ 39953 2, OMA.k _ 39953 5, OMA.k _ 39887 41, OMA.k _ 39971 2,
    OMA.k _ 39971 5, OMA.k _ 39983 2, OMA.k _ 39989 2, OMA.k _ 39989 5]

end OMA.Sol_oeis_a185091_R2_H2_R1_H2_R1_H3

open OMA.Sol_oeis_a185091_R2_H2_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a185091_R2_H2_R1_H2_R1.H3 := by
  intro N h1 h2 x0 x1
  by_cases c30001 : N ≤ 30500
  · exact C30001 N (by omega) c30001 x0 x1
  by_cases c30501 : N ≤ 31000
  · exact C30501 N (by omega) c30501 x0 x1
  by_cases c31001 : N ≤ 31500
  · exact C31001 N (by omega) c31001 x0 x1
  by_cases c31501 : N ≤ 32000
  · exact C31501 N (by omega) c31501 x0 x1
  by_cases c32001 : N ≤ 32500
  · exact C32001 N (by omega) c32001 x0 x1
  by_cases c32501 : N ≤ 33000
  · exact C32501 N (by omega) c32501 x0 x1
  by_cases c33001 : N ≤ 33500
  · exact C33001 N (by omega) c33001 x0 x1
  by_cases c33501 : N ≤ 34000
  · exact C33501 N (by omega) c33501 x0 x1
  by_cases c34001 : N ≤ 34500
  · exact C34001 N (by omega) c34001 x0 x1
  by_cases c34501 : N ≤ 35000
  · exact C34501 N (by omega) c34501 x0 x1
  by_cases c35001 : N ≤ 35500
  · exact C35001 N (by omega) c35001 x0 x1
  by_cases c35501 : N ≤ 36000
  · exact C35501 N (by omega) c35501 x0 x1
  by_cases c36001 : N ≤ 36500
  · exact C36001 N (by omega) c36001 x0 x1
  by_cases c36501 : N ≤ 37000
  · exact C36501 N (by omega) c36501 x0 x1
  by_cases c37001 : N ≤ 37500
  · exact C37001 N (by omega) c37001 x0 x1
  by_cases c37501 : N ≤ 38000
  · exact C37501 N (by omega) c37501 x0 x1
  by_cases c38001 : N ≤ 38500
  · exact C38001 N (by omega) c38001 x0 x1
  by_cases c38501 : N ≤ 39000
  · exact C38501 N (by omega) c38501 x0 x1
  by_cases c39001 : N ≤ 39500
  · exact C39001 N (by omega) c39001 x0 x1
  exact C39501 N (by omega) h2 x0 x1
