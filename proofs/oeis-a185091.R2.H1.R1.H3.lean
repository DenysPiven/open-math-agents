import OMAReductions.R_oeis_a185091_R2_H1_R1
import Mathlib

open  OMA.R_oeis_a185091_R2_H1_R1 in
theorem OMA.k (N p q : ℕ) (h : p.Prime ∧ q.Prime ∧ N = p + 2 * q := by refine ⟨by norm_num, by norm_num, by norm_num⟩) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := ⟨p, q, h⟩


namespace OMA.Sol_oeis_a185091_R2_H1_R1_H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C30001 : ∀ N : ℕ, 30001 ≤ N → N ≤ 30500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 29927 37, OMA.k _ 29983 11, OMA.k _ 29921 43, OMA.k _ 29989 11, OMA.k _ 29927 43,
    OMA.k _ 30013 2, OMA.k _ 30013 3, OMA.k _ 30013 5, OMA.k _ 30011 7, OMA.k _ 29983 23,
    OMA.k _ 29873 79, OMA.k _ 30029 3, OMA.k _ 30011 13, OMA.k _ 29983 29, OMA.k _ 30029 7,
    OMA.k _ 30013 17, OMA.k _ 30011 19, OMA.k _ 30047 3, OMA.k _ 30029 13, OMA.k _ 30013 23,
    OMA.k _ 30047 7, OMA.k _ 30059 3, OMA.k _ 30029 19, OMA.k _ 30013 29, OMA.k _ 30059 7,
    OMA.k _ 30071 3, OMA.k _ 29921 79, OMA.k _ 29989 47, OMA.k _ 30071 7, OMA.k _ 29983 53,
    OMA.k _ 30029 31, OMA.k _ 30091 2, OMA.k _ 30091 3, OMA.k _ 30097 2, OMA.k _ 30097 3,
    OMA.k _ 30103 2, OMA.k _ 30103 3, OMA.k _ 30109 2, OMA.k _ 30109 3, OMA.k _ 30113 3,
    OMA.k _ 30059 31, OMA.k _ 30119 3, OMA.k _ 30113 7, OMA.k _ 30109 11, OMA.k _ 30119 7,
    OMA.k _ 30133 2, OMA.k _ 30133 3, OMA.k _ 30139 2, OMA.k _ 30139 3, OMA.k _ 30139 5,
    OMA.k _ 30137 7, OMA.k _ 30133 11, OMA.k _ 30119 19, OMA.k _ 30139 11, OMA.k _ 30137 13,
    OMA.k _ 30161 3, OMA.k _ 30047 61, OMA.k _ 30169 2, OMA.k _ 30169 3, OMA.k _ 30169 5,
    OMA.k _ 30119 31, OMA.k _ 30181 2, OMA.k _ 30181 3, OMA.k _ 30187 2, OMA.k _ 30187 3,
    OMA.k _ 30187 5, OMA.k _ 30161 19, OMA.k _ 30197 3, OMA.k _ 30119 43, OMA.k _ 30203 3,
    OMA.k _ 30197 7, OMA.k _ 30211 2, OMA.k _ 30211 3, OMA.k _ 30211 5, OMA.k _ 30197 13,
    OMA.k _ 30223 2, OMA.k _ 30223 3, OMA.k _ 30223 5, OMA.k _ 30197 19, OMA.k _ 30181 29,
    OMA.k _ 30203 19, OMA.k _ 30241 2, OMA.k _ 30241 3, OMA.k _ 30241 5, OMA.k _ 30119 67,
    OMA.k _ 30253 2, OMA.k _ 30253 3, OMA.k _ 30259 2, OMA.k _ 30259 3, OMA.k _ 30259 5,
    OMA.k _ 30197 37, OMA.k _ 30271 2, OMA.k _ 30271 3, OMA.k _ 30271 5, OMA.k _ 30269 7,
    OMA.k _ 30253 17, OMA.k _ 30203 43, OMA.k _ 30271 11, OMA.k _ 30269 13, OMA.k _ 30293 3,
    OMA.k _ 30047 127, OMA.k _ 30271 17, OMA.k _ 30293 7, OMA.k _ 30307 2, OMA.k _ 30307 3,
    OMA.k _ 30313 2, OMA.k _ 30313 3, OMA.k _ 30319 2, OMA.k _ 30319 3, OMA.k _ 30323 3,
    OMA.k _ 30293 19, OMA.k _ 30313 11, OMA.k _ 30323 7, OMA.k _ 30319 11, OMA.k _ 30269 37,
    OMA.k _ 30341 3, OMA.k _ 30323 13, OMA.k _ 30347 3, OMA.k _ 30341 7, OMA.k _ 30313 23,
    OMA.k _ 30347 7, OMA.k _ 30319 23, OMA.k _ 30341 13, OMA.k _ 30367 2, OMA.k _ 30367 3,
    OMA.k _ 30367 5, OMA.k _ 30341 19, OMA.k _ 30241 71, OMA.k _ 30347 19, OMA.k _ 30367 11,
    OMA.k _ 30269 61, OMA.k _ 30391 2, OMA.k _ 30391 3, OMA.k _ 30391 5, OMA.k _ 30389 7,
    OMA.k _ 30403 2, OMA.k _ 30403 3, OMA.k _ 30403 5, OMA.k _ 30389 13, OMA.k _ 30313 53,
    OMA.k _ 30347 37, OMA.k _ 30403 11, OMA.k _ 30389 19, OMA.k _ 30427 2, OMA.k _ 30427 3,
    OMA.k _ 30431 3, OMA.k _ 30293 73, OMA.k _ 30241 101, OMA.k _ 30431 7, OMA.k _ 30427 11,
    OMA.k _ 30389 31, OMA.k _ 30449 3, OMA.k _ 30431 13, OMA.k _ 30427 17, OMA.k _ 30449 7,
    OMA.k _ 30253 107, OMA.k _ 30431 19, OMA.k _ 30469 2, OMA.k _ 30469 3, OMA.k _ 30469 5,
    OMA.k _ 30467 7, OMA.k _ 30427 29, OMA.k _ 30449 19, OMA.k _ 30469 11, OMA.k _ 30467 13,
    OMA.k _ 30493 2, OMA.k _ 30493 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C30501 : ∀ N : ℕ, 30501 ≤ N → N ≤ 31000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 30497 3, OMA.k _ 30491 7, OMA.k _ 30427 41, OMA.k _ 30497 7, OMA.k _ 30509 3,
    OMA.k _ 30491 13, OMA.k _ 30517 2, OMA.k _ 30517 3, OMA.k _ 30517 5, OMA.k _ 30491 19,
    OMA.k _ 30529 2, OMA.k _ 30529 3, OMA.k _ 30529 5, OMA.k _ 30467 37, OMA.k _ 30539 3,
    OMA.k _ 30509 19, OMA.k _ 30529 11, OMA.k _ 30539 7, OMA.k _ 30553 2, OMA.k _ 30553 3,
    OMA.k _ 30559 2, OMA.k _ 30559 3, OMA.k _ 30559 5, OMA.k _ 30557 7, OMA.k _ 30553 11,
    OMA.k _ 30539 19, OMA.k _ 30577 2, OMA.k _ 30577 3, OMA.k _ 30577 5, OMA.k _ 30467 61,
    OMA.k _ 30559 17, OMA.k _ 30557 19, OMA.k _ 30593 3, OMA.k _ 30539 31, OMA.k _ 30559 23,
    OMA.k _ 30593 7, OMA.k _ 30577 17, OMA.k _ 30539 37, OMA.k _ 30559 29, OMA.k _ 30593 13,
    OMA.k _ 30577 23, OMA.k _ 30539 43, OMA.k _ 30427 101, OMA.k _ 30593 19, OMA.k _ 30631 2,
    OMA.k _ 30631 3, OMA.k _ 30637 2, OMA.k _ 30637 3, OMA.k _ 30643 2, OMA.k _ 30643 3,
    OMA.k _ 30649 2, OMA.k _ 30649 3, OMA.k _ 30649 5, OMA.k _ 30539 61, OMA.k _ 30661 2,
    OMA.k _ 30661 3, OMA.k _ 30661 5, OMA.k _ 30539 67, OMA.k _ 30671 3, OMA.k _ 30593 43,
    OMA.k _ 30677 3, OMA.k _ 30671 7, OMA.k _ 30643 23, OMA.k _ 30677 7, OMA.k _ 30689 3,
    OMA.k _ 30671 13, OMA.k _ 30697 2, OMA.k _ 30697 3, OMA.k _ 30703 2, OMA.k _ 30703 3,
    OMA.k _ 30707 3, OMA.k _ 30689 13, OMA.k _ 30713 3, OMA.k _ 30707 7, OMA.k _ 30703 11,
    OMA.k _ 30713 7, OMA.k _ 30727 2, OMA.k _ 30727 3, OMA.k _ 30727 5, OMA.k _ 30713 13,
    OMA.k _ 30697 23, OMA.k _ 30707 19, OMA.k _ 30727 11, OMA.k _ 30713 19, OMA.k _ 30697 29,
    OMA.k _ 30671 43, OMA.k _ 30757 2, OMA.k _ 30757 3, OMA.k _ 30763 2, OMA.k _ 30763 3,
    OMA.k _ 30763 5, OMA.k _ 30713 31, OMA.k _ 30773 3, OMA.k _ 30707 37, OMA.k _ 30781 2,
    OMA.k _ 30781 3, OMA.k _ 30781 5, OMA.k _ 30707 43, OMA.k _ 30763 17, OMA.k _ 30773 13,
    OMA.k _ 30781 11, OMA.k _ 30671 67, OMA.k _ 30803 3, OMA.k _ 30773 19, OMA.k _ 30809 3,
    OMA.k _ 30803 7, OMA.k _ 30817 2, OMA.k _ 30817 3, OMA.k _ 30817 5, OMA.k _ 30803 13,
    OMA.k _ 30829 2, OMA.k _ 30829 3, OMA.k _ 30829 5, OMA.k _ 30803 19, OMA.k _ 30841 2,
    OMA.k _ 30841 3, OMA.k _ 30841 5, OMA.k _ 30839 7, OMA.k _ 30853 2, OMA.k _ 30853 3,
    OMA.k _ 30859 2, OMA.k _ 30859 3, OMA.k _ 30859 5, OMA.k _ 30809 31, OMA.k _ 30871 2,
    OMA.k _ 30871 3, OMA.k _ 30871 5, OMA.k _ 30869 7, OMA.k _ 30881 3, OMA.k _ 30851 19,
    OMA.k _ 30871 11, OMA.k _ 30881 7, OMA.k _ 30893 3, OMA.k _ 30839 31, OMA.k _ 30871 17,
    OMA.k _ 30893 7, OMA.k _ 30853 29, OMA.k _ 30851 31, OMA.k _ 30911 3, OMA.k _ 30893 13,
    OMA.k _ 30841 41, OMA.k _ 30911 7, OMA.k _ 30871 29, OMA.k _ 30893 19, OMA.k _ 30931 2,
    OMA.k _ 30931 3, OMA.k _ 30937 2, OMA.k _ 30937 3, OMA.k _ 30941 3, OMA.k _ 30911 19,
    OMA.k _ 30949 2, OMA.k _ 30949 3, OMA.k _ 30949 5, OMA.k _ 30839 61, OMA.k _ 30931 17,
    OMA.k _ 30941 13, OMA.k _ 30949 11, OMA.k _ 30911 31, OMA.k _ 30971 3, OMA.k _ 30941 19,
    OMA.k _ 30977 3, OMA.k _ 30971 7, OMA.k _ 30983 3, OMA.k _ 30977 7, OMA.k _ 30949 23,
    OMA.k _ 30983 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C31001 : ∀ N : ℕ, 31001 ≤ N → N ≤ 31500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 30859 71, OMA.k _ 30977 13, OMA.k _ 30949 29, OMA.k _ 30983 13, OMA.k _ 30931 41,
    OMA.k _ 30977 19, OMA.k _ 31013 3, OMA.k _ 30983 19, OMA.k _ 31019 3, OMA.k _ 31013 7,
    OMA.k _ 30949 41, OMA.k _ 31019 7, OMA.k _ 31033 2, OMA.k _ 31033 3, OMA.k _ 31039 2,
    OMA.k _ 31039 3, OMA.k _ 31039 5, OMA.k _ 31013 19, OMA.k _ 31051 2, OMA.k _ 31051 3,
    OMA.k _ 31051 5, OMA.k _ 30977 43, OMA.k _ 31063 2, OMA.k _ 31063 3, OMA.k _ 31069 2,
    OMA.k _ 31069 3, OMA.k _ 31069 5, OMA.k _ 31019 31, OMA.k _ 31081 2, OMA.k _ 31081 3,
    OMA.k _ 31081 5, OMA.k _ 31079 7, OMA.k _ 31091 3, OMA.k _ 31013 43, OMA.k _ 31081 11,
    OMA.k _ 31091 7, OMA.k _ 31063 23, OMA.k _ 30977 67, OMA.k _ 31081 17, OMA.k _ 31091 13,
    OMA.k _ 31063 29, OMA.k _ 30977 73, OMA.k _ 31123 2, OMA.k _ 31123 3, OMA.k _ 31123 5,
    OMA.k _ 31121 7, OMA.k _ 31081 29, OMA.k _ 31079 31, OMA.k _ 31139 3, OMA.k _ 31121 13,
    OMA.k _ 31147 2, OMA.k _ 31147 3, OMA.k _ 31153 2, OMA.k _ 31153 3, OMA.k _ 31159 2,
    OMA.k _ 31159 3, OMA.k _ 31159 5, OMA.k _ 31013 79, OMA.k _ 31153 11, OMA.k _ 31151 13,
    OMA.k _ 31177 2, OMA.k _ 31177 3, OMA.k _ 31183 2, OMA.k _ 31183 3, OMA.k _ 31189 2,
    OMA.k _ 31189 3, OMA.k _ 31193 3, OMA.k _ 31139 31, OMA.k _ 31183 11, OMA.k _ 31193 7,
    OMA.k _ 31189 11, OMA.k _ 31151 31, OMA.k _ 31183 17, OMA.k _ 31193 13, OMA.k _ 31219 2,
    OMA.k _ 31219 3, OMA.k _ 31223 3, OMA.k _ 31193 19, OMA.k _ 31231 2, OMA.k _ 31231 3,
    OMA.k _ 31237 2, OMA.k _ 31237 3, OMA.k _ 31237 5, OMA.k _ 31223 13, OMA.k _ 31249 2,
    OMA.k _ 31249 3, OMA.k _ 31253 3, OMA.k _ 31247 7, OMA.k _ 31259 3, OMA.k _ 31253 7,
    OMA.k _ 31267 2, OMA.k _ 31267 3, OMA.k _ 31271 3, OMA.k _ 31253 13, OMA.k _ 31277 3,
    OMA.k _ 31271 7, OMA.k _ 31267 11, OMA.k _ 31277 7, OMA.k _ 31249 23, OMA.k _ 31271 13,
    OMA.k _ 31267 17, OMA.k _ 31277 13, OMA.k _ 31249 29, OMA.k _ 31271 19, OMA.k _ 31307 3,
    OMA.k _ 31277 19, OMA.k _ 31237 41, OMA.k _ 31307 7, OMA.k _ 31321 2, OMA.k _ 31321 3,
    OMA.k _ 31327 2, OMA.k _ 31327 3, OMA.k _ 31333 2, OMA.k _ 31333 3, OMA.k _ 31337 3,
    OMA.k _ 31319 13, OMA.k _ 31327 11, OMA.k _ 31337 7, OMA.k _ 31333 11, OMA.k _ 31319 19,
    OMA.k _ 31357 2, OMA.k _ 31357 3, OMA.k _ 31357 5, OMA.k _ 31307 31, OMA.k _ 31327 23,
    OMA.k _ 31337 19, OMA.k _ 31357 11, OMA.k _ 31319 31, OMA.k _ 31379 3, OMA.k _ 31253 67,
    OMA.k _ 31387 2, OMA.k _ 31387 3, OMA.k _ 31393 2, OMA.k _ 31393 3, OMA.k _ 31397 3,
    OMA.k _ 31391 7, OMA.k _ 31387 11, OMA.k _ 31397 7, OMA.k _ 31393 11, OMA.k _ 31391 13,
    OMA.k _ 31387 17, OMA.k _ 31397 13, OMA.k _ 31393 17, OMA.k _ 31391 19, OMA.k _ 31387 23,
    OMA.k _ 31397 19, OMA.k _ 31393 23, OMA.k _ 31379 31, OMA.k _ 31387 29, OMA.k _ 31253 97,
    OMA.k _ 31393 29, OMA.k _ 31391 31, OMA.k _ 31231 113, OMA.k _ 31397 31, OMA.k _ 31357 53,
    OMA.k _ 31391 37, OMA.k _ 31387 41, OMA.k _ 31397 37, OMA.k _ 31469 3, OMA.k _ 31391 43,
    OMA.k _ 31477 2, OMA.k _ 31477 3, OMA.k _ 31481 3, OMA.k _ 31271 109, OMA.k _ 31489 2,
    OMA.k _ 31489 3, OMA.k _ 31489 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C31501 : ∀ N : ℕ, 31501 ≤ N → N ≤ 32000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 31379 61, OMA.k _ 31387 59, OMA.k _ 31481 13, OMA.k _ 31489 11, OMA.k _ 31391 61,
    OMA.k _ 31513 2, OMA.k _ 31513 3, OMA.k _ 31517 3, OMA.k _ 31511 7, OMA.k _ 31387 71,
    OMA.k _ 31517 7, OMA.k _ 31531 2, OMA.k _ 31531 3, OMA.k _ 31531 5, OMA.k _ 31517 13,
    OMA.k _ 31543 2, OMA.k _ 31543 3, OMA.k _ 31547 3, OMA.k _ 31541 7, OMA.k _ 31513 23,
    OMA.k _ 31547 7, OMA.k _ 31543 11, OMA.k _ 31541 13, OMA.k _ 31567 2, OMA.k _ 31567 3,
    OMA.k _ 31573 2, OMA.k _ 31573 3, OMA.k _ 31573 5, OMA.k _ 31547 19, OMA.k _ 31583 3,
    OMA.k _ 31517 37, OMA.k _ 31573 11, OMA.k _ 31583 7, OMA.k _ 31567 17, OMA.k _ 31541 31,
    OMA.k _ 31601 3, OMA.k _ 31583 13, OMA.k _ 31607 3, OMA.k _ 31601 7, OMA.k _ 31573 23,
    OMA.k _ 31607 7, OMA.k _ 31567 29, OMA.k _ 31601 13, OMA.k _ 31627 2, OMA.k _ 31627 3,
    OMA.k _ 31627 5, OMA.k _ 31601 19, OMA.k _ 31477 83, OMA.k _ 31607 19, OMA.k _ 31643 3,
    OMA.k _ 31517 67, OMA.k _ 31649 3, OMA.k _ 31643 7, OMA.k _ 31657 2, OMA.k _ 31657 3,
    OMA.k _ 31663 2, OMA.k _ 31663 3, OMA.k _ 31667 3, OMA.k _ 31649 13, OMA.k _ 31657 11,
    OMA.k _ 31667 7, OMA.k _ 31663 11, OMA.k _ 31649 19, OMA.k _ 31687 2, OMA.k _ 31687 3,
    OMA.k _ 31687 5, OMA.k _ 31541 79, OMA.k _ 31699 2, OMA.k _ 31699 3, OMA.k _ 31699 5,
    OMA.k _ 31649 31, OMA.k _ 31657 29, OMA.k _ 31643 37, OMA.k _ 31699 11, OMA.k _ 31649 37,
    OMA.k _ 31723 2, OMA.k _ 31723 3, OMA.k _ 31729 2, OMA.k _ 31729 3, OMA.k _ 31729 5,
    OMA.k _ 31727 7, OMA.k _ 31741 2, OMA.k _ 31741 3, OMA.k _ 31741 5, OMA.k _ 31727 13,
    OMA.k _ 31751 3, OMA.k _ 31721 19, OMA.k _ 31741 11, OMA.k _ 31751 7, OMA.k _ 31723 23,
    OMA.k _ 31649 61, OMA.k _ 31771 2, OMA.k _ 31771 3, OMA.k _ 31771 5, OMA.k _ 31769 7,
    OMA.k _ 31741 23, OMA.k _ 31751 19, OMA.k _ 31771 11, OMA.k _ 31769 13, OMA.k _ 31793 3,
    OMA.k _ 31727 37, OMA.k _ 31799 3, OMA.k _ 31793 7, OMA.k _ 31729 41, OMA.k _ 31799 7,
    OMA.k _ 31771 23, OMA.k _ 31793 13, OMA.k _ 31817 3, OMA.k _ 31799 13, OMA.k _ 31771 29,
    OMA.k _ 31817 7, OMA.k _ 31741 47, OMA.k _ 31799 19, OMA.k _ 31723 59, OMA.k _ 31817 13,
    OMA.k _ 31741 53, OMA.k _ 31727 61, OMA.k _ 31849 2, OMA.k _ 31849 3, OMA.k _ 31849 5,
    OMA.k _ 31847 7, OMA.k _ 31859 3, OMA.k _ 31793 37, OMA.k _ 31849 11, OMA.k _ 31859 7,
    OMA.k _ 31873 2, OMA.k _ 31873 3, OMA.k _ 31873 5, OMA.k _ 31859 13, OMA.k _ 31883 3,
    OMA.k _ 31817 37, OMA.k _ 31891 2, OMA.k _ 31891 3, OMA.k _ 31891 5, OMA.k _ 31817 43,
    OMA.k _ 31873 17, OMA.k _ 31883 13, OMA.k _ 31907 3, OMA.k _ 31793 61, OMA.k _ 31873 23,
    OMA.k _ 31907 7, OMA.k _ 31891 17, OMA.k _ 31793 67, OMA.k _ 31873 29, OMA.k _ 31907 13,
    OMA.k _ 31891 23, OMA.k _ 31817 61, OMA.k _ 31849 47, OMA.k _ 31907 19, OMA.k _ 31891 29,
    OMA.k _ 31817 67, OMA.k _ 31873 41, OMA.k _ 31883 37, OMA.k _ 31957 2, OMA.k _ 31957 3,
    OMA.k _ 31963 2, OMA.k _ 31963 3, OMA.k _ 31963 5, OMA.k _ 31817 79, OMA.k _ 31973 3,
    OMA.k _ 31907 37, OMA.k _ 31981 2, OMA.k _ 31981 3, OMA.k _ 31981 5, OMA.k _ 31907 43,
    OMA.k _ 31991 3, OMA.k _ 31973 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C32001 : ∀ N : ℕ, 32001 ≤ N → N ≤ 32500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 31981 11, OMA.k _ 31991 7, OMA.k _ 32003 3, OMA.k _ 31973 19, OMA.k _ 32009 3,
    OMA.k _ 32003 7, OMA.k _ 31963 29, OMA.k _ 32009 7, OMA.k _ 31981 23, OMA.k _ 32003 13,
    OMA.k _ 32029 2, OMA.k _ 32029 3, OMA.k _ 32029 5, OMA.k _ 32027 7, OMA.k _ 31963 41,
    OMA.k _ 32009 19, OMA.k _ 32029 11, OMA.k _ 32027 13, OMA.k _ 32051 3, OMA.k _ 31973 43,
    OMA.k _ 32059 2, OMA.k _ 32059 3, OMA.k _ 32063 3, OMA.k _ 32057 7, OMA.k _ 32069 3,
    OMA.k _ 32063 7, OMA.k _ 32077 2, OMA.k _ 32077 3, OMA.k _ 32083 2, OMA.k _ 32083 3,
    OMA.k _ 32089 2, OMA.k _ 32089 3, OMA.k _ 32089 5, OMA.k _ 32063 19, OMA.k _ 32099 3,
    OMA.k _ 32069 19, OMA.k _ 32089 11, OMA.k _ 32099 7, OMA.k _ 32083 17, OMA.k _ 32057 31,
    OMA.k _ 32119 2, OMA.k _ 32119 3, OMA.k _ 32119 5, OMA.k _ 32117 7, OMA.k _ 32089 23,
    OMA.k _ 32099 19, OMA.k _ 32119 11, OMA.k _ 32117 13, OMA.k _ 32143 2, OMA.k _ 32143 3,
    OMA.k _ 32143 5, OMA.k _ 32141 7, OMA.k _ 32077 41, OMA.k _ 32099 31, OMA.k _ 32159 3,
    OMA.k _ 32141 13, OMA.k _ 32089 41, OMA.k _ 32159 7, OMA.k _ 32173 2, OMA.k _ 32173 3,
    OMA.k _ 32173 5, OMA.k _ 32159 13, OMA.k _ 32183 3, OMA.k _ 32117 37, OMA.k _ 32191 2,
    OMA.k _ 32191 3, OMA.k _ 32191 5, OMA.k _ 32189 7, OMA.k _ 32203 2, OMA.k _ 32203 3,
    OMA.k _ 32203 5, OMA.k _ 32189 13, OMA.k _ 32213 3, OMA.k _ 32183 19, OMA.k _ 32203 11,
    OMA.k _ 32213 7, OMA.k _ 32173 29, OMA.k _ 32159 37, OMA.k _ 32233 2, OMA.k _ 32233 3,
    OMA.k _ 32237 3, OMA.k _ 32183 31, OMA.k _ 32203 23, OMA.k _ 32237 7, OMA.k _ 32251 2,
    OMA.k _ 32251 3, OMA.k _ 32257 2, OMA.k _ 32257 3, OMA.k _ 32261 3, OMA.k _ 32183 43,
    OMA.k _ 32251 11, OMA.k _ 32261 7, OMA.k _ 32257 11, OMA.k _ 32159 61, OMA.k _ 32251 17,
    OMA.k _ 32261 13, OMA.k _ 32257 17, OMA.k _ 32159 67, OMA.k _ 32251 23, OMA.k _ 32261 19,
    OMA.k _ 32299 2, OMA.k _ 32299 3, OMA.k _ 32303 3, OMA.k _ 32297 7, OMA.k _ 32309 3,
    OMA.k _ 32303 7, OMA.k _ 32299 11, OMA.k _ 32309 7, OMA.k _ 32323 2, OMA.k _ 32323 3,
    OMA.k _ 32327 3, OMA.k _ 32321 7, OMA.k _ 32257 41, OMA.k _ 32327 7, OMA.k _ 32341 2,
    OMA.k _ 32341 3, OMA.k _ 32341 5, OMA.k _ 32327 13, OMA.k _ 32353 2, OMA.k _ 32353 3,
    OMA.k _ 32359 2, OMA.k _ 32359 3, OMA.k _ 32363 3, OMA.k _ 32309 31, OMA.k _ 32371 2,
    OMA.k _ 32371 3, OMA.k _ 32377 2, OMA.k _ 32377 3, OMA.k _ 32381 3, OMA.k _ 32363 13,
    OMA.k _ 32371 11, OMA.k _ 32381 7, OMA.k _ 32377 11, OMA.k _ 32363 19, OMA.k _ 32401 2,
    OMA.k _ 32401 3, OMA.k _ 32401 5, OMA.k _ 32327 43, OMA.k _ 32413 2, OMA.k _ 32413 3,
    OMA.k _ 32413 5, OMA.k _ 32411 7, OMA.k _ 32423 3, OMA.k _ 32369 31, OMA.k _ 32429 3,
    OMA.k _ 32423 7, OMA.k _ 32359 41, OMA.k _ 32429 7, OMA.k _ 32443 2, OMA.k _ 32443 3,
    OMA.k _ 32443 5, OMA.k _ 32441 7, OMA.k _ 32413 23, OMA.k _ 32423 19, OMA.k _ 32443 11,
    OMA.k _ 32441 13, OMA.k _ 32467 2, OMA.k _ 32467 3, OMA.k _ 32467 5, OMA.k _ 32441 19,
    OMA.k _ 32479 2, OMA.k _ 32479 3, OMA.k _ 32479 5, OMA.k _ 32429 31, OMA.k _ 32491 2,
    OMA.k _ 32491 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C32501 : ∀ N : ℕ, 32501 ≤ N → N ≤ 33000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 32497 2, OMA.k _ 32497 3, OMA.k _ 32503 2, OMA.k _ 32503 3, OMA.k _ 32507 3,
    OMA.k _ 32441 37, OMA.k _ 32497 11, OMA.k _ 32507 7, OMA.k _ 32503 11, OMA.k _ 32441 43,
    OMA.k _ 32497 17, OMA.k _ 32507 13, OMA.k _ 32533 2, OMA.k _ 32533 3, OMA.k _ 32537 3,
    OMA.k _ 32531 7, OMA.k _ 32503 23, OMA.k _ 32537 7, OMA.k _ 32533 11, OMA.k _ 32531 13,
    OMA.k _ 32503 29, OMA.k _ 32537 13, OMA.k _ 32563 2, OMA.k _ 32563 3, OMA.k _ 32569 2,
    OMA.k _ 32569 3, OMA.k _ 32573 3, OMA.k _ 32507 37, OMA.k _ 32579 3, OMA.k _ 32573 7,
    OMA.k _ 32587 2, OMA.k _ 32587 3, OMA.k _ 32587 5, OMA.k _ 32573 13, OMA.k _ 32569 17,
    OMA.k _ 32579 13, OMA.k _ 32603 3, OMA.k _ 32573 19, OMA.k _ 32611 2, OMA.k _ 32611 3,
    OMA.k _ 32611 5, OMA.k _ 32609 7, OMA.k _ 32621 3, OMA.k _ 32603 13, OMA.k _ 32611 11,
    OMA.k _ 32621 7, OMA.k _ 32633 3, OMA.k _ 32603 19, OMA.k _ 32611 17, OMA.k _ 32633 7,
    OMA.k _ 32647 2, OMA.k _ 32647 3, OMA.k _ 32653 2, OMA.k _ 32653 3, OMA.k _ 32653 5,
    OMA.k _ 32603 31, OMA.k _ 32647 11, OMA.k _ 32633 19, OMA.k _ 32653 11, OMA.k _ 32603 37,
    OMA.k _ 32647 17, OMA.k _ 32621 31, OMA.k _ 32653 17, OMA.k _ 32603 43, OMA.k _ 32687 3,
    OMA.k _ 32633 31, OMA.k _ 32693 3, OMA.k _ 32687 7, OMA.k _ 32647 29, OMA.k _ 32693 7,
    OMA.k _ 32707 2, OMA.k _ 32707 3, OMA.k _ 32713 2, OMA.k _ 32713 3, OMA.k _ 32719 2,
    OMA.k _ 32719 3, OMA.k _ 32719 5, OMA.k _ 32717 7, OMA.k _ 32713 11, OMA.k _ 32603 67,
    OMA.k _ 32719 11, OMA.k _ 32717 13, OMA.k _ 32713 17, OMA.k _ 32687 31, OMA.k _ 32749 2,
    OMA.k _ 32749 3, OMA.k _ 32749 5, OMA.k _ 32687 37, OMA.k _ 32719 23, OMA.k _ 32693 37,
    OMA.k _ 32749 11, OMA.k _ 32687 43, OMA.k _ 32771 3, OMA.k _ 32717 31, OMA.k _ 32779 2,
    OMA.k _ 32779 3, OMA.k _ 32783 3, OMA.k _ 32717 37, OMA.k _ 32789 3, OMA.k _ 32783 7,
    OMA.k _ 32797 2, OMA.k _ 32797 3, OMA.k _ 32803 2, OMA.k _ 32803 3, OMA.k _ 32803 5,
    OMA.k _ 32801 7, OMA.k _ 32797 11, OMA.k _ 32783 19, OMA.k _ 32803 11, OMA.k _ 32801 13,
    OMA.k _ 32797 17, OMA.k _ 32771 31, OMA.k _ 32833 2, OMA.k _ 32833 3, OMA.k _ 32839 2,
    OMA.k _ 32839 3, OMA.k _ 32843 3, OMA.k _ 32789 31, OMA.k _ 32833 11, OMA.k _ 32843 7,
    OMA.k _ 32839 11, OMA.k _ 32801 31, OMA.k _ 32833 17, OMA.k _ 32843 13, OMA.k _ 32869 2,
    OMA.k _ 32869 3, OMA.k _ 32869 5, OMA.k _ 32843 19, OMA.k _ 32839 23, OMA.k _ 32801 43,
    OMA.k _ 32887 2, OMA.k _ 32887 3, OMA.k _ 32887 5, OMA.k _ 32693 103, OMA.k _ 32869 17,
    OMA.k _ 32843 31, OMA.k _ 32887 11, OMA.k _ 32789 61, OMA.k _ 32911 2, OMA.k _ 32911 3,
    OMA.k _ 32917 2, OMA.k _ 32917 3, OMA.k _ 32917 5, OMA.k _ 32843 43, OMA.k _ 32911 11,
    OMA.k _ 32909 13, OMA.k _ 32933 3, OMA.k _ 32783 79, OMA.k _ 32941 2, OMA.k _ 32941 3,
    OMA.k _ 32941 5, OMA.k _ 32939 7, OMA.k _ 32911 23, OMA.k _ 32933 13, OMA.k _ 32957 3,
    OMA.k _ 32939 13, OMA.k _ 32911 29, OMA.k _ 32957 7, OMA.k _ 32971 2, OMA.k _ 32971 3,
    OMA.k _ 32971 5, OMA.k _ 32969 7, OMA.k _ 32983 2, OMA.k _ 32983 3, OMA.k _ 32987 3,
    OMA.k _ 32969 13, OMA.k _ 32993 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C33001 : ∀ N : ℕ, 33001 ≤ N → N ≤ 33500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 32987 7, OMA.k _ 32999 3, OMA.k _ 32993 7, OMA.k _ 32917 47, OMA.k _ 32999 7,
    OMA.k _ 33013 2, OMA.k _ 33013 3, OMA.k _ 33013 5, OMA.k _ 32999 13, OMA.k _ 33023 3,
    OMA.k _ 32993 19, OMA.k _ 33029 3, OMA.k _ 33023 7, OMA.k _ 33037 2, OMA.k _ 33037 3,
    OMA.k _ 33037 5, OMA.k _ 33023 13, OMA.k _ 33049 2, OMA.k _ 33049 3, OMA.k _ 33053 3,
    OMA.k _ 33023 19, OMA.k _ 32983 41, OMA.k _ 33053 7, OMA.k _ 33049 11, OMA.k _ 32999 37,
    OMA.k _ 33073 2, OMA.k _ 33073 3, OMA.k _ 33073 5, OMA.k _ 33071 7, OMA.k _ 33083 3,
    OMA.k _ 33053 19, OMA.k _ 33091 2, OMA.k _ 33091 3, OMA.k _ 33091 5, OMA.k _ 33029 37,
    OMA.k _ 33073 17, OMA.k _ 33083 13, OMA.k _ 33107 3, OMA.k _ 33053 31, OMA.k _ 33113 3,
    OMA.k _ 33107 7, OMA.k _ 33119 3, OMA.k _ 33113 7, OMA.k _ 33073 29, OMA.k _ 33119 7,
    OMA.k _ 33091 23, OMA.k _ 33113 13, OMA.k _ 33049 47, OMA.k _ 33119 13, OMA.k _ 33091 29,
    OMA.k _ 33113 19, OMA.k _ 33151 2, OMA.k _ 33151 3, OMA.k _ 33151 5, OMA.k _ 33149 7,
    OMA.k _ 33161 3, OMA.k _ 33107 31, OMA.k _ 33151 11, OMA.k _ 33161 7, OMA.k _ 33073 53,
    OMA.k _ 33119 31, OMA.k _ 33181 2, OMA.k _ 33181 3, OMA.k _ 33181 5, OMA.k _ 33179 7,
    OMA.k _ 33191 3, OMA.k _ 33161 19, OMA.k _ 33199 2, OMA.k _ 33199 3, OMA.k _ 33203 3,
    OMA.k _ 33149 31, OMA.k _ 33211 2, OMA.k _ 33211 3, OMA.k _ 33211 5, OMA.k _ 33161 31,
    OMA.k _ 33223 2, OMA.k _ 33223 3, OMA.k _ 33223 5, OMA.k _ 33161 37, OMA.k _ 33181 29,
    OMA.k _ 33203 19, OMA.k _ 33223 11, OMA.k _ 33161 43, OMA.k _ 33247 2, OMA.k _ 33247 3,
    OMA.k _ 33247 5, OMA.k _ 33113 73, OMA.k _ 33181 41, OMA.k _ 33203 31, OMA.k _ 33247 11,
    OMA.k _ 33149 61, OMA.k _ 33181 47, OMA.k _ 33203 37, OMA.k _ 33247 17, OMA.k _ 33161 61,
    OMA.k _ 33181 53, OMA.k _ 33203 43, OMA.k _ 33289 2, OMA.k _ 33289 3, OMA.k _ 33289 5,
    OMA.k _ 33287 7, OMA.k _ 33301 2, OMA.k _ 33301 3, OMA.k _ 33301 5, OMA.k _ 33287 13,
    OMA.k _ 33311 3, OMA.k _ 33161 79, OMA.k _ 33317 3, OMA.k _ 33311 7, OMA.k _ 33247 41,
    OMA.k _ 33317 7, OMA.k _ 33331 2, OMA.k _ 33331 3, OMA.k _ 33331 5, OMA.k _ 33329 7,
    OMA.k _ 33343 2, OMA.k _ 33343 3, OMA.k _ 33349 2, OMA.k _ 33349 3, OMA.k _ 33353 3,
    OMA.k _ 33347 7, OMA.k _ 33359 3, OMA.k _ 33353 7, OMA.k _ 33349 11, OMA.k _ 33359 7,
    OMA.k _ 33343 17, OMA.k _ 33353 13, OMA.k _ 33377 3, OMA.k _ 33359 13, OMA.k _ 33343 23,
    OMA.k _ 33377 7, OMA.k _ 33391 2, OMA.k _ 33391 3, OMA.k _ 33391 5, OMA.k _ 33377 13,
    OMA.k _ 33403 2, OMA.k _ 33403 3, OMA.k _ 33409 2, OMA.k _ 33409 3, OMA.k _ 33413 3,
    OMA.k _ 33359 31, OMA.k _ 33403 11, OMA.k _ 33413 7, OMA.k _ 33427 2, OMA.k _ 33427 3,
    OMA.k _ 33427 5, OMA.k _ 33413 13, OMA.k _ 33409 17, OMA.k _ 33359 43, OMA.k _ 33427 11,
    OMA.k _ 33413 19, OMA.k _ 33409 23, OMA.k _ 33311 73, OMA.k _ 33457 2, OMA.k _ 33457 3,
    OMA.k _ 33461 3, OMA.k _ 33347 61, OMA.k _ 33469 2, OMA.k _ 33469 3, OMA.k _ 33469 5,
    OMA.k _ 33359 61, OMA.k _ 33479 3, OMA.k _ 33461 13, OMA.k _ 33487 2, OMA.k _ 33487 3,
    OMA.k _ 33493 2, OMA.k _ 33493 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C33501 : ∀ N : ℕ, 33501 ≤ N → N ≤ 34000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 33493 5, OMA.k _ 33479 13, OMA.k _ 33503 3, OMA.k _ 33377 67, OMA.k _ 33493 11,
    OMA.k _ 33503 7, OMA.k _ 33487 17, OMA.k _ 33461 31, OMA.k _ 33521 3, OMA.k _ 33503 13,
    OMA.k _ 33529 2, OMA.k _ 33529 3, OMA.k _ 33533 3, OMA.k _ 33503 19, OMA.k _ 33487 29,
    OMA.k _ 33533 7, OMA.k _ 33547 2, OMA.k _ 33547 3, OMA.k _ 33547 5, OMA.k _ 33533 13,
    OMA.k _ 33529 17, OMA.k _ 33503 31, OMA.k _ 33563 3, OMA.k _ 33533 19, OMA.k _ 33569 3,
    OMA.k _ 33563 7, OMA.k _ 33577 2, OMA.k _ 33577 3, OMA.k _ 33581 3, OMA.k _ 33563 13,
    OMA.k _ 33589 2, OMA.k _ 33589 3, OMA.k _ 33589 5, OMA.k _ 33587 7, OMA.k _ 33601 2,
    OMA.k _ 33601 3, OMA.k _ 33601 5, OMA.k _ 33599 7, OMA.k _ 33613 2, OMA.k _ 33613 3,
    OMA.k _ 33619 2, OMA.k _ 33619 3, OMA.k _ 33623 3, OMA.k _ 33617 7, OMA.k _ 33629 3,
    OMA.k _ 33623 7, OMA.k _ 33637 2, OMA.k _ 33637 3, OMA.k _ 33641 3, OMA.k _ 33623 13,
    OMA.k _ 33647 3, OMA.k _ 33641 7, OMA.k _ 33637 11, OMA.k _ 33647 7, OMA.k _ 33619 23,
    OMA.k _ 33641 13, OMA.k _ 33637 17, OMA.k _ 33647 13, OMA.k _ 33619 29, OMA.k _ 33641 19,
    OMA.k _ 33679 2, OMA.k _ 33679 3, OMA.k _ 33679 5, OMA.k _ 33629 31, OMA.k _ 33637 29,
    OMA.k _ 33623 37, OMA.k _ 33679 11, OMA.k _ 33641 31, OMA.k _ 33703 2, OMA.k _ 33703 3,
    OMA.k _ 33703 5, OMA.k _ 33641 37, OMA.k _ 33713 3, OMA.k _ 33647 37, OMA.k _ 33721 2,
    OMA.k _ 33721 3, OMA.k _ 33721 5, OMA.k _ 33647 43, OMA.k _ 33703 17, OMA.k _ 33713 13,
    OMA.k _ 33739 2, OMA.k _ 33739 3, OMA.k _ 33739 5, OMA.k _ 33713 19, OMA.k _ 33751 2,
    OMA.k _ 33751 3, OMA.k _ 33757 2, OMA.k _ 33757 3, OMA.k _ 33757 5, OMA.k _ 33647 61,
    OMA.k _ 33769 2, OMA.k _ 33769 3, OMA.k _ 33773 3, OMA.k _ 33767 7, OMA.k _ 33751 17,
    OMA.k _ 33773 7, OMA.k _ 33769 11, OMA.k _ 33767 13, OMA.k _ 33791 3, OMA.k _ 33773 13,
    OMA.k _ 33797 3, OMA.k _ 33791 7, OMA.k _ 33751 29, OMA.k _ 33797 7, OMA.k _ 33811 2,
    OMA.k _ 33811 3, OMA.k _ 33811 5, OMA.k _ 33809 7, OMA.k _ 33769 29, OMA.k _ 33791 19,
    OMA.k _ 33829 2, OMA.k _ 33829 3, OMA.k _ 33829 5, OMA.k _ 33827 7, OMA.k _ 33811 17,
    OMA.k _ 33809 19, OMA.k _ 33829 11, OMA.k _ 33827 13, OMA.k _ 33851 3, OMA.k _ 33797 31,
    OMA.k _ 33857 3, OMA.k _ 33851 7, OMA.k _ 33863 3, OMA.k _ 33857 7, OMA.k _ 33871 2,
    OMA.k _ 33871 3, OMA.k _ 33871 5, OMA.k _ 33857 13, OMA.k _ 33829 29, OMA.k _ 33863 13,
    OMA.k _ 33889 2, OMA.k _ 33889 3, OMA.k _ 33893 3, OMA.k _ 33863 19, OMA.k _ 33871 17,
    OMA.k _ 33893 7, OMA.k _ 33889 11, OMA.k _ 33851 31, OMA.k _ 33911 3, OMA.k _ 33893 13,
    OMA.k _ 33889 17, OMA.k _ 33911 7, OMA.k _ 33923 3, OMA.k _ 33893 19, OMA.k _ 33931 2,
    OMA.k _ 33931 3, OMA.k _ 33937 2, OMA.k _ 33937 3, OMA.k _ 33941 3, OMA.k _ 33923 13,
    OMA.k _ 33931 11, OMA.k _ 33941 7, OMA.k _ 33937 11, OMA.k _ 33923 19, OMA.k _ 33961 2,
    OMA.k _ 33961 3, OMA.k _ 33967 2, OMA.k _ 33967 3, OMA.k _ 33967 5, OMA.k _ 33941 19,
    OMA.k _ 33961 11, OMA.k _ 33923 31, OMA.k _ 33967 11, OMA.k _ 33857 67, OMA.k _ 33961 17,
    OMA.k _ 33923 37]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C34001 : ∀ N : ℕ, 34001 ≤ N → N ≤ 34500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 33997 2, OMA.k _ 33997 3, OMA.k _ 33997 5, OMA.k _ 33923 43, OMA.k _ 33967 23,
    OMA.k _ 33941 37, OMA.k _ 33997 11, OMA.k _ 33863 79, OMA.k _ 34019 3, OMA.k _ 33941 43,
    OMA.k _ 33997 17, OMA.k _ 34019 7, OMA.k _ 34033 2, OMA.k _ 34033 3, OMA.k _ 34039 2,
    OMA.k _ 34039 3, OMA.k _ 34039 5, OMA.k _ 33893 79, OMA.k _ 34033 11, OMA.k _ 34031 13,
    OMA.k _ 34057 2, OMA.k _ 34057 3, OMA.k _ 34061 3, OMA.k _ 34031 19, OMA.k _ 34039 17,
    OMA.k _ 34061 7, OMA.k _ 34057 11, OMA.k _ 34019 31, OMA.k _ 34039 23, OMA.k _ 34061 13,
    OMA.k _ 34057 17, OMA.k _ 34031 31, OMA.k _ 34039 29, OMA.k _ 34061 19, OMA.k _ 34057 23,
    OMA.k _ 34031 37, OMA.k _ 33967 71, OMA.k _ 33893 109, OMA.k _ 34057 29, OMA.k _ 34031 43,
    OMA.k _ 34039 41, OMA.k _ 34061 31, OMA.k _ 34123 2, OMA.k _ 34123 3, OMA.k _ 34129 2,
    OMA.k _ 34129 3, OMA.k _ 34129 5, OMA.k _ 34127 7, OMA.k _ 34141 2, OMA.k _ 34141 3,
    OMA.k _ 34147 2, OMA.k _ 34147 3, OMA.k _ 34147 5, OMA.k _ 33941 109, OMA.k _ 34159 2,
    OMA.k _ 34159 3, OMA.k _ 34159 5, OMA.k _ 34157 7, OMA.k _ 34171 2, OMA.k _ 34171 3,
    OMA.k _ 34171 5, OMA.k _ 34157 13, OMA.k _ 34183 2, OMA.k _ 34183 3, OMA.k _ 34183 5,
    OMA.k _ 34157 19, OMA.k _ 34141 29, OMA.k _ 34127 37, OMA.k _ 34183 11, OMA.k _ 34061 73,
    OMA.k _ 34129 41, OMA.k _ 34127 43, OMA.k _ 34213 2, OMA.k _ 34213 3, OMA.k _ 34217 3,
    OMA.k _ 34211 7, OMA.k _ 34183 23, OMA.k _ 34217 7, OMA.k _ 34231 2, OMA.k _ 34231 3,
    OMA.k _ 34231 5, OMA.k _ 34217 13, OMA.k _ 34213 17, OMA.k _ 34211 19, OMA.k _ 34231 11,
    OMA.k _ 34217 19, OMA.k _ 34253 3, OMA.k _ 34127 67, OMA.k _ 34261 2, OMA.k _ 34261 3,
    OMA.k _ 34267 2, OMA.k _ 34267 3, OMA.k _ 34273 2, OMA.k _ 34273 3, OMA.k _ 34273 5,
    OMA.k _ 34259 13, OMA.k _ 34283 3, OMA.k _ 34253 19, OMA.k _ 34273 11, OMA.k _ 34283 7,
    OMA.k _ 34297 2, OMA.k _ 34297 3, OMA.k _ 34303 2, OMA.k _ 34303 3, OMA.k _ 34303 5,
    OMA.k _ 34301 7, OMA.k _ 34313 3, OMA.k _ 34283 19, OMA.k _ 34319 3, OMA.k _ 34313 7,
    OMA.k _ 34327 2, OMA.k _ 34327 3, OMA.k _ 34327 5, OMA.k _ 34313 13, OMA.k _ 34337 3,
    OMA.k _ 34319 13, OMA.k _ 34327 11, OMA.k _ 34337 7, OMA.k _ 34351 2, OMA.k _ 34351 3,
    OMA.k _ 34351 5, OMA.k _ 34337 13, OMA.k _ 34361 3, OMA.k _ 34283 43, OMA.k _ 34369 2,
    OMA.k _ 34369 3, OMA.k _ 34369 5, OMA.k _ 34367 7, OMA.k _ 34381 2, OMA.k _ 34381 3,
    OMA.k _ 34381 5, OMA.k _ 34367 13, OMA.k _ 34351 23, OMA.k _ 34361 19, OMA.k _ 34381 11,
    OMA.k _ 34367 19, OMA.k _ 34403 3, OMA.k _ 34337 37, OMA.k _ 34381 17, OMA.k _ 34403 7,
    OMA.k _ 34327 47, OMA.k _ 34361 31, OMA.k _ 34421 3, OMA.k _ 34403 13, OMA.k _ 34429 2,
    OMA.k _ 34429 3, OMA.k _ 34429 5, OMA.k _ 34403 19, OMA.k _ 34439 3, OMA.k _ 34421 13,
    OMA.k _ 34429 11, OMA.k _ 34439 7, OMA.k _ 34351 53, OMA.k _ 34421 19, OMA.k _ 34457 3,
    OMA.k _ 34439 13, OMA.k _ 34351 59, OMA.k _ 34457 7, OMA.k _ 34471 2, OMA.k _ 34471 3,
    OMA.k _ 34471 5, OMA.k _ 34469 7, OMA.k _ 34483 2, OMA.k _ 34483 3, OMA.k _ 34487 3,
    OMA.k _ 34469 13, OMA.k _ 34381 59]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C34501 : ∀ N : ℕ, 34501 ≤ N → N ≤ 35000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 34487 7, OMA.k _ 34501 2, OMA.k _ 34501 3, OMA.k _ 34501 5, OMA.k _ 34499 7,
    OMA.k _ 34513 2, OMA.k _ 34513 3, OMA.k _ 34519 2, OMA.k _ 34519 3, OMA.k _ 34519 5,
    OMA.k _ 34469 31, OMA.k _ 34513 11, OMA.k _ 34511 13, OMA.k _ 34537 2, OMA.k _ 34537 3,
    OMA.k _ 34543 2, OMA.k _ 34543 3, OMA.k _ 34549 2, OMA.k _ 34549 3, OMA.k _ 34549 5,
    OMA.k _ 34499 31, OMA.k _ 34543 11, OMA.k _ 34421 73, OMA.k _ 34549 11, OMA.k _ 34511 31,
    OMA.k _ 34543 17, OMA.k _ 34457 61, OMA.k _ 34549 17, OMA.k _ 34511 37, OMA.k _ 34583 3,
    OMA.k _ 34469 61, OMA.k _ 34591 2, OMA.k _ 34591 3, OMA.k _ 34591 5, OMA.k _ 34589 7,
    OMA.k _ 34603 2, OMA.k _ 34603 3, OMA.k _ 34607 3, OMA.k _ 34589 13, OMA.k _ 34613 3,
    OMA.k _ 34607 7, OMA.k _ 34603 11, OMA.k _ 34613 7, OMA.k _ 34549 41, OMA.k _ 34607 13,
    OMA.k _ 34631 3, OMA.k _ 34613 13, OMA.k _ 34549 47, OMA.k _ 34631 7, OMA.k _ 34603 23,
    OMA.k _ 34613 19, OMA.k _ 34651 2, OMA.k _ 34651 3, OMA.k _ 34651 5, OMA.k _ 34649 7,
    OMA.k _ 34549 59, OMA.k _ 34631 19, OMA.k _ 34667 3, OMA.k _ 34649 13, OMA.k _ 34673 3,
    OMA.k _ 34667 7, OMA.k _ 34679 3, OMA.k _ 34673 7, OMA.k _ 34687 2, OMA.k _ 34687 3,
    OMA.k _ 34693 2, OMA.k _ 34693 3, OMA.k _ 34693 5, OMA.k _ 34679 13, OMA.k _ 34703 3,
    OMA.k _ 34673 19, OMA.k _ 34693 11, OMA.k _ 34703 7, OMA.k _ 34687 17, OMA.k _ 34649 37,
    OMA.k _ 34721 3, OMA.k _ 34703 13, OMA.k _ 34729 2, OMA.k _ 34729 3, OMA.k _ 34729 5,
    OMA.k _ 34703 19, OMA.k _ 34739 3, OMA.k _ 34721 13, OMA.k _ 34747 2, OMA.k _ 34747 3,
    OMA.k _ 34747 5, OMA.k _ 34721 19, OMA.k _ 34759 2, OMA.k _ 34759 3, OMA.k _ 34763 3,
    OMA.k _ 34757 7, OMA.k _ 34729 23, OMA.k _ 34763 7, OMA.k _ 34759 11, OMA.k _ 34757 13,
    OMA.k _ 34781 3, OMA.k _ 34763 13, OMA.k _ 34759 17, OMA.k _ 34781 7, OMA.k _ 34693 53,
    OMA.k _ 34763 19, OMA.k _ 34759 23, OMA.k _ 34781 13, OMA.k _ 34807 2, OMA.k _ 34807 3,
    OMA.k _ 34807 5, OMA.k _ 34781 19, OMA.k _ 34819 2, OMA.k _ 34819 3, OMA.k _ 34819 5,
    OMA.k _ 34757 37, OMA.k _ 34729 53, OMA.k _ 34763 37, OMA.k _ 34819 11, OMA.k _ 34781 31,
    OMA.k _ 34843 2, OMA.k _ 34843 3, OMA.k _ 34849 2, OMA.k _ 34849 3, OMA.k _ 34849 5,
    OMA.k _ 34847 7, OMA.k _ 34843 11, OMA.k _ 34841 13, OMA.k _ 34849 11, OMA.k _ 34847 13,
    OMA.k _ 34871 3, OMA.k _ 34841 19, OMA.k _ 34877 3, OMA.k _ 34871 7, OMA.k _ 34883 3,
    OMA.k _ 34877 7, OMA.k _ 34849 23, OMA.k _ 34883 7, OMA.k _ 34897 2, OMA.k _ 34897 3,
    OMA.k _ 34897 5, OMA.k _ 34883 13, OMA.k _ 34819 47, OMA.k _ 34877 19, OMA.k _ 34913 3,
    OMA.k _ 34883 19, OMA.k _ 34919 3, OMA.k _ 34913 7, OMA.k _ 34897 17, OMA.k _ 34919 7,
    OMA.k _ 34843 47, OMA.k _ 34913 13, OMA.k _ 34939 2, OMA.k _ 34939 3, OMA.k _ 34939 5,
    OMA.k _ 34913 19, OMA.k _ 34949 3, OMA.k _ 34919 19, OMA.k _ 34939 11, OMA.k _ 34949 7,
    OMA.k _ 34963 2, OMA.k _ 34963 3, OMA.k _ 34963 5, OMA.k _ 34961 7, OMA.k _ 34897 41,
    OMA.k _ 34919 31, OMA.k _ 34981 2, OMA.k _ 34981 3, OMA.k _ 34981 5, OMA.k _ 34919 37,
    OMA.k _ 34963 17, OMA.k _ 34961 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C35001 : ∀ N : ℕ, 35001 ≤ N → N ≤ 35500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 34981 11, OMA.k _ 34919 43, OMA.k _ 34963 23, OMA.k _ 34949 31, OMA.k _ 34981 17,
    OMA.k _ 34883 67, OMA.k _ 34963 29, OMA.k _ 34961 31, OMA.k _ 35023 2, OMA.k _ 35023 3,
    OMA.k _ 35027 3, OMA.k _ 34961 37, OMA.k _ 34981 29, OMA.k _ 35027 7, OMA.k _ 35023 11,
    OMA.k _ 34961 43, OMA.k _ 34849 101, OMA.k _ 35027 13, OMA.k _ 35053 2, OMA.k _ 35053 3,
    OMA.k _ 35059 2, OMA.k _ 35059 3, OMA.k _ 35059 5, OMA.k _ 34949 61, OMA.k _ 35069 3,
    OMA.k _ 35051 13, OMA.k _ 35059 11, OMA.k _ 35069 7, OMA.k _ 35083 2, OMA.k _ 35083 3,
    OMA.k _ 35089 2, OMA.k _ 35089 3, OMA.k _ 35089 5, OMA.k _ 35027 37, OMA.k _ 35099 3,
    OMA.k _ 35081 13, OMA.k _ 35107 2, OMA.k _ 35107 3, OMA.k _ 35111 3, OMA.k _ 35081 19,
    OMA.k _ 35117 3, OMA.k _ 35111 7, OMA.k _ 35107 11, OMA.k _ 35117 7, OMA.k _ 35129 3,
    OMA.k _ 35111 13, OMA.k _ 35107 17, OMA.k _ 35129 7, OMA.k _ 35141 3, OMA.k _ 35111 19,
    OMA.k _ 35149 2, OMA.k _ 35149 3, OMA.k _ 35153 3, OMA.k _ 35099 31, OMA.k _ 35159 3,
    OMA.k _ 35153 7, OMA.k _ 35149 11, OMA.k _ 35159 7, OMA.k _ 35171 3, OMA.k _ 35153 13,
    OMA.k _ 35149 17, OMA.k _ 35171 7, OMA.k _ 35107 41, OMA.k _ 35153 19, OMA.k _ 35149 23,
    OMA.k _ 35171 13, OMA.k _ 35107 47, OMA.k _ 35141 31, OMA.k _ 35201 3, OMA.k _ 35171 19,
    OMA.k _ 35107 53, OMA.k _ 35201 7, OMA.k _ 35053 83, OMA.k _ 35159 31, OMA.k _ 35221 2,
    OMA.k _ 35221 3, OMA.k _ 35227 2, OMA.k _ 35227 3, OMA.k _ 35227 5, OMA.k _ 35201 19,
    OMA.k _ 35221 11, OMA.k _ 35171 37, OMA.k _ 35227 11, OMA.k _ 35129 61, OMA.k _ 35251 2,
    OMA.k _ 35251 3, OMA.k _ 35257 2, OMA.k _ 35257 3, OMA.k _ 35257 5, OMA.k _ 35111 79,
    OMA.k _ 35267 3, OMA.k _ 35201 37, OMA.k _ 35257 11, OMA.k _ 35267 7, OMA.k _ 35281 2,
    OMA.k _ 35281 3, OMA.k _ 35281 5, OMA.k _ 35279 7, OMA.k _ 35291 3, OMA.k _ 35153 73,
    OMA.k _ 35281 11, OMA.k _ 35291 7, OMA.k _ 35251 29, OMA.k _ 35153 79, OMA.k _ 35311 2,
    OMA.k _ 35311 3, OMA.k _ 35317 2, OMA.k _ 35317 3, OMA.k _ 35323 2, OMA.k _ 35323 3,
    OMA.k _ 35327 3, OMA.k _ 35201 67, OMA.k _ 35317 11, OMA.k _ 35327 7, OMA.k _ 35339 3,
    OMA.k _ 35201 73, OMA.k _ 35317 17, OMA.k _ 35339 7, OMA.k _ 35353 2, OMA.k _ 35353 3,
    OMA.k _ 35353 5, OMA.k _ 35339 13, OMA.k _ 35363 3, OMA.k _ 35153 109, OMA.k _ 35353 11,
    OMA.k _ 35363 7, OMA.k _ 35323 29, OMA.k _ 35129 127, OMA.k _ 35381 3, OMA.k _ 35363 13,
    OMA.k _ 35311 41, OMA.k _ 35381 7, OMA.k _ 35393 3, OMA.k _ 35363 19, OMA.k _ 35401 2,
    OMA.k _ 35401 3, OMA.k _ 35407 2, OMA.k _ 35407 3, OMA.k _ 35407 5, OMA.k _ 35393 13,
    OMA.k _ 35419 2, OMA.k _ 35419 3, OMA.k _ 35423 3, OMA.k _ 35393 19, OMA.k _ 35401 17,
    OMA.k _ 35423 7, OMA.k _ 35437 2, OMA.k _ 35437 3, OMA.k _ 35437 5, OMA.k _ 35423 13,
    OMA.k _ 35449 2, OMA.k _ 35449 3, OMA.k _ 35449 5, OMA.k _ 35447 7, OMA.k _ 35461 2,
    OMA.k _ 35461 3, OMA.k _ 35461 5, OMA.k _ 35447 13, OMA.k _ 35419 29, OMA.k _ 35393 43,
    OMA.k _ 35461 11, OMA.k _ 35447 19, OMA.k _ 35407 41, OMA.k _ 35129 181, OMA.k _ 35491 2,
    OMA.k _ 35491 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C35501 : ∀ N : ℕ, 35501 ≤ N → N ≤ 36000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 35491 5, OMA.k _ 35381 61, OMA.k _ 35461 23, OMA.k _ 35447 31, OMA.k _ 35509 2,
    OMA.k _ 35509 3, OMA.k _ 35509 5, OMA.k _ 35507 7, OMA.k _ 35521 2, OMA.k _ 35521 3,
    OMA.k _ 35527 2, OMA.k _ 35527 3, OMA.k _ 35533 2, OMA.k _ 35533 3, OMA.k _ 35537 3,
    OMA.k _ 35531 7, OMA.k _ 35543 3, OMA.k _ 35537 7, OMA.k _ 35533 11, OMA.k _ 35543 7,
    OMA.k _ 35527 17, OMA.k _ 35537 13, OMA.k _ 35533 17, OMA.k _ 35543 13, OMA.k _ 35569 2,
    OMA.k _ 35569 3, OMA.k _ 35573 3, OMA.k _ 35543 19, OMA.k _ 35527 29, OMA.k _ 35573 7,
    OMA.k _ 35569 11, OMA.k _ 35531 31, OMA.k _ 35593 2, OMA.k _ 35593 3, OMA.k _ 35597 3,
    OMA.k _ 35591 7, OMA.k _ 35603 3, OMA.k _ 35597 7, OMA.k _ 35593 11, OMA.k _ 35603 7,
    OMA.k _ 35617 2, OMA.k _ 35617 3, OMA.k _ 35617 5, OMA.k _ 35603 13, OMA.k _ 35527 53,
    OMA.k _ 35597 19, OMA.k _ 35617 11, OMA.k _ 35603 19, OMA.k _ 35527 59, OMA.k _ 35573 37,
    OMA.k _ 35617 17, OMA.k _ 35591 31, OMA.k _ 35491 83, OMA.k _ 35597 31, OMA.k _ 35617 23,
    OMA.k _ 35603 31, OMA.k _ 35527 71, OMA.k _ 35597 37, OMA.k _ 35671 2, OMA.k _ 35671 3,
    OMA.k _ 35677 2, OMA.k _ 35677 3, OMA.k _ 35677 5, OMA.k _ 35603 43, OMA.k _ 35671 11,
    OMA.k _ 35573 61, OMA.k _ 35677 11, OMA.k _ 35543 79, OMA.k _ 35671 17, OMA.k _ 35573 67,
    OMA.k _ 35677 17, OMA.k _ 35591 61, OMA.k _ 35671 23, OMA.k _ 35597 61, OMA.k _ 35677 23,
    OMA.k _ 35603 61, OMA.k _ 35671 29, OMA.k _ 35597 67, OMA.k _ 35731 2, OMA.k _ 35731 3,
    OMA.k _ 35731 5, OMA.k _ 35729 7, OMA.k _ 35569 89, OMA.k _ 35603 73, OMA.k _ 35747 3,
    OMA.k _ 35729 13, OMA.k _ 35753 3, OMA.k _ 35747 7, OMA.k _ 35759 3, OMA.k _ 35753 7,
    OMA.k _ 35677 47, OMA.k _ 35759 7, OMA.k _ 35771 3, OMA.k _ 35753 13, OMA.k _ 35677 53,
    OMA.k _ 35771 7, OMA.k _ 35731 29, OMA.k _ 35753 19, OMA.k _ 35677 59, OMA.k _ 35771 13,
    OMA.k _ 35797 2, OMA.k _ 35797 3, OMA.k _ 35803 2, OMA.k _ 35803 3, OMA.k _ 35809 2,
    OMA.k _ 35809 3, OMA.k _ 35809 5, OMA.k _ 35759 31, OMA.k _ 35803 11, OMA.k _ 35801 13,
    OMA.k _ 35809 11, OMA.k _ 35771 31, OMA.k _ 35831 3, OMA.k _ 35801 19, OMA.k _ 35839 2,
    OMA.k _ 35839 3, OMA.k _ 35839 5, OMA.k _ 35837 7, OMA.k _ 35851 2, OMA.k _ 35851 3,
    OMA.k _ 35851 5, OMA.k _ 35837 13, OMA.k _ 35863 2, OMA.k _ 35863 3, OMA.k _ 35869 2,
    OMA.k _ 35869 3, OMA.k _ 35869 5, OMA.k _ 35759 61, OMA.k _ 35879 3, OMA.k _ 35801 43,
    OMA.k _ 35869 11, OMA.k _ 35879 7, OMA.k _ 35863 17, OMA.k _ 35837 31, OMA.k _ 35899 2,
    OMA.k _ 35899 3, OMA.k _ 35899 5, OMA.k _ 35897 7, OMA.k _ 35911 2, OMA.k _ 35911 3,
    OMA.k _ 35911 5, OMA.k _ 35897 13, OMA.k _ 35923 2, OMA.k _ 35923 3, OMA.k _ 35923 5,
    OMA.k _ 35897 19, OMA.k _ 35933 3, OMA.k _ 35879 31, OMA.k _ 35923 11, OMA.k _ 35933 7,
    OMA.k _ 35869 41, OMA.k _ 35879 37, OMA.k _ 35951 3, OMA.k _ 35933 13, OMA.k _ 35869 47,
    OMA.k _ 35951 7, OMA.k _ 35963 3, OMA.k _ 35933 19, OMA.k _ 35969 3, OMA.k _ 35963 7,
    OMA.k _ 35977 2, OMA.k _ 35977 3, OMA.k _ 35983 2, OMA.k _ 35983 3, OMA.k _ 35983 5,
    OMA.k _ 35969 13, OMA.k _ 35993 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C36001 : ∀ N : ℕ, 36001 ≤ N → N ≤ 36500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 35963 19, OMA.k _ 35999 3, OMA.k _ 35993 7, OMA.k _ 36007 2, OMA.k _ 36007 3,
    OMA.k _ 36013 2, OMA.k _ 36013 3, OMA.k _ 36017 3, OMA.k _ 36011 7, OMA.k _ 36007 11,
    OMA.k _ 36017 7, OMA.k _ 36013 11, OMA.k _ 36011 13, OMA.k _ 36037 2, OMA.k _ 36037 3,
    OMA.k _ 36037 5, OMA.k _ 36011 19, OMA.k _ 36007 23, OMA.k _ 36017 19, OMA.k _ 36037 11,
    OMA.k _ 35999 31, OMA.k _ 36061 2, OMA.k _ 36061 3, OMA.k _ 36067 2, OMA.k _ 36067 3,
    OMA.k _ 36073 2, OMA.k _ 36073 3, OMA.k _ 36073 5, OMA.k _ 36011 37, OMA.k _ 36083 3,
    OMA.k _ 36017 37, OMA.k _ 36073 11, OMA.k _ 36083 7, OMA.k _ 36097 2, OMA.k _ 36097 3,
    OMA.k _ 36097 5, OMA.k _ 36083 13, OMA.k _ 36109 2, OMA.k _ 36109 3, OMA.k _ 36109 5,
    OMA.k _ 36107 7, OMA.k _ 36067 29, OMA.k _ 35993 67, OMA.k _ 36109 11, OMA.k _ 36107 13,
    OMA.k _ 36131 3, OMA.k _ 36017 61, OMA.k _ 36137 3, OMA.k _ 36131 7, OMA.k _ 36067 41,
    OMA.k _ 36137 7, OMA.k _ 36151 2, OMA.k _ 36151 3, OMA.k _ 36151 5, OMA.k _ 36137 13,
    OMA.k _ 36161 3, OMA.k _ 36131 19, OMA.k _ 36151 11, OMA.k _ 36161 7, OMA.k _ 36097 41,
    OMA.k _ 36107 37, OMA.k _ 36151 17, OMA.k _ 36161 13, OMA.k _ 36187 2, OMA.k _ 36187 3,
    OMA.k _ 36191 3, OMA.k _ 36161 19, OMA.k _ 36109 47, OMA.k _ 36191 7, OMA.k _ 36187 11,
    OMA.k _ 36137 37, OMA.k _ 36209 3, OMA.k _ 36191 13, OMA.k _ 36217 2, OMA.k _ 36217 3,
    OMA.k _ 36217 5, OMA.k _ 36191 19, OMA.k _ 36229 2, OMA.k _ 36229 3, OMA.k _ 36229 5,
    OMA.k _ 36107 67, OMA.k _ 36241 2, OMA.k _ 36241 3, OMA.k _ 36241 5, OMA.k _ 36191 31,
    OMA.k _ 36251 3, OMA.k _ 36137 61, OMA.k _ 36241 11, OMA.k _ 36251 7, OMA.k _ 36263 3,
    OMA.k _ 36209 31, OMA.k _ 36269 3, OMA.k _ 36263 7, OMA.k _ 36277 2, OMA.k _ 36277 3,
    OMA.k _ 36277 5, OMA.k _ 36263 13, OMA.k _ 36187 53, OMA.k _ 36269 13, OMA.k _ 36293 3,
    OMA.k _ 36263 19, OMA.k _ 36299 3, OMA.k _ 36293 7, OMA.k _ 36307 2, OMA.k _ 36307 3,
    OMA.k _ 36313 2, OMA.k _ 36313 3, OMA.k _ 36319 2, OMA.k _ 36319 3, OMA.k _ 36319 5,
    OMA.k _ 36293 19, OMA.k _ 36313 11, OMA.k _ 36299 19, OMA.k _ 36319 11, OMA.k _ 36269 37,
    OMA.k _ 36343 2, OMA.k _ 36343 3, OMA.k _ 36343 5, OMA.k _ 36341 7, OMA.k _ 36353 3,
    OMA.k _ 36299 31, OMA.k _ 36343 11, OMA.k _ 36353 7, OMA.k _ 36313 29, OMA.k _ 36299 37,
    OMA.k _ 36373 2, OMA.k _ 36373 3, OMA.k _ 36373 5, OMA.k _ 36299 43, OMA.k _ 36383 3,
    OMA.k _ 36353 19, OMA.k _ 36389 3, OMA.k _ 36383 7, OMA.k _ 36343 29, OMA.k _ 36389 7,
    OMA.k _ 36373 17, OMA.k _ 36383 13, OMA.k _ 36319 47, OMA.k _ 36389 13, OMA.k _ 36373 23,
    OMA.k _ 36383 19, OMA.k _ 36343 41, OMA.k _ 36389 19, OMA.k _ 36373 29, OMA.k _ 36299 67,
    OMA.k _ 36433 2, OMA.k _ 36433 3, OMA.k _ 36433 5, OMA.k _ 36383 31, OMA.k _ 36343 53,
    OMA.k _ 36389 31, OMA.k _ 36451 2, OMA.k _ 36451 3, OMA.k _ 36457 2, OMA.k _ 36457 3,
    OMA.k _ 36457 5, OMA.k _ 36383 43, OMA.k _ 36469 2, OMA.k _ 36469 3, OMA.k _ 36473 3,
    OMA.k _ 36467 7, OMA.k _ 36479 3, OMA.k _ 36473 7, OMA.k _ 36469 11, OMA.k _ 36479 7,
    OMA.k _ 36493 2, OMA.k _ 36493 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C36501 : ∀ N : ℕ, 36501 ≤ N → N ≤ 37000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 36497 3, OMA.k _ 36479 13, OMA.k _ 36451 29, OMA.k _ 36497 7, OMA.k _ 36493 11,
    OMA.k _ 36479 19, OMA.k _ 36343 89, OMA.k _ 36497 13, OMA.k _ 36523 2, OMA.k _ 36523 3,
    OMA.k _ 36529 2, OMA.k _ 36529 3, OMA.k _ 36529 5, OMA.k _ 36527 7, OMA.k _ 36541 2,
    OMA.k _ 36541 3, OMA.k _ 36541 5, OMA.k _ 36527 13, OMA.k _ 36551 3, OMA.k _ 36497 31,
    OMA.k _ 36559 2, OMA.k _ 36559 3, OMA.k _ 36563 3, OMA.k _ 36497 37, OMA.k _ 36571 2,
    OMA.k _ 36571 3, OMA.k _ 36571 5, OMA.k _ 36497 43, OMA.k _ 36583 2, OMA.k _ 36583 3,
    OMA.k _ 36587 3, OMA.k _ 36473 61, OMA.k _ 36541 29, OMA.k _ 36587 7, OMA.k _ 36599 3,
    OMA.k _ 36473 67, OMA.k _ 36607 2, OMA.k _ 36607 3, OMA.k _ 36607 5, OMA.k _ 36497 61,
    OMA.k _ 36541 41, OMA.k _ 36599 13, OMA.k _ 36607 11, OMA.k _ 36497 67, OMA.k _ 36629 3,
    OMA.k _ 36599 19, OMA.k _ 36637 2, OMA.k _ 36637 3, OMA.k _ 36643 2, OMA.k _ 36643 3,
    OMA.k _ 36643 5, OMA.k _ 36629 13, OMA.k _ 36653 3, OMA.k _ 36599 31, OMA.k _ 36643 11,
    OMA.k _ 36653 7, OMA.k _ 36637 17, OMA.k _ 36599 37, OMA.k _ 36671 3, OMA.k _ 36653 13,
    OMA.k _ 36677 3, OMA.k _ 36671 7, OMA.k _ 36683 3, OMA.k _ 36677 7, OMA.k _ 36691 2,
    OMA.k _ 36691 3, OMA.k _ 36697 2, OMA.k _ 36697 3, OMA.k _ 36697 5, OMA.k _ 36683 13,
    OMA.k _ 36709 2, OMA.k _ 36709 3, OMA.k _ 36713 3, OMA.k _ 36683 19, OMA.k _ 36721 2,
    OMA.k _ 36721 3, OMA.k _ 36721 5, OMA.k _ 36671 31, OMA.k _ 36691 23, OMA.k _ 36713 13,
    OMA.k _ 36739 2, OMA.k _ 36739 3, OMA.k _ 36739 5, OMA.k _ 36713 19, OMA.k _ 36749 3,
    OMA.k _ 36683 37, OMA.k _ 36739 11, OMA.k _ 36749 7, OMA.k _ 36761 3, OMA.k _ 36683 43,
    OMA.k _ 36767 3, OMA.k _ 36761 7, OMA.k _ 36721 29, OMA.k _ 36767 7, OMA.k _ 36781 2,
    OMA.k _ 36781 3, OMA.k _ 36787 2, OMA.k _ 36787 3, OMA.k _ 36793 2, OMA.k _ 36793 3,
    OMA.k _ 36793 5, OMA.k _ 36791 7, OMA.k _ 36787 11, OMA.k _ 36749 31, OMA.k _ 36809 3,
    OMA.k _ 36791 13, OMA.k _ 36787 17, OMA.k _ 36809 7, OMA.k _ 36821 3, OMA.k _ 36791 19,
    OMA.k _ 36787 23, OMA.k _ 36821 7, OMA.k _ 36833 3, OMA.k _ 36779 31, OMA.k _ 36787 29,
    OMA.k _ 36833 7, OMA.k _ 36847 2, OMA.k _ 36847 3, OMA.k _ 36847 5, OMA.k _ 36833 13,
    OMA.k _ 36857 3, OMA.k _ 36791 37, OMA.k _ 36847 11, OMA.k _ 36857 7, OMA.k _ 36871 2,
    OMA.k _ 36871 3, OMA.k _ 36877 2, OMA.k _ 36877 3, OMA.k _ 36877 5, OMA.k _ 36767 61,
    OMA.k _ 36887 3, OMA.k _ 36857 19, OMA.k _ 36877 11, OMA.k _ 36887 7, OMA.k _ 36901 2,
    OMA.k _ 36901 3, OMA.k _ 36901 5, OMA.k _ 36899 7, OMA.k _ 36913 2, OMA.k _ 36913 3,
    OMA.k _ 36919 2, OMA.k _ 36919 3, OMA.k _ 36923 3, OMA.k _ 36857 37, OMA.k _ 36931 2,
    OMA.k _ 36931 3, OMA.k _ 36931 5, OMA.k _ 36929 7, OMA.k _ 36943 2, OMA.k _ 36943 3,
    OMA.k _ 36947 3, OMA.k _ 36929 13, OMA.k _ 36913 23, OMA.k _ 36947 7, OMA.k _ 36943 11,
    OMA.k _ 36929 19, OMA.k _ 36913 29, OMA.k _ 36947 13, OMA.k _ 36973 2, OMA.k _ 36973 3,
    OMA.k _ 36979 2, OMA.k _ 36979 3, OMA.k _ 36979 5, OMA.k _ 36929 31, OMA.k _ 36973 11,
    OMA.k _ 36923 37]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C37001 : ∀ N : ℕ, 37001 ≤ N → N ≤ 37500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 36997 2, OMA.k _ 36997 3, OMA.k _ 37003 2, OMA.k _ 37003 3, OMA.k _ 37003 5,
    OMA.k _ 36929 43, OMA.k _ 37013 3, OMA.k _ 36947 37, OMA.k _ 37021 2, OMA.k _ 37021 3,
    OMA.k _ 37021 5, OMA.k _ 37019 7, OMA.k _ 37003 17, OMA.k _ 37013 13, OMA.k _ 37039 2,
    OMA.k _ 37039 3, OMA.k _ 37039 5, OMA.k _ 37013 19, OMA.k _ 37049 3, OMA.k _ 37019 19,
    OMA.k _ 37057 2, OMA.k _ 37057 3, OMA.k _ 37061 3, OMA.k _ 36947 61, OMA.k _ 37039 17,
    OMA.k _ 37061 7, OMA.k _ 37057 11, OMA.k _ 37019 31, OMA.k _ 37039 23, OMA.k _ 37061 13,
    OMA.k _ 37087 2, OMA.k _ 37087 3, OMA.k _ 37087 5, OMA.k _ 37061 19, OMA.k _ 37097 3,
    OMA.k _ 37019 43, OMA.k _ 37087 11, OMA.k _ 37097 7, OMA.k _ 37057 29, OMA.k _ 36923 97,
    OMA.k _ 37117 2, OMA.k _ 37117 3, OMA.k _ 37123 2, OMA.k _ 37123 3, OMA.k _ 37123 5,
    OMA.k _ 37097 19, OMA.k _ 37117 11, OMA.k _ 37019 61, OMA.k _ 37139 3, OMA.k _ 37061 43,
    OMA.k _ 37117 17, OMA.k _ 37139 7, OMA.k _ 37123 17, OMA.k _ 37097 31, OMA.k _ 37159 2,
    OMA.k _ 37159 3, OMA.k _ 37159 5, OMA.k _ 37097 37, OMA.k _ 37171 2, OMA.k _ 37171 3,
    OMA.k _ 37171 5, OMA.k _ 37097 43, OMA.k _ 37181 3, OMA.k _ 36887 151, OMA.k _ 37189 2,
    OMA.k _ 37189 3, OMA.k _ 37189 5, OMA.k _ 37139 31, OMA.k _ 37201 2, OMA.k _ 37201 3,
    OMA.k _ 37201 5, OMA.k _ 37199 7, OMA.k _ 37171 23, OMA.k _ 37181 19, OMA.k _ 37217 3,
    OMA.k _ 37199 13, OMA.k _ 37223 3, OMA.k _ 37217 7, OMA.k _ 37201 17, OMA.k _ 37223 7,
    OMA.k _ 37159 41, OMA.k _ 37217 13, OMA.k _ 37243 2, OMA.k _ 37243 3, OMA.k _ 37243 5,
    OMA.k _ 37217 19, OMA.k _ 37253 3, OMA.k _ 37223 19, OMA.k _ 37243 11, OMA.k _ 37253 7,
    OMA.k _ 37189 41, OMA.k _ 37199 37, OMA.k _ 37273 2, OMA.k _ 37273 3, OMA.k _ 37277 3,
    OMA.k _ 37223 31, OMA.k _ 37243 23, OMA.k _ 37277 7, OMA.k _ 37273 11, OMA.k _ 37223 37,
    OMA.k _ 37243 29, OMA.k _ 37277 13, OMA.k _ 37273 17, OMA.k _ 37223 43, OMA.k _ 37309 2,
    OMA.k _ 37309 3, OMA.k _ 37313 3, OMA.k _ 37307 7, OMA.k _ 37321 2, OMA.k _ 37321 3,
    OMA.k _ 37321 5, OMA.k _ 37307 13, OMA.k _ 37243 47, OMA.k _ 37313 13, OMA.k _ 37339 2,
    OMA.k _ 37339 3, OMA.k _ 37339 5, OMA.k _ 37337 7, OMA.k _ 37321 17, OMA.k _ 37223 67,
    OMA.k _ 37357 2, OMA.k _ 37357 3, OMA.k _ 37363 2, OMA.k _ 37363 3, OMA.k _ 37369 2,
    OMA.k _ 37369 3, OMA.k _ 37369 5, OMA.k _ 37307 37, OMA.k _ 37379 3, OMA.k _ 37361 13,
    OMA.k _ 37369 11, OMA.k _ 37379 7, OMA.k _ 37363 17, OMA.k _ 37361 19, OMA.k _ 37397 3,
    OMA.k _ 37379 13, OMA.k _ 37363 23, OMA.k _ 37397 7, OMA.k _ 37409 3, OMA.k _ 37379 19,
    OMA.k _ 37363 29, OMA.k _ 37409 7, OMA.k _ 37423 2, OMA.k _ 37423 3, OMA.k _ 37423 5,
    OMA.k _ 37409 13, OMA.k _ 37357 41, OMA.k _ 37379 31, OMA.k _ 37441 2, OMA.k _ 37441 3,
    OMA.k _ 37447 2, OMA.k _ 37447 3, OMA.k _ 37447 5, OMA.k _ 37397 31, OMA.k _ 37441 11,
    OMA.k _ 37379 43, OMA.k _ 37463 3, OMA.k _ 37409 31, OMA.k _ 37441 17, OMA.k _ 37463 7,
    OMA.k _ 37447 17, OMA.k _ 37409 37, OMA.k _ 37483 2, OMA.k _ 37483 3, OMA.k _ 37489 2,
    OMA.k _ 37489 3, OMA.k _ 37493 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C37501 : ∀ N : ℕ, 37501 ≤ N → N ≤ 38000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 37463 19, OMA.k _ 37501 2, OMA.k _ 37501 3, OMA.k _ 37507 2, OMA.k _ 37507 3,
    OMA.k _ 37511 3, OMA.k _ 37493 13, OMA.k _ 37517 3, OMA.k _ 37511 7, OMA.k _ 37507 11,
    OMA.k _ 37517 7, OMA.k _ 37529 3, OMA.k _ 37511 13, OMA.k _ 37537 2, OMA.k _ 37537 3,
    OMA.k _ 37537 5, OMA.k _ 37511 19, OMA.k _ 37549 2, OMA.k _ 37549 3, OMA.k _ 37549 5,
    OMA.k _ 37547 7, OMA.k _ 37561 2, OMA.k _ 37561 3, OMA.k _ 37567 2, OMA.k _ 37567 3,
    OMA.k _ 37573 2, OMA.k _ 37573 3, OMA.k _ 37579 2, OMA.k _ 37579 3, OMA.k _ 37579 5,
    OMA.k _ 37529 31, OMA.k _ 37591 2, OMA.k _ 37591 3, OMA.k _ 37591 5, OMA.k _ 37589 7,
    OMA.k _ 37573 17, OMA.k _ 37571 19, OMA.k _ 37607 3, OMA.k _ 37589 13, OMA.k _ 37573 23,
    OMA.k _ 37607 7, OMA.k _ 37619 3, OMA.k _ 37589 19, OMA.k _ 37573 29, OMA.k _ 37619 7,
    OMA.k _ 37633 2, OMA.k _ 37633 3, OMA.k _ 37633 5, OMA.k _ 37619 13, OMA.k _ 37643 3,
    OMA.k _ 37589 31, OMA.k _ 37649 3, OMA.k _ 37643 7, OMA.k _ 37657 2, OMA.k _ 37657 3,
    OMA.k _ 37663 2, OMA.k _ 37663 3, OMA.k _ 37663 5, OMA.k _ 37649 13, OMA.k _ 37657 11,
    OMA.k _ 37643 19, OMA.k _ 37663 11, OMA.k _ 37649 19, OMA.k _ 37657 17, OMA.k _ 37619 37,
    OMA.k _ 37693 2, OMA.k _ 37693 3, OMA.k _ 37699 2, OMA.k _ 37699 3, OMA.k _ 37699 5,
    OMA.k _ 37649 31, OMA.k _ 37693 11, OMA.k _ 37691 13, OMA.k _ 37717 2, OMA.k _ 37717 3,
    OMA.k _ 37717 5, OMA.k _ 37691 19, OMA.k _ 37699 17, OMA.k _ 37649 43, OMA.k _ 37717 11,
    OMA.k _ 37619 61, OMA.k _ 37699 23, OMA.k _ 37589 79, OMA.k _ 37747 2, OMA.k _ 37747 3,
    OMA.k _ 37747 5, OMA.k _ 37397 181, OMA.k _ 37717 23, OMA.k _ 37691 37, OMA.k _ 37747 11,
    OMA.k _ 37649 61, OMA.k _ 37717 29, OMA.k _ 37691 43, OMA.k _ 37747 17, OMA.k _ 37649 67,
    OMA.k _ 37783 2, OMA.k _ 37783 3, OMA.k _ 37783 5, OMA.k _ 37781 7, OMA.k _ 37717 41,
    OMA.k _ 37643 79, OMA.k _ 37799 3, OMA.k _ 37781 13, OMA.k _ 37717 47, OMA.k _ 37799 7,
    OMA.k _ 37813 2, OMA.k _ 37813 3, OMA.k _ 37813 5, OMA.k _ 37811 7, OMA.k _ 37783 23,
    OMA.k _ 37529 151, OMA.k _ 37831 2, OMA.k _ 37831 3, OMA.k _ 37831 5, OMA.k _ 37781 31,
    OMA.k _ 37813 17, OMA.k _ 37811 19, OMA.k _ 37847 3, OMA.k _ 37781 37, OMA.k _ 37853 3,
    OMA.k _ 37847 7, OMA.k _ 37861 2, OMA.k _ 37861 3, OMA.k _ 37861 5, OMA.k _ 37847 13,
    OMA.k _ 37871 3, OMA.k _ 37853 13, OMA.k _ 37879 2, OMA.k _ 37879 3, OMA.k _ 37879 5,
    OMA.k _ 37853 19, OMA.k _ 37889 3, OMA.k _ 37871 13, OMA.k _ 37897 2, OMA.k _ 37897 3,
    OMA.k _ 37897 5, OMA.k _ 37871 19, OMA.k _ 37907 3, OMA.k _ 37889 13, OMA.k _ 37897 11,
    OMA.k _ 37907 7, OMA.k _ 37879 23, OMA.k _ 37889 19, OMA.k _ 37897 17, OMA.k _ 37907 13,
    OMA.k _ 37879 29, OMA.k _ 37853 43, OMA.k _ 37897 23, OMA.k _ 37907 19, OMA.k _ 37831 59,
    OMA.k _ 37889 31, OMA.k _ 37951 2, OMA.k _ 37951 3, OMA.k _ 37957 2, OMA.k _ 37957 3,
    OMA.k _ 37963 2, OMA.k _ 37963 3, OMA.k _ 37967 3, OMA.k _ 37889 43, OMA.k _ 37957 11,
    OMA.k _ 37967 7, OMA.k _ 37963 11, OMA.k _ 37853 67, OMA.k _ 37987 2, OMA.k _ 37987 3,
    OMA.k _ 37993 2, OMA.k _ 37993 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C38001 : ∀ N : ℕ, 38001 ≤ N → N ≤ 38500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 37997 3, OMA.k _ 37991 7, OMA.k _ 37987 11, OMA.k _ 37997 7, OMA.k _ 38011 2,
    OMA.k _ 38011 3, OMA.k _ 38011 5, OMA.k _ 37997 13, OMA.k _ 37993 17, OMA.k _ 37991 19,
    OMA.k _ 38011 11, OMA.k _ 37997 19, OMA.k _ 37993 23, OMA.k _ 37967 37, OMA.k _ 38039 3,
    OMA.k _ 37889 79, OMA.k _ 38047 2, OMA.k _ 38047 3, OMA.k _ 38053 2, OMA.k _ 38053 3,
    OMA.k _ 38053 5, OMA.k _ 38039 13, OMA.k _ 38047 11, OMA.k _ 37997 37, OMA.k _ 38069 3,
    OMA.k _ 38039 19, OMA.k _ 38047 17, OMA.k _ 38069 7, OMA.k _ 38083 2, OMA.k _ 38083 3,
    OMA.k _ 38083 5, OMA.k _ 38069 13, OMA.k _ 38053 23, OMA.k _ 38039 31, OMA.k _ 38083 11,
    OMA.k _ 38069 19, OMA.k _ 38053 29, OMA.k _ 38039 37, OMA.k _ 38113 2, OMA.k _ 38113 3,
    OMA.k _ 38119 2, OMA.k _ 38119 3, OMA.k _ 38119 5, OMA.k _ 38069 31, OMA.k _ 38113 11,
    OMA.k _ 37991 73, OMA.k _ 38119 11, OMA.k _ 38069 37, OMA.k _ 38113 17, OMA.k _ 37991 79,
    OMA.k _ 38149 2, OMA.k _ 38149 3, OMA.k _ 38153 3, OMA.k _ 38039 61, OMA.k _ 38119 23,
    OMA.k _ 38153 7, OMA.k _ 38167 2, OMA.k _ 38167 3, OMA.k _ 38167 5, OMA.k _ 38153 13,
    OMA.k _ 38177 3, OMA.k _ 38039 73, OMA.k _ 38183 3, OMA.k _ 38177 7, OMA.k _ 38189 3,
    OMA.k _ 38183 7, OMA.k _ 38197 2, OMA.k _ 38197 3, OMA.k _ 38201 3, OMA.k _ 38183 13,
    OMA.k _ 38167 23, OMA.k _ 38201 7, OMA.k _ 38197 11, OMA.k _ 38183 19, OMA.k _ 38219 3,
    OMA.k _ 38201 13, OMA.k _ 38197 17, OMA.k _ 38219 7, OMA.k _ 38231 3, OMA.k _ 38201 19,
    OMA.k _ 38239 2, OMA.k _ 38239 3, OMA.k _ 38239 5, OMA.k _ 38237 7, OMA.k _ 38197 29,
    OMA.k _ 38231 13, OMA.k _ 38239 11, OMA.k _ 38237 13, OMA.k _ 38261 3, OMA.k _ 38231 19,
    OMA.k _ 38239 17, OMA.k _ 38261 7, OMA.k _ 38273 3, OMA.k _ 38219 31, OMA.k _ 38281 2,
    OMA.k _ 38281 3, OMA.k _ 38287 2, OMA.k _ 38287 3, OMA.k _ 38287 5, OMA.k _ 38273 13,
    OMA.k _ 38299 2, OMA.k _ 38299 3, OMA.k _ 38303 3, OMA.k _ 38273 19, OMA.k _ 38281 17,
    OMA.k _ 38303 7, OMA.k _ 38317 2, OMA.k _ 38317 3, OMA.k _ 38321 3, OMA.k _ 38303 13,
    OMA.k _ 38329 2, OMA.k _ 38329 3, OMA.k _ 38333 3, OMA.k _ 38327 7, OMA.k _ 38299 23,
    OMA.k _ 38333 7, OMA.k _ 38329 11, OMA.k _ 38327 13, OMA.k _ 38351 3, OMA.k _ 38333 13,
    OMA.k _ 38329 17, OMA.k _ 38351 7, OMA.k _ 38287 41, OMA.k _ 38333 19, OMA.k _ 38371 2,
    OMA.k _ 38371 3, OMA.k _ 38377 2, OMA.k _ 38377 3, OMA.k _ 38377 5, OMA.k _ 38351 19,
    OMA.k _ 38371 11, OMA.k _ 38333 31, OMA.k _ 38393 3, OMA.k _ 38327 37, OMA.k _ 38371 17,
    OMA.k _ 38393 7, OMA.k _ 38377 17, OMA.k _ 38351 31, OMA.k _ 38371 23, OMA.k _ 38393 13,
    OMA.k _ 38377 23, OMA.k _ 38351 37, OMA.k _ 38371 29, OMA.k _ 38393 19, OMA.k _ 38431 2,
    OMA.k _ 38431 3, OMA.k _ 38431 5, OMA.k _ 38321 61, OMA.k _ 38329 59, OMA.k _ 38327 61,
    OMA.k _ 38449 2, OMA.k _ 38449 3, OMA.k _ 38453 3, OMA.k _ 38447 7, OMA.k _ 38461 2,
    OMA.k _ 38461 3, OMA.k _ 38461 5, OMA.k _ 38459 7, OMA.k _ 38431 23, OMA.k _ 38453 13,
    OMA.k _ 38461 11, OMA.k _ 38459 13, OMA.k _ 38431 29, OMA.k _ 38453 19, OMA.k _ 38461 17,
    OMA.k _ 38459 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C38501 : ∀ N : ℕ, 38501 ≤ N → N ≤ 39000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 38299 101, OMA.k _ 38201 151, OMA.k _ 38501 3, OMA.k _ 38447 31,
    OMA.k _ 38431 41, OMA.k _ 38501 7, OMA.k _ 38461 29, OMA.k _ 38459 31, OMA.k _ 38431 47,
    OMA.k _ 38501 13, OMA.k _ 38449 41, OMA.k _ 38459 37, OMA.k _ 38431 53, OMA.k _ 38501 19,
    OMA.k _ 38461 41, OMA.k _ 38459 43, OMA.k _ 38543 3, OMA.k _ 38393 79, OMA.k _ 38461 47,
    OMA.k _ 38543 7, OMA.k _ 38557 2, OMA.k _ 38557 3, OMA.k _ 38561 3, OMA.k _ 38543 13,
    OMA.k _ 38569 2, OMA.k _ 38569 3, OMA.k _ 38569 5, OMA.k _ 38567 7, OMA.k _ 38371 107,
    OMA.k _ 38561 13, OMA.k _ 38569 11, OMA.k _ 38567 13, OMA.k _ 38593 2, OMA.k _ 38593 3,
    OMA.k _ 38593 5, OMA.k _ 38567 19, OMA.k _ 38603 3, OMA.k _ 38453 79, OMA.k _ 38611 2,
    OMA.k _ 38611 3, OMA.k _ 38611 5, OMA.k _ 38609 7, OMA.k _ 38593 17, OMA.k _ 38603 13,
    OMA.k _ 38629 2, OMA.k _ 38629 3, OMA.k _ 38629 5, OMA.k _ 38603 19, OMA.k _ 38639 3,
    OMA.k _ 38609 19, OMA.k _ 38629 11, OMA.k _ 38639 7, OMA.k _ 38653 2, OMA.k _ 38653 3,
    OMA.k _ 38653 5, OMA.k _ 38651 7, OMA.k _ 38611 29, OMA.k _ 38609 31, OMA.k _ 38671 2,
    OMA.k _ 38671 3, OMA.k _ 38677 2, OMA.k _ 38677 3, OMA.k _ 38677 5, OMA.k _ 38651 19,
    OMA.k _ 38671 11, OMA.k _ 38669 13, OMA.k _ 38693 3, OMA.k _ 38639 31, OMA.k _ 38699 3,
    OMA.k _ 38693 7, OMA.k _ 38707 2, OMA.k _ 38707 3, OMA.k _ 38713 2, OMA.k _ 38713 3,
    OMA.k _ 38713 5, OMA.k _ 38711 7, OMA.k _ 38723 3, OMA.k _ 38693 19, OMA.k _ 38729 3,
    OMA.k _ 38723 7, OMA.k _ 38737 2, OMA.k _ 38737 3, OMA.k _ 38737 5, OMA.k _ 38723 13,
    OMA.k _ 38749 2, OMA.k _ 38749 3, OMA.k _ 38749 5, OMA.k _ 38747 7, OMA.k _ 38707 29,
    OMA.k _ 38729 19, OMA.k _ 38767 2, OMA.k _ 38767 3, OMA.k _ 38767 5, OMA.k _ 38693 43,
    OMA.k _ 38749 17, OMA.k _ 38747 19, OMA.k _ 38783 3, OMA.k _ 38729 31, OMA.k _ 38791 2,
    OMA.k _ 38791 3, OMA.k _ 38791 5, OMA.k _ 38729 37, OMA.k _ 38803 2, OMA.k _ 38803 3,
    OMA.k _ 38803 5, OMA.k _ 38729 43, OMA.k _ 38737 41, OMA.k _ 38783 19, OMA.k _ 38821 2,
    OMA.k _ 38821 3, OMA.k _ 38821 5, OMA.k _ 38747 43, OMA.k _ 38833 2, OMA.k _ 38833 3,
    OMA.k _ 38839 2, OMA.k _ 38839 3, OMA.k _ 38839 5, OMA.k _ 38729 61, OMA.k _ 38851 2,
    OMA.k _ 38851 3, OMA.k _ 38851 5, OMA.k _ 38729 67, OMA.k _ 38861 3, OMA.k _ 38783 43,
    OMA.k _ 38867 3, OMA.k _ 38861 7, OMA.k _ 38873 3, OMA.k _ 38867 7, OMA.k _ 38851 17,
    OMA.k _ 38873 7, OMA.k _ 38833 29, OMA.k _ 38867 13, OMA.k _ 38891 3, OMA.k _ 38873 13,
    OMA.k _ 38821 41, OMA.k _ 38891 7, OMA.k _ 38903 3, OMA.k _ 38873 19, OMA.k _ 38833 41,
    OMA.k _ 38903 7, OMA.k _ 38917 2, OMA.k _ 38917 3, OMA.k _ 38923 2, OMA.k _ 38923 3,
    OMA.k _ 38923 5, OMA.k _ 38921 7, OMA.k _ 38933 3, OMA.k _ 38903 19, OMA.k _ 38923 11,
    OMA.k _ 38933 7, OMA.k _ 38917 17, OMA.k _ 38891 31, OMA.k _ 38953 2, OMA.k _ 38953 3,
    OMA.k _ 38959 2, OMA.k _ 38959 3, OMA.k _ 38959 5, OMA.k _ 38933 19, OMA.k _ 38971 2,
    OMA.k _ 38971 3, OMA.k _ 38977 2, OMA.k _ 38977 3, OMA.k _ 38977 5, OMA.k _ 38903 43,
    OMA.k _ 38971 11, OMA.k _ 38933 31, OMA.k _ 38993 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C39001 : ∀ N : ℕ, 39001 ≤ N → N ≤ 39500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 38867 67, OMA.k _ 38971 17, OMA.k _ 38993 7, OMA.k _ 38977 17, OMA.k _ 38891 61,
    OMA.k _ 38971 23, OMA.k _ 38993 13, OMA.k _ 39019 2, OMA.k _ 39019 3, OMA.k _ 39023 3,
    OMA.k _ 38993 19, OMA.k _ 38977 29, OMA.k _ 39023 7, OMA.k _ 39019 11, OMA.k _ 38921 61,
    OMA.k _ 39043 2, OMA.k _ 39043 3, OMA.k _ 39047 3, OMA.k _ 39041 7, OMA.k _ 38977 41,
    OMA.k _ 39047 7, OMA.k _ 39043 11, OMA.k _ 39041 13, OMA.k _ 38977 47, OMA.k _ 39047 13,
    OMA.k _ 39043 17, OMA.k _ 39041 19, OMA.k _ 39079 2, OMA.k _ 39079 3, OMA.k _ 39079 5,
    OMA.k _ 38933 79, OMA.k _ 39089 3, OMA.k _ 39023 37, OMA.k _ 39097 2, OMA.k _ 39097 3,
    OMA.k _ 39103 2, OMA.k _ 39103 3, OMA.k _ 39107 3, OMA.k _ 39089 13, OMA.k _ 39113 3,
    OMA.k _ 39107 7, OMA.k _ 39119 3, OMA.k _ 39113 7, OMA.k _ 39097 17, OMA.k _ 39119 7,
    OMA.k _ 39133 2, OMA.k _ 39133 3, OMA.k _ 39139 2, OMA.k _ 39139 3, OMA.k _ 39139 5,
    OMA.k _ 39113 19, OMA.k _ 39133 11, OMA.k _ 39119 19, OMA.k _ 39157 2, OMA.k _ 39157 3,
    OMA.k _ 39163 2, OMA.k _ 39163 3, OMA.k _ 39163 5, OMA.k _ 39161 7, OMA.k _ 39157 11,
    OMA.k _ 39119 31, OMA.k _ 39181 2, OMA.k _ 39181 3, OMA.k _ 39181 5, OMA.k _ 39119 37,
    OMA.k _ 39191 3, OMA.k _ 39161 19, OMA.k _ 39199 2, OMA.k _ 39199 3, OMA.k _ 39199 5,
    OMA.k _ 39089 61, OMA.k _ 39209 3, OMA.k _ 39191 13, OMA.k _ 39217 2, OMA.k _ 39217 3,
    OMA.k _ 39217 5, OMA.k _ 39191 19, OMA.k _ 39229 2, OMA.k _ 39229 3, OMA.k _ 39233 3,
    OMA.k _ 39227 7, OMA.k _ 39241 2, OMA.k _ 39241 3, OMA.k _ 39241 5, OMA.k _ 39239 7,
    OMA.k _ 39251 3, OMA.k _ 39233 13, OMA.k _ 39241 11, OMA.k _ 39251 7, OMA.k _ 39163 53,
    OMA.k _ 39233 19, OMA.k _ 39241 17, OMA.k _ 39251 13, OMA.k _ 39199 41, OMA.k _ 39209 37,
    OMA.k _ 39241 23, OMA.k _ 39251 19, OMA.k _ 39199 47, OMA.k _ 39233 31, OMA.k _ 39293 3,
    OMA.k _ 39239 31, OMA.k _ 39301 2, OMA.k _ 39301 3, OMA.k _ 39301 5, OMA.k _ 39251 31,
    OMA.k _ 39313 2, OMA.k _ 39313 3, OMA.k _ 39317 3, OMA.k _ 39251 37, OMA.k _ 39323 3,
    OMA.k _ 39317 7, OMA.k _ 39313 11, OMA.k _ 39323 7, OMA.k _ 39199 71, OMA.k _ 39317 13,
    OMA.k _ 39343 2, OMA.k _ 39343 3, OMA.k _ 39343 5, OMA.k _ 39341 7, OMA.k _ 39313 23,
    OMA.k _ 39323 19, OMA.k _ 39359 3, OMA.k _ 39341 13, OMA.k _ 39367 2, OMA.k _ 39367 3,
    OMA.k _ 39373 2, OMA.k _ 39373 3, OMA.k _ 39373 5, OMA.k _ 39371 7, OMA.k _ 39383 3,
    OMA.k _ 39317 37, OMA.k _ 39373 11, OMA.k _ 39383 7, OMA.k _ 39397 2, OMA.k _ 39397 3,
    OMA.k _ 39397 5, OMA.k _ 39383 13, OMA.k _ 39409 2, OMA.k _ 39409 3, OMA.k _ 39409 5,
    OMA.k _ 39383 19, OMA.k _ 39419 3, OMA.k _ 39341 43, OMA.k _ 39409 11, OMA.k _ 39419 7,
    OMA.k _ 39343 47, OMA.k _ 39317 61, OMA.k _ 39439 2, OMA.k _ 39439 3, OMA.k _ 39443 3,
    OMA.k _ 39317 67, OMA.k _ 39451 2, OMA.k _ 39451 3, OMA.k _ 39451 5, OMA.k _ 39341 61,
    OMA.k _ 39461 3, OMA.k _ 39443 13, OMA.k _ 39451 11, OMA.k _ 39461 7, OMA.k _ 39397 41,
    OMA.k _ 39443 19, OMA.k _ 39451 17, OMA.k _ 39461 13, OMA.k _ 39409 41, OMA.k _ 39419 37,
    OMA.k _ 39451 23, OMA.k _ 39461 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C39501 : ∀ N : ℕ, 39501 ≤ N → N ≤ 40000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 39499 2, OMA.k _ 39499 3, OMA.k _ 39503 3, OMA.k _ 39317 97, OMA.k _ 39511 2,
    OMA.k _ 39511 3, OMA.k _ 39511 5, OMA.k _ 39509 7, OMA.k _ 39521 3, OMA.k _ 39503 13,
    OMA.k _ 39511 11, OMA.k _ 39521 7, OMA.k _ 39397 71, OMA.k _ 39503 19, OMA.k _ 39541 2,
    OMA.k _ 39541 3, OMA.k _ 39541 5, OMA.k _ 39419 67, OMA.k _ 39551 3, OMA.k _ 39521 19,
    OMA.k _ 39541 11, OMA.k _ 39551 7, OMA.k _ 39563 3, OMA.k _ 39509 31, OMA.k _ 39569 3,
    OMA.k _ 39563 7, OMA.k _ 39499 41, OMA.k _ 39569 7, OMA.k _ 39581 3, OMA.k _ 39563 13,
    OMA.k _ 39511 41, OMA.k _ 39581 7, OMA.k _ 39541 29, OMA.k _ 39563 19, OMA.k _ 39511 47,
    OMA.k _ 39581 13, OMA.k _ 39607 2, OMA.k _ 39607 3, OMA.k _ 39607 5, OMA.k _ 39581 19,
    OMA.k _ 39619 2, OMA.k _ 39619 3, OMA.k _ 39623 3, OMA.k _ 39569 31, OMA.k _ 39631 2,
    OMA.k _ 39631 3, OMA.k _ 39631 5, OMA.k _ 39581 31, OMA.k _ 39541 53, OMA.k _ 39623 13,
    OMA.k _ 39631 11, OMA.k _ 39581 37, OMA.k _ 39541 59, OMA.k _ 39623 19, OMA.k _ 39659 3,
    OMA.k _ 39581 43, OMA.k _ 39667 2, OMA.k _ 39667 3, OMA.k _ 39671 3, OMA.k _ 39521 79,
    OMA.k _ 39679 2, OMA.k _ 39679 3, OMA.k _ 39679 5, OMA.k _ 39569 61, OMA.k _ 39397 149,
    OMA.k _ 39671 13, OMA.k _ 39679 11, OMA.k _ 39581 61, OMA.k _ 39703 2, OMA.k _ 39703 3,
    OMA.k _ 39709 2, OMA.k _ 39709 3, OMA.k _ 39709 5, OMA.k _ 39659 31, OMA.k _ 39719 3,
    OMA.k _ 39581 73, OMA.k _ 39727 2, OMA.k _ 39727 3, OMA.k _ 39733 2, OMA.k _ 39733 3,
    OMA.k _ 39733 5, OMA.k _ 39719 13, OMA.k _ 39727 11, OMA.k _ 39293 229, OMA.k _ 39749 3,
    OMA.k _ 39719 19, OMA.k _ 39727 17, OMA.k _ 39749 7, OMA.k _ 39761 3, OMA.k _ 39623 73,
    OMA.k _ 39769 2, OMA.k _ 39769 3, OMA.k _ 39769 5, OMA.k _ 39719 31, OMA.k _ 39779 3,
    OMA.k _ 39761 13, OMA.k _ 39769 11, OMA.k _ 39779 7, OMA.k _ 39791 3, OMA.k _ 39761 19,
    OMA.k _ 39799 2, OMA.k _ 39799 3, OMA.k _ 39799 5, OMA.k _ 39749 31, OMA.k _ 39769 23,
    OMA.k _ 39791 13, OMA.k _ 39799 11, OMA.k _ 39761 31, OMA.k _ 39821 3, OMA.k _ 39791 19,
    OMA.k _ 39829 2, OMA.k _ 39829 3, OMA.k _ 39829 5, OMA.k _ 39827 7, OMA.k _ 39841 2,
    OMA.k _ 39841 3, OMA.k _ 39847 2, OMA.k _ 39847 3, OMA.k _ 39847 5, OMA.k _ 39821 19,
    OMA.k _ 39857 3, OMA.k _ 39839 13, OMA.k _ 39863 3, OMA.k _ 39857 7, OMA.k _ 39869 3,
    OMA.k _ 39863 7, OMA.k _ 39877 2, OMA.k _ 39877 3, OMA.k _ 39883 2, OMA.k _ 39883 3,
    OMA.k _ 39887 3, OMA.k _ 39869 13, OMA.k _ 39877 11, OMA.k _ 39887 7, OMA.k _ 39901 2,
    OMA.k _ 39901 3, OMA.k _ 39901 5, OMA.k _ 39887 13, OMA.k _ 39883 17, OMA.k _ 39857 31,
    OMA.k _ 39901 11, OMA.k _ 39887 19, OMA.k _ 39883 23, OMA.k _ 39869 31, OMA.k _ 39929 3,
    OMA.k _ 39863 37, OMA.k _ 39937 2, OMA.k _ 39937 3, OMA.k _ 39937 5, OMA.k _ 39887 31,
    OMA.k _ 39847 53, OMA.k _ 39929 13, OMA.k _ 39953 3, OMA.k _ 39887 37, OMA.k _ 39883 41,
    OMA.k _ 39953 7, OMA.k _ 39937 17, OMA.k _ 39887 43, OMA.k _ 39971 3, OMA.k _ 39953 13,
    OMA.k _ 39979 2, OMA.k _ 39979 3, OMA.k _ 39983 3, OMA.k _ 39953 19, OMA.k _ 39989 3,
    OMA.k _ 39983 7]

end OMA.Sol_oeis_a185091_R2_H1_R1_H3

open OMA.Sol_oeis_a185091_R2_H1_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a185091_R2_H1_R1.H3 := by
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
