import OMAReductions.R_oeis_a185091_R2_H2_R1_H2_R1
import Mathlib

open  OMA.R_oeis_a185091_R2_H2_R1_H2_R1 in
theorem OMA.k (N p q : ℕ) (h : p.Prime ∧ q.Prime ∧ N = p + 2 * q := by refine ⟨by norm_num, by norm_num, by norm_num⟩) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := ⟨p, q, h⟩


namespace OMA.Sol_oeis_a185091_R2_H2_R1_H2_R1_H2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C20001 : ∀ N : ℕ, 20001 ≤ N → N ≤ 20500 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 19997 2, OMA.k _ 19997 5, OMA.k _ 19991 11, OMA.k _ 19997 11, OMA.k _ 20021 2,
    OMA.k _ 20021 5, OMA.k _ 20023 7, OMA.k _ 20029 7, OMA.k _ 20023 13, OMA.k _ 20051 2,
    OMA.k _ 20051 5, OMA.k _ 20063 2, OMA.k _ 20063 5, OMA.k _ 20021 29, OMA.k _ 20071 7,
    OMA.k _ 20029 31, OMA.k _ 20071 13, OMA.k _ 20089 7, OMA.k _ 20071 19, OMA.k _ 20101 7,
    OMA.k _ 20117 2, OMA.k _ 20123 2, OMA.k _ 20129 2, OMA.k _ 20129 5, OMA.k _ 20123 11,
    OMA.k _ 20147 2, OMA.k _ 20147 5, OMA.k _ 20149 7, OMA.k _ 20147 11, OMA.k _ 20161 7,
    OMA.k _ 20177 2, OMA.k _ 20183 2, OMA.k _ 20183 5, OMA.k _ 20177 11, OMA.k _ 20201 2,
    OMA.k _ 20201 5, OMA.k _ 20183 17, OMA.k _ 20219 2, OMA.k _ 20219 5, OMA.k _ 20231 2,
    OMA.k _ 20231 5, OMA.k _ 20233 7, OMA.k _ 20249 2, OMA.k _ 20249 5, OMA.k _ 20261 2,
    OMA.k _ 20261 5, OMA.k _ 20231 23, OMA.k _ 20269 7, OMA.k _ 20231 29, OMA.k _ 20269 13,
    OMA.k _ 20297 2, OMA.k _ 20297 5, OMA.k _ 20287 13, OMA.k _ 20297 11, OMA.k _ 20287 19,
    OMA.k _ 20327 2, OMA.k _ 20333 2, OMA.k _ 20333 5, OMA.k _ 20327 11, OMA.k _ 20341 7,
    OMA.k _ 20357 2, OMA.k _ 20357 5, OMA.k _ 20369 2, OMA.k _ 20369 5, OMA.k _ 20359 13,
    OMA.k _ 20369 11, OMA.k _ 20393 2, OMA.k _ 20399 2, OMA.k _ 20399 5, OMA.k _ 20411 2,
    OMA.k _ 20411 5, OMA.k _ 20393 17, OMA.k _ 20411 11, OMA.k _ 20393 23, OMA.k _ 20441 2,
    OMA.k _ 20441 5, OMA.k _ 20443 7, OMA.k _ 20441 11, OMA.k _ 20443 13, OMA.k _ 20441 17,
    OMA.k _ 20477 2, OMA.k _ 20483 2, OMA.k _ 20483 5, OMA.k _ 20477 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C20501 : ∀ N : ℕ, 20501 ≤ N → N ≤ 21000 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 20483 11, OMA.k _ 20507 2, OMA.k _ 20507 5, OMA.k _ 20509 7, OMA.k _ 20507 11,
    OMA.k _ 20521 7, OMA.k _ 20507 17, OMA.k _ 20543 2, OMA.k _ 20549 2, OMA.k _ 20549 5,
    OMA.k _ 20551 7, OMA.k _ 20549 11, OMA.k _ 20563 7, OMA.k _ 20549 17, OMA.k _ 20563 13,
    OMA.k _ 20549 23, OMA.k _ 20563 19, OMA.k _ 20593 7, OMA.k _ 20599 7, OMA.k _ 20593 13,
    OMA.k _ 20611 7, OMA.k _ 20627 2, OMA.k _ 20627 5, OMA.k _ 20639 2, OMA.k _ 20639 5,
    OMA.k _ 20641 7, OMA.k _ 20639 11, OMA.k _ 20663 2, OMA.k _ 20663 5, OMA.k _ 20641 19,
    OMA.k _ 20681 2, OMA.k _ 20681 5, OMA.k _ 20693 2, OMA.k _ 20693 5, OMA.k _ 20663 23,
    OMA.k _ 20693 11, OMA.k _ 20717 2, OMA.k _ 20717 5, OMA.k _ 20719 7, OMA.k _ 20717 11,
    OMA.k _ 20731 7, OMA.k _ 20747 2, OMA.k _ 20753 2, OMA.k _ 20759 2, OMA.k _ 20759 5,
    OMA.k _ 20771 2, OMA.k _ 20771 5, OMA.k _ 20773 7, OMA.k _ 20789 2, OMA.k _ 20789 5,
    OMA.k _ 20771 17, OMA.k _ 20807 2, OMA.k _ 20807 5, OMA.k _ 20809 7, OMA.k _ 20807 11,
    OMA.k _ 20809 13, OMA.k _ 20807 17, OMA.k _ 20809 19, OMA.k _ 20849 2, OMA.k _ 20849 5,
    OMA.k _ 20807 29, OMA.k _ 20857 7, OMA.k _ 20873 2, OMA.k _ 20879 2, OMA.k _ 20879 5,
    OMA.k _ 20873 11, OMA.k _ 20897 2, OMA.k _ 20903 2, OMA.k _ 20903 5, OMA.k _ 20897 11,
    OMA.k _ 20921 2, OMA.k _ 20921 5, OMA.k _ 20903 17, OMA.k _ 20939 2, OMA.k _ 20939 5,
    OMA.k _ 20929 13, OMA.k _ 20947 7, OMA.k _ 20963 2, OMA.k _ 20963 5, OMA.k _ 20921 29,
    OMA.k _ 20981 2, OMA.k _ 20981 5, OMA.k _ 20983 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C21001 : ∀ N : ℕ, 21001 ≤ N → N ≤ 21500 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 20981 11, OMA.k _ 20983 13, OMA.k _ 21011 2, OMA.k _ 21017 2, OMA.k _ 21023 2,
    OMA.k _ 21023 5, OMA.k _ 21017 11, OMA.k _ 21031 7, OMA.k _ 21017 17, OMA.k _ 21031 13,
    OMA.k _ 21059 2, OMA.k _ 21059 5, OMA.k _ 21061 7, OMA.k _ 21067 7, OMA.k _ 21061 13,
    OMA.k _ 21089 2, OMA.k _ 21089 5, OMA.k _ 21101 2, OMA.k _ 21107 2, OMA.k _ 21107 5,
    OMA.k _ 21101 11, OMA.k _ 21107 11, OMA.k _ 21121 7, OMA.k _ 21107 17, OMA.k _ 21143 2,
    OMA.k _ 21149 2, OMA.k _ 21149 5, OMA.k _ 21143 11, OMA.k _ 21157 7, OMA.k _ 21163 7,
    OMA.k _ 21179 2, OMA.k _ 21179 5, OMA.k _ 21191 2, OMA.k _ 21191 5, OMA.k _ 21193 7,
    OMA.k _ 21191 11, OMA.k _ 21193 13, OMA.k _ 21221 2, OMA.k _ 21227 2, OMA.k _ 21227 5,
    OMA.k _ 21221 11, OMA.k _ 21227 11, OMA.k _ 21221 17, OMA.k _ 21247 7, OMA.k _ 21221 23,
    OMA.k _ 21269 2, OMA.k _ 21269 5, OMA.k _ 21247 19, OMA.k _ 21277 7, OMA.k _ 21283 7,
    OMA.k _ 21277 13, OMA.k _ 21283 13, OMA.k _ 21277 19, OMA.k _ 21317 2, OMA.k _ 21323 2,
    OMA.k _ 21323 5, OMA.k _ 21317 11, OMA.k _ 21341 2, OMA.k _ 21347 2, OMA.k _ 21347 5,
    OMA.k _ 21341 11, OMA.k _ 21347 11, OMA.k _ 21341 17, OMA.k _ 21377 2, OMA.k _ 21383 2,
    OMA.k _ 21383 5, OMA.k _ 21377 11, OMA.k _ 21401 2, OMA.k _ 21407 2, OMA.k _ 21407 5,
    OMA.k _ 21419 2, OMA.k _ 21419 5, OMA.k _ 21401 17, OMA.k _ 21419 11, OMA.k _ 21433 7,
    OMA.k _ 21419 17, OMA.k _ 21433 13, OMA.k _ 21419 23, OMA.k _ 21467 2, OMA.k _ 21467 5,
    OMA.k _ 21401 41, OMA.k _ 21467 11, OMA.k _ 21491 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C21501 : ∀ N : ℕ, 21501 ≤ N → N ≤ 22000 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 21491 5, OMA.k _ 21503 2, OMA.k _ 21503 5, OMA.k _ 21493 13, OMA.k _ 21521 2,
    OMA.k _ 21521 5, OMA.k _ 21523 7, OMA.k _ 21529 7, OMA.k _ 21523 13, OMA.k _ 21529 13,
    OMA.k _ 21557 2, OMA.k _ 21563 2, OMA.k _ 21569 2, OMA.k _ 21569 5, OMA.k _ 21563 11,
    OMA.k _ 21587 2, OMA.k _ 21587 5, OMA.k _ 21599 2, OMA.k _ 21599 5, OMA.k _ 21611 2,
    OMA.k _ 21617 2, OMA.k _ 21617 5, OMA.k _ 21611 11, OMA.k _ 21617 11, OMA.k _ 21611 17,
    OMA.k _ 21647 2, OMA.k _ 21647 5, OMA.k _ 21649 7, OMA.k _ 21647 11, OMA.k _ 21661 7,
    OMA.k _ 21647 17, OMA.k _ 21683 2, OMA.k _ 21683 5, OMA.k _ 21673 13, OMA.k _ 21701 2,
    OMA.k _ 21701 5, OMA.k _ 21713 2, OMA.k _ 21713 5, OMA.k _ 21683 23, OMA.k _ 21713 11,
    OMA.k _ 21737 2, OMA.k _ 21737 5, OMA.k _ 21739 7, OMA.k _ 21737 11, OMA.k _ 21751 7,
    OMA.k _ 21767 2, OMA.k _ 21773 2, OMA.k _ 21773 5, OMA.k _ 21767 11, OMA.k _ 21773 11,
    OMA.k _ 21787 7, OMA.k _ 21803 2, OMA.k _ 21803 5, OMA.k _ 21773 23, OMA.k _ 21821 2,
    OMA.k _ 21821 5, OMA.k _ 21803 17, OMA.k _ 21839 2, OMA.k _ 21839 5, OMA.k _ 21851 2,
    OMA.k _ 21851 5, OMA.k _ 21863 2, OMA.k _ 21863 5, OMA.k _ 21841 19, OMA.k _ 21881 2,
    OMA.k _ 21881 5, OMA.k _ 21893 2, OMA.k _ 21893 5, OMA.k _ 21871 19, OMA.k _ 21911 2,
    OMA.k _ 21911 5, OMA.k _ 21893 17, OMA.k _ 21929 2, OMA.k _ 21929 5, OMA.k _ 21911 17,
    OMA.k _ 21937 7, OMA.k _ 21943 7, OMA.k _ 21937 13, OMA.k _ 21943 13, OMA.k _ 21961 7,
    OMA.k _ 21977 2, OMA.k _ 21977 5, OMA.k _ 21911 41, OMA.k _ 21977 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C22001 : ∀ N : ℕ, 22001 ≤ N → N ≤ 22500 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 21991 7, OMA.k _ 21997 7, OMA.k _ 22013 2, OMA.k _ 22013 5, OMA.k _ 22003 13,
    OMA.k _ 22031 2, OMA.k _ 22037 2, OMA.k _ 22037 5, OMA.k _ 22039 7, OMA.k _ 22037 11,
    OMA.k _ 22051 7, OMA.k _ 22067 2, OMA.k _ 22073 2, OMA.k _ 22079 2, OMA.k _ 22079 5,
    OMA.k _ 22091 2, OMA.k _ 22091 5, OMA.k _ 22093 7, OMA.k _ 22109 2, OMA.k _ 22109 5,
    OMA.k _ 22111 7, OMA.k _ 22109 11, OMA.k _ 22133 2, OMA.k _ 22133 5, OMA.k _ 22123 13,
    OMA.k _ 22133 11, OMA.k _ 22157 2, OMA.k _ 22157 5, OMA.k _ 22159 7, OMA.k _ 22157 11,
    OMA.k _ 22171 7, OMA.k _ 22157 17, OMA.k _ 22193 2, OMA.k _ 22193 5, OMA.k _ 22171 19,
    OMA.k _ 22193 11, OMA.k _ 22159 31, OMA.k _ 22193 17, OMA.k _ 22229 2, OMA.k _ 22229 5,
    OMA.k _ 22171 37, OMA.k _ 22247 2, OMA.k _ 22247 5, OMA.k _ 22259 2, OMA.k _ 22259 5,
    OMA.k _ 22271 2, OMA.k _ 22277 2, OMA.k _ 22283 2, OMA.k _ 22283 5, OMA.k _ 22277 11,
    OMA.k _ 22291 7, OMA.k _ 22307 2, OMA.k _ 22307 5, OMA.k _ 22277 23, OMA.k _ 22307 11,
    OMA.k _ 22277 29, OMA.k _ 22307 17, OMA.k _ 22343 2, OMA.k _ 22349 2, OMA.k _ 22349 5,
    OMA.k _ 22343 11, OMA.k _ 22367 2, OMA.k _ 22367 5, OMA.k _ 22369 7, OMA.k _ 22367 11,
    OMA.k _ 22391 2, OMA.k _ 22397 2, OMA.k _ 22397 5, OMA.k _ 22409 2, OMA.k _ 22409 5,
    OMA.k _ 22391 17, OMA.k _ 22409 11, OMA.k _ 22433 2, OMA.k _ 22433 5, OMA.k _ 22391 29,
    OMA.k _ 22441 7, OMA.k _ 22447 7, OMA.k _ 22453 7, OMA.k _ 22469 2, OMA.k _ 22469 5,
    OMA.k _ 22481 2, OMA.k _ 22481 5, OMA.k _ 22483 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C22501 : ∀ N : ℕ, 22501 ≤ N → N ≤ 23000 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 22481 11, OMA.k _ 22483 13, OMA.k _ 22511 2, OMA.k _ 22511 5, OMA.k _ 22501 13,
    OMA.k _ 22511 11, OMA.k _ 22501 19, OMA.k _ 22541 2, OMA.k _ 22541 5, OMA.k _ 22543 7,
    OMA.k _ 22549 7, OMA.k _ 22543 13, OMA.k _ 22571 2, OMA.k _ 22571 5, OMA.k _ 22573 7,
    OMA.k _ 22571 11, OMA.k _ 22573 13, OMA.k _ 22571 17, OMA.k _ 22573 19, OMA.k _ 22613 2,
    OMA.k _ 22619 2, OMA.k _ 22619 5, OMA.k _ 22621 7, OMA.k _ 22637 2, OMA.k _ 22643 2,
    OMA.k _ 22643 5, OMA.k _ 22637 11, OMA.k _ 22651 7, OMA.k _ 22637 17, OMA.k _ 22651 13,
    OMA.k _ 22679 2, OMA.k _ 22679 5, OMA.k _ 22691 2, OMA.k _ 22697 2, OMA.k _ 22697 5,
    OMA.k _ 22709 2, OMA.k _ 22709 5, OMA.k _ 22721 2, OMA.k _ 22727 2, OMA.k _ 22727 5,
    OMA.k _ 22739 2, OMA.k _ 22739 5, OMA.k _ 22751 2, OMA.k _ 22751 5, OMA.k _ 22741 13,
    OMA.k _ 22769 2, OMA.k _ 22769 5, OMA.k _ 22751 17, OMA.k _ 22787 2, OMA.k _ 22787 5,
    OMA.k _ 22777 13, OMA.k _ 22787 11, OMA.k _ 22811 2, OMA.k _ 22817 2, OMA.k _ 22817 5,
    OMA.k _ 22811 11, OMA.k _ 22817 11, OMA.k _ 22811 17, OMA.k _ 22817 17, OMA.k _ 22853 2,
    OMA.k _ 22859 2, OMA.k _ 22859 5, OMA.k _ 22871 2, OMA.k _ 22877 2, OMA.k _ 22877 5,
    OMA.k _ 22871 11, OMA.k _ 22877 11, OMA.k _ 22901 2, OMA.k _ 22907 2, OMA.k _ 22907 5,
    OMA.k _ 22901 11, OMA.k _ 22907 11, OMA.k _ 22921 7, OMA.k _ 22937 2, OMA.k _ 22943 2,
    OMA.k _ 22943 5, OMA.k _ 22937 11, OMA.k _ 22961 2, OMA.k _ 22961 5, OMA.k _ 22973 2,
    OMA.k _ 22973 5, OMA.k _ 22963 13, OMA.k _ 22973 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C23001 : ∀ N : ℕ, 23001 ≤ N → N ≤ 23500 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 22963 19, OMA.k _ 23003 2, OMA.k _ 23003 5, OMA.k _ 22993 13, OMA.k _ 23021 2,
    OMA.k _ 23027 2, OMA.k _ 23027 5, OMA.k _ 23039 2, OMA.k _ 23039 5, OMA.k _ 23041 7,
    OMA.k _ 23057 2, OMA.k _ 23063 2, OMA.k _ 23063 5, OMA.k _ 23057 11, OMA.k _ 23081 2,
    OMA.k _ 23087 2, OMA.k _ 23087 5, OMA.k _ 23099 2, OMA.k _ 23099 5, OMA.k _ 23081 17,
    OMA.k _ 23117 2, OMA.k _ 23117 5, OMA.k _ 23099 17, OMA.k _ 23117 11, OMA.k _ 23131 7,
    OMA.k _ 23117 17, OMA.k _ 23143 7, OMA.k _ 23159 2, OMA.k _ 23159 5, OMA.k _ 23117 29,
    OMA.k _ 23167 7, OMA.k _ 23173 7, OMA.k _ 23189 2, OMA.k _ 23189 5, OMA.k _ 23201 2,
    OMA.k _ 23201 5, OMA.k _ 23203 7, OMA.k _ 23209 7, OMA.k _ 23203 13, OMA.k _ 23209 13,
    OMA.k _ 23227 7, OMA.k _ 23209 19, OMA.k _ 23227 13, OMA.k _ 23201 29, OMA.k _ 23251 7,
    OMA.k _ 23209 31, OMA.k _ 23251 13, OMA.k _ 23279 2, OMA.k _ 23279 5, OMA.k _ 23291 2,
    OMA.k _ 23297 2, OMA.k _ 23297 5, OMA.k _ 23291 11, OMA.k _ 23297 11, OMA.k _ 23321 2,
    OMA.k _ 23327 2, OMA.k _ 23333 2, OMA.k _ 23339 2, OMA.k _ 23339 5, OMA.k _ 23333 11,
    OMA.k _ 23357 2, OMA.k _ 23357 5, OMA.k _ 23369 2, OMA.k _ 23369 5, OMA.k _ 23371 7,
    OMA.k _ 23369 11, OMA.k _ 23371 13, OMA.k _ 23399 2, OMA.k _ 23399 5, OMA.k _ 23369 23,
    OMA.k _ 23417 2, OMA.k _ 23417 5, OMA.k _ 23399 17, OMA.k _ 23417 11, OMA.k _ 23431 7,
    OMA.k _ 23447 2, OMA.k _ 23447 5, OMA.k _ 23459 2, OMA.k _ 23459 5, OMA.k _ 23417 29,
    OMA.k _ 23459 11, OMA.k _ 23473 7, OMA.k _ 23459 17, OMA.k _ 23473 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C23501 : ∀ N : ℕ, 23501 ≤ N → N ≤ 24000 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 23459 23, OMA.k _ 23497 7, OMA.k _ 23459 29, OMA.k _ 23509 7, OMA.k _ 23447 41,
    OMA.k _ 23531 2, OMA.k _ 23537 2, OMA.k _ 23537 5, OMA.k _ 23549 2, OMA.k _ 23549 5,
    OMA.k _ 23561 2, OMA.k _ 23567 2, OMA.k _ 23567 5, OMA.k _ 23561 11, OMA.k _ 23567 11,
    OMA.k _ 23581 7, OMA.k _ 23567 17, OMA.k _ 23603 2, OMA.k _ 23609 2, OMA.k _ 23609 5,
    OMA.k _ 23603 11, OMA.k _ 23627 2, OMA.k _ 23633 2, OMA.k _ 23633 5, OMA.k _ 23627 11,
    OMA.k _ 23633 11, OMA.k _ 23627 17, OMA.k _ 23663 2, OMA.k _ 23669 2, OMA.k _ 23669 5,
    OMA.k _ 23671 7, OMA.k _ 23687 2, OMA.k _ 23687 5, OMA.k _ 23689 7, OMA.k _ 23687 11,
    OMA.k _ 23689 13, OMA.k _ 23687 17, OMA.k _ 23689 19, OMA.k _ 23719 7, OMA.k _ 23677 31,
    OMA.k _ 23741 2, OMA.k _ 23747 2, OMA.k _ 23753 2, OMA.k _ 23753 5, OMA.k _ 23747 11,
    OMA.k _ 23761 7, OMA.k _ 23767 7, OMA.k _ 23773 7, OMA.k _ 23789 2, OMA.k _ 23789 5,
    OMA.k _ 23801 2, OMA.k _ 23801 5, OMA.k _ 23813 2, OMA.k _ 23819 2, OMA.k _ 23819 5,
    OMA.k _ 23831 2, OMA.k _ 23831 5, OMA.k _ 23833 7, OMA.k _ 23831 11, OMA.k _ 23833 13,
    OMA.k _ 23831 17, OMA.k _ 23857 7, OMA.k _ 23873 2, OMA.k _ 23879 2, OMA.k _ 23879 5,
    OMA.k _ 23873 11, OMA.k _ 23887 7, OMA.k _ 23893 7, OMA.k _ 23909 2, OMA.k _ 23909 5,
    OMA.k _ 23911 7, OMA.k _ 23917 7, OMA.k _ 23911 13, OMA.k _ 23929 7, OMA.k _ 23911 19,
    OMA.k _ 23929 13, OMA.k _ 23957 2, OMA.k _ 23957 5, OMA.k _ 23911 31, OMA.k _ 23957 11,
    OMA.k _ 23981 2, OMA.k _ 23981 5, OMA.k _ 23993 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C24001 : ∀ N : ℕ, 24001 ≤ N → N ≤ 24500 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 23993 5, OMA.k _ 23971 19, OMA.k _ 24001 7, OMA.k _ 24007 7, OMA.k _ 24023 2,
    OMA.k _ 24029 2, OMA.k _ 24029 5, OMA.k _ 24023 11, OMA.k _ 24029 11, OMA.k _ 24043 7,
    OMA.k _ 24049 7, OMA.k _ 24043 13, OMA.k _ 24071 2, OMA.k _ 24077 2, OMA.k _ 24083 2,
    OMA.k _ 24083 5, OMA.k _ 24077 11, OMA.k _ 24091 7, OMA.k _ 24107 2, OMA.k _ 24113 2,
    OMA.k _ 24113 5, OMA.k _ 24107 11, OMA.k _ 24121 7, OMA.k _ 24137 2, OMA.k _ 24137 5,
    OMA.k _ 24107 23, OMA.k _ 24137 11, OMA.k _ 24151 7, OMA.k _ 24137 17, OMA.k _ 24151 13,
    OMA.k _ 24179 2, OMA.k _ 24179 5, OMA.k _ 24181 7, OMA.k _ 24197 2, OMA.k _ 24203 2,
    OMA.k _ 24203 5, OMA.k _ 24197 11, OMA.k _ 24203 11, OMA.k _ 24197 17, OMA.k _ 24223 7,
    OMA.k _ 24239 2, OMA.k _ 24239 5, OMA.k _ 24251 2, OMA.k _ 24251 5, OMA.k _ 24229 19,
    OMA.k _ 24251 11, OMA.k _ 24197 41, OMA.k _ 24281 2, OMA.k _ 24281 5, OMA.k _ 24251 23,
    OMA.k _ 24281 11, OMA.k _ 24251 29, OMA.k _ 24281 17, OMA.k _ 24317 2, OMA.k _ 24317 5,
    OMA.k _ 24329 2, OMA.k _ 24329 5, OMA.k _ 24251 47, OMA.k _ 24337 7, OMA.k _ 24251 53,
    OMA.k _ 24359 2, OMA.k _ 24359 5, OMA.k _ 24371 2, OMA.k _ 24371 5, OMA.k _ 24373 7,
    OMA.k _ 24379 7, OMA.k _ 24373 13, OMA.k _ 24391 7, OMA.k _ 24407 2, OMA.k _ 24413 2,
    OMA.k _ 24419 2, OMA.k _ 24419 5, OMA.k _ 24421 7, OMA.k _ 24419 11, OMA.k _ 24443 2,
    OMA.k _ 24443 5, OMA.k _ 24421 19, OMA.k _ 24443 11, OMA.k _ 24413 29, OMA.k _ 24473 2,
    OMA.k _ 24473 5, OMA.k _ 24443 23, OMA.k _ 24481 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C24501 : ∀ N : ℕ, 24501 ≤ N → N ≤ 25000 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 24443 29, OMA.k _ 24481 13, OMA.k _ 24509 2, OMA.k _ 24509 5, OMA.k _ 24499 13,
    OMA.k _ 24527 2, OMA.k _ 24533 2, OMA.k _ 24533 5, OMA.k _ 24527 11, OMA.k _ 24551 2,
    OMA.k _ 24551 5, OMA.k _ 24533 17, OMA.k _ 24551 11, OMA.k _ 24533 23, OMA.k _ 24571 7,
    OMA.k _ 24533 29, OMA.k _ 24593 2, OMA.k _ 24593 5, OMA.k _ 24571 19, OMA.k _ 24611 2,
    OMA.k _ 24611 5, OMA.k _ 24623 2, OMA.k _ 24623 5, OMA.k _ 24593 23, OMA.k _ 24631 7,
    OMA.k _ 24593 29, OMA.k _ 24631 13, OMA.k _ 24659 2, OMA.k _ 24659 5, OMA.k _ 24671 2,
    OMA.k _ 24677 2, OMA.k _ 24683 2, OMA.k _ 24683 5, OMA.k _ 24677 11, OMA.k _ 24691 7,
    OMA.k _ 24697 7, OMA.k _ 24691 13, OMA.k _ 24709 7, OMA.k _ 24691 19, OMA.k _ 24709 13,
    OMA.k _ 24683 29, OMA.k _ 24733 7, OMA.k _ 24749 2, OMA.k _ 24749 5, OMA.k _ 24691 37,
    OMA.k _ 24767 2, OMA.k _ 24767 5, OMA.k _ 24749 17, OMA.k _ 24767 11, OMA.k _ 24781 7,
    OMA.k _ 24767 17, OMA.k _ 24793 7, OMA.k _ 24809 2, OMA.k _ 24809 5, OMA.k _ 24821 2,
    OMA.k _ 24821 5, OMA.k _ 24799 19, OMA.k _ 24821 11, OMA.k _ 24767 41, OMA.k _ 24851 2,
    OMA.k _ 24851 5, OMA.k _ 24841 13, OMA.k _ 24859 7, OMA.k _ 24841 19, OMA.k _ 24859 13,
    OMA.k _ 24877 7, OMA.k _ 24859 19, OMA.k _ 24889 7, OMA.k _ 24851 29, OMA.k _ 24889 13,
    OMA.k _ 24917 2, OMA.k _ 24923 2, OMA.k _ 24923 5, OMA.k _ 24917 11, OMA.k _ 24923 11,
    OMA.k _ 24917 17, OMA.k _ 24953 2, OMA.k _ 24953 5, OMA.k _ 24943 13, OMA.k _ 24971 2,
    OMA.k _ 24977 2, OMA.k _ 24977 5, OMA.k _ 24989 2, OMA.k _ 24989 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C25001 : ∀ N : ℕ, 25001 ≤ N → N ≤ 25500 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 24979 13, OMA.k _ 24989 11, OMA.k _ 25013 2, OMA.k _ 25013 5, OMA.k _ 24971 29,
    OMA.k _ 25031 2, OMA.k _ 25037 2, OMA.k _ 25037 5, OMA.k _ 25031 11, OMA.k _ 25037 11,
    OMA.k _ 25031 17, OMA.k _ 25057 7, OMA.k _ 25073 2, OMA.k _ 25073 5, OMA.k _ 25031 29,
    OMA.k _ 25073 11, OMA.k _ 25097 2, OMA.k _ 25097 5, OMA.k _ 25087 13, OMA.k _ 25097 11,
    OMA.k _ 25121 2, OMA.k _ 25127 2, OMA.k _ 25127 5, OMA.k _ 25121 11, OMA.k _ 25127 11,
    OMA.k _ 25121 17, OMA.k _ 25147 7, OMA.k _ 25163 2, OMA.k _ 25169 2, OMA.k _ 25169 5,
    OMA.k _ 25171 7, OMA.k _ 25169 11, OMA.k _ 25183 7, OMA.k _ 25189 7, OMA.k _ 25183 13,
    OMA.k _ 25189 13, OMA.k _ 25183 19, OMA.k _ 25189 19, OMA.k _ 25229 2, OMA.k _ 25229 5,
    OMA.k _ 25219 13, OMA.k _ 25247 2, OMA.k _ 25253 2, OMA.k _ 25253 5, OMA.k _ 25247 11,
    OMA.k _ 25261 7, OMA.k _ 25247 17, OMA.k _ 25261 13, OMA.k _ 25247 23, OMA.k _ 25261 19,
    OMA.k _ 25301 2, OMA.k _ 25307 2, OMA.k _ 25307 5, OMA.k _ 25309 7, OMA.k _ 25307 11,
    OMA.k _ 25321 7, OMA.k _ 25307 17, OMA.k _ 25343 2, OMA.k _ 25349 2, OMA.k _ 25349 5,
    OMA.k _ 25343 11, OMA.k _ 25367 2, OMA.k _ 25373 2, OMA.k _ 25373 5, OMA.k _ 25367 11,
    OMA.k _ 25391 2, OMA.k _ 25391 5, OMA.k _ 25373 17, OMA.k _ 25409 2, OMA.k _ 25409 5,
    OMA.k _ 25411 7, OMA.k _ 25409 11, OMA.k _ 25423 7, OMA.k _ 25439 2, OMA.k _ 25439 5,
    OMA.k _ 25409 23, OMA.k _ 25457 2, OMA.k _ 25463 2, OMA.k _ 25469 2, OMA.k _ 25469 5,
    OMA.k _ 25471 7, OMA.k _ 25469 11, OMA.k _ 25471 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C25501 : ∀ N : ℕ, 25501 ≤ N → N ≤ 26000 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 25469 17, OMA.k _ 25471 19, OMA.k _ 25469 23, OMA.k _ 25463 29, OMA.k _ 25523 2,
    OMA.k _ 25523 5, OMA.k _ 25457 41, OMA.k _ 25541 2, OMA.k _ 25541 5, OMA.k _ 25523 17,
    OMA.k _ 25541 11, OMA.k _ 25523 23, OMA.k _ 25561 7, OMA.k _ 25577 2, OMA.k _ 25583 2,
    OMA.k _ 25589 2, OMA.k _ 25589 5, OMA.k _ 25601 2, OMA.k _ 25601 5, OMA.k _ 25603 7,
    OMA.k _ 25609 7, OMA.k _ 25603 13, OMA.k _ 25621 7, OMA.k _ 25603 19, OMA.k _ 25643 2,
    OMA.k _ 25643 5, OMA.k _ 25633 13, OMA.k _ 25643 11, OMA.k _ 25667 2, OMA.k _ 25673 2,
    OMA.k _ 25679 2, OMA.k _ 25679 5, OMA.k _ 25673 11, OMA.k _ 25679 11, OMA.k _ 25703 2,
    OMA.k _ 25703 5, OMA.k _ 25693 13, OMA.k _ 25703 11, OMA.k _ 25717 7, OMA.k _ 25733 2,
    OMA.k _ 25733 5, OMA.k _ 25703 23, OMA.k _ 25741 7, OMA.k _ 25747 7, OMA.k _ 25763 2,
    OMA.k _ 25763 5, OMA.k _ 25741 19, OMA.k _ 25771 7, OMA.k _ 25733 29, OMA.k _ 25793 2,
    OMA.k _ 25799 2, OMA.k _ 25799 5, OMA.k _ 25801 7, OMA.k _ 25799 11, OMA.k _ 25801 13,
    OMA.k _ 25819 7, OMA.k _ 25801 19, OMA.k _ 25841 2, OMA.k _ 25847 2, OMA.k _ 25847 5,
    OMA.k _ 25849 7, OMA.k _ 25847 11, OMA.k _ 25849 13, OMA.k _ 25867 7, OMA.k _ 25873 7,
    OMA.k _ 25889 2, OMA.k _ 25889 5, OMA.k _ 25867 19, OMA.k _ 25889 11, OMA.k _ 25913 2,
    OMA.k _ 25919 2, OMA.k _ 25919 5, OMA.k _ 25931 2, OMA.k _ 25931 5, OMA.k _ 25943 2,
    OMA.k _ 25943 5, OMA.k _ 25933 13, OMA.k _ 25951 7, OMA.k _ 25933 19, OMA.k _ 25951 13,
    OMA.k _ 25969 7, OMA.k _ 25951 19, OMA.k _ 25981 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C26001 : ∀ N : ℕ, 26001 ≤ N → N ≤ 26500 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 25997 2, OMA.k _ 26003 2, OMA.k _ 26003 5, OMA.k _ 25997 11, OMA.k _ 26021 2,
    OMA.k _ 26021 5, OMA.k _ 26003 17, OMA.k _ 26029 7, OMA.k _ 26003 23, OMA.k _ 26041 7,
    OMA.k _ 26003 29, OMA.k _ 26053 7, OMA.k _ 25999 37, OMA.k _ 26053 13, OMA.k _ 26003 41,
    OMA.k _ 26053 19, OMA.k _ 26083 7, OMA.k _ 26099 2, OMA.k _ 26099 5, OMA.k _ 26111 2,
    OMA.k _ 26111 5, OMA.k _ 26113 7, OMA.k _ 26119 7, OMA.k _ 26113 13, OMA.k _ 26141 2,
    OMA.k _ 26141 5, OMA.k _ 26153 2, OMA.k _ 26153 5, OMA.k _ 26111 29, OMA.k _ 26171 2,
    OMA.k _ 26177 2, OMA.k _ 26183 2, OMA.k _ 26189 2, OMA.k _ 26189 5, OMA.k _ 26183 11,
    OMA.k _ 26189 11, OMA.k _ 26203 7, OMA.k _ 26209 7, OMA.k _ 26203 13, OMA.k _ 26209 13,
    OMA.k _ 26237 2, OMA.k _ 26237 5, OMA.k _ 26249 2, OMA.k _ 26249 5, OMA.k _ 26261 2,
    OMA.k _ 26267 2, OMA.k _ 26267 5, OMA.k _ 26261 11, OMA.k _ 26267 11, OMA.k _ 26261 17,
    OMA.k _ 26297 2, OMA.k _ 26297 5, OMA.k _ 26309 2, OMA.k _ 26309 5, OMA.k _ 26321 2,
    OMA.k _ 26321 5, OMA.k _ 26263 37, OMA.k _ 26339 2, OMA.k _ 26339 5, OMA.k _ 26321 17,
    OMA.k _ 26357 2, OMA.k _ 26357 5, OMA.k _ 26347 13, OMA.k _ 26357 11, OMA.k _ 26371 7,
    OMA.k _ 26387 2, OMA.k _ 26393 2, OMA.k _ 26399 2, OMA.k _ 26399 5, OMA.k _ 26393 11,
    OMA.k _ 26417 2, OMA.k _ 26423 2, OMA.k _ 26423 5, OMA.k _ 26417 11, OMA.k _ 26431 7,
    OMA.k _ 26437 7, OMA.k _ 26431 13, OMA.k _ 26459 2, OMA.k _ 26459 5, OMA.k _ 26449 13,
    OMA.k _ 26459 11, OMA.k _ 26449 19, OMA.k _ 26489 2, OMA.k _ 26489 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C26501 : ∀ N : ℕ, 26501 ≤ N → N ≤ 27000 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 26501 2, OMA.k _ 26501 5, OMA.k _ 26513 2, OMA.k _ 26513 5, OMA.k _ 26423 53,
    OMA.k _ 26513 11, OMA.k _ 26479 31, OMA.k _ 26513 17, OMA.k _ 26539 7, OMA.k _ 26513 23,
    OMA.k _ 26561 2, OMA.k _ 26561 5, OMA.k _ 26573 2, OMA.k _ 26573 5, OMA.k _ 26431 79,
    OMA.k _ 26591 2, OMA.k _ 26597 2, OMA.k _ 26597 5, OMA.k _ 26591 11, OMA.k _ 26597 11,
    OMA.k _ 26591 17, OMA.k _ 26627 2, OMA.k _ 26633 2, OMA.k _ 26633 5, OMA.k _ 26627 11,
    OMA.k _ 26641 7, OMA.k _ 26647 7, OMA.k _ 26641 13, OMA.k _ 26669 2, OMA.k _ 26669 5,
    OMA.k _ 26681 2, OMA.k _ 26687 2, OMA.k _ 26693 2, OMA.k _ 26699 2, OMA.k _ 26699 5,
    OMA.k _ 26711 2, OMA.k _ 26717 2, OMA.k _ 26723 2, OMA.k _ 26729 2, OMA.k _ 26729 5,
    OMA.k _ 26731 7, OMA.k _ 26737 7, OMA.k _ 26731 13, OMA.k _ 26759 2, OMA.k _ 26759 5,
    OMA.k _ 26737 19, OMA.k _ 26777 2, OMA.k _ 26783 2, OMA.k _ 26783 5, OMA.k _ 26777 11,
    OMA.k _ 26801 2, OMA.k _ 26801 5, OMA.k _ 26813 2, OMA.k _ 26813 5, OMA.k _ 26783 23,
    OMA.k _ 26821 7, OMA.k _ 26783 29, OMA.k _ 26833 7, OMA.k _ 26849 2, OMA.k _ 26849 5,
    OMA.k _ 26861 2, OMA.k _ 26861 5, OMA.k _ 26863 7, OMA.k _ 26879 2, OMA.k _ 26879 5,
    OMA.k _ 26891 2, OMA.k _ 26891 5, OMA.k _ 26903 2, OMA.k _ 26903 5, OMA.k _ 26893 13,
    OMA.k _ 26921 2, OMA.k _ 26927 2, OMA.k _ 26927 5, OMA.k _ 26921 11, OMA.k _ 26927 11,
    OMA.k _ 26951 2, OMA.k _ 26951 5, OMA.k _ 26953 7, OMA.k _ 26959 7, OMA.k _ 26953 13,
    OMA.k _ 26981 2, OMA.k _ 26987 2, OMA.k _ 26993 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C27001 : ∀ N : ℕ, 27001 ≤ N → N ≤ 27500 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 26993 5, OMA.k _ 26987 11, OMA.k _ 27011 2, OMA.k _ 27017 2, OMA.k _ 27017 5,
    OMA.k _ 27011 11, OMA.k _ 27017 11, OMA.k _ 27031 7, OMA.k _ 27017 17, OMA.k _ 27043 7,
    OMA.k _ 27059 2, OMA.k _ 27059 5, OMA.k _ 27061 7, OMA.k _ 27077 2, OMA.k _ 27077 5,
    OMA.k _ 27067 13, OMA.k _ 27077 11, OMA.k _ 27091 7, OMA.k _ 27107 2, OMA.k _ 27107 5,
    OMA.k _ 27109 7, OMA.k _ 27107 11, OMA.k _ 27109 13, OMA.k _ 27127 7, OMA.k _ 27143 2,
    OMA.k _ 27143 5, OMA.k _ 27077 41, OMA.k _ 27143 11, OMA.k _ 27109 31, OMA.k _ 27143 17,
    OMA.k _ 27179 2, OMA.k _ 27179 5, OMA.k _ 27191 2, OMA.k _ 27197 2, OMA.k _ 27197 5,
    OMA.k _ 27191 11, OMA.k _ 27197 11, OMA.k _ 27211 7, OMA.k _ 27197 17, OMA.k _ 27211 13,
    OMA.k _ 27239 2, OMA.k _ 27239 5, OMA.k _ 27241 7, OMA.k _ 27239 11, OMA.k _ 27253 7,
    OMA.k _ 27259 7, OMA.k _ 27253 13, OMA.k _ 27281 2, OMA.k _ 27281 5, OMA.k _ 27283 7,
    OMA.k _ 27299 2, OMA.k _ 27299 5, OMA.k _ 27281 17, OMA.k _ 27299 11, OMA.k _ 27281 23,
    OMA.k _ 27329 2, OMA.k _ 27329 5, OMA.k _ 27299 23, OMA.k _ 27337 7, OMA.k _ 27299 29,
    OMA.k _ 27337 13, OMA.k _ 27283 43, OMA.k _ 27361 7, OMA.k _ 27367 7, OMA.k _ 27361 13,
    OMA.k _ 27367 13, OMA.k _ 27361 19, OMA.k _ 27367 19, OMA.k _ 27407 2, OMA.k _ 27407 5,
    OMA.k _ 27409 7, OMA.k _ 27407 11, OMA.k _ 27431 2, OMA.k _ 27437 2, OMA.k _ 27437 5,
    OMA.k _ 27449 2, OMA.k _ 27449 5, OMA.k _ 27431 17, OMA.k _ 27457 7, OMA.k _ 27431 23,
    OMA.k _ 27479 2, OMA.k _ 27479 5, OMA.k _ 27481 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C27501 : ∀ N : ℕ, 27501 ≤ N → N ≤ 28000 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 27487 7, OMA.k _ 27481 13, OMA.k _ 27509 2, OMA.k _ 27509 5, OMA.k _ 27487 19,
    OMA.k _ 27527 2, OMA.k _ 27527 5, OMA.k _ 27539 2, OMA.k _ 27539 5, OMA.k _ 27551 2,
    OMA.k _ 27551 5, OMA.k _ 27541 13, OMA.k _ 27551 11, OMA.k _ 27541 19, OMA.k _ 27581 2,
    OMA.k _ 27581 5, OMA.k _ 27583 7, OMA.k _ 27581 11, OMA.k _ 27583 13, OMA.k _ 27611 2,
    OMA.k _ 27617 2, OMA.k _ 27617 5, OMA.k _ 27611 11, OMA.k _ 27617 11, OMA.k _ 27631 7,
    OMA.k _ 27647 2, OMA.k _ 27653 2, OMA.k _ 27653 5, OMA.k _ 27647 11, OMA.k _ 27653 11,
    OMA.k _ 27647 17, OMA.k _ 27673 7, OMA.k _ 27689 2, OMA.k _ 27689 5, OMA.k _ 27701 2,
    OMA.k _ 27701 5, OMA.k _ 27691 13, OMA.k _ 27701 11, OMA.k _ 27691 19, OMA.k _ 27701 17,
    OMA.k _ 27737 2, OMA.k _ 27743 2, OMA.k _ 27749 2, OMA.k _ 27749 5, OMA.k _ 27751 7,
    OMA.k _ 27767 2, OMA.k _ 27773 2, OMA.k _ 27779 2, OMA.k _ 27779 5, OMA.k _ 27791 2,
    OMA.k _ 27791 5, OMA.k _ 27803 2, OMA.k _ 27809 2, OMA.k _ 27809 5, OMA.k _ 27803 11,
    OMA.k _ 27827 2, OMA.k _ 27827 5, OMA.k _ 27817 13, OMA.k _ 27827 11, OMA.k _ 27851 2,
    OMA.k _ 27851 5, OMA.k _ 27809 29, OMA.k _ 27851 11, OMA.k _ 27817 31, OMA.k _ 27851 17,
    OMA.k _ 27817 37, OMA.k _ 27893 2, OMA.k _ 27893 5, OMA.k _ 27883 13, OMA.k _ 27901 7,
    OMA.k _ 27917 2, OMA.k _ 27917 5, OMA.k _ 27919 7, OMA.k _ 27917 11, OMA.k _ 27941 2,
    OMA.k _ 27947 2, OMA.k _ 27953 2, OMA.k _ 27953 5, OMA.k _ 27947 11, OMA.k _ 27961 7,
    OMA.k _ 27967 7, OMA.k _ 27983 2, OMA.k _ 27983 5, OMA.k _ 27961 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C28001 : ∀ N : ℕ, 28001 ≤ N → N ≤ 28500 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 28001 2, OMA.k _ 28001 5, OMA.k _ 27983 17, OMA.k _ 28019 2, OMA.k _ 28019 5,
    OMA.k _ 28031 2, OMA.k _ 28031 5, OMA.k _ 28001 23, OMA.k _ 28031 11, OMA.k _ 28001 29,
    OMA.k _ 28051 7, OMA.k _ 28057 7, OMA.k _ 28051 13, OMA.k _ 28069 7, OMA.k _ 28051 19,
    OMA.k _ 28081 7, OMA.k _ 28097 2, OMA.k _ 28097 5, OMA.k _ 28109 2, OMA.k _ 28109 5,
    OMA.k _ 28111 7, OMA.k _ 28109 11, OMA.k _ 28123 7, OMA.k _ 28109 17, OMA.k _ 28123 13,
    OMA.k _ 28151 2, OMA.k _ 28151 5, OMA.k _ 28163 2, OMA.k _ 28163 5, OMA.k _ 28097 41,
    OMA.k _ 28181 2, OMA.k _ 28181 5, OMA.k _ 28183 7, OMA.k _ 28181 11, OMA.k _ 28183 13,
    OMA.k _ 28211 2, OMA.k _ 28211 5, OMA.k _ 28201 13, OMA.k _ 28229 2, OMA.k _ 28229 5,
    OMA.k _ 28219 13, OMA.k _ 28229 11, OMA.k _ 28219 19, OMA.k _ 28229 17, OMA.k _ 28211 29,
    OMA.k _ 28229 23, OMA.k _ 28277 2, OMA.k _ 28283 2, OMA.k _ 28289 2, OMA.k _ 28289 5,
    OMA.k _ 28283 11, OMA.k _ 28307 2, OMA.k _ 28307 5, OMA.k _ 28319 2, OMA.k _ 28319 5,
    OMA.k _ 28309 13, OMA.k _ 28319 11, OMA.k _ 28309 19, OMA.k _ 28349 2, OMA.k _ 28349 5,
    OMA.k _ 28351 7, OMA.k _ 28349 11, OMA.k _ 28351 13, OMA.k _ 28349 17, OMA.k _ 28351 19,
    OMA.k _ 28349 23, OMA.k _ 28387 7, OMA.k _ 28403 2, OMA.k _ 28409 2, OMA.k _ 28409 5,
    OMA.k _ 28411 7, OMA.k _ 28409 11, OMA.k _ 28433 2, OMA.k _ 28439 2, OMA.k _ 28439 5,
    OMA.k _ 28433 11, OMA.k _ 28447 7, OMA.k _ 28463 2, OMA.k _ 28463 5, OMA.k _ 28433 23,
    OMA.k _ 28463 11, OMA.k _ 28477 7, OMA.k _ 28493 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C28501 : ∀ N : ℕ, 28501 ≤ N → N ≤ 29000 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 28499 2, OMA.k _ 28499 5, OMA.k _ 28493 11, OMA.k _ 28517 2, OMA.k _ 28517 5,
    OMA.k _ 28499 17, OMA.k _ 28517 11, OMA.k _ 28541 2, OMA.k _ 28547 2, OMA.k _ 28547 5,
    OMA.k _ 28559 2, OMA.k _ 28559 5, OMA.k _ 28571 2, OMA.k _ 28571 5, OMA.k _ 28573 7,
    OMA.k _ 28579 7, OMA.k _ 28573 13, OMA.k _ 28591 7, OMA.k _ 28607 2, OMA.k _ 28607 5,
    OMA.k _ 28619 2, OMA.k _ 28619 5, OMA.k _ 28631 2, OMA.k _ 28631 5, OMA.k _ 28643 2,
    OMA.k _ 28649 2, OMA.k _ 28649 5, OMA.k _ 28661 2, OMA.k _ 28661 5, OMA.k _ 28663 7,
    OMA.k _ 28669 7, OMA.k _ 28663 13, OMA.k _ 28669 13, OMA.k _ 28697 2, OMA.k _ 28703 2,
    OMA.k _ 28703 5, OMA.k _ 28697 11, OMA.k _ 28711 7, OMA.k _ 28697 17, OMA.k _ 28723 7,
    OMA.k _ 28729 7, OMA.k _ 28723 13, OMA.k _ 28751 2, OMA.k _ 28751 5, OMA.k _ 28753 7,
    OMA.k _ 28759 7, OMA.k _ 28753 13, OMA.k _ 28771 7, OMA.k _ 28753 19, OMA.k _ 28793 2,
    OMA.k _ 28793 5, OMA.k _ 28771 19, OMA.k _ 28793 11, OMA.k _ 28817 2, OMA.k _ 28817 5,
    OMA.k _ 28807 13, OMA.k _ 28817 11, OMA.k _ 28807 19, OMA.k _ 28837 7, OMA.k _ 28843 7,
    OMA.k _ 28859 2, OMA.k _ 28859 5, OMA.k _ 28871 2, OMA.k _ 28871 5, OMA.k _ 28813 37,
    OMA.k _ 28879 7, OMA.k _ 28837 31, OMA.k _ 28901 2, OMA.k _ 28901 5, OMA.k _ 28879 19,
    OMA.k _ 28909 7, OMA.k _ 28871 29, OMA.k _ 28921 7, OMA.k _ 28927 7, OMA.k _ 28933 7,
    OMA.k _ 28949 2, OMA.k _ 28949 5, OMA.k _ 28961 2, OMA.k _ 28961 5, OMA.k _ 28871 53,
    OMA.k _ 28979 2, OMA.k _ 28979 5, OMA.k _ 28961 17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C29001 : ∀ N : ℕ, 29001 ≤ N → N ≤ 29500 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 28979 11, OMA.k _ 28961 23, OMA.k _ 29009 2, OMA.k _ 29009 5, OMA.k _ 29021 2,
    OMA.k _ 29027 2, OMA.k _ 29033 2, OMA.k _ 29033 5, OMA.k _ 29027 11, OMA.k _ 29033 11,
    OMA.k _ 29027 17, OMA.k _ 29063 2, OMA.k _ 29063 5, OMA.k _ 29033 23, OMA.k _ 29063 11,
    OMA.k _ 29077 7, OMA.k _ 29063 17, OMA.k _ 29077 13, OMA.k _ 29063 23, OMA.k _ 29101 7,
    OMA.k _ 29063 29, OMA.k _ 29123 2, OMA.k _ 29129 2, OMA.k _ 29129 5, OMA.k _ 29131 7,
    OMA.k _ 29147 2, OMA.k _ 29153 2, OMA.k _ 29153 5, OMA.k _ 29147 11, OMA.k _ 29153 11,
    OMA.k _ 29167 7, OMA.k _ 29173 7, OMA.k _ 29179 7, OMA.k _ 29173 13, OMA.k _ 29201 2,
    OMA.k _ 29207 2, OMA.k _ 29207 5, OMA.k _ 29209 7, OMA.k _ 29207 11, OMA.k _ 29231 2,
    OMA.k _ 29231 5, OMA.k _ 29243 2, OMA.k _ 29243 5, OMA.k _ 29221 19, OMA.k _ 29251 7,
    OMA.k _ 29209 31, OMA.k _ 29251 13, OMA.k _ 29269 7, OMA.k _ 29251 19, OMA.k _ 29269 13,
    OMA.k _ 29297 2, OMA.k _ 29303 2, OMA.k _ 29303 5, OMA.k _ 29297 11, OMA.k _ 29311 7,
    OMA.k _ 29327 2, OMA.k _ 29333 2, OMA.k _ 29339 2, OMA.k _ 29339 5, OMA.k _ 29333 11,
    OMA.k _ 29347 7, OMA.k _ 29363 2, OMA.k _ 29363 5, OMA.k _ 29333 23, OMA.k _ 29363 11,
    OMA.k _ 29387 2, OMA.k _ 29387 5, OMA.k _ 29399 2, OMA.k _ 29399 5, OMA.k _ 29411 2,
    OMA.k _ 29411 5, OMA.k _ 29423 2, OMA.k _ 29429 2, OMA.k _ 29429 5, OMA.k _ 29423 11,
    OMA.k _ 29437 7, OMA.k _ 29453 2, OMA.k _ 29453 5, OMA.k _ 29443 13, OMA.k _ 29453 11,
    OMA.k _ 29443 19, OMA.k _ 29483 2, OMA.k _ 29483 5, OMA.k _ 29473 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C29501 : ∀ N : ℕ, 29501 ≤ N → N ≤ 30000 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 29501 2, OMA.k _ 29501 5, OMA.k _ 29483 17, OMA.k _ 29501 11, OMA.k _ 29483 23,
    OMA.k _ 29531 2, OMA.k _ 29537 2, OMA.k _ 29537 5, OMA.k _ 29531 11, OMA.k _ 29537 11,
    OMA.k _ 29531 17, OMA.k _ 29567 2, OMA.k _ 29573 2, OMA.k _ 29573 5, OMA.k _ 29567 11,
    OMA.k _ 29581 7, OMA.k _ 29587 7, OMA.k _ 29581 13, OMA.k _ 29599 7, OMA.k _ 29581 19,
    OMA.k _ 29611 7, OMA.k _ 29573 29, OMA.k _ 29633 2, OMA.k _ 29633 5, OMA.k _ 29611 19,
    OMA.k _ 29641 7, OMA.k _ 29599 31, OMA.k _ 29663 2, OMA.k _ 29669 2, OMA.k _ 29669 5,
    OMA.k _ 29671 7, OMA.k _ 29669 11, OMA.k _ 29683 7, OMA.k _ 29669 17, OMA.k _ 29683 13,
    OMA.k _ 29669 23, OMA.k _ 29717 2, OMA.k _ 29723 2, OMA.k _ 29723 5, OMA.k _ 29717 11,
    OMA.k _ 29741 2, OMA.k _ 29741 5, OMA.k _ 29753 2, OMA.k _ 29759 2, OMA.k _ 29759 5,
    OMA.k _ 29761 7, OMA.k _ 29759 11, OMA.k _ 29761 13, OMA.k _ 29789 2, OMA.k _ 29789 5,
    OMA.k _ 29759 23, OMA.k _ 29789 11, OMA.k _ 29803 7, OMA.k _ 29819 2, OMA.k _ 29819 5,
    OMA.k _ 29789 23, OMA.k _ 29837 2, OMA.k _ 29837 5, OMA.k _ 29819 17, OMA.k _ 29837 11,
    OMA.k _ 29851 7, OMA.k _ 29867 2, OMA.k _ 29873 2, OMA.k _ 29879 2, OMA.k _ 29879 5,
    OMA.k _ 29881 7, OMA.k _ 29879 11, OMA.k _ 29881 13, OMA.k _ 29879 17, OMA.k _ 29881 19,
    OMA.k _ 29921 2, OMA.k _ 29927 2, OMA.k _ 29927 5, OMA.k _ 29921 11, OMA.k _ 29927 11,
    OMA.k _ 29921 17, OMA.k _ 29947 7, OMA.k _ 29921 23, OMA.k _ 29959 7, OMA.k _ 29921 29,
    OMA.k _ 29959 13, OMA.k _ 29917 37, OMA.k _ 29983 7]

end OMA.Sol_oeis_a185091_R2_H2_R1_H2_R1_H2

open OMA.Sol_oeis_a185091_R2_H2_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a185091_R2_H2_R1_H2_R1.H2 := by
  intro N h1 h2 x0 x1
  by_cases c20001 : N ≤ 20500
  · exact C20001 N (by omega) c20001 x0 x1
  by_cases c20501 : N ≤ 21000
  · exact C20501 N (by omega) c20501 x0 x1
  by_cases c21001 : N ≤ 21500
  · exact C21001 N (by omega) c21001 x0 x1
  by_cases c21501 : N ≤ 22000
  · exact C21501 N (by omega) c21501 x0 x1
  by_cases c22001 : N ≤ 22500
  · exact C22001 N (by omega) c22001 x0 x1
  by_cases c22501 : N ≤ 23000
  · exact C22501 N (by omega) c22501 x0 x1
  by_cases c23001 : N ≤ 23500
  · exact C23001 N (by omega) c23001 x0 x1
  by_cases c23501 : N ≤ 24000
  · exact C23501 N (by omega) c23501 x0 x1
  by_cases c24001 : N ≤ 24500
  · exact C24001 N (by omega) c24001 x0 x1
  by_cases c24501 : N ≤ 25000
  · exact C24501 N (by omega) c24501 x0 x1
  by_cases c25001 : N ≤ 25500
  · exact C25001 N (by omega) c25001 x0 x1
  by_cases c25501 : N ≤ 26000
  · exact C25501 N (by omega) c25501 x0 x1
  by_cases c26001 : N ≤ 26500
  · exact C26001 N (by omega) c26001 x0 x1
  by_cases c26501 : N ≤ 27000
  · exact C26501 N (by omega) c26501 x0 x1
  by_cases c27001 : N ≤ 27500
  · exact C27001 N (by omega) c27001 x0 x1
  by_cases c27501 : N ≤ 28000
  · exact C27501 N (by omega) c27501 x0 x1
  by_cases c28001 : N ≤ 28500
  · exact C28001 N (by omega) c28001 x0 x1
  by_cases c28501 : N ≤ 29000
  · exact C28501 N (by omega) c28501 x0 x1
  by_cases c29001 : N ≤ 29500
  · exact C29001 N (by omega) c29001 x0 x1
  exact C29501 N (by omega) h2 x0 x1
