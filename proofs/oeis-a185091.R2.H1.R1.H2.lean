import OMAReductions.R_oeis_a185091_R2_H1_R1
import Mathlib

open  OMA.R_oeis_a185091_R2_H1_R1 in
theorem OMA.k (N p q : ℕ) (h : p.Prime ∧ q.Prime ∧ N = p + 2 * q := by refine ⟨by norm_num, by norm_num, by norm_num⟩) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := ⟨p, q, h⟩


namespace OMA.Sol_oeis_a185091_R2_H1_R1_H2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C20001 : ∀ N : ℕ, 20001 ≤ N → N ≤ 20500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 19997 3, OMA.k _ 19991 7, OMA.k _ 19963 23, OMA.k _ 19997 7, OMA.k _ 20011 2,
    OMA.k _ 20011 3, OMA.k _ 20011 5, OMA.k _ 19997 13, OMA.k _ 20023 2, OMA.k _ 20023 3,
    OMA.k _ 20029 2, OMA.k _ 20029 3, OMA.k _ 20029 5, OMA.k _ 19979 31, OMA.k _ 20023 11,
    OMA.k _ 20021 13, OMA.k _ 20047 2, OMA.k _ 20047 3, OMA.k _ 20051 3, OMA.k _ 20021 19,
    OMA.k _ 20029 17, OMA.k _ 20051 7, OMA.k _ 20063 3, OMA.k _ 19997 37, OMA.k _ 20071 2,
    OMA.k _ 20071 3, OMA.k _ 20071 5, OMA.k _ 20021 31, OMA.k _ 20029 29, OMA.k _ 20063 13,
    OMA.k _ 20089 2, OMA.k _ 20089 3, OMA.k _ 20089 5, OMA.k _ 20063 19, OMA.k _ 20101 2,
    OMA.k _ 20101 3, OMA.k _ 20107 2, OMA.k _ 20107 3, OMA.k _ 20113 2, OMA.k _ 20113 3,
    OMA.k _ 20117 3, OMA.k _ 20063 31, OMA.k _ 20123 3, OMA.k _ 20117 7, OMA.k _ 20129 3,
    OMA.k _ 20123 7, OMA.k _ 20107 17, OMA.k _ 20129 7, OMA.k _ 20143 2, OMA.k _ 20143 3,
    OMA.k _ 20149 2, OMA.k _ 20149 3, OMA.k _ 20149 5, OMA.k _ 20147 7, OMA.k _ 20161 2,
    OMA.k _ 20161 3, OMA.k _ 20161 5, OMA.k _ 20147 13, OMA.k _ 20173 2, OMA.k _ 20173 3,
    OMA.k _ 20177 3, OMA.k _ 20147 19, OMA.k _ 20183 3, OMA.k _ 20177 7, OMA.k _ 20173 11,
    OMA.k _ 20183 7, OMA.k _ 20143 29, OMA.k _ 20177 13, OMA.k _ 20201 3, OMA.k _ 20183 13,
    OMA.k _ 20107 53, OMA.k _ 20201 7, OMA.k _ 20173 23, OMA.k _ 20183 19, OMA.k _ 20219 3,
    OMA.k _ 20201 13, OMA.k _ 20173 29, OMA.k _ 20219 7, OMA.k _ 20233 2, OMA.k _ 20233 3,
    OMA.k _ 20233 5, OMA.k _ 20231 7, OMA.k _ 20143 53, OMA.k _ 20177 37, OMA.k _ 20249 3,
    OMA.k _ 20231 13, OMA.k _ 20143 59, OMA.k _ 20249 7, OMA.k _ 20261 3, OMA.k _ 20231 19,
    OMA.k _ 20269 2, OMA.k _ 20269 3, OMA.k _ 20269 5, OMA.k _ 20219 31, OMA.k _ 20143 71,
    OMA.k _ 20261 13, OMA.k _ 20287 2, OMA.k _ 20287 3, OMA.k _ 20287 5, OMA.k _ 20261 19,
    OMA.k _ 20297 3, OMA.k _ 20231 37, OMA.k _ 20287 11, OMA.k _ 20297 7, OMA.k _ 20269 23,
    OMA.k _ 20231 43, OMA.k _ 20287 17, OMA.k _ 20297 13, OMA.k _ 20323 2, OMA.k _ 20323 3,
    OMA.k _ 20327 3, OMA.k _ 20297 19, OMA.k _ 20333 3, OMA.k _ 20327 7, OMA.k _ 20341 2,
    OMA.k _ 20341 3, OMA.k _ 20347 2, OMA.k _ 20347 3, OMA.k _ 20353 2, OMA.k _ 20353 3,
    OMA.k _ 20359 2, OMA.k _ 20359 3, OMA.k _ 20359 5, OMA.k _ 20357 7, OMA.k _ 20369 3,
    OMA.k _ 20231 73, OMA.k _ 20359 11, OMA.k _ 20369 7, OMA.k _ 20353 17, OMA.k _ 20327 31,
    OMA.k _ 20389 2, OMA.k _ 20389 3, OMA.k _ 20393 3, OMA.k _ 20327 37, OMA.k _ 20399 3,
    OMA.k _ 20393 7, OMA.k _ 20407 2, OMA.k _ 20407 3, OMA.k _ 20411 3, OMA.k _ 20393 13,
    OMA.k _ 20389 17, OMA.k _ 20411 7, OMA.k _ 20407 11, OMA.k _ 20393 19, OMA.k _ 20431 2,
    OMA.k _ 20431 3, OMA.k _ 20431 5, OMA.k _ 20369 37, OMA.k _ 20443 2, OMA.k _ 20443 3,
    OMA.k _ 20443 5, OMA.k _ 20441 7, OMA.k _ 20353 53, OMA.k _ 20399 31, OMA.k _ 20443 11,
    OMA.k _ 20441 13, OMA.k _ 20389 41, OMA.k _ 20411 31, OMA.k _ 20443 17, OMA.k _ 20441 19,
    OMA.k _ 20479 2, OMA.k _ 20479 3, OMA.k _ 20483 3, OMA.k _ 20477 7, OMA.k _ 20389 53,
    OMA.k _ 20483 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C20501 : ∀ N : ℕ, 20501 ≤ N → N ≤ 21000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 20479 11, OMA.k _ 20477 13, OMA.k _ 20389 59, OMA.k _ 20483 13, OMA.k _ 20509 2,
    OMA.k _ 20509 3, OMA.k _ 20509 5, OMA.k _ 20507 7, OMA.k _ 20521 2, OMA.k _ 20521 3,
    OMA.k _ 20521 5, OMA.k _ 20507 13, OMA.k _ 20533 2, OMA.k _ 20533 3, OMA.k _ 20533 5,
    OMA.k _ 20507 19, OMA.k _ 20543 3, OMA.k _ 20477 37, OMA.k _ 20551 2, OMA.k _ 20551 3,
    OMA.k _ 20551 5, OMA.k _ 20549 7, OMA.k _ 20563 2, OMA.k _ 20563 3, OMA.k _ 20563 5,
    OMA.k _ 20549 13, OMA.k _ 20533 23, OMA.k _ 20543 19, OMA.k _ 20563 11, OMA.k _ 20549 19,
    OMA.k _ 20533 29, OMA.k _ 20507 43, OMA.k _ 20593 2, OMA.k _ 20593 3, OMA.k _ 20599 2,
    OMA.k _ 20599 3, OMA.k _ 20599 5, OMA.k _ 20549 31, OMA.k _ 20611 2, OMA.k _ 20611 3,
    OMA.k _ 20611 5, OMA.k _ 20549 37, OMA.k _ 20593 17, OMA.k _ 20543 43, OMA.k _ 20627 3,
    OMA.k _ 20549 43, OMA.k _ 20593 23, OMA.k _ 20627 7, OMA.k _ 20641 2, OMA.k _ 20641 3,
    OMA.k _ 20641 5, OMA.k _ 20639 7, OMA.k _ 20611 23, OMA.k _ 20441 109, OMA.k _ 20641 11,
    OMA.k _ 20639 13, OMA.k _ 20663 3, OMA.k _ 20549 61, OMA.k _ 20641 17, OMA.k _ 20663 7,
    OMA.k _ 20599 41, OMA.k _ 20549 67, OMA.k _ 20681 3, OMA.k _ 20663 13, OMA.k _ 20611 41,
    OMA.k _ 20681 7, OMA.k _ 20693 3, OMA.k _ 20663 19, OMA.k _ 20611 47, OMA.k _ 20693 7,
    OMA.k _ 20707 2, OMA.k _ 20707 3, OMA.k _ 20707 5, OMA.k _ 20693 13, OMA.k _ 20719 2,
    OMA.k _ 20719 3, OMA.k _ 20719 5, OMA.k _ 20717 7, OMA.k _ 20731 2, OMA.k _ 20731 3,
    OMA.k _ 20731 5, OMA.k _ 20717 13, OMA.k _ 20743 2, OMA.k _ 20743 3, OMA.k _ 20749 2,
    OMA.k _ 20749 3, OMA.k _ 20753 3, OMA.k _ 20747 7, OMA.k _ 20759 3, OMA.k _ 20753 7,
    OMA.k _ 20749 11, OMA.k _ 20759 7, OMA.k _ 20773 2, OMA.k _ 20773 3, OMA.k _ 20773 5,
    OMA.k _ 20771 7, OMA.k _ 20743 23, OMA.k _ 20753 19, OMA.k _ 20789 3, OMA.k _ 20771 13,
    OMA.k _ 20743 29, OMA.k _ 20789 7, OMA.k _ 20773 17, OMA.k _ 20771 19, OMA.k _ 20809 2,
    OMA.k _ 20809 3, OMA.k _ 20809 5, OMA.k _ 20807 7, OMA.k _ 20743 41, OMA.k _ 20789 19,
    OMA.k _ 20809 11, OMA.k _ 20807 13, OMA.k _ 20743 47, OMA.k _ 20753 43, OMA.k _ 20809 17,
    OMA.k _ 20807 19, OMA.k _ 20743 53, OMA.k _ 20789 31, OMA.k _ 20849 3, OMA.k _ 20771 43,
    OMA.k _ 20857 2, OMA.k _ 20857 3, OMA.k _ 20857 5, OMA.k _ 20807 31, OMA.k _ 20731 71,
    OMA.k _ 20849 13, OMA.k _ 20873 3, OMA.k _ 20807 37, OMA.k _ 20879 3, OMA.k _ 20873 7,
    OMA.k _ 20887 2, OMA.k _ 20887 3, OMA.k _ 20887 5, OMA.k _ 20873 13, OMA.k _ 20899 2,
    OMA.k _ 20899 3, OMA.k _ 20903 3, OMA.k _ 20897 7, OMA.k _ 20857 29, OMA.k _ 20903 7,
    OMA.k _ 20899 11, OMA.k _ 20897 13, OMA.k _ 20921 3, OMA.k _ 20903 13, OMA.k _ 20929 2,
    OMA.k _ 20929 3, OMA.k _ 20929 5, OMA.k _ 20903 19, OMA.k _ 20939 3, OMA.k _ 20921 13,
    OMA.k _ 20947 2, OMA.k _ 20947 3, OMA.k _ 20947 5, OMA.k _ 20921 19, OMA.k _ 20959 2,
    OMA.k _ 20959 3, OMA.k _ 20963 3, OMA.k _ 20897 37, OMA.k _ 20929 23, OMA.k _ 20963 7,
    OMA.k _ 20959 11, OMA.k _ 20921 31, OMA.k _ 20983 2, OMA.k _ 20983 3, OMA.k _ 20983 5,
    OMA.k _ 20981 7, OMA.k _ 20857 71]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C21001 : ∀ N : ℕ, 21001 ≤ N → N ≤ 21500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 20963 19, OMA.k _ 21001 2, OMA.k _ 21001 3, OMA.k _ 21001 5, OMA.k _ 20939 37,
    OMA.k _ 21013 2, OMA.k _ 21013 3, OMA.k _ 21019 2, OMA.k _ 21019 3, OMA.k _ 21023 3,
    OMA.k _ 21017 7, OMA.k _ 21031 2, OMA.k _ 21031 3, OMA.k _ 21031 5, OMA.k _ 21017 13,
    OMA.k _ 21013 17, OMA.k _ 21023 13, OMA.k _ 21031 11, OMA.k _ 21017 19, OMA.k _ 21013 23,
    OMA.k _ 21023 19, OMA.k _ 21061 2, OMA.k _ 21061 3, OMA.k _ 21067 2, OMA.k _ 21067 3,
    OMA.k _ 21067 5, OMA.k _ 21017 31, OMA.k _ 21061 11, OMA.k _ 21059 13, OMA.k _ 21067 11,
    OMA.k _ 21017 37, OMA.k _ 21089 3, OMA.k _ 21059 19, OMA.k _ 21067 17, OMA.k _ 21089 7,
    OMA.k _ 21101 3, OMA.k _ 21023 43, OMA.k _ 21107 3, OMA.k _ 21101 7, OMA.k _ 21061 29,
    OMA.k _ 21107 7, OMA.k _ 21121 2, OMA.k _ 21121 3, OMA.k _ 21121 5, OMA.k _ 21107 13,
    OMA.k _ 21031 53, OMA.k _ 21101 19, OMA.k _ 21139 2, OMA.k _ 21139 3, OMA.k _ 21143 3,
    OMA.k _ 21089 31, OMA.k _ 21149 3, OMA.k _ 21143 7, OMA.k _ 21157 2, OMA.k _ 21157 3,
    OMA.k _ 21163 2, OMA.k _ 21163 3, OMA.k _ 21169 2, OMA.k _ 21169 3, OMA.k _ 21169 5,
    OMA.k _ 21143 19, OMA.k _ 21179 3, OMA.k _ 21149 19, OMA.k _ 21187 2, OMA.k _ 21187 3,
    OMA.k _ 21193 2, OMA.k _ 21193 3, OMA.k _ 21193 5, OMA.k _ 21191 7, OMA.k _ 21187 11,
    OMA.k _ 21149 31, OMA.k _ 21211 2, OMA.k _ 21211 3, OMA.k _ 21211 5, OMA.k _ 21149 37,
    OMA.k _ 21221 3, OMA.k _ 21191 19, OMA.k _ 21227 3, OMA.k _ 21221 7, OMA.k _ 21193 23,
    OMA.k _ 21227 7, OMA.k _ 21211 17, OMA.k _ 21221 13, OMA.k _ 21247 2, OMA.k _ 21247 3,
    OMA.k _ 21247 5, OMA.k _ 21221 19, OMA.k _ 21169 47, OMA.k _ 21227 19, OMA.k _ 21247 11,
    OMA.k _ 21149 61, OMA.k _ 21269 3, OMA.k _ 21191 43, OMA.k _ 21277 2, OMA.k _ 21277 3,
    OMA.k _ 21283 2, OMA.k _ 21283 3, OMA.k _ 21283 5, OMA.k _ 21269 13, OMA.k _ 21277 11,
    OMA.k _ 21227 37, OMA.k _ 21283 11, OMA.k _ 21269 19, OMA.k _ 21277 17, OMA.k _ 21227 43,
    OMA.k _ 21313 2, OMA.k _ 21313 3, OMA.k _ 21319 2, OMA.k _ 21319 3, OMA.k _ 21323 3,
    OMA.k _ 21317 7, OMA.k _ 21313 11, OMA.k _ 21323 7, OMA.k _ 21319 11, OMA.k _ 21317 13,
    OMA.k _ 21341 3, OMA.k _ 21323 13, OMA.k _ 21347 3, OMA.k _ 21341 7, OMA.k _ 21313 23,
    OMA.k _ 21347 7, OMA.k _ 21319 23, OMA.k _ 21341 13, OMA.k _ 21313 29, OMA.k _ 21347 13,
    OMA.k _ 21319 29, OMA.k _ 21341 19, OMA.k _ 21379 2, OMA.k _ 21379 3, OMA.k _ 21383 3,
    OMA.k _ 21377 7, OMA.k _ 21391 2, OMA.k _ 21391 3, OMA.k _ 21397 2, OMA.k _ 21397 3,
    OMA.k _ 21401 3, OMA.k _ 21383 13, OMA.k _ 21407 3, OMA.k _ 21401 7, OMA.k _ 21397 11,
    OMA.k _ 21407 7, OMA.k _ 21419 3, OMA.k _ 21401 13, OMA.k _ 21397 17, OMA.k _ 21419 7,
    OMA.k _ 21433 2, OMA.k _ 21433 3, OMA.k _ 21433 5, OMA.k _ 21419 13, OMA.k _ 21391 29,
    OMA.k _ 21377 37, OMA.k _ 21433 11, OMA.k _ 21419 19, OMA.k _ 21379 41, OMA.k _ 21401 31,
    OMA.k _ 21433 17, OMA.k _ 21407 31, OMA.k _ 21467 3, OMA.k _ 21401 37, OMA.k _ 21433 23,
    OMA.k _ 21467 7, OMA.k _ 21481 2, OMA.k _ 21481 3, OMA.k _ 21487 2, OMA.k _ 21487 3,
    OMA.k _ 21493 2, OMA.k _ 21493 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C21501 : ∀ N : ℕ, 21501 ≤ N → N ≤ 22000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 21499 2, OMA.k _ 21499 3, OMA.k _ 21503 3, OMA.k _ 21377 67, OMA.k _ 21493 11,
    OMA.k _ 21503 7, OMA.k _ 21517 2, OMA.k _ 21517 3, OMA.k _ 21523 2, OMA.k _ 21523 3,
    OMA.k _ 21529 2, OMA.k _ 21529 3, OMA.k _ 21529 5, OMA.k _ 21503 19, OMA.k _ 21523 11,
    OMA.k _ 21521 13, OMA.k _ 21529 11, OMA.k _ 21491 31, OMA.k _ 21523 17, OMA.k _ 21521 19,
    OMA.k _ 21559 2, OMA.k _ 21559 3, OMA.k _ 21563 3, OMA.k _ 21557 7, OMA.k _ 21569 3,
    OMA.k _ 21563 7, OMA.k _ 21577 2, OMA.k _ 21577 3, OMA.k _ 21577 5, OMA.k _ 21563 13,
    OMA.k _ 21589 2, OMA.k _ 21589 3, OMA.k _ 21589 5, OMA.k _ 21587 7, OMA.k _ 21601 2,
    OMA.k _ 21601 3, OMA.k _ 21601 5, OMA.k _ 21599 7, OMA.k _ 21613 2, OMA.k _ 21613 3,
    OMA.k _ 21617 3, OMA.k _ 21611 7, OMA.k _ 21523 53, OMA.k _ 21617 7, OMA.k _ 21613 11,
    OMA.k _ 21611 13, OMA.k _ 21559 41, OMA.k _ 21617 13, OMA.k _ 21613 17, OMA.k _ 21611 19,
    OMA.k _ 21649 2, OMA.k _ 21649 3, OMA.k _ 21649 5, OMA.k _ 21647 7, OMA.k _ 21661 2,
    OMA.k _ 21661 3, OMA.k _ 21661 5, OMA.k _ 21647 13, OMA.k _ 21673 2, OMA.k _ 21673 3,
    OMA.k _ 21673 5, OMA.k _ 21647 19, OMA.k _ 21683 3, OMA.k _ 21617 37, OMA.k _ 21673 11,
    OMA.k _ 21683 7, OMA.k _ 21559 71, OMA.k _ 21617 43, OMA.k _ 21701 3, OMA.k _ 21683 13,
    OMA.k _ 21499 107, OMA.k _ 21701 7, OMA.k _ 21713 3, OMA.k _ 21683 19, OMA.k _ 21559 83,
    OMA.k _ 21713 7, OMA.k _ 21727 2, OMA.k _ 21727 3, OMA.k _ 21727 5, OMA.k _ 21713 13,
    OMA.k _ 21739 2, OMA.k _ 21739 3, OMA.k _ 21739 5, OMA.k _ 21737 7, OMA.k _ 21751 2,
    OMA.k _ 21751 3, OMA.k _ 21757 2, OMA.k _ 21757 3, OMA.k _ 21757 5, OMA.k _ 21683 43,
    OMA.k _ 21767 3, OMA.k _ 21737 19, OMA.k _ 21773 3, OMA.k _ 21767 7, OMA.k _ 21751 17,
    OMA.k _ 21773 7, OMA.k _ 21787 2, OMA.k _ 21787 3, OMA.k _ 21787 5, OMA.k _ 21773 13,
    OMA.k _ 21799 2, OMA.k _ 21799 3, OMA.k _ 21803 3, OMA.k _ 21773 19, OMA.k _ 21757 29,
    OMA.k _ 21803 7, OMA.k _ 21817 2, OMA.k _ 21817 3, OMA.k _ 21821 3, OMA.k _ 21803 13,
    OMA.k _ 21799 17, OMA.k _ 21821 7, OMA.k _ 21817 11, OMA.k _ 21803 19, OMA.k _ 21841 2,
    OMA.k _ 21841 3, OMA.k _ 21841 5, OMA.k _ 21839 7, OMA.k _ 21851 3, OMA.k _ 21821 19,
    OMA.k _ 21859 2, OMA.k _ 21859 3, OMA.k _ 21863 3, OMA.k _ 21737 67, OMA.k _ 21871 2,
    OMA.k _ 21871 3, OMA.k _ 21871 5, OMA.k _ 21821 31, OMA.k _ 21881 3, OMA.k _ 21863 13,
    OMA.k _ 21871 11, OMA.k _ 21881 7, OMA.k _ 21893 3, OMA.k _ 21863 19, OMA.k _ 21871 17,
    OMA.k _ 21893 7, OMA.k _ 21817 47, OMA.k _ 21851 31, OMA.k _ 21911 3, OMA.k _ 21893 13,
    OMA.k _ 21841 41, OMA.k _ 21911 7, OMA.k _ 21871 29, OMA.k _ 21893 19, OMA.k _ 21929 3,
    OMA.k _ 21911 13, OMA.k _ 21937 2, OMA.k _ 21937 3, OMA.k _ 21943 2, OMA.k _ 21943 3,
    OMA.k _ 21943 5, OMA.k _ 21929 13, OMA.k _ 21937 11, OMA.k _ 21839 61, OMA.k _ 21961 2,
    OMA.k _ 21961 3, OMA.k _ 21961 5, OMA.k _ 21911 31, OMA.k _ 21943 17, OMA.k _ 21893 43,
    OMA.k _ 21977 3, OMA.k _ 21911 37, OMA.k _ 21943 23, OMA.k _ 21977 7, OMA.k _ 21991 2,
    OMA.k _ 21991 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C22001 : ∀ N : ℕ, 22001 ≤ N → N ≤ 22500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 21997 2, OMA.k _ 21997 3, OMA.k _ 22003 2, OMA.k _ 22003 3, OMA.k _ 22003 5,
    OMA.k _ 21977 19, OMA.k _ 22013 3, OMA.k _ 21863 79, OMA.k _ 22003 11, OMA.k _ 22013 7,
    OMA.k _ 22027 2, OMA.k _ 22027 3, OMA.k _ 22031 3, OMA.k _ 22013 13, OMA.k _ 22039 2,
    OMA.k _ 22039 3, OMA.k _ 22039 5, OMA.k _ 22037 7, OMA.k _ 22051 2, OMA.k _ 22051 3,
    OMA.k _ 22051 5, OMA.k _ 22037 13, OMA.k _ 22063 2, OMA.k _ 22063 3, OMA.k _ 22067 3,
    OMA.k _ 22037 19, OMA.k _ 22073 3, OMA.k _ 22067 7, OMA.k _ 22079 3, OMA.k _ 22073 7,
    OMA.k _ 21997 47, OMA.k _ 22079 7, OMA.k _ 22093 2, OMA.k _ 22093 3, OMA.k _ 22093 5,
    OMA.k _ 22091 7, OMA.k _ 22063 23, OMA.k _ 22073 19, OMA.k _ 22111 2, OMA.k _ 22111 3,
    OMA.k _ 22111 5, OMA.k _ 22109 7, OMA.k _ 22123 2, OMA.k _ 22123 3, OMA.k _ 22129 2,
    OMA.k _ 22129 3, OMA.k _ 22133 3, OMA.k _ 22079 31, OMA.k _ 22123 11, OMA.k _ 22133 7,
    OMA.k _ 22147 2, OMA.k _ 22147 3, OMA.k _ 22153 2, OMA.k _ 22153 3, OMA.k _ 22159 2,
    OMA.k _ 22159 3, OMA.k _ 22159 5, OMA.k _ 22157 7, OMA.k _ 22171 2, OMA.k _ 22171 3,
    OMA.k _ 22171 5, OMA.k _ 22157 13, OMA.k _ 22153 17, OMA.k _ 22067 61, OMA.k _ 22189 2,
    OMA.k _ 22189 3, OMA.k _ 22193 3, OMA.k _ 22079 61, OMA.k _ 22171 17, OMA.k _ 22193 7,
    OMA.k _ 22189 11, OMA.k _ 22091 61, OMA.k _ 22171 23, OMA.k _ 22193 13, OMA.k _ 22189 17,
    OMA.k _ 22091 67, OMA.k _ 22171 29, OMA.k _ 22193 19, OMA.k _ 22229 3, OMA.k _ 22091 73,
    OMA.k _ 22159 41, OMA.k _ 22229 7, OMA.k _ 22189 29, OMA.k _ 22091 79, OMA.k _ 22247 3,
    OMA.k _ 22229 13, OMA.k _ 22153 53, OMA.k _ 22247 7, OMA.k _ 22259 3, OMA.k _ 22229 19,
    OMA.k _ 22189 41, OMA.k _ 22259 7, OMA.k _ 22273 2, OMA.k _ 22273 3, OMA.k _ 22279 2,
    OMA.k _ 22279 3, OMA.k _ 22283 3, OMA.k _ 22277 7, OMA.k _ 22291 2, OMA.k _ 22291 3,
    OMA.k _ 22291 5, OMA.k _ 22277 13, OMA.k _ 22303 2, OMA.k _ 22303 3, OMA.k _ 22307 3,
    OMA.k _ 22277 19, OMA.k _ 22273 23, OMA.k _ 22307 7, OMA.k _ 22303 11, OMA.k _ 22193 67,
    OMA.k _ 22273 29, OMA.k _ 22307 13, OMA.k _ 22303 17, OMA.k _ 22277 31, OMA.k _ 22129 107,
    OMA.k _ 22307 19, OMA.k _ 22343 3, OMA.k _ 22277 37, OMA.k _ 22349 3, OMA.k _ 22343 7,
    OMA.k _ 22303 29, OMA.k _ 22349 7, OMA.k _ 22273 47, OMA.k _ 22343 13, OMA.k _ 22369 2,
    OMA.k _ 22369 3, OMA.k _ 22369 5, OMA.k _ 22367 7, OMA.k _ 22381 2, OMA.k _ 22381 3,
    OMA.k _ 22381 5, OMA.k _ 22367 13, OMA.k _ 22391 3, OMA.k _ 22277 61, OMA.k _ 22397 3,
    OMA.k _ 22391 7, OMA.k _ 22303 53, OMA.k _ 22397 7, OMA.k _ 22409 3, OMA.k _ 22391 13,
    OMA.k _ 22303 59, OMA.k _ 22409 7, OMA.k _ 22381 23, OMA.k _ 22391 19, OMA.k _ 22291 71,
    OMA.k _ 22409 13, OMA.k _ 22433 3, OMA.k _ 22367 37, OMA.k _ 22441 2, OMA.k _ 22441 3,
    OMA.k _ 22447 2, OMA.k _ 22447 3, OMA.k _ 22453 2, OMA.k _ 22453 3, OMA.k _ 22453 5,
    OMA.k _ 22391 37, OMA.k _ 22447 11, OMA.k _ 22433 19, OMA.k _ 22469 3, OMA.k _ 22391 43,
    OMA.k _ 22447 17, OMA.k _ 22469 7, OMA.k _ 22483 2, OMA.k _ 22483 3, OMA.k _ 22483 5,
    OMA.k _ 22481 7, OMA.k _ 22453 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C22501 : ∀ N : ℕ, 22501 ≤ N → N ≤ 23000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 22367 67, OMA.k _ 22501 2, OMA.k _ 22501 3, OMA.k _ 22501 5, OMA.k _ 22391 61,
    OMA.k _ 22511 3, OMA.k _ 22481 19, OMA.k _ 22501 11, OMA.k _ 22511 7, OMA.k _ 22483 23,
    OMA.k _ 22469 31, OMA.k _ 22531 2, OMA.k _ 22531 3, OMA.k _ 22531 5, OMA.k _ 22481 31,
    OMA.k _ 22543 2, OMA.k _ 22543 3, OMA.k _ 22549 2, OMA.k _ 22549 3, OMA.k _ 22549 5,
    OMA.k _ 22367 97, OMA.k _ 22543 11, OMA.k _ 22541 13, OMA.k _ 22567 2, OMA.k _ 22567 3,
    OMA.k _ 22573 2, OMA.k _ 22573 3, OMA.k _ 22573 5, OMA.k _ 22571 7, OMA.k _ 22567 11,
    OMA.k _ 22469 61, OMA.k _ 22573 11, OMA.k _ 22571 13, OMA.k _ 22567 17, OMA.k _ 22541 31,
    OMA.k _ 22573 17, OMA.k _ 22571 19, OMA.k _ 22567 23, OMA.k _ 22541 37, OMA.k _ 22613 3,
    OMA.k _ 22367 127, OMA.k _ 22621 2, OMA.k _ 22621 3, OMA.k _ 22621 5, OMA.k _ 22619 7,
    OMA.k _ 22543 47, OMA.k _ 22613 13, OMA.k _ 22639 2, OMA.k _ 22639 3, OMA.k _ 22643 3,
    OMA.k _ 22637 7, OMA.k _ 22651 2, OMA.k _ 22651 3, OMA.k _ 22651 5, OMA.k _ 22637 13,
    OMA.k _ 22621 23, OMA.k _ 22643 13, OMA.k _ 22669 2, OMA.k _ 22669 3, OMA.k _ 22669 5,
    OMA.k _ 22643 19, OMA.k _ 22679 3, OMA.k _ 22613 37, OMA.k _ 22669 11, OMA.k _ 22679 7,
    OMA.k _ 22691 3, OMA.k _ 22637 31, OMA.k _ 22699 2, OMA.k _ 22699 3, OMA.k _ 22699 5,
    OMA.k _ 22697 7, OMA.k _ 22709 3, OMA.k _ 22691 13, OMA.k _ 22717 2, OMA.k _ 22717 3,
    OMA.k _ 22721 3, OMA.k _ 22691 19, OMA.k _ 22727 3, OMA.k _ 22721 7, OMA.k _ 22717 11,
    OMA.k _ 22727 7, OMA.k _ 22741 2, OMA.k _ 22741 3, OMA.k _ 22741 5, OMA.k _ 22739 7,
    OMA.k _ 22751 3, OMA.k _ 22721 19, OMA.k _ 22741 11, OMA.k _ 22751 7, OMA.k _ 22651 59,
    OMA.k _ 22709 31, OMA.k _ 22769 3, OMA.k _ 22751 13, OMA.k _ 22777 2, OMA.k _ 22777 3,
    OMA.k _ 22783 2, OMA.k _ 22783 3, OMA.k _ 22787 3, OMA.k _ 22769 13, OMA.k _ 22777 11,
    OMA.k _ 22787 7, OMA.k _ 22783 11, OMA.k _ 22769 19, OMA.k _ 22807 2, OMA.k _ 22807 3,
    OMA.k _ 22811 3, OMA.k _ 22697 61, OMA.k _ 22817 3, OMA.k _ 22811 7, OMA.k _ 22807 11,
    OMA.k _ 22817 7, OMA.k _ 22777 29, OMA.k _ 22811 13, OMA.k _ 22807 17, OMA.k _ 22817 13,
    OMA.k _ 22741 53, OMA.k _ 22811 19, OMA.k _ 22807 23, OMA.k _ 22817 19, OMA.k _ 22853 3,
    OMA.k _ 22787 37, OMA.k _ 22861 2, OMA.k _ 22861 3, OMA.k _ 22861 5, OMA.k _ 22859 7,
    OMA.k _ 22871 3, OMA.k _ 22853 13, OMA.k _ 22877 3, OMA.k _ 22871 7, OMA.k _ 22807 41,
    OMA.k _ 22877 7, OMA.k _ 22861 17, OMA.k _ 22871 13, OMA.k _ 22807 47, OMA.k _ 22877 13,
    OMA.k _ 22901 3, OMA.k _ 22871 19, OMA.k _ 22907 3, OMA.k _ 22901 7, OMA.k _ 22861 29,
    OMA.k _ 22907 7, OMA.k _ 22921 2, OMA.k _ 22921 3, OMA.k _ 22921 5, OMA.k _ 22907 13,
    OMA.k _ 22639 149, OMA.k _ 22901 19, OMA.k _ 22937 3, OMA.k _ 22907 19, OMA.k _ 22943 3,
    OMA.k _ 22937 7, OMA.k _ 22921 17, OMA.k _ 22943 7, OMA.k _ 22783 89, OMA.k _ 22937 13,
    OMA.k _ 22963 2, OMA.k _ 22963 3, OMA.k _ 22963 5, OMA.k _ 22961 7, OMA.k _ 22973 3,
    OMA.k _ 22943 19, OMA.k _ 22963 11, OMA.k _ 22973 7, OMA.k _ 22777 107, OMA.k _ 22907 43,
    OMA.k _ 22993 2, OMA.k _ 22993 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C23001 : ∀ N : ℕ, 23001 ≤ N → N ≤ 23500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 22993 5, OMA.k _ 22943 31, OMA.k _ 23003 3, OMA.k _ 22973 19, OMA.k _ 23011 2,
    OMA.k _ 23011 3, OMA.k _ 23017 2, OMA.k _ 23017 3, OMA.k _ 23021 3, OMA.k _ 23003 13,
    OMA.k _ 23029 2, OMA.k _ 23029 3, OMA.k _ 23029 5, OMA.k _ 23027 7, OMA.k _ 23041 2,
    OMA.k _ 23041 3, OMA.k _ 23041 5, OMA.k _ 23039 7, OMA.k _ 23053 2, OMA.k _ 23053 3,
    OMA.k _ 23059 2, OMA.k _ 23059 3, OMA.k _ 23063 3, OMA.k _ 23057 7, OMA.k _ 23071 2,
    OMA.k _ 23071 3, OMA.k _ 23071 5, OMA.k _ 23057 13, OMA.k _ 23081 3, OMA.k _ 23063 13,
    OMA.k _ 23087 3, OMA.k _ 23081 7, OMA.k _ 23053 23, OMA.k _ 23087 7, OMA.k _ 23099 3,
    OMA.k _ 23081 13, OMA.k _ 23053 29, OMA.k _ 23099 7, OMA.k _ 23071 23, OMA.k _ 23081 19,
    OMA.k _ 23117 3, OMA.k _ 23099 13, OMA.k _ 23071 29, OMA.k _ 23117 7, OMA.k _ 23131 2,
    OMA.k _ 23131 3, OMA.k _ 23131 5, OMA.k _ 23117 13, OMA.k _ 23143 2, OMA.k _ 23143 3,
    OMA.k _ 23143 5, OMA.k _ 23117 19, OMA.k _ 23053 53, OMA.k _ 23099 31, OMA.k _ 23159 3,
    OMA.k _ 23081 43, OMA.k _ 23167 2, OMA.k _ 23167 3, OMA.k _ 23173 2, OMA.k _ 23173 3,
    OMA.k _ 23173 5, OMA.k _ 23159 13, OMA.k _ 23167 11, OMA.k _ 23117 37, OMA.k _ 23189 3,
    OMA.k _ 23159 19, OMA.k _ 23197 2, OMA.k _ 23197 3, OMA.k _ 23203 2, OMA.k _ 23203 3,
    OMA.k _ 23209 2, OMA.k _ 23209 3, OMA.k _ 23209 5, OMA.k _ 23159 31, OMA.k _ 23203 11,
    OMA.k _ 23201 13, OMA.k _ 23227 2, OMA.k _ 23227 3, OMA.k _ 23227 5, OMA.k _ 23201 19,
    OMA.k _ 23209 17, OMA.k _ 23159 43, OMA.k _ 23227 11, OMA.k _ 23189 31, OMA.k _ 23251 2,
    OMA.k _ 23251 3, OMA.k _ 23251 5, OMA.k _ 23201 31, OMA.k _ 23209 29, OMA.k _ 23063 103,
    OMA.k _ 23269 2, OMA.k _ 23269 3, OMA.k _ 23269 5, OMA.k _ 23159 61, OMA.k _ 23279 3,
    OMA.k _ 23201 43, OMA.k _ 23269 11, OMA.k _ 23279 7, OMA.k _ 23293 2, OMA.k _ 23293 3,
    OMA.k _ 23297 3, OMA.k _ 23291 7, OMA.k _ 23251 29, OMA.k _ 23297 7, OMA.k _ 23311 2,
    OMA.k _ 23311 3, OMA.k _ 23311 5, OMA.k _ 23297 13, OMA.k _ 23321 3, OMA.k _ 23291 19,
    OMA.k _ 23327 3, OMA.k _ 23321 7, OMA.k _ 23333 3, OMA.k _ 23327 7, OMA.k _ 23339 3,
    OMA.k _ 23333 7, OMA.k _ 23293 29, OMA.k _ 23339 7, OMA.k _ 23311 23, OMA.k _ 23333 13,
    OMA.k _ 23357 3, OMA.k _ 23339 13, OMA.k _ 23311 29, OMA.k _ 23357 7, OMA.k _ 23371 2,
    OMA.k _ 23371 3, OMA.k _ 23371 5, OMA.k _ 23369 7, OMA.k _ 23293 47, OMA.k _ 23327 31,
    OMA.k _ 23371 11, OMA.k _ 23369 13, OMA.k _ 23293 53, OMA.k _ 23339 31, OMA.k _ 23399 3,
    OMA.k _ 23369 19, OMA.k _ 23293 59, OMA.k _ 23399 7, OMA.k _ 23371 23, OMA.k _ 23357 31,
    OMA.k _ 23417 3, OMA.k _ 23399 13, OMA.k _ 23371 29, OMA.k _ 23417 7, OMA.k _ 23431 2,
    OMA.k _ 23431 3, OMA.k _ 23431 5, OMA.k _ 23417 13, OMA.k _ 23269 89, OMA.k _ 23327 61,
    OMA.k _ 23447 3, OMA.k _ 23417 19, OMA.k _ 23293 83, OMA.k _ 23447 7, OMA.k _ 23459 3,
    OMA.k _ 23333 67, OMA.k _ 23293 89, OMA.k _ 23459 7, OMA.k _ 23473 2, OMA.k _ 23473 3,
    OMA.k _ 23473 5, OMA.k _ 23459 13, OMA.k _ 23431 29, OMA.k _ 23417 37, OMA.k _ 23473 11,
    OMA.k _ 23459 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C23501 : ∀ N : ℕ, 23501 ≤ N → N ≤ 24000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 23497 2, OMA.k _ 23497 3, OMA.k _ 23497 5, OMA.k _ 23447 31, OMA.k _ 23509 2,
    OMA.k _ 23509 3, OMA.k _ 23509 5, OMA.k _ 23459 31, OMA.k _ 23431 47, OMA.k _ 23369 79,
    OMA.k _ 23509 11, OMA.k _ 23459 37, OMA.k _ 23531 3, OMA.k _ 23417 61, OMA.k _ 23539 2,
    OMA.k _ 23539 3, OMA.k _ 23539 5, OMA.k _ 23537 7, OMA.k _ 23549 3, OMA.k _ 23531 13,
    OMA.k _ 23557 2, OMA.k _ 23557 3, OMA.k _ 23563 2, OMA.k _ 23563 3, OMA.k _ 23567 3,
    OMA.k _ 23561 7, OMA.k _ 23557 11, OMA.k _ 23567 7, OMA.k _ 23581 2, OMA.k _ 23581 3,
    OMA.k _ 23581 5, OMA.k _ 23567 13, OMA.k _ 23593 2, OMA.k _ 23593 3, OMA.k _ 23599 2,
    OMA.k _ 23599 3, OMA.k _ 23603 3, OMA.k _ 23549 31, OMA.k _ 23609 3, OMA.k _ 23603 7,
    OMA.k _ 23599 11, OMA.k _ 23609 7, OMA.k _ 23623 2, OMA.k _ 23623 3, OMA.k _ 23629 2,
    OMA.k _ 23629 3, OMA.k _ 23633 3, OMA.k _ 23627 7, OMA.k _ 23623 11, OMA.k _ 23633 7,
    OMA.k _ 23629 11, OMA.k _ 23627 13, OMA.k _ 23623 17, OMA.k _ 23633 13, OMA.k _ 23629 17,
    OMA.k _ 23627 19, OMA.k _ 23663 3, OMA.k _ 23633 19, OMA.k _ 23671 2, OMA.k _ 23671 3,
    OMA.k _ 23677 2, OMA.k _ 23677 3, OMA.k _ 23677 5, OMA.k _ 23663 13, OMA.k _ 23689 2,
    OMA.k _ 23689 3, OMA.k _ 23689 5, OMA.k _ 23687 7, OMA.k _ 23671 17, OMA.k _ 23669 19,
    OMA.k _ 23689 11, OMA.k _ 23687 13, OMA.k _ 23671 23, OMA.k _ 23633 43, OMA.k _ 23719 2,
    OMA.k _ 23719 3, OMA.k _ 23719 5, OMA.k _ 23669 31, OMA.k _ 23689 23, OMA.k _ 23663 37,
    OMA.k _ 23719 11, OMA.k _ 23669 37, OMA.k _ 23743 2, OMA.k _ 23743 3, OMA.k _ 23747 3,
    OMA.k _ 23741 7, OMA.k _ 23753 3, OMA.k _ 23747 7, OMA.k _ 23761 2, OMA.k _ 23761 3,
    OMA.k _ 23767 2, OMA.k _ 23767 3, OMA.k _ 23773 2, OMA.k _ 23773 3, OMA.k _ 23773 5,
    OMA.k _ 23747 19, OMA.k _ 23767 11, OMA.k _ 23753 19, OMA.k _ 23789 3, OMA.k _ 23663 67,
    OMA.k _ 23767 17, OMA.k _ 23789 7, OMA.k _ 23801 3, OMA.k _ 23747 31, OMA.k _ 23767 23,
    OMA.k _ 23801 7, OMA.k _ 23813 3, OMA.k _ 23747 37, OMA.k _ 23819 3, OMA.k _ 23813 7,
    OMA.k _ 23827 2, OMA.k _ 23827 3, OMA.k _ 23833 2, OMA.k _ 23833 3, OMA.k _ 23833 5,
    OMA.k _ 23831 7, OMA.k _ 23827 11, OMA.k _ 23813 19, OMA.k _ 23833 11, OMA.k _ 23831 13,
    OMA.k _ 23857 2, OMA.k _ 23857 3, OMA.k _ 23857 5, OMA.k _ 23831 19, OMA.k _ 23869 2,
    OMA.k _ 23869 3, OMA.k _ 23873 3, OMA.k _ 23819 31, OMA.k _ 23879 3, OMA.k _ 23873 7,
    OMA.k _ 23887 2, OMA.k _ 23887 3, OMA.k _ 23893 2, OMA.k _ 23893 3, OMA.k _ 23899 2,
    OMA.k _ 23899 3, OMA.k _ 23899 5, OMA.k _ 23873 19, OMA.k _ 23911 2, OMA.k _ 23911 3,
    OMA.k _ 23917 2, OMA.k _ 23917 3, OMA.k _ 23917 5, OMA.k _ 23627 151, OMA.k _ 23929 2,
    OMA.k _ 23929 3, OMA.k _ 23929 5, OMA.k _ 23879 31, OMA.k _ 23911 17, OMA.k _ 23909 19,
    OMA.k _ 23929 11, OMA.k _ 23879 37, OMA.k _ 23911 23, OMA.k _ 23873 43, OMA.k _ 23957 3,
    OMA.k _ 23879 43, OMA.k _ 23911 29, OMA.k _ 23957 7, OMA.k _ 23971 2, OMA.k _ 23971 3,
    OMA.k _ 23977 2, OMA.k _ 23977 3, OMA.k _ 23981 3, OMA.k _ 23831 79, OMA.k _ 23971 11,
    OMA.k _ 23981 7, OMA.k _ 23993 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C24001 : ∀ N : ℕ, 24001 ≤ N → N ≤ 24500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 23879 61, OMA.k _ 24001 2, OMA.k _ 24001 3, OMA.k _ 24007 2, OMA.k _ 24007 3,
    OMA.k _ 24007 5, OMA.k _ 23993 13, OMA.k _ 24019 2, OMA.k _ 24019 3, OMA.k _ 24023 3,
    OMA.k _ 23993 19, OMA.k _ 24029 3, OMA.k _ 24023 7, OMA.k _ 24019 11, OMA.k _ 24029 7,
    OMA.k _ 24043 2, OMA.k _ 24043 3, OMA.k _ 24049 2, OMA.k _ 24049 3, OMA.k _ 24049 5,
    OMA.k _ 24023 19, OMA.k _ 24061 2, OMA.k _ 24061 3, OMA.k _ 24061 5, OMA.k _ 23879 97,
    OMA.k _ 24071 3, OMA.k _ 23993 43, OMA.k _ 24077 3, OMA.k _ 24071 7, OMA.k _ 24083 3,
    OMA.k _ 24077 7, OMA.k _ 24091 2, OMA.k _ 24091 3, OMA.k _ 24097 2, OMA.k _ 24097 3,
    OMA.k _ 24103 2, OMA.k _ 24103 3, OMA.k _ 24109 2, OMA.k _ 24109 3, OMA.k _ 24113 3,
    OMA.k _ 24107 7, OMA.k _ 24121 2, OMA.k _ 24121 3, OMA.k _ 24121 5, OMA.k _ 24107 13,
    OMA.k _ 24133 2, OMA.k _ 24133 3, OMA.k _ 24137 3, OMA.k _ 24107 19, OMA.k _ 24103 23,
    OMA.k _ 24137 7, OMA.k _ 24151 2, OMA.k _ 24151 3, OMA.k _ 24151 5, OMA.k _ 24137 13,
    OMA.k _ 24133 17, OMA.k _ 24107 31, OMA.k _ 24169 2, OMA.k _ 24169 3, OMA.k _ 24169 5,
    OMA.k _ 24107 37, OMA.k _ 24181 2, OMA.k _ 24181 3, OMA.k _ 24181 5, OMA.k _ 24179 7,
    OMA.k _ 24151 23, OMA.k _ 24137 31, OMA.k _ 24197 3, OMA.k _ 24179 13, OMA.k _ 24203 3,
    OMA.k _ 24197 7, OMA.k _ 24181 17, OMA.k _ 24203 7, OMA.k _ 24103 59, OMA.k _ 24197 13,
    OMA.k _ 24223 2, OMA.k _ 24223 3, OMA.k _ 24229 2, OMA.k _ 24229 3, OMA.k _ 24229 5,
    OMA.k _ 24203 19, OMA.k _ 24239 3, OMA.k _ 24113 67, OMA.k _ 24247 2, OMA.k _ 24247 3,
    OMA.k _ 24251 3, OMA.k _ 24197 31, OMA.k _ 24229 17, OMA.k _ 24251 7, OMA.k _ 24247 11,
    OMA.k _ 24197 37, OMA.k _ 24229 23, OMA.k _ 24251 13, OMA.k _ 24247 17, OMA.k _ 24197 43,
    OMA.k _ 24281 3, OMA.k _ 24251 19, OMA.k _ 24247 23, OMA.k _ 24281 7, OMA.k _ 24181 59,
    OMA.k _ 24239 31, OMA.k _ 24247 29, OMA.k _ 24281 13, OMA.k _ 24229 41, OMA.k _ 24251 31,
    OMA.k _ 24223 47, OMA.k _ 24281 19, OMA.k _ 24317 3, OMA.k _ 24251 37, OMA.k _ 24247 41,
    OMA.k _ 24317 7, OMA.k _ 24329 3, OMA.k _ 24251 43, OMA.k _ 24337 2, OMA.k _ 24337 3,
    OMA.k _ 24337 5, OMA.k _ 24203 73, OMA.k _ 24247 53, OMA.k _ 24329 13, OMA.k _ 24337 11,
    OMA.k _ 24239 61, OMA.k _ 24359 3, OMA.k _ 24329 19, OMA.k _ 24337 17, OMA.k _ 24359 7,
    OMA.k _ 24373 2, OMA.k _ 24373 3, OMA.k _ 24379 2, OMA.k _ 24379 3, OMA.k _ 24379 5,
    OMA.k _ 24329 31, OMA.k _ 24391 2, OMA.k _ 24391 3, OMA.k _ 24391 5, OMA.k _ 24329 37,
    OMA.k _ 24373 17, OMA.k _ 24371 19, OMA.k _ 24407 3, OMA.k _ 24329 43, OMA.k _ 24413 3,
    OMA.k _ 24407 7, OMA.k _ 24421 2, OMA.k _ 24421 3, OMA.k _ 24421 5, OMA.k _ 24419 7,
    OMA.k _ 24391 23, OMA.k _ 24413 13, OMA.k _ 24439 2, OMA.k _ 24439 3, OMA.k _ 24443 3,
    OMA.k _ 24413 19, OMA.k _ 24421 17, OMA.k _ 24443 7, OMA.k _ 24439 11, OMA.k _ 24329 67,
    OMA.k _ 24421 23, OMA.k _ 24443 13, OMA.k _ 24469 2, OMA.k _ 24469 3, OMA.k _ 24473 3,
    OMA.k _ 24443 19, OMA.k _ 24481 2, OMA.k _ 24481 3, OMA.k _ 24481 5, OMA.k _ 24419 37,
    OMA.k _ 24439 29, OMA.k _ 24473 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C24501 : ∀ N : ℕ, 24501 ≤ N → N ≤ 25000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 24499 2, OMA.k _ 24499 3, OMA.k _ 24499 5, OMA.k _ 24473 19, OMA.k _ 24509 3,
    OMA.k _ 24443 37, OMA.k _ 24517 2, OMA.k _ 24517 3, OMA.k _ 24517 5, OMA.k _ 24443 43,
    OMA.k _ 24527 3, OMA.k _ 24509 13, OMA.k _ 24533 3, OMA.k _ 24527 7, OMA.k _ 24499 23,
    OMA.k _ 24533 7, OMA.k _ 24547 2, OMA.k _ 24547 3, OMA.k _ 24551 3, OMA.k _ 24533 13,
    OMA.k _ 24517 23, OMA.k _ 24551 7, OMA.k _ 24547 11, OMA.k _ 24533 19, OMA.k _ 24571 2,
    OMA.k _ 24571 3, OMA.k _ 24571 5, OMA.k _ 24509 37, OMA.k _ 24481 53, OMA.k _ 24551 19,
    OMA.k _ 24571 11, OMA.k _ 24533 31, OMA.k _ 24593 3, OMA.k _ 24527 37, OMA.k _ 24571 17,
    OMA.k _ 24593 7, OMA.k _ 24517 47, OMA.k _ 24551 31, OMA.k _ 24611 3, OMA.k _ 24593 13,
    OMA.k _ 24517 53, OMA.k _ 24611 7, OMA.k _ 24623 3, OMA.k _ 24593 19, OMA.k _ 24631 2,
    OMA.k _ 24631 3, OMA.k _ 24631 5, OMA.k _ 24509 67, OMA.k _ 24481 83, OMA.k _ 24623 13,
    OMA.k _ 24631 11, OMA.k _ 24593 31, OMA.k _ 24517 71, OMA.k _ 24623 19, OMA.k _ 24659 3,
    OMA.k _ 24593 37, OMA.k _ 24469 101, OMA.k _ 24659 7, OMA.k _ 24671 3, OMA.k _ 24593 43,
    OMA.k _ 24677 3, OMA.k _ 24671 7, OMA.k _ 24683 3, OMA.k _ 24677 7, OMA.k _ 24691 2,
    OMA.k _ 24691 3, OMA.k _ 24697 2, OMA.k _ 24697 3, OMA.k _ 24697 5, OMA.k _ 24683 13,
    OMA.k _ 24709 2, OMA.k _ 24709 3, OMA.k _ 24709 5, OMA.k _ 24683 19, OMA.k _ 24691 17,
    OMA.k _ 24593 67, OMA.k _ 24709 11, OMA.k _ 24671 31, OMA.k _ 24733 2, OMA.k _ 24733 3,
    OMA.k _ 24733 5, OMA.k _ 24683 31, OMA.k _ 24691 29, OMA.k _ 24677 37, OMA.k _ 24749 3,
    OMA.k _ 24683 37, OMA.k _ 24547 107, OMA.k _ 24749 7, OMA.k _ 24763 2, OMA.k _ 24763 3,
    OMA.k _ 24767 3, OMA.k _ 24749 13, OMA.k _ 24733 23, OMA.k _ 24767 7, OMA.k _ 24781 2,
    OMA.k _ 24781 3, OMA.k _ 24781 5, OMA.k _ 24767 13, OMA.k _ 24793 2, OMA.k _ 24793 3,
    OMA.k _ 24799 2, OMA.k _ 24799 3, OMA.k _ 24799 5, OMA.k _ 24749 31, OMA.k _ 24809 3,
    OMA.k _ 24683 67, OMA.k _ 24799 11, OMA.k _ 24809 7, OMA.k _ 24821 3, OMA.k _ 24767 31,
    OMA.k _ 24799 17, OMA.k _ 24821 7, OMA.k _ 24793 23, OMA.k _ 24767 37, OMA.k _ 24841 2,
    OMA.k _ 24841 3, OMA.k _ 24847 2, OMA.k _ 24847 3, OMA.k _ 24851 3, OMA.k _ 24821 19,
    OMA.k _ 24859 2, OMA.k _ 24859 3, OMA.k _ 24859 5, OMA.k _ 24809 31, OMA.k _ 24841 17,
    OMA.k _ 24851 13, OMA.k _ 24877 2, OMA.k _ 24877 3, OMA.k _ 24877 5, OMA.k _ 24851 19,
    OMA.k _ 24889 2, OMA.k _ 24889 3, OMA.k _ 24889 5, OMA.k _ 24767 67, OMA.k _ 24859 23,
    OMA.k _ 24821 43, OMA.k _ 24907 2, OMA.k _ 24907 3, OMA.k _ 24907 5, OMA.k _ 24593 163,
    OMA.k _ 24919 2, OMA.k _ 24919 3, OMA.k _ 24923 3, OMA.k _ 24917 7, OMA.k _ 24889 23,
    OMA.k _ 24923 7, OMA.k _ 24919 11, OMA.k _ 24917 13, OMA.k _ 24943 2, OMA.k _ 24943 3,
    OMA.k _ 24943 5, OMA.k _ 24917 19, OMA.k _ 24953 3, OMA.k _ 24923 19, OMA.k _ 24943 11,
    OMA.k _ 24953 7, OMA.k _ 24967 2, OMA.k _ 24967 3, OMA.k _ 24971 3, OMA.k _ 24953 13,
    OMA.k _ 24979 2, OMA.k _ 24979 3, OMA.k _ 24979 5, OMA.k _ 24977 7, OMA.k _ 24989 3,
    OMA.k _ 24971 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C25001 : ∀ N : ℕ, 25001 ≤ N → N ≤ 25500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 24979 11, OMA.k _ 24989 7, OMA.k _ 24889 59, OMA.k _ 24971 19, OMA.k _ 24979 17,
    OMA.k _ 24989 13, OMA.k _ 25013 3, OMA.k _ 24767 127, OMA.k _ 24979 23, OMA.k _ 25013 7,
    OMA.k _ 24889 71, OMA.k _ 24971 31, OMA.k _ 25033 2, OMA.k _ 25033 3, OMA.k _ 25037 3,
    OMA.k _ 25031 7, OMA.k _ 24967 41, OMA.k _ 25037 7, OMA.k _ 25033 11, OMA.k _ 25031 13,
    OMA.k _ 25057 2, OMA.k _ 25057 3, OMA.k _ 25057 5, OMA.k _ 25031 19, OMA.k _ 24979 47,
    OMA.k _ 25037 19, OMA.k _ 25073 3, OMA.k _ 24923 79, OMA.k _ 24979 53, OMA.k _ 25073 7,
    OMA.k _ 25087 2, OMA.k _ 25087 3, OMA.k _ 25087 5, OMA.k _ 25073 13, OMA.k _ 25097 3,
    OMA.k _ 25031 37, OMA.k _ 25087 11, OMA.k _ 25097 7, OMA.k _ 25111 2, OMA.k _ 25111 3,
    OMA.k _ 25117 2, OMA.k _ 25117 3, OMA.k _ 25121 3, OMA.k _ 24971 79, OMA.k _ 25127 3,
    OMA.k _ 25121 7, OMA.k _ 25117 11, OMA.k _ 25127 7, OMA.k _ 25111 17, OMA.k _ 25121 13,
    OMA.k _ 25147 2, OMA.k _ 25147 3, OMA.k _ 25153 2, OMA.k _ 25153 3, OMA.k _ 25153 5,
    OMA.k _ 25127 19, OMA.k _ 25163 3, OMA.k _ 25097 37, OMA.k _ 25171 2, OMA.k _ 25171 3,
    OMA.k _ 25171 5, OMA.k _ 25169 7, OMA.k _ 25183 2, OMA.k _ 25183 3, OMA.k _ 25189 2,
    OMA.k _ 25189 3, OMA.k _ 25189 5, OMA.k _ 25163 19, OMA.k _ 25183 11, OMA.k _ 25169 19,
    OMA.k _ 25189 11, OMA.k _ 25127 43, OMA.k _ 25183 17, OMA.k _ 25097 61, OMA.k _ 25219 2,
    OMA.k _ 25219 3, OMA.k _ 25219 5, OMA.k _ 25169 31, OMA.k _ 25229 3, OMA.k _ 25163 37,
    OMA.k _ 25237 2, OMA.k _ 25237 3, OMA.k _ 25243 2, OMA.k _ 25243 3, OMA.k _ 25247 3,
    OMA.k _ 25229 13, OMA.k _ 25253 3, OMA.k _ 25247 7, OMA.k _ 25261 2, OMA.k _ 25261 3,
    OMA.k _ 25261 5, OMA.k _ 25247 13, OMA.k _ 25243 17, OMA.k _ 25253 13, OMA.k _ 25261 11,
    OMA.k _ 25247 19, OMA.k _ 25243 23, OMA.k _ 25253 19, OMA.k _ 25261 17, OMA.k _ 25163 67,
    OMA.k _ 25243 29, OMA.k _ 25229 37, OMA.k _ 25303 2, OMA.k _ 25303 3, OMA.k _ 25309 2,
    OMA.k _ 25309 3, OMA.k _ 25309 5, OMA.k _ 25307 7, OMA.k _ 25321 2, OMA.k _ 25321 3,
    OMA.k _ 25321 5, OMA.k _ 25307 13, OMA.k _ 25303 17, OMA.k _ 25301 19, OMA.k _ 25339 2,
    OMA.k _ 25339 3, OMA.k _ 25343 3, OMA.k _ 25229 61, OMA.k _ 25349 3, OMA.k _ 25343 7,
    OMA.k _ 25357 2, OMA.k _ 25357 3, OMA.k _ 25357 5, OMA.k _ 25343 13, OMA.k _ 25367 3,
    OMA.k _ 25349 13, OMA.k _ 25373 3, OMA.k _ 25367 7, OMA.k _ 25339 23, OMA.k _ 25373 7,
    OMA.k _ 25357 17, OMA.k _ 25367 13, OMA.k _ 25391 3, OMA.k _ 25373 13, OMA.k _ 25357 23,
    OMA.k _ 25391 7, OMA.k _ 25303 53, OMA.k _ 25373 19, OMA.k _ 25411 2, OMA.k _ 25411 3,
    OMA.k _ 25411 5, OMA.k _ 25409 7, OMA.k _ 25423 2, OMA.k _ 25423 3, OMA.k _ 25423 5,
    OMA.k _ 25409 13, OMA.k _ 25357 41, OMA.k _ 25367 37, OMA.k _ 25439 3, OMA.k _ 25409 19,
    OMA.k _ 25447 2, OMA.k _ 25447 3, OMA.k _ 25453 2, OMA.k _ 25453 3, OMA.k _ 25457 3,
    OMA.k _ 25439 13, OMA.k _ 25463 3, OMA.k _ 25457 7, OMA.k _ 25471 2, OMA.k _ 25471 3,
    OMA.k _ 25471 5, OMA.k _ 25469 7, OMA.k _ 25453 17, OMA.k _ 25463 13, OMA.k _ 25471 11,
    OMA.k _ 25469 13, OMA.k _ 25453 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C25501 : ∀ N : ℕ, 25501 ≤ N → N ≤ 26000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 25463 19, OMA.k _ 25471 17, OMA.k _ 25469 19, OMA.k _ 25453 29, OMA.k _ 25439 37,
    OMA.k _ 25471 23, OMA.k _ 25457 31, OMA.k _ 25357 83, OMA.k _ 25463 31, OMA.k _ 25523 3,
    OMA.k _ 25469 31, OMA.k _ 25453 41, OMA.k _ 25523 7, OMA.k _ 25537 2, OMA.k _ 25537 3,
    OMA.k _ 25541 3, OMA.k _ 25523 13, OMA.k _ 25471 41, OMA.k _ 25541 7, OMA.k _ 25537 11,
    OMA.k _ 25523 19, OMA.k _ 25561 2, OMA.k _ 25561 3, OMA.k _ 25561 5, OMA.k _ 25439 67,
    OMA.k _ 25471 53, OMA.k _ 25541 19, OMA.k _ 25579 2, OMA.k _ 25579 3, OMA.k _ 25583 3,
    OMA.k _ 25577 7, OMA.k _ 25589 3, OMA.k _ 25583 7, OMA.k _ 25579 11, OMA.k _ 25589 7,
    OMA.k _ 25603 2, OMA.k _ 25603 3, OMA.k _ 25609 2, OMA.k _ 25609 3, OMA.k _ 25609 5,
    OMA.k _ 25583 19, OMA.k _ 25621 2, OMA.k _ 25621 3, OMA.k _ 25621 5, OMA.k _ 25439 97,
    OMA.k _ 25633 2, OMA.k _ 25633 3, OMA.k _ 25639 2, OMA.k _ 25639 3, OMA.k _ 25643 3,
    OMA.k _ 25589 31, OMA.k _ 25633 11, OMA.k _ 25643 7, OMA.k _ 25657 2, OMA.k _ 25657 3,
    OMA.k _ 25657 5, OMA.k _ 25643 13, OMA.k _ 25667 3, OMA.k _ 25601 37, OMA.k _ 25673 3,
    OMA.k _ 25667 7, OMA.k _ 25679 3, OMA.k _ 25673 7, OMA.k _ 25657 17, OMA.k _ 25679 7,
    OMA.k _ 25693 2, OMA.k _ 25693 3, OMA.k _ 25693 5, OMA.k _ 25679 13, OMA.k _ 25703 3,
    OMA.k _ 25673 19, OMA.k _ 25693 11, OMA.k _ 25703 7, OMA.k _ 25717 2, OMA.k _ 25717 3,
    OMA.k _ 25717 5, OMA.k _ 25703 13, OMA.k _ 25639 47, OMA.k _ 25673 31, OMA.k _ 25733 3,
    OMA.k _ 25703 19, OMA.k _ 25741 2, OMA.k _ 25741 3, OMA.k _ 25747 2, OMA.k _ 25747 3,
    OMA.k _ 25747 5, OMA.k _ 25733 13, OMA.k _ 25759 2, OMA.k _ 25759 3, OMA.k _ 25763 3,
    OMA.k _ 25733 19, OMA.k _ 25771 2, OMA.k _ 25771 3, OMA.k _ 25771 5, OMA.k _ 25589 97,
    OMA.k _ 25741 23, OMA.k _ 25763 13, OMA.k _ 25771 11, OMA.k _ 25733 31, OMA.k _ 25793 3,
    OMA.k _ 25763 19, OMA.k _ 25801 2, OMA.k _ 25801 3, OMA.k _ 25801 5, OMA.k _ 25799 7,
    OMA.k _ 25771 23, OMA.k _ 25793 13, OMA.k _ 25819 2, OMA.k _ 25819 3, OMA.k _ 25819 5,
    OMA.k _ 25793 19, OMA.k _ 25801 17, OMA.k _ 25799 19, OMA.k _ 25819 11, OMA.k _ 25589 127,
    OMA.k _ 25841 3, OMA.k _ 25763 43, OMA.k _ 25849 2, OMA.k _ 25849 3, OMA.k _ 25849 5,
    OMA.k _ 25847 7, OMA.k _ 25819 23, OMA.k _ 25841 13, OMA.k _ 25867 2, OMA.k _ 25867 3,
    OMA.k _ 25873 2, OMA.k _ 25873 3, OMA.k _ 25873 5, OMA.k _ 25847 19, OMA.k _ 25867 11,
    OMA.k _ 25733 79, OMA.k _ 25889 3, OMA.k _ 25763 67, OMA.k _ 25867 17, OMA.k _ 25889 7,
    OMA.k _ 25903 2, OMA.k _ 25903 3, OMA.k _ 25903 5, OMA.k _ 25889 13, OMA.k _ 25913 3,
    OMA.k _ 25847 37, OMA.k _ 25919 3, OMA.k _ 25913 7, OMA.k _ 25873 29, OMA.k _ 25919 7,
    OMA.k _ 25933 2, OMA.k _ 25933 3, OMA.k _ 25939 2, OMA.k _ 25939 3, OMA.k _ 25943 3,
    OMA.k _ 25913 19, OMA.k _ 25951 2, OMA.k _ 25951 3, OMA.k _ 25951 5, OMA.k _ 25889 37,
    OMA.k _ 25933 17, OMA.k _ 25943 13, OMA.k _ 25969 2, OMA.k _ 25969 3, OMA.k _ 25969 5,
    OMA.k _ 25943 19, OMA.k _ 25981 2, OMA.k _ 25981 3, OMA.k _ 25981 5, OMA.k _ 25931 31,
    OMA.k _ 25951 23, OMA.k _ 25913 43]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C26001 : ∀ N : ℕ, 26001 ≤ N → N ≤ 26500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 25999 2, OMA.k _ 25999 3, OMA.k _ 26003 3, OMA.k _ 25997 7, OMA.k _ 25981 17,
    OMA.k _ 26003 7, OMA.k _ 26017 2, OMA.k _ 26017 3, OMA.k _ 26021 3, OMA.k _ 26003 13,
    OMA.k _ 26029 2, OMA.k _ 26029 3, OMA.k _ 26029 5, OMA.k _ 26003 19, OMA.k _ 26041 2,
    OMA.k _ 26041 3, OMA.k _ 26041 5, OMA.k _ 25931 61, OMA.k _ 26053 2, OMA.k _ 26053 3,
    OMA.k _ 26053 5, OMA.k _ 26003 31, OMA.k _ 25951 59, OMA.k _ 25997 37, OMA.k _ 26053 11,
    OMA.k _ 26003 37, OMA.k _ 25999 41, OMA.k _ 26021 31, OMA.k _ 26083 2, OMA.k _ 26083 3,
    OMA.k _ 26083 5, OMA.k _ 26021 37, OMA.k _ 26053 23, OMA.k _ 25943 79, OMA.k _ 26099 3,
    OMA.k _ 26021 43, OMA.k _ 26107 2, OMA.k _ 26107 3, OMA.k _ 26113 2, OMA.k _ 26113 3,
    OMA.k _ 26119 2, OMA.k _ 26119 3, OMA.k _ 26119 5, OMA.k _ 25997 67, OMA.k _ 26113 11,
    OMA.k _ 26111 13, OMA.k _ 26119 11, OMA.k _ 26021 61, OMA.k _ 26141 3, OMA.k _ 26111 19,
    OMA.k _ 26119 17, OMA.k _ 26141 7, OMA.k _ 26153 3, OMA.k _ 26099 31, OMA.k _ 26161 2,
    OMA.k _ 26161 3, OMA.k _ 26161 5, OMA.k _ 26111 31, OMA.k _ 26171 3, OMA.k _ 26153 13,
    OMA.k _ 26177 3, OMA.k _ 26171 7, OMA.k _ 26183 3, OMA.k _ 26177 7, OMA.k _ 26189 3,
    OMA.k _ 26183 7, OMA.k _ 26119 41, OMA.k _ 26189 7, OMA.k _ 26203 2, OMA.k _ 26203 3,
    OMA.k _ 26209 2, OMA.k _ 26209 3, OMA.k _ 26209 5, OMA.k _ 26183 19, OMA.k _ 26203 11,
    OMA.k _ 26189 19, OMA.k _ 26227 2, OMA.k _ 26227 3, OMA.k _ 26227 5, OMA.k _ 26177 31,
    OMA.k _ 26237 3, OMA.k _ 26183 31, OMA.k _ 26227 11, OMA.k _ 26237 7, OMA.k _ 26251 2,
    OMA.k _ 26251 3, OMA.k _ 26251 5, OMA.k _ 26249 7, OMA.k _ 26263 2, OMA.k _ 26263 3,
    OMA.k _ 26267 3, OMA.k _ 26261 7, OMA.k _ 26161 59, OMA.k _ 26267 7, OMA.k _ 26263 11,
    OMA.k _ 26261 13, OMA.k _ 26209 41, OMA.k _ 26267 13, OMA.k _ 26293 2, OMA.k _ 26293 3,
    OMA.k _ 26297 3, OMA.k _ 26267 19, OMA.k _ 26263 23, OMA.k _ 26297 7, OMA.k _ 26309 3,
    OMA.k _ 26183 67, OMA.k _ 26317 2, OMA.k _ 26317 3, OMA.k _ 26321 3, OMA.k _ 26267 31,
    OMA.k _ 26251 41, OMA.k _ 26321 7, OMA.k _ 26317 11, OMA.k _ 26267 37, OMA.k _ 26339 3,
    OMA.k _ 26321 13, OMA.k _ 26347 2, OMA.k _ 26347 3, OMA.k _ 26347 5, OMA.k _ 26321 19,
    OMA.k _ 26357 3, OMA.k _ 26339 13, OMA.k _ 26347 11, OMA.k _ 26357 7, OMA.k _ 26371 2,
    OMA.k _ 26371 3, OMA.k _ 26371 5, OMA.k _ 26357 13, OMA.k _ 26293 47, OMA.k _ 26267 61,
    OMA.k _ 26387 3, OMA.k _ 26357 19, OMA.k _ 26393 3, OMA.k _ 26387 7, OMA.k _ 26399 3,
    OMA.k _ 26393 7, OMA.k _ 26407 2, OMA.k _ 26407 3, OMA.k _ 26407 5, OMA.k _ 26393 13,
    OMA.k _ 26417 3, OMA.k _ 26399 13, OMA.k _ 26423 3, OMA.k _ 26417 7, OMA.k _ 26431 2,
    OMA.k _ 26431 3, OMA.k _ 26437 2, OMA.k _ 26437 3, OMA.k _ 26437 5, OMA.k _ 26423 13,
    OMA.k _ 26449 2, OMA.k _ 26449 3, OMA.k _ 26449 5, OMA.k _ 26423 19, OMA.k _ 26459 3,
    OMA.k _ 26393 37, OMA.k _ 26449 11, OMA.k _ 26459 7, OMA.k _ 26431 23, OMA.k _ 26417 31,
    OMA.k _ 26479 2, OMA.k _ 26479 3, OMA.k _ 26479 5, OMA.k _ 26417 37, OMA.k _ 26489 3,
    OMA.k _ 26459 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C26501 : ∀ N : ℕ, 26501 ≤ N → N ≤ 27000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 26497 2, OMA.k _ 26497 3, OMA.k _ 26501 3, OMA.k _ 26423 43, OMA.k _ 26479 17,
    OMA.k _ 26501 7, OMA.k _ 26513 3, OMA.k _ 26459 31, OMA.k _ 26479 23, OMA.k _ 26513 7,
    OMA.k _ 26497 17, OMA.k _ 26459 37, OMA.k _ 26479 29, OMA.k _ 26513 13, OMA.k _ 26539 2,
    OMA.k _ 26539 3, OMA.k _ 26539 5, OMA.k _ 26513 19, OMA.k _ 26497 29, OMA.k _ 26423 67,
    OMA.k _ 26557 2, OMA.k _ 26557 3, OMA.k _ 26561 3, OMA.k _ 26423 73, OMA.k _ 26539 17,
    OMA.k _ 26561 7, OMA.k _ 26573 3, OMA.k _ 26459 61, OMA.k _ 26539 23, OMA.k _ 26573 7,
    OMA.k _ 26557 17, OMA.k _ 26459 67, OMA.k _ 26591 3, OMA.k _ 26573 13, OMA.k _ 26597 3,
    OMA.k _ 26591 7, OMA.k _ 26431 89, OMA.k _ 26597 7, OMA.k _ 26557 29, OMA.k _ 26591 13,
    OMA.k _ 26539 41, OMA.k _ 26597 13, OMA.k _ 26449 89, OMA.k _ 26591 19, OMA.k _ 26627 3,
    OMA.k _ 26597 19, OMA.k _ 26633 3, OMA.k _ 26627 7, OMA.k _ 26641 2, OMA.k _ 26641 3,
    OMA.k _ 26647 2, OMA.k _ 26647 3, OMA.k _ 26647 5, OMA.k _ 26633 13, OMA.k _ 26641 11,
    OMA.k _ 26627 19, OMA.k _ 26647 11, OMA.k _ 26633 19, OMA.k _ 26669 3, OMA.k _ 26591 43,
    OMA.k _ 26647 17, OMA.k _ 26669 7, OMA.k _ 26683 2, OMA.k _ 26683 3, OMA.k _ 26687 3,
    OMA.k _ 26681 7, OMA.k _ 26693 3, OMA.k _ 26687 7, OMA.k _ 26701 2, OMA.k _ 26701 3,
    OMA.k _ 26701 5, OMA.k _ 26699 7, OMA.k _ 26713 2, OMA.k _ 26713 3, OMA.k _ 26717 3,
    OMA.k _ 26711 7, OMA.k _ 26723 3, OMA.k _ 26717 7, OMA.k _ 26731 2, OMA.k _ 26731 3,
    OMA.k _ 26737 2, OMA.k _ 26737 3, OMA.k _ 26737 5, OMA.k _ 26723 13, OMA.k _ 26731 11,
    OMA.k _ 26729 13, OMA.k _ 26737 11, OMA.k _ 26723 19, OMA.k _ 26759 3, OMA.k _ 26729 19,
    OMA.k _ 26737 17, OMA.k _ 26759 7, OMA.k _ 26731 23, OMA.k _ 26717 31, OMA.k _ 26777 3,
    OMA.k _ 26759 13, OMA.k _ 26783 3, OMA.k _ 26777 7, OMA.k _ 26737 29, OMA.k _ 26783 7,
    OMA.k _ 26683 59, OMA.k _ 26777 13, OMA.k _ 26801 3, OMA.k _ 26783 13, OMA.k _ 26731 41,
    OMA.k _ 26801 7, OMA.k _ 26813 3, OMA.k _ 26783 19, OMA.k _ 26821 2, OMA.k _ 26821 3,
    OMA.k _ 26821 5, OMA.k _ 26759 37, OMA.k _ 26833 2, OMA.k _ 26833 3, OMA.k _ 26839 2,
    OMA.k _ 26839 3, OMA.k _ 26839 5, OMA.k _ 26813 19, OMA.k _ 26849 3, OMA.k _ 26783 37,
    OMA.k _ 26839 11, OMA.k _ 26849 7, OMA.k _ 26863 2, OMA.k _ 26863 3, OMA.k _ 26863 5,
    OMA.k _ 26861 7, OMA.k _ 26833 23, OMA.k _ 26759 61, OMA.k _ 26881 2, OMA.k _ 26881 3,
    OMA.k _ 26881 5, OMA.k _ 26879 7, OMA.k _ 26893 2, OMA.k _ 26893 3, OMA.k _ 26893 5,
    OMA.k _ 26891 7, OMA.k _ 26903 3, OMA.k _ 26849 31, OMA.k _ 26893 11, OMA.k _ 26903 7,
    OMA.k _ 26863 29, OMA.k _ 26861 31, OMA.k _ 26921 3, OMA.k _ 26903 13, OMA.k _ 26927 3,
    OMA.k _ 26921 7, OMA.k _ 26893 23, OMA.k _ 26927 7, OMA.k _ 26863 41, OMA.k _ 26921 13,
    OMA.k _ 26947 2, OMA.k _ 26947 3, OMA.k _ 26953 2, OMA.k _ 26953 3, OMA.k _ 26959 2,
    OMA.k _ 26959 3, OMA.k _ 26959 5, OMA.k _ 26849 61, OMA.k _ 26953 11, OMA.k _ 26951 13,
    OMA.k _ 26959 11, OMA.k _ 26921 31, OMA.k _ 26981 3, OMA.k _ 26951 19, OMA.k _ 26987 3,
    OMA.k _ 26981 7, OMA.k _ 26993 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C27001 : ∀ N : ℕ, 27001 ≤ N → N ≤ 27500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 26987 7, OMA.k _ 26959 23, OMA.k _ 26993 7, OMA.k _ 26953 29, OMA.k _ 26987 13,
    OMA.k _ 27011 3, OMA.k _ 26993 13, OMA.k _ 27017 3, OMA.k _ 27011 7, OMA.k _ 26947 41,
    OMA.k _ 27017 7, OMA.k _ 27031 2, OMA.k _ 27031 3, OMA.k _ 27031 5, OMA.k _ 27017 13,
    OMA.k _ 27043 2, OMA.k _ 27043 3, OMA.k _ 27043 5, OMA.k _ 27017 19, OMA.k _ 26953 53,
    OMA.k _ 26987 37, OMA.k _ 27061 2, OMA.k _ 27061 3, OMA.k _ 27067 2, OMA.k _ 27067 3,
    OMA.k _ 27073 2, OMA.k _ 27073 3, OMA.k _ 27077 3, OMA.k _ 27059 13, OMA.k _ 27067 11,
    OMA.k _ 27077 7, OMA.k _ 27091 2, OMA.k _ 27091 3, OMA.k _ 27091 5, OMA.k _ 27077 13,
    OMA.k _ 27103 2, OMA.k _ 27103 3, OMA.k _ 27109 2, OMA.k _ 27109 3, OMA.k _ 27109 5,
    OMA.k _ 27107 7, OMA.k _ 27103 11, OMA.k _ 26993 67, OMA.k _ 27127 2, OMA.k _ 27127 3,
    OMA.k _ 27127 5, OMA.k _ 27077 31, OMA.k _ 27109 17, OMA.k _ 27107 19, OMA.k _ 27143 3,
    OMA.k _ 27077 37, OMA.k _ 27109 23, OMA.k _ 27143 7, OMA.k _ 27127 17, OMA.k _ 27077 43,
    OMA.k _ 27109 29, OMA.k _ 27143 13, OMA.k _ 27127 23, OMA.k _ 27017 79, OMA.k _ 27073 53,
    OMA.k _ 27143 19, OMA.k _ 27179 3, OMA.k _ 26993 97, OMA.k _ 27109 41, OMA.k _ 27179 7,
    OMA.k _ 27191 3, OMA.k _ 27077 61, OMA.k _ 27197 3, OMA.k _ 27191 7, OMA.k _ 27127 41,
    OMA.k _ 27197 7, OMA.k _ 27211 2, OMA.k _ 27211 3, OMA.k _ 27211 5, OMA.k _ 27197 13,
    OMA.k _ 27109 59, OMA.k _ 27191 19, OMA.k _ 27211 11, OMA.k _ 27197 19, OMA.k _ 27073 83,
    OMA.k _ 27179 31, OMA.k _ 27241 2, OMA.k _ 27241 3, OMA.k _ 27241 5, OMA.k _ 27239 7,
    OMA.k _ 27253 2, OMA.k _ 27253 3, OMA.k _ 27259 2, OMA.k _ 27259 3, OMA.k _ 27259 5,
    OMA.k _ 27197 37, OMA.k _ 27271 2, OMA.k _ 27271 3, OMA.k _ 27277 2, OMA.k _ 27277 3,
    OMA.k _ 27283 2, OMA.k _ 27283 3, OMA.k _ 27283 5, OMA.k _ 27281 7, OMA.k _ 27277 11,
    OMA.k _ 27239 31, OMA.k _ 27299 3, OMA.k _ 27281 13, OMA.k _ 27277 17, OMA.k _ 27299 7,
    OMA.k _ 27283 17, OMA.k _ 27281 19, OMA.k _ 27277 23, OMA.k _ 27299 13, OMA.k _ 27283 23,
    OMA.k _ 27197 67, OMA.k _ 27329 3, OMA.k _ 27299 19, OMA.k _ 27337 2, OMA.k _ 27337 3,
    OMA.k _ 27337 5, OMA.k _ 27191 79, OMA.k _ 27271 41, OMA.k _ 27329 13, OMA.k _ 27337 11,
    OMA.k _ 27299 31, OMA.k _ 27361 2, OMA.k _ 27361 3, OMA.k _ 27367 2, OMA.k _ 27367 3,
    OMA.k _ 27367 5, OMA.k _ 27077 151, OMA.k _ 27361 11, OMA.k _ 27299 43, OMA.k _ 27367 11,
    OMA.k _ 27329 31, OMA.k _ 27361 17, OMA.k _ 27239 79, OMA.k _ 27397 2, OMA.k _ 27397 3,
    OMA.k _ 27397 5, OMA.k _ 27191 109, OMA.k _ 27409 2, OMA.k _ 27409 3, OMA.k _ 27409 5,
    OMA.k _ 27407 7, OMA.k _ 27367 29, OMA.k _ 27281 73, OMA.k _ 27427 2, OMA.k _ 27427 3,
    OMA.k _ 27431 3, OMA.k _ 27281 79, OMA.k _ 27437 3, OMA.k _ 27431 7, OMA.k _ 27427 11,
    OMA.k _ 27437 7, OMA.k _ 27449 3, OMA.k _ 27431 13, OMA.k _ 27457 2, OMA.k _ 27457 3,
    OMA.k _ 27457 5, OMA.k _ 27431 19, OMA.k _ 27427 23, OMA.k _ 27449 13, OMA.k _ 27457 11,
    OMA.k _ 27407 37, OMA.k _ 27481 2, OMA.k _ 27481 3, OMA.k _ 27487 2, OMA.k _ 27487 3,
    OMA.k _ 27487 5, OMA.k _ 27437 31]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C27501 : ∀ N : ℕ, 27501 ≤ N → N ≤ 28000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 27481 11, OMA.k _ 27479 13, OMA.k _ 27487 11, OMA.k _ 27449 31, OMA.k _ 27509 3,
    OMA.k _ 27479 19, OMA.k _ 27487 17, OMA.k _ 27509 7, OMA.k _ 27481 23, OMA.k _ 27407 61,
    OMA.k _ 27529 2, OMA.k _ 27529 3, OMA.k _ 27529 5, OMA.k _ 27527 7, OMA.k _ 27541 2,
    OMA.k _ 27541 3, OMA.k _ 27541 5, OMA.k _ 27539 7, OMA.k _ 27551 3, OMA.k _ 27437 61,
    OMA.k _ 27541 11, OMA.k _ 27551 7, OMA.k _ 27487 41, OMA.k _ 27509 31, OMA.k _ 27541 17,
    OMA.k _ 27551 13, OMA.k _ 27487 47, OMA.k _ 27509 37, OMA.k _ 27583 2, OMA.k _ 27583 3,
    OMA.k _ 27583 5, OMA.k _ 27581 7, OMA.k _ 27541 29, OMA.k _ 27539 31, OMA.k _ 27583 11,
    OMA.k _ 27581 13, OMA.k _ 27529 41, OMA.k _ 27551 31, OMA.k _ 27611 3, OMA.k _ 27581 19,
    OMA.k _ 27617 3, OMA.k _ 27611 7, OMA.k _ 27583 23, OMA.k _ 27617 7, OMA.k _ 27631 2,
    OMA.k _ 27631 3, OMA.k _ 27631 5, OMA.k _ 27617 13, OMA.k _ 27541 53, OMA.k _ 27611 19,
    OMA.k _ 27647 3, OMA.k _ 27617 19, OMA.k _ 27653 3, OMA.k _ 27647 7, OMA.k _ 27631 17,
    OMA.k _ 27653 7, OMA.k _ 27529 71, OMA.k _ 27647 13, OMA.k _ 27673 2, OMA.k _ 27673 3,
    OMA.k _ 27673 5, OMA.k _ 27647 19, OMA.k _ 27631 29, OMA.k _ 27653 19, OMA.k _ 27691 2,
    OMA.k _ 27691 3, OMA.k _ 27697 2, OMA.k _ 27697 3, OMA.k _ 27701 3, OMA.k _ 27647 31,
    OMA.k _ 27691 11, OMA.k _ 27701 7, OMA.k _ 27697 11, OMA.k _ 27647 37, OMA.k _ 27691 17,
    OMA.k _ 27701 13, OMA.k _ 27697 17, OMA.k _ 27647 43, OMA.k _ 27733 2, OMA.k _ 27733 3,
    OMA.k _ 27739 2, OMA.k _ 27739 3, OMA.k _ 27743 3, OMA.k _ 27737 7, OMA.k _ 27751 2,
    OMA.k _ 27751 3, OMA.k _ 27751 5, OMA.k _ 27749 7, OMA.k _ 27763 2, OMA.k _ 27763 3,
    OMA.k _ 27767 3, OMA.k _ 27749 13, OMA.k _ 27773 3, OMA.k _ 27767 7, OMA.k _ 27779 3,
    OMA.k _ 27773 7, OMA.k _ 27733 29, OMA.k _ 27779 7, OMA.k _ 27793 2, OMA.k _ 27793 3,
    OMA.k _ 27799 2, OMA.k _ 27799 3, OMA.k _ 27803 3, OMA.k _ 27773 19, OMA.k _ 27809 3,
    OMA.k _ 27803 7, OMA.k _ 27817 2, OMA.k _ 27817 3, OMA.k _ 27823 2, OMA.k _ 27823 3,
    OMA.k _ 27827 3, OMA.k _ 27809 13, OMA.k _ 27817 11, OMA.k _ 27827 7, OMA.k _ 27823 11,
    OMA.k _ 27809 19, OMA.k _ 27847 2, OMA.k _ 27847 3, OMA.k _ 27851 3, OMA.k _ 27773 43,
    OMA.k _ 27817 23, OMA.k _ 27851 7, OMA.k _ 27847 11, OMA.k _ 27809 31, OMA.k _ 27817 29,
    OMA.k _ 27851 13, OMA.k _ 27847 17, OMA.k _ 27809 37, OMA.k _ 27883 2, OMA.k _ 27883 3,
    OMA.k _ 27883 5, OMA.k _ 27809 43, OMA.k _ 27893 3, OMA.k _ 27827 37, OMA.k _ 27901 2,
    OMA.k _ 27901 3, OMA.k _ 27901 5, OMA.k _ 27851 31, OMA.k _ 27883 17, OMA.k _ 27893 13,
    OMA.k _ 27919 2, OMA.k _ 27919 3, OMA.k _ 27919 5, OMA.k _ 27917 7, OMA.k _ 27901 17,
    OMA.k _ 27851 43, OMA.k _ 27919 11, OMA.k _ 27917 13, OMA.k _ 27943 2, OMA.k _ 27943 3,
    OMA.k _ 27947 3, OMA.k _ 27941 7, OMA.k _ 27953 3, OMA.k _ 27947 7, OMA.k _ 27961 2,
    OMA.k _ 27961 3, OMA.k _ 27967 2, OMA.k _ 27967 3, OMA.k _ 27967 5, OMA.k _ 27953 13,
    OMA.k _ 27961 11, OMA.k _ 27947 19, OMA.k _ 27983 3, OMA.k _ 27953 19, OMA.k _ 27961 17,
    OMA.k _ 27983 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C28001 : ∀ N : ℕ, 28001 ≤ N → N ≤ 28500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 27997 2, OMA.k _ 27997 3, OMA.k _ 28001 3, OMA.k _ 27983 13, OMA.k _ 27967 23,
    OMA.k _ 28001 7, OMA.k _ 27997 11, OMA.k _ 27983 19, OMA.k _ 28019 3, OMA.k _ 28001 13,
    OMA.k _ 28027 2, OMA.k _ 28027 3, OMA.k _ 28031 3, OMA.k _ 28001 19, OMA.k _ 27997 23,
    OMA.k _ 28031 7, OMA.k _ 28027 11, OMA.k _ 27917 67, OMA.k _ 28051 2, OMA.k _ 28051 3,
    OMA.k _ 28057 2, OMA.k _ 28057 3, OMA.k _ 28057 5, OMA.k _ 28031 19, OMA.k _ 28069 2,
    OMA.k _ 28069 3, OMA.k _ 28069 5, OMA.k _ 28019 31, OMA.k _ 28081 2, OMA.k _ 28081 3,
    OMA.k _ 28087 2, OMA.k _ 28087 3, OMA.k _ 28087 5, OMA.k _ 27953 73, OMA.k _ 28099 2,
    OMA.k _ 28099 3, OMA.k _ 28099 5, OMA.k _ 28097 7, OMA.k _ 28111 2, OMA.k _ 28111 3,
    OMA.k _ 28111 5, OMA.k _ 28109 7, OMA.k _ 28123 2, OMA.k _ 28123 3, OMA.k _ 28123 5,
    OMA.k _ 28109 13, OMA.k _ 28081 29, OMA.k _ 28019 61, OMA.k _ 28123 11, OMA.k _ 28109 19,
    OMA.k _ 28069 41, OMA.k _ 28031 61, OMA.k _ 28151 3, OMA.k _ 28097 31, OMA.k _ 28081 41,
    OMA.k _ 28151 7, OMA.k _ 28163 3, OMA.k _ 28109 31, OMA.k _ 28081 47, OMA.k _ 28163 7,
    OMA.k _ 28123 29, OMA.k _ 28109 37, OMA.k _ 28183 2, OMA.k _ 28183 3, OMA.k _ 28183 5,
    OMA.k _ 28181 7, OMA.k _ 28081 59, OMA.k _ 28163 19, OMA.k _ 28201 2, OMA.k _ 28201 3,
    OMA.k _ 28201 5, OMA.k _ 28151 31, OMA.k _ 28211 3, OMA.k _ 28181 19, OMA.k _ 28219 2,
    OMA.k _ 28219 3, OMA.k _ 28219 5, OMA.k _ 28109 61, OMA.k _ 28229 3, OMA.k _ 28211 13,
    OMA.k _ 28219 11, OMA.k _ 28229 7, OMA.k _ 28201 23, OMA.k _ 28211 19, OMA.k _ 28219 17,
    OMA.k _ 28229 13, OMA.k _ 28201 29, OMA.k _ 27983 139, OMA.k _ 28219 23, OMA.k _ 28229 19,
    OMA.k _ 28069 101, OMA.k _ 28211 31, OMA.k _ 28219 29, OMA.k _ 28001 139, OMA.k _ 28279 2,
    OMA.k _ 28279 3, OMA.k _ 28283 3, OMA.k _ 28277 7, OMA.k _ 28289 3, OMA.k _ 28283 7,
    OMA.k _ 28297 2, OMA.k _ 28297 3, OMA.k _ 28297 5, OMA.k _ 28283 13, OMA.k _ 28309 2,
    OMA.k _ 28309 3, OMA.k _ 28309 5, OMA.k _ 28307 7, OMA.k _ 28319 3, OMA.k _ 28289 19,
    OMA.k _ 28309 11, OMA.k _ 28319 7, OMA.k _ 28279 29, OMA.k _ 28277 31, OMA.k _ 28309 17,
    OMA.k _ 28319 13, OMA.k _ 28183 83, OMA.k _ 28289 31, OMA.k _ 28351 2, OMA.k _ 28351 3,
    OMA.k _ 28351 5, OMA.k _ 28349 7, OMA.k _ 28309 29, OMA.k _ 28307 31, OMA.k _ 28351 11,
    OMA.k _ 28349 13, OMA.k _ 28297 41, OMA.k _ 28319 31, OMA.k _ 28351 17, OMA.k _ 28349 19,
    OMA.k _ 28387 2, OMA.k _ 28387 3, OMA.k _ 28393 2, OMA.k _ 28393 3, OMA.k _ 28393 5,
    OMA.k _ 28319 43, OMA.k _ 28403 3, OMA.k _ 28349 31, OMA.k _ 28411 2, OMA.k _ 28411 3,
    OMA.k _ 28411 5, OMA.k _ 28409 7, OMA.k _ 28393 17, OMA.k _ 28403 13, OMA.k _ 28429 2,
    OMA.k _ 28429 3, OMA.k _ 28433 3, OMA.k _ 28403 19, OMA.k _ 28439 3, OMA.k _ 28433 7,
    OMA.k _ 28447 2, OMA.k _ 28447 3, OMA.k _ 28447 5, OMA.k _ 28433 13, OMA.k _ 28429 17,
    OMA.k _ 28439 13, OMA.k _ 28463 3, OMA.k _ 28433 19, OMA.k _ 28429 23, OMA.k _ 28463 7,
    OMA.k _ 28477 2, OMA.k _ 28477 3, OMA.k _ 28477 5, OMA.k _ 28463 13, OMA.k _ 28447 23,
    OMA.k _ 28433 31, OMA.k _ 28493 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C28501 : ∀ N : ℕ, 28501 ≤ N → N ≤ 29000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 28463 19, OMA.k _ 28499 3, OMA.k _ 28493 7, OMA.k _ 28477 17, OMA.k _ 28499 7,
    OMA.k _ 28513 2, OMA.k _ 28513 3, OMA.k _ 28517 3, OMA.k _ 28499 13, OMA.k _ 28447 41,
    OMA.k _ 28517 7, OMA.k _ 28513 11, OMA.k _ 28499 19, OMA.k _ 28537 2, OMA.k _ 28537 3,
    OMA.k _ 28541 3, OMA.k _ 28463 43, OMA.k _ 28549 2, OMA.k _ 28549 3, OMA.k _ 28549 5,
    OMA.k _ 28547 7, OMA.k _ 28559 3, OMA.k _ 28541 13, OMA.k _ 28549 11, OMA.k _ 28559 7,
    OMA.k _ 28573 2, OMA.k _ 28573 3, OMA.k _ 28579 2, OMA.k _ 28579 3, OMA.k _ 28579 5,
    OMA.k _ 28517 37, OMA.k _ 28591 2, OMA.k _ 28591 3, OMA.k _ 28597 2, OMA.k _ 28597 3,
    OMA.k _ 28603 2, OMA.k _ 28603 3, OMA.k _ 28607 3, OMA.k _ 28541 37, OMA.k _ 28597 11,
    OMA.k _ 28607 7, OMA.k _ 28621 2, OMA.k _ 28621 3, OMA.k _ 28627 2, OMA.k _ 28627 3,
    OMA.k _ 28631 3, OMA.k _ 28517 61, OMA.k _ 28621 11, OMA.k _ 28631 7, OMA.k _ 28643 3,
    OMA.k _ 28517 67, OMA.k _ 28649 3, OMA.k _ 28643 7, OMA.k _ 28657 2, OMA.k _ 28657 3,
    OMA.k _ 28663 2, OMA.k _ 28663 3, OMA.k _ 28669 2, OMA.k _ 28669 3, OMA.k _ 28669 5,
    OMA.k _ 28643 19, OMA.k _ 28663 11, OMA.k _ 28661 13, OMA.k _ 28687 2, OMA.k _ 28687 3,
    OMA.k _ 28687 5, OMA.k _ 28661 19, OMA.k _ 28697 3, OMA.k _ 28643 31, OMA.k _ 28703 3,
    OMA.k _ 28697 7, OMA.k _ 28711 2, OMA.k _ 28711 3, OMA.k _ 28711 5, OMA.k _ 28697 13,
    OMA.k _ 28723 2, OMA.k _ 28723 3, OMA.k _ 28729 2, OMA.k _ 28729 3, OMA.k _ 28729 5,
    OMA.k _ 28703 19, OMA.k _ 28723 11, OMA.k _ 28661 43, OMA.k _ 28729 11, OMA.k _ 28631 61,
    OMA.k _ 28753 2, OMA.k _ 28753 3, OMA.k _ 28759 2, OMA.k _ 28759 3, OMA.k _ 28759 5,
    OMA.k _ 28697 37, OMA.k _ 28771 2, OMA.k _ 28771 3, OMA.k _ 28771 5, OMA.k _ 28697 43,
    OMA.k _ 28753 17, OMA.k _ 28751 19, OMA.k _ 28789 2, OMA.k _ 28789 3, OMA.k _ 28793 3,
    OMA.k _ 28643 79, OMA.k _ 28771 17, OMA.k _ 28793 7, OMA.k _ 28807 2, OMA.k _ 28807 3,
    OMA.k _ 28813 2, OMA.k _ 28813 3, OMA.k _ 28817 3, OMA.k _ 28751 37, OMA.k _ 28807 11,
    OMA.k _ 28817 7, OMA.k _ 28813 11, OMA.k _ 28751 43, OMA.k _ 28837 2, OMA.k _ 28837 3,
    OMA.k _ 28843 2, OMA.k _ 28843 3, OMA.k _ 28843 5, OMA.k _ 28817 19, OMA.k _ 28837 11,
    OMA.k _ 28703 79, OMA.k _ 28859 3, OMA.k _ 28793 37, OMA.k _ 28867 2, OMA.k _ 28867 3,
    OMA.k _ 28871 3, OMA.k _ 28817 31, OMA.k _ 28879 2, OMA.k _ 28879 3, OMA.k _ 28879 5,
    OMA.k _ 28817 37, OMA.k _ 28837 29, OMA.k _ 28871 13, OMA.k _ 28879 11, OMA.k _ 28817 43,
    OMA.k _ 28901 3, OMA.k _ 28871 19, OMA.k _ 28909 2, OMA.k _ 28909 3, OMA.k _ 28909 5,
    OMA.k _ 28859 31, OMA.k _ 28921 2, OMA.k _ 28921 3, OMA.k _ 28927 2, OMA.k _ 28927 3,
    OMA.k _ 28933 2, OMA.k _ 28933 3, OMA.k _ 28933 5, OMA.k _ 28871 37, OMA.k _ 28927 11,
    OMA.k _ 28817 67, OMA.k _ 28949 3, OMA.k _ 28871 43, OMA.k _ 28927 17, OMA.k _ 28949 7,
    OMA.k _ 28961 3, OMA.k _ 28751 109, OMA.k _ 28927 23, OMA.k _ 28961 7, OMA.k _ 28933 23,
    OMA.k _ 28859 61, OMA.k _ 28979 3, OMA.k _ 28961 13, OMA.k _ 28933 29, OMA.k _ 28979 7,
    OMA.k _ 28879 59, OMA.k _ 28961 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C29001 : ∀ N : ℕ, 29001 ≤ N → N ≤ 29500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x1; decide; done) | (absurd x0; decide; done) | skip
  exacts [OMA.k _ 28921 41, OMA.k _ 28979 13, OMA.k _ 28927 41, OMA.k _ 28949 31, OMA.k _ 29009 3,
    OMA.k _ 28979 19, OMA.k _ 29017 2, OMA.k _ 29017 3, OMA.k _ 29023 2, OMA.k _ 29023 3,
    OMA.k _ 29027 3, OMA.k _ 29021 7, OMA.k _ 29033 3, OMA.k _ 29027 7, OMA.k _ 29023 11,
    OMA.k _ 29033 7, OMA.k _ 29017 17, OMA.k _ 29027 13, OMA.k _ 29023 17, OMA.k _ 29033 13,
    OMA.k _ 29059 2, OMA.k _ 29059 3, OMA.k _ 29063 3, OMA.k _ 29033 19, OMA.k _ 29017 29,
    OMA.k _ 29063 7, OMA.k _ 29077 2, OMA.k _ 29077 3, OMA.k _ 29077 5, OMA.k _ 29063 13,
    OMA.k _ 29059 17, OMA.k _ 29033 31, OMA.k _ 29077 11, OMA.k _ 29063 19, OMA.k _ 29101 2,
    OMA.k _ 29101 3, OMA.k _ 29101 5, OMA.k _ 29027 43, OMA.k _ 29059 29, OMA.k _ 29033 43,
    OMA.k _ 29101 11, OMA.k _ 29063 31, OMA.k _ 29123 3, OMA.k _ 29009 61, OMA.k _ 29131 2,
    OMA.k _ 29131 3, OMA.k _ 29137 2, OMA.k _ 29137 3, OMA.k _ 29137 5, OMA.k _ 29123 13,
    OMA.k _ 29147 3, OMA.k _ 29129 13, OMA.k _ 29153 3, OMA.k _ 29147 7, OMA.k _ 29131 17,
    OMA.k _ 29153 7, OMA.k _ 29167 2, OMA.k _ 29167 3, OMA.k _ 29173 2, OMA.k _ 29173 3,
    OMA.k _ 29179 2, OMA.k _ 29179 3, OMA.k _ 29179 5, OMA.k _ 29153 19, OMA.k _ 29191 2,
    OMA.k _ 29191 3, OMA.k _ 29191 5, OMA.k _ 29129 37, OMA.k _ 29201 3, OMA.k _ 29147 31,
    OMA.k _ 29209 2, OMA.k _ 29209 3, OMA.k _ 29209 5, OMA.k _ 29207 7, OMA.k _ 29221 2,
    OMA.k _ 29221 3, OMA.k _ 29221 5, OMA.k _ 29207 13, OMA.k _ 29231 3, OMA.k _ 29201 19,
    OMA.k _ 29221 11, OMA.k _ 29231 7, OMA.k _ 29243 3, OMA.k _ 29129 61, OMA.k _ 29251 2,
    OMA.k _ 29251 3, OMA.k _ 29251 5, OMA.k _ 29201 31, OMA.k _ 29221 23, OMA.k _ 29243 13,
    OMA.k _ 29269 2, OMA.k _ 29269 3, OMA.k _ 29269 5, OMA.k _ 29243 19, OMA.k _ 29251 17,
    OMA.k _ 29201 43, OMA.k _ 29287 2, OMA.k _ 29287 3, OMA.k _ 29287 5, OMA.k _ 29153 73,
    OMA.k _ 29297 3, OMA.k _ 29243 31, OMA.k _ 29303 3, OMA.k _ 29297 7, OMA.k _ 29311 2,
    OMA.k _ 29311 3, OMA.k _ 29311 5, OMA.k _ 29297 13, OMA.k _ 29269 29, OMA.k _ 29303 13,
    OMA.k _ 29327 3, OMA.k _ 29297 19, OMA.k _ 29333 3, OMA.k _ 29327 7, OMA.k _ 29339 3,
    OMA.k _ 29333 7, OMA.k _ 29347 2, OMA.k _ 29347 3, OMA.k _ 29347 5, OMA.k _ 29333 13,
    OMA.k _ 29269 47, OMA.k _ 29339 13, OMA.k _ 29363 3, OMA.k _ 29333 19, OMA.k _ 29269 53,
    OMA.k _ 29363 7, OMA.k _ 29347 17, OMA.k _ 29297 43, OMA.k _ 29383 2, OMA.k _ 29383 3,
    OMA.k _ 29389 2, OMA.k _ 29389 3, OMA.k _ 29389 5, OMA.k _ 29387 7, OMA.k _ 29401 2,
    OMA.k _ 29401 3, OMA.k _ 29401 5, OMA.k _ 29399 7, OMA.k _ 29411 3, OMA.k _ 29333 43,
    OMA.k _ 29401 11, OMA.k _ 29411 7, OMA.k _ 29423 3, OMA.k _ 29297 67, OMA.k _ 29429 3,
    OMA.k _ 29423 7, OMA.k _ 29437 2, OMA.k _ 29437 3, OMA.k _ 29443 2, OMA.k _ 29443 3,
    OMA.k _ 29443 5, OMA.k _ 29429 13, OMA.k _ 29453 3, OMA.k _ 29423 19, OMA.k _ 29443 11,
    OMA.k _ 29453 7, OMA.k _ 29437 17, OMA.k _ 29411 31, OMA.k _ 29473 2, OMA.k _ 29473 3,
    OMA.k _ 29473 5, OMA.k _ 29423 31, OMA.k _ 29483 3, OMA.k _ 29453 19, OMA.k _ 29473 11,
    OMA.k _ 29483 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C29501 : ∀ N : ℕ, 29501 ≤ N → N ≤ 30000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 29443 29, OMA.k _ 29429 37, OMA.k _ 29501 3, OMA.k _ 29483 13, OMA.k _ 29347 83,
    OMA.k _ 29501 7, OMA.k _ 29473 23, OMA.k _ 29483 19, OMA.k _ 29443 41, OMA.k _ 29501 13,
    OMA.k _ 29527 2, OMA.k _ 29527 3, OMA.k _ 29531 3, OMA.k _ 29501 19, OMA.k _ 29537 3,
    OMA.k _ 29531 7, OMA.k _ 29527 11, OMA.k _ 29537 7, OMA.k _ 29473 41, OMA.k _ 29531 13,
    OMA.k _ 29527 17, OMA.k _ 29537 13, OMA.k _ 29473 47, OMA.k _ 29531 19, OMA.k _ 29569 2,
    OMA.k _ 29569 3, OMA.k _ 29573 3, OMA.k _ 29567 7, OMA.k _ 29581 2, OMA.k _ 29581 3,
    OMA.k _ 29587 2, OMA.k _ 29587 3, OMA.k _ 29587 5, OMA.k _ 29573 13, OMA.k _ 29599 2,
    OMA.k _ 29599 3, OMA.k _ 29599 5, OMA.k _ 29573 19, OMA.k _ 29611 2, OMA.k _ 29611 3,
    OMA.k _ 29611 5, OMA.k _ 29537 43, OMA.k _ 29581 23, OMA.k _ 29567 31, OMA.k _ 29629 2,
    OMA.k _ 29629 3, OMA.k _ 29633 3, OMA.k _ 29567 37, OMA.k _ 29641 2, OMA.k _ 29641 3,
    OMA.k _ 29641 5, OMA.k _ 29567 43, OMA.k _ 29611 23, OMA.k _ 29633 13, OMA.k _ 29641 11,
    OMA.k _ 29531 67, OMA.k _ 29663 3, OMA.k _ 29633 19, OMA.k _ 29671 2, OMA.k _ 29671 3,
    OMA.k _ 29671 5, OMA.k _ 29669 7, OMA.k _ 29683 2, OMA.k _ 29683 3, OMA.k _ 29683 5,
    OMA.k _ 29669 13, OMA.k _ 29641 29, OMA.k _ 29663 19, OMA.k _ 29683 11, OMA.k _ 29669 19,
    OMA.k _ 29629 41, OMA.k _ 29567 73, OMA.k _ 29683 17, OMA.k _ 29633 43, OMA.k _ 29717 3,
    OMA.k _ 29663 31, OMA.k _ 29723 3, OMA.k _ 29717 7, OMA.k _ 29641 47, OMA.k _ 29723 7,
    OMA.k _ 29683 29, OMA.k _ 29717 13, OMA.k _ 29741 3, OMA.k _ 29723 13, OMA.k _ 29671 41,
    OMA.k _ 29741 7, OMA.k _ 29753 3, OMA.k _ 29723 19, OMA.k _ 29761 2, OMA.k _ 29761 3,
    OMA.k _ 29761 5, OMA.k _ 29759 7, OMA.k _ 29683 47, OMA.k _ 29753 13, OMA.k _ 29761 11,
    OMA.k _ 29759 13, OMA.k _ 29683 53, OMA.k _ 29753 19, OMA.k _ 29789 3, OMA.k _ 29759 19,
    OMA.k _ 29683 59, OMA.k _ 29789 7, OMA.k _ 29803 2, OMA.k _ 29803 3, OMA.k _ 29803 5,
    OMA.k _ 29789 13, OMA.k _ 29761 29, OMA.k _ 29759 31, OMA.k _ 29819 3, OMA.k _ 29789 19,
    OMA.k _ 29629 101, OMA.k _ 29819 7, OMA.k _ 29833 2, OMA.k _ 29833 3, OMA.k _ 29837 3,
    OMA.k _ 29819 13, OMA.k _ 29803 23, OMA.k _ 29837 7, OMA.k _ 29851 2, OMA.k _ 29851 3,
    OMA.k _ 29851 5, OMA.k _ 29837 13, OMA.k _ 29863 2, OMA.k _ 29863 3, OMA.k _ 29867 3,
    OMA.k _ 29837 19, OMA.k _ 29873 3, OMA.k _ 29867 7, OMA.k _ 29881 2, OMA.k _ 29881 3,
    OMA.k _ 29881 5, OMA.k _ 29879 7, OMA.k _ 29863 17, OMA.k _ 29873 13, OMA.k _ 29881 11,
    OMA.k _ 29879 13, OMA.k _ 29863 23, OMA.k _ 29873 19, OMA.k _ 29881 17, OMA.k _ 29879 19,
    OMA.k _ 29917 2, OMA.k _ 29917 3, OMA.k _ 29921 3, OMA.k _ 29867 31, OMA.k _ 29927 3,
    OMA.k _ 29921 7, OMA.k _ 29917 11, OMA.k _ 29927 7, OMA.k _ 29863 41, OMA.k _ 29921 13,
    OMA.k _ 29947 2, OMA.k _ 29947 3, OMA.k _ 29947 5, OMA.k _ 29921 19, OMA.k _ 29959 2,
    OMA.k _ 29959 3, OMA.k _ 29959 5, OMA.k _ 29837 67, OMA.k _ 29917 29, OMA.k _ 29819 79,
    OMA.k _ 29959 11, OMA.k _ 29921 31, OMA.k _ 29983 2, OMA.k _ 29983 3, OMA.k _ 29989 2,
    OMA.k _ 29989 3, OMA.k _ 29989 5]

end OMA.Sol_oeis_a185091_R2_H1_R1_H2

open OMA.Sol_oeis_a185091_R2_H1_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a185091_R2_H1_R1.H2 := by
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
