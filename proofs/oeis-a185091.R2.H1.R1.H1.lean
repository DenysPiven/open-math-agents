import OMAReductions.R_oeis_a185091_R2_H1_R1
import Mathlib

open  OMA.R_oeis_a185091_R2_H1_R1 in
theorem OMA.k (N p q : ℕ) (h : p.Prime ∧ q.Prime ∧ N = p + 2 * q := by refine ⟨by norm_num, by norm_num, by norm_num⟩) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := ⟨p, q, h⟩


namespace OMA.Sol_oeis_a185091_R2_H1_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10002 : ∀ N : ℕ, 10002 ≤ N → N ≤ 10501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 9941 31, OMA.k _ 9973 17, OMA.k _ 9923 43, OMA.k _ 10009 2, OMA.k _ 10009 3,
    OMA.k _ 10009 5, OMA.k _ 10007 7, OMA.k _ 9967 29, OMA.k _ 9941 43, OMA.k _ 10009 11,
    OMA.k _ 10007 13, OMA.k _ 9931 53, OMA.k _ 9833 103, OMA.k _ 10039 2, OMA.k _ 10039 3,
    OMA.k _ 10039 5, OMA.k _ 10037 7, OMA.k _ 10009 23, OMA.k _ 9923 67, OMA.k _ 10039 11,
    OMA.k _ 10037 13, OMA.k _ 10061 3, OMA.k _ 10007 31, OMA.k _ 10069 2, OMA.k _ 10069 3,
    OMA.k _ 10069 5, OMA.k _ 10067 7, OMA.k _ 10079 3, OMA.k _ 10061 13, OMA.k _ 10069 11,
    OMA.k _ 10079 7, OMA.k _ 10093 2, OMA.k _ 10093 3, OMA.k _ 10099 2, OMA.k _ 10099 3,
    OMA.k _ 10103 3, OMA.k _ 10037 37, OMA.k _ 10111 2, OMA.k _ 10111 3, OMA.k _ 10111 5,
    OMA.k _ 10061 31, OMA.k _ 10093 17, OMA.k _ 10103 13, OMA.k _ 10111 11, OMA.k _ 10061 37,
    OMA.k _ 10133 3, OMA.k _ 10103 19, OMA.k _ 10141 2, OMA.k _ 10141 3, OMA.k _ 10141 5,
    OMA.k _ 10139 7, OMA.k _ 10151 3, OMA.k _ 10133 13, OMA.k _ 10159 2, OMA.k _ 10159 3,
    OMA.k _ 10163 3, OMA.k _ 10133 19, OMA.k _ 10169 3, OMA.k _ 10163 7, OMA.k _ 10177 2,
    OMA.k _ 10177 3, OMA.k _ 10181 3, OMA.k _ 10163 13, OMA.k _ 10159 17, OMA.k _ 10181 7,
    OMA.k _ 10193 3, OMA.k _ 10163 19, OMA.k _ 10159 23, OMA.k _ 10193 7, OMA.k _ 10177 17,
    OMA.k _ 10151 31, OMA.k _ 10211 3, OMA.k _ 10193 13, OMA.k _ 10177 23, OMA.k _ 10211 7,
    OMA.k _ 10223 3, OMA.k _ 10193 19, OMA.k _ 10177 29, OMA.k _ 10223 7, OMA.k _ 10159 41,
    OMA.k _ 10181 31, OMA.k _ 10243 2, OMA.k _ 10243 3, OMA.k _ 10247 3, OMA.k _ 10193 31,
    OMA.k _ 10253 3, OMA.k _ 10247 7, OMA.k _ 10259 3, OMA.k _ 10253 7, OMA.k _ 10267 2,
    OMA.k _ 10267 3, OMA.k _ 10273 2, OMA.k _ 10273 3, OMA.k _ 10273 5, OMA.k _ 10271 7,
    OMA.k _ 10267 11, OMA.k _ 10253 19, OMA.k _ 10289 3, OMA.k _ 10271 13, OMA.k _ 10267 17,
    OMA.k _ 10289 7, OMA.k _ 10303 2, OMA.k _ 10303 3, OMA.k _ 10303 5, OMA.k _ 10301 7,
    OMA.k _ 10313 3, OMA.k _ 10259 31, OMA.k _ 10321 2, OMA.k _ 10321 3, OMA.k _ 10321 5,
    OMA.k _ 10271 31, OMA.k _ 10333 2, OMA.k _ 10333 3, OMA.k _ 10337 3, OMA.k _ 10331 7,
    OMA.k _ 10343 3, OMA.k _ 10337 7, OMA.k _ 10333 11, OMA.k _ 10343 7, OMA.k _ 10357 2,
    OMA.k _ 10357 3, OMA.k _ 10357 5, OMA.k _ 10343 13, OMA.k _ 10369 2, OMA.k _ 10369 3,
    OMA.k _ 10369 5, OMA.k _ 10343 19, OMA.k _ 10303 41, OMA.k _ 10313 37, OMA.k _ 10369 11,
    OMA.k _ 10331 31, OMA.k _ 10391 3, OMA.k _ 10337 31, OMA.k _ 10399 2, OMA.k _ 10399 3,
    OMA.k _ 10399 5, OMA.k _ 10337 37, OMA.k _ 10369 23, OMA.k _ 10391 13, OMA.k _ 10399 11,
    OMA.k _ 10337 43, OMA.k _ 10369 29, OMA.k _ 10391 19, OMA.k _ 10429 2, OMA.k _ 10429 3,
    OMA.k _ 10433 3, OMA.k _ 10427 7, OMA.k _ 10399 23, OMA.k _ 10433 7, OMA.k _ 10429 11,
    OMA.k _ 10427 13, OMA.k _ 10453 2, OMA.k _ 10453 3, OMA.k _ 10459 2, OMA.k _ 10459 3,
    OMA.k _ 10463 3, OMA.k _ 10457 7, OMA.k _ 10453 11, OMA.k _ 10463 7, OMA.k _ 10477 2,
    OMA.k _ 10477 3, OMA.k _ 10477 5, OMA.k _ 10463 13, OMA.k _ 10487 3, OMA.k _ 10457 19,
    OMA.k _ 10477 11, OMA.k _ 10487 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10502 : ∀ N : ℕ, 10502 ≤ N → N ≤ 11001 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 10501 2, OMA.k _ 10501 3, OMA.k _ 10501 5, OMA.k _ 10499 7, OMA.k _ 10513 2,
    OMA.k _ 10513 3, OMA.k _ 10513 5, OMA.k _ 10499 13, OMA.k _ 10303 113, OMA.k _ 10457 37,
    OMA.k _ 10531 2, OMA.k _ 10531 3, OMA.k _ 10531 5, OMA.k _ 10529 7, OMA.k _ 10513 17,
    OMA.k _ 10487 31, OMA.k _ 10531 11, OMA.k _ 10529 13, OMA.k _ 10513 23, OMA.k _ 10499 31,
    OMA.k _ 10559 3, OMA.k _ 10529 19, OMA.k _ 10567 2, OMA.k _ 10567 3, OMA.k _ 10567 5,
    OMA.k _ 10457 61, OMA.k _ 10501 41, OMA.k _ 10559 13, OMA.k _ 10567 11, OMA.k _ 10529 31,
    OMA.k _ 10589 3, OMA.k _ 10559 19, OMA.k _ 10597 2, OMA.k _ 10597 3, OMA.k _ 10601 3,
    OMA.k _ 10487 61, OMA.k _ 10607 3, OMA.k _ 10601 7, OMA.k _ 10613 3, OMA.k _ 10607 7,
    OMA.k _ 10567 29, OMA.k _ 10613 7, OMA.k _ 10627 2, OMA.k _ 10627 3, OMA.k _ 10631 3,
    OMA.k _ 10613 13, OMA.k _ 10639 2, OMA.k _ 10639 3, OMA.k _ 10639 5, OMA.k _ 10613 19,
    OMA.k _ 10651 2, OMA.k _ 10651 3, OMA.k _ 10657 2, OMA.k _ 10657 3, OMA.k _ 10663 2,
    OMA.k _ 10663 3, OMA.k _ 10667 3, OMA.k _ 10613 31, OMA.k _ 10657 11, OMA.k _ 10667 7,
    OMA.k _ 10663 11, OMA.k _ 10613 37, OMA.k _ 10687 2, OMA.k _ 10687 3, OMA.k _ 10691 3,
    OMA.k _ 10613 43, OMA.k _ 10657 23, OMA.k _ 10691 7, OMA.k _ 10687 11, OMA.k _ 10589 61,
    OMA.k _ 10711 2, OMA.k _ 10711 3, OMA.k _ 10711 5, OMA.k _ 10709 7, OMA.k _ 10723 2,
    OMA.k _ 10723 3, OMA.k _ 10729 2, OMA.k _ 10729 3, OMA.k _ 10733 3, OMA.k _ 10667 37,
    OMA.k _ 10739 3, OMA.k _ 10733 7, OMA.k _ 10729 11, OMA.k _ 10739 7, OMA.k _ 10753 2,
    OMA.k _ 10753 3, OMA.k _ 10753 5, OMA.k _ 10739 13, OMA.k _ 10723 23, OMA.k _ 10733 19,
    OMA.k _ 10771 2, OMA.k _ 10771 3, OMA.k _ 10771 5, OMA.k _ 10709 37, OMA.k _ 10781 3,
    OMA.k _ 10667 61, OMA.k _ 10789 2, OMA.k _ 10789 3, OMA.k _ 10789 5, OMA.k _ 10739 31,
    OMA.k _ 10799 3, OMA.k _ 10781 13, OMA.k _ 10789 11, OMA.k _ 10799 7, OMA.k _ 10771 23,
    OMA.k _ 10781 19, OMA.k _ 10789 17, OMA.k _ 10799 13, OMA.k _ 10771 29, OMA.k _ 10709 61,
    OMA.k _ 10831 2, OMA.k _ 10831 3, OMA.k _ 10837 2, OMA.k _ 10837 3, OMA.k _ 10837 5,
    OMA.k _ 10691 79, OMA.k _ 10847 3, OMA.k _ 10781 37, OMA.k _ 10853 3, OMA.k _ 10847 7,
    OMA.k _ 10861 2, OMA.k _ 10861 3, OMA.k _ 10867 2, OMA.k _ 10867 3, OMA.k _ 10867 5,
    OMA.k _ 10853 13, OMA.k _ 10861 11, OMA.k _ 10859 13, OMA.k _ 10883 3, OMA.k _ 10853 19,
    OMA.k _ 10891 2, OMA.k _ 10891 3, OMA.k _ 10891 5, OMA.k _ 10889 7, OMA.k _ 10903 2,
    OMA.k _ 10903 3, OMA.k _ 10909 2, OMA.k _ 10909 3, OMA.k _ 10909 5, OMA.k _ 10883 19,
    OMA.k _ 10903 11, OMA.k _ 10889 19, OMA.k _ 10909 11, OMA.k _ 10859 37, OMA.k _ 10903 17,
    OMA.k _ 10853 43, OMA.k _ 10939 2, OMA.k _ 10939 3, OMA.k _ 10939 5, OMA.k _ 10937 7,
    OMA.k _ 10949 3, OMA.k _ 10883 37, OMA.k _ 10957 2, OMA.k _ 10957 3, OMA.k _ 10957 5,
    OMA.k _ 10883 43, OMA.k _ 10939 17, OMA.k _ 10949 13, OMA.k _ 10973 3, OMA.k _ 10859 61,
    OMA.k _ 10979 3, OMA.k _ 10973 7, OMA.k _ 10987 2, OMA.k _ 10987 3, OMA.k _ 10993 2,
    OMA.k _ 10993 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C11002 : ∀ N : ℕ, 11002 ≤ N → N ≤ 11501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 10993 5, OMA.k _ 10979 13, OMA.k _ 11003 3, OMA.k _ 10973 19, OMA.k _ 10993 11,
    OMA.k _ 11003 7, OMA.k _ 10987 17, OMA.k _ 10949 37, OMA.k _ 10993 17, OMA.k _ 11003 13,
    OMA.k _ 11027 3, OMA.k _ 10973 31, OMA.k _ 10993 23, OMA.k _ 11027 7, OMA.k _ 10987 29,
    OMA.k _ 10973 37, OMA.k _ 11047 2, OMA.k _ 11047 3, OMA.k _ 11047 5, OMA.k _ 10973 43,
    OMA.k _ 11059 2, OMA.k _ 11059 3, OMA.k _ 11059 5, OMA.k _ 11057 7, OMA.k _ 11071 2,
    OMA.k _ 11071 3, OMA.k _ 11071 5, OMA.k _ 11069 7, OMA.k _ 11083 2, OMA.k _ 11083 3,
    OMA.k _ 11087 3, OMA.k _ 11069 13, OMA.k _ 11093 3, OMA.k _ 11087 7, OMA.k _ 11083 11,
    OMA.k _ 11093 7, OMA.k _ 10993 59, OMA.k _ 11087 13, OMA.k _ 11113 2, OMA.k _ 11113 3,
    OMA.k _ 11119 2, OMA.k _ 11119 3, OMA.k _ 11119 5, OMA.k _ 11117 7, OMA.k _ 11131 2,
    OMA.k _ 11131 3, OMA.k _ 11131 5, OMA.k _ 11117 13, OMA.k _ 11113 17, OMA.k _ 11087 31,
    OMA.k _ 11149 2, OMA.k _ 11149 3, OMA.k _ 11149 5, OMA.k _ 11087 37, OMA.k _ 11161 2,
    OMA.k _ 11161 3, OMA.k _ 11161 5, OMA.k _ 11159 7, OMA.k _ 11173 2, OMA.k _ 11173 3,
    OMA.k _ 11177 3, OMA.k _ 11171 7, OMA.k _ 11131 29, OMA.k _ 11177 7, OMA.k _ 11173 11,
    OMA.k _ 11171 13, OMA.k _ 11197 2, OMA.k _ 11197 3, OMA.k _ 11197 5, OMA.k _ 11171 19,
    OMA.k _ 11131 41, OMA.k _ 11177 19, OMA.k _ 11213 3, OMA.k _ 11159 31, OMA.k _ 11131 47,
    OMA.k _ 11213 7, OMA.k _ 11197 17, OMA.k _ 11171 31, OMA.k _ 11131 53, OMA.k _ 11213 13,
    OMA.k _ 11239 2, OMA.k _ 11239 3, OMA.k _ 11243 3, OMA.k _ 11213 19, OMA.k _ 11251 2,
    OMA.k _ 11251 3, OMA.k _ 11257 2, OMA.k _ 11257 3, OMA.k _ 11261 3, OMA.k _ 11243 13,
    OMA.k _ 11251 11, OMA.k _ 11261 7, OMA.k _ 11273 3, OMA.k _ 11243 19, OMA.k _ 11279 3,
    OMA.k _ 11273 7, OMA.k _ 11287 2, OMA.k _ 11287 3, OMA.k _ 11287 5, OMA.k _ 11273 13,
    OMA.k _ 11299 2, OMA.k _ 11299 3, OMA.k _ 11299 5, OMA.k _ 11273 19, OMA.k _ 11311 2,
    OMA.k _ 11311 3, OMA.k _ 11317 2, OMA.k _ 11317 3, OMA.k _ 11321 3, OMA.k _ 11243 43,
    OMA.k _ 11329 2, OMA.k _ 11329 3, OMA.k _ 11329 5, OMA.k _ 11279 31, OMA.k _ 11311 17,
    OMA.k _ 11321 13, OMA.k _ 11329 11, OMA.k _ 11279 37, OMA.k _ 11353 2, OMA.k _ 11353 3,
    OMA.k _ 11353 5, OMA.k _ 11351 7, OMA.k _ 11311 29, OMA.k _ 11213 79, OMA.k _ 11369 3,
    OMA.k _ 11351 13, OMA.k _ 11299 41, OMA.k _ 11369 7, OMA.k _ 11383 2, OMA.k _ 11383 3,
    OMA.k _ 11383 5, OMA.k _ 11369 13, OMA.k _ 11393 3, OMA.k _ 11279 61, OMA.k _ 11399 3,
    OMA.k _ 11393 7, OMA.k _ 11353 29, OMA.k _ 11399 7, OMA.k _ 11411 3, OMA.k _ 11393 13,
    OMA.k _ 11329 47, OMA.k _ 11411 7, OMA.k _ 11423 3, OMA.k _ 11393 19, OMA.k _ 11353 41,
    OMA.k _ 11423 7, OMA.k _ 11437 2, OMA.k _ 11437 3, OMA.k _ 11443 2, OMA.k _ 11443 3,
    OMA.k _ 11447 3, OMA.k _ 11393 31, OMA.k _ 11437 11, OMA.k _ 11447 7, OMA.k _ 11443 11,
    OMA.k _ 11393 37, OMA.k _ 11467 2, OMA.k _ 11467 3, OMA.k _ 11471 3, OMA.k _ 11393 43,
    OMA.k _ 11437 23, OMA.k _ 11471 7, OMA.k _ 11483 3, OMA.k _ 11369 61, OMA.k _ 11491 2,
    OMA.k _ 11491 3, OMA.k _ 11497 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C11502 : ∀ N : ℕ, 11502 ≤ N → N ≤ 12001 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 11497 3, OMA.k _ 11503 2, OMA.k _ 11503 3, OMA.k _ 11503 5, OMA.k _ 11489 13,
    OMA.k _ 11497 11, OMA.k _ 11483 19, OMA.k _ 11519 3, OMA.k _ 11489 19, OMA.k _ 11527 2,
    OMA.k _ 11527 3, OMA.k _ 11527 5, OMA.k _ 11393 73, OMA.k _ 11497 23, OMA.k _ 11519 13,
    OMA.k _ 11527 11, OMA.k _ 11489 31, OMA.k _ 11551 2, OMA.k _ 11551 3, OMA.k _ 11551 5,
    OMA.k _ 11549 7, OMA.k _ 11353 107, OMA.k _ 11483 43, OMA.k _ 11551 11, OMA.k _ 11549 13,
    OMA.k _ 11497 41, OMA.k _ 11519 31, OMA.k _ 11579 3, OMA.k _ 11549 19, OMA.k _ 11587 2,
    OMA.k _ 11587 3, OMA.k _ 11593 2, OMA.k _ 11593 3, OMA.k _ 11597 3, OMA.k _ 11579 13,
    OMA.k _ 11587 11, OMA.k _ 11597 7, OMA.k _ 11593 11, OMA.k _ 11579 19, OMA.k _ 11617 2,
    OMA.k _ 11617 3, OMA.k _ 11621 3, OMA.k _ 11483 73, OMA.k _ 11587 23, OMA.k _ 11621 7,
    OMA.k _ 11633 3, OMA.k _ 11579 31, OMA.k _ 11587 29, OMA.k _ 11633 7, OMA.k _ 11617 17,
    OMA.k _ 11579 37, OMA.k _ 11551 53, OMA.k _ 11633 13, OMA.k _ 11657 3, OMA.k _ 11579 43,
    OMA.k _ 11587 41, OMA.k _ 11657 7, OMA.k _ 11617 29, OMA.k _ 11519 79, OMA.k _ 11677 2,
    OMA.k _ 11677 3, OMA.k _ 11681 3, OMA.k _ 11483 103, OMA.k _ 11689 2, OMA.k _ 11689 3,
    OMA.k _ 11689 5, OMA.k _ 11579 61, OMA.k _ 11701 2, OMA.k _ 11701 3, OMA.k _ 11701 5,
    OMA.k _ 11699 7, OMA.k _ 11551 83, OMA.k _ 11681 19, OMA.k _ 11719 2, OMA.k _ 11719 3,
    OMA.k _ 11719 5, OMA.k _ 11717 7, OMA.k _ 11731 2, OMA.k _ 11731 3, OMA.k _ 11731 5,
    OMA.k _ 11717 13, OMA.k _ 11743 2, OMA.k _ 11743 3, OMA.k _ 11743 5, OMA.k _ 11717 19,
    OMA.k _ 11701 29, OMA.k _ 11699 31, OMA.k _ 11743 11, OMA.k _ 11681 43, OMA.k _ 11689 41,
    OMA.k _ 11699 37, OMA.k _ 11743 17, OMA.k _ 11717 31, OMA.k _ 11779 2, OMA.k _ 11779 3,
    OMA.k _ 11783 3, OMA.k _ 11777 7, OMA.k _ 11789 3, OMA.k _ 11783 7, OMA.k _ 11779 11,
    OMA.k _ 11789 7, OMA.k _ 11801 3, OMA.k _ 11783 13, OMA.k _ 11807 3, OMA.k _ 11801 7,
    OMA.k _ 11813 3, OMA.k _ 11807 7, OMA.k _ 11821 2, OMA.k _ 11821 3, OMA.k _ 11827 2,
    OMA.k _ 11827 3, OMA.k _ 11833 2, OMA.k _ 11833 3, OMA.k _ 11839 2, OMA.k _ 11839 3,
    OMA.k _ 11839 5, OMA.k _ 11813 19, OMA.k _ 11833 11, OMA.k _ 11831 13, OMA.k _ 11839 11,
    OMA.k _ 11801 31, OMA.k _ 11863 2, OMA.k _ 11863 3, OMA.k _ 11867 3, OMA.k _ 11813 31,
    OMA.k _ 11833 23, OMA.k _ 11867 7, OMA.k _ 11863 11, OMA.k _ 11813 37, OMA.k _ 11887 2,
    OMA.k _ 11887 3, OMA.k _ 11887 5, OMA.k _ 11813 43, OMA.k _ 11897 3, OMA.k _ 11867 19,
    OMA.k _ 11903 3, OMA.k _ 11897 7, OMA.k _ 11909 3, OMA.k _ 11903 7, OMA.k _ 11887 17,
    OMA.k _ 11909 7, OMA.k _ 11923 2, OMA.k _ 11923 3, OMA.k _ 11927 3, OMA.k _ 11909 13,
    OMA.k _ 11933 3, OMA.k _ 11927 7, OMA.k _ 11941 2, OMA.k _ 11941 3, OMA.k _ 11941 5,
    OMA.k _ 11939 7, OMA.k _ 11953 2, OMA.k _ 11953 3, OMA.k _ 11959 2, OMA.k _ 11959 3,
    OMA.k _ 11959 5, OMA.k _ 11933 19, OMA.k _ 11971 2, OMA.k _ 11971 3, OMA.k _ 11971 5,
    OMA.k _ 11969 7, OMA.k _ 11981 3, OMA.k _ 11927 31, OMA.k _ 11987 3, OMA.k _ 11981 7,
    OMA.k _ 11953 23, OMA.k _ 11987 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C12002 : ∀ N : ℕ, 12002 ≤ N → N ≤ 12501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 11971 17, OMA.k _ 11981 13, OMA.k _ 12007 2, OMA.k _ 12007 3, OMA.k _ 12011 3,
    OMA.k _ 11981 19, OMA.k _ 11941 41, OMA.k _ 12011 7, OMA.k _ 12007 11, OMA.k _ 11969 31,
    OMA.k _ 11953 41, OMA.k _ 12011 13, OMA.k _ 12037 2, OMA.k _ 12037 3, OMA.k _ 12043 2,
    OMA.k _ 12043 3, OMA.k _ 12049 2, OMA.k _ 12049 3, OMA.k _ 12049 5, OMA.k _ 11987 37,
    OMA.k _ 12043 11, OMA.k _ 12041 13, OMA.k _ 12049 11, OMA.k _ 12011 31, OMA.k _ 12073 2,
    OMA.k _ 12073 3, OMA.k _ 12073 5, OMA.k _ 12071 7, OMA.k _ 12043 23, OMA.k _ 11969 61,
    OMA.k _ 12073 11, OMA.k _ 12071 13, OMA.k _ 12097 2, OMA.k _ 12097 3, OMA.k _ 12101 3,
    OMA.k _ 12071 19, OMA.k _ 12109 2, OMA.k _ 12109 3, OMA.k _ 12113 3, OMA.k _ 12107 7,
    OMA.k _ 12119 3, OMA.k _ 12113 7, OMA.k _ 12109 11, OMA.k _ 12119 7, OMA.k _ 12043 47,
    OMA.k _ 12113 13, OMA.k _ 12109 17, OMA.k _ 12119 13, OMA.k _ 12143 3, OMA.k _ 12113 19,
    OMA.k _ 12149 3, OMA.k _ 12143 7, OMA.k _ 12157 2, OMA.k _ 12157 3, OMA.k _ 12163 2,
    OMA.k _ 12163 3, OMA.k _ 12163 5, OMA.k _ 12161 7, OMA.k _ 12157 11, OMA.k _ 12143 19,
    OMA.k _ 12163 11, OMA.k _ 12161 13, OMA.k _ 12157 17, OMA.k _ 12119 37, OMA.k _ 12163 17,
    OMA.k _ 12161 19, OMA.k _ 12197 3, OMA.k _ 12143 31, OMA.k _ 12203 3, OMA.k _ 12197 7,
    OMA.k _ 12211 2, OMA.k _ 12211 3, OMA.k _ 12211 5, OMA.k _ 12197 13, OMA.k _ 12109 59,
    OMA.k _ 12203 13, OMA.k _ 12227 3, OMA.k _ 12197 19, OMA.k _ 12157 41, OMA.k _ 12227 7,
    OMA.k _ 12241 2, OMA.k _ 12241 3, OMA.k _ 12241 5, OMA.k _ 12239 7, OMA.k _ 12253 2,
    OMA.k _ 12253 3, OMA.k _ 12253 5, OMA.k _ 12251 7, OMA.k _ 12263 3, OMA.k _ 12197 37,
    OMA.k _ 12269 3, OMA.k _ 12263 7, OMA.k _ 12277 2, OMA.k _ 12277 3, OMA.k _ 12281 3,
    OMA.k _ 12263 13, OMA.k _ 12289 2, OMA.k _ 12289 3, OMA.k _ 12289 5, OMA.k _ 12263 19,
    OMA.k _ 12301 2, OMA.k _ 12301 3, OMA.k _ 12301 5, OMA.k _ 12251 31, OMA.k _ 12211 53,
    OMA.k _ 12281 19, OMA.k _ 12301 11, OMA.k _ 12263 31, OMA.k _ 12323 3, OMA.k _ 12269 31,
    OMA.k _ 12329 3, OMA.k _ 12323 7, OMA.k _ 12163 89, OMA.k _ 12329 7, OMA.k _ 12343 2,
    OMA.k _ 12343 3, OMA.k _ 12347 3, OMA.k _ 12329 13, OMA.k _ 12301 29, OMA.k _ 12347 7,
    OMA.k _ 12343 11, OMA.k _ 12329 19, OMA.k _ 12289 41, OMA.k _ 12347 13, OMA.k _ 12373 2,
    OMA.k _ 12373 3, OMA.k _ 12379 2, OMA.k _ 12379 3, OMA.k _ 12379 5, OMA.k _ 12377 7,
    OMA.k _ 12391 2, OMA.k _ 12391 3, OMA.k _ 12391 5, OMA.k _ 12377 13, OMA.k _ 12401 3,
    OMA.k _ 12347 31, OMA.k _ 12409 2, OMA.k _ 12409 3, OMA.k _ 12413 3, OMA.k _ 12347 37,
    OMA.k _ 12421 2, OMA.k _ 12421 3, OMA.k _ 12421 5, OMA.k _ 12347 43, OMA.k _ 12433 2,
    OMA.k _ 12433 3, OMA.k _ 12437 3, OMA.k _ 12323 61, OMA.k _ 12391 29, OMA.k _ 12437 7,
    OMA.k _ 12451 2, OMA.k _ 12451 3, OMA.k _ 12457 2, OMA.k _ 12457 3, OMA.k _ 12457 5,
    OMA.k _ 12347 61, OMA.k _ 12451 11, OMA.k _ 12437 19, OMA.k _ 12473 3, OMA.k _ 12347 67,
    OMA.k _ 12479 3, OMA.k _ 12473 7, OMA.k _ 12487 2, OMA.k _ 12487 3, OMA.k _ 12491 3,
    OMA.k _ 12473 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C12502 : ∀ N : ℕ, 12502 ≤ N → N ≤ 13001 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 12497 3, OMA.k _ 12491 7, OMA.k _ 12503 3, OMA.k _ 12497 7, OMA.k _ 12511 2,
    OMA.k _ 12511 3, OMA.k _ 12517 2, OMA.k _ 12517 3, OMA.k _ 12517 5, OMA.k _ 12503 13,
    OMA.k _ 12527 3, OMA.k _ 12497 19, OMA.k _ 12517 11, OMA.k _ 12527 7, OMA.k _ 12541 2,
    OMA.k _ 12541 3, OMA.k _ 12547 2, OMA.k _ 12547 3, OMA.k _ 12553 2, OMA.k _ 12553 3,
    OMA.k _ 12553 5, OMA.k _ 12539 13, OMA.k _ 12547 11, OMA.k _ 12497 37, OMA.k _ 12569 3,
    OMA.k _ 12539 19, OMA.k _ 12577 2, OMA.k _ 12577 3, OMA.k _ 12583 2, OMA.k _ 12583 3,
    OMA.k _ 12589 2, OMA.k _ 12589 3, OMA.k _ 12589 5, OMA.k _ 12539 31, OMA.k _ 12601 2,
    OMA.k _ 12601 3, OMA.k _ 12601 5, OMA.k _ 12539 37, OMA.k _ 12613 2, OMA.k _ 12613 3,
    OMA.k _ 12619 2, OMA.k _ 12619 3, OMA.k _ 12619 5, OMA.k _ 12569 31, OMA.k _ 12613 11,
    OMA.k _ 12611 13, OMA.k _ 12637 2, OMA.k _ 12637 3, OMA.k _ 12641 3, OMA.k _ 12611 19,
    OMA.k _ 12647 3, OMA.k _ 12641 7, OMA.k _ 12653 3, OMA.k _ 12647 7, OMA.k _ 12659 3,
    OMA.k _ 12653 7, OMA.k _ 12637 17, OMA.k _ 12659 7, OMA.k _ 12671 3, OMA.k _ 12653 13,
    OMA.k _ 12637 23, OMA.k _ 12671 7, OMA.k _ 12583 53, OMA.k _ 12653 19, OMA.k _ 12689 3,
    OMA.k _ 12671 13, OMA.k _ 12697 2, OMA.k _ 12697 3, OMA.k _ 12703 2, OMA.k _ 12703 3,
    OMA.k _ 12703 5, OMA.k _ 12689 13, OMA.k _ 12713 3, OMA.k _ 12659 31, OMA.k _ 12721 2,
    OMA.k _ 12721 3, OMA.k _ 12721 5, OMA.k _ 12671 31, OMA.k _ 12703 17, OMA.k _ 12713 13,
    OMA.k _ 12739 2, OMA.k _ 12739 3, OMA.k _ 12743 3, OMA.k _ 12713 19, OMA.k _ 12721 17,
    OMA.k _ 12743 7, OMA.k _ 12757 2, OMA.k _ 12757 3, OMA.k _ 12763 2, OMA.k _ 12763 3,
    OMA.k _ 12763 5, OMA.k _ 12713 31, OMA.k _ 12757 11, OMA.k _ 12743 19, OMA.k _ 12781 2,
    OMA.k _ 12781 3, OMA.k _ 12781 5, OMA.k _ 12671 61, OMA.k _ 12791 3, OMA.k _ 12713 43,
    OMA.k _ 12799 2, OMA.k _ 12799 3, OMA.k _ 12799 5, OMA.k _ 12689 61, OMA.k _ 12809 3,
    OMA.k _ 12791 13, OMA.k _ 12799 11, OMA.k _ 12809 7, OMA.k _ 12823 2, OMA.k _ 12823 3,
    OMA.k _ 12829 2, OMA.k _ 12829 3, OMA.k _ 12829 5, OMA.k _ 12647 97, OMA.k _ 12841 2,
    OMA.k _ 12841 3, OMA.k _ 12841 5, OMA.k _ 12791 31, OMA.k _ 12853 2, OMA.k _ 12853 3,
    OMA.k _ 12853 5, OMA.k _ 12791 37, OMA.k _ 12823 23, OMA.k _ 12809 31, OMA.k _ 12853 11,
    OMA.k _ 12791 43, OMA.k _ 12823 29, OMA.k _ 12821 31, OMA.k _ 12853 17, OMA.k _ 12743 73,
    OMA.k _ 12889 2, OMA.k _ 12889 3, OMA.k _ 12893 3, OMA.k _ 12743 79, OMA.k _ 12899 3,
    OMA.k _ 12893 7, OMA.k _ 12907 2, OMA.k _ 12907 3, OMA.k _ 12911 3, OMA.k _ 12893 13,
    OMA.k _ 12919 2, OMA.k _ 12919 3, OMA.k _ 12923 3, OMA.k _ 12917 7, OMA.k _ 12889 23,
    OMA.k _ 12923 7, OMA.k _ 12919 11, OMA.k _ 12917 13, OMA.k _ 12941 3, OMA.k _ 12923 13,
    OMA.k _ 12919 17, OMA.k _ 12941 7, OMA.k _ 12953 3, OMA.k _ 12923 19, OMA.k _ 12959 3,
    OMA.k _ 12953 7, OMA.k _ 12967 2, OMA.k _ 12967 3, OMA.k _ 12973 2, OMA.k _ 12973 3,
    OMA.k _ 12979 2, OMA.k _ 12979 3, OMA.k _ 12983 3, OMA.k _ 12953 19, OMA.k _ 12973 11,
    OMA.k _ 12983 7, OMA.k _ 12979 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C13002 : ∀ N : ℕ, 13002 ≤ N → N ≤ 13501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 12941 31, OMA.k _ 13003 2, OMA.k _ 13003 3, OMA.k _ 13009 2, OMA.k _ 13009 3,
    OMA.k _ 13009 5, OMA.k _ 13007 7, OMA.k _ 13003 11, OMA.k _ 13001 13, OMA.k _ 13009 11,
    OMA.k _ 13007 13, OMA.k _ 13033 2, OMA.k _ 13033 3, OMA.k _ 13037 3, OMA.k _ 13007 19,
    OMA.k _ 13043 3, OMA.k _ 13037 7, OMA.k _ 13049 3, OMA.k _ 13043 7, OMA.k _ 13003 29,
    OMA.k _ 13049 7, OMA.k _ 13063 2, OMA.k _ 13063 3, OMA.k _ 13063 5, OMA.k _ 13049 13,
    OMA.k _ 13033 23, OMA.k _ 13043 19, OMA.k _ 13063 11, OMA.k _ 13049 19, OMA.k _ 13033 29,
    OMA.k _ 13007 43, OMA.k _ 13093 2, OMA.k _ 13093 3, OMA.k _ 13099 2, OMA.k _ 13099 3,
    OMA.k _ 13103 3, OMA.k _ 13049 31, OMA.k _ 13109 3, OMA.k _ 13103 7, OMA.k _ 13099 11,
    OMA.k _ 13109 7, OMA.k _ 13121 3, OMA.k _ 13103 13, OMA.k _ 13127 3, OMA.k _ 13121 7,
    OMA.k _ 13093 23, OMA.k _ 13127 7, OMA.k _ 13099 23, OMA.k _ 13121 13, OMA.k _ 13147 2,
    OMA.k _ 13147 3, OMA.k _ 13151 3, OMA.k _ 13121 19, OMA.k _ 13159 2, OMA.k _ 13159 3,
    OMA.k _ 13163 3, OMA.k _ 13109 31, OMA.k _ 13171 2, OMA.k _ 13171 3, OMA.k _ 13177 2,
    OMA.k _ 13177 3, OMA.k _ 13183 2, OMA.k _ 13183 3, OMA.k _ 13187 3, OMA.k _ 13121 37,
    OMA.k _ 13177 11, OMA.k _ 13187 7, OMA.k _ 13183 11, OMA.k _ 13121 43, OMA.k _ 13177 17,
    OMA.k _ 13187 13, OMA.k _ 13183 17, OMA.k _ 13001 109, OMA.k _ 13219 2, OMA.k _ 13219 3,
    OMA.k _ 13219 5, OMA.k _ 13217 7, OMA.k _ 13229 3, OMA.k _ 13163 37, OMA.k _ 13219 11,
    OMA.k _ 13229 7, OMA.k _ 13241 3, OMA.k _ 13187 31, OMA.k _ 13249 2, OMA.k _ 13249 3,
    OMA.k _ 13249 5, OMA.k _ 13187 37, OMA.k _ 13259 3, OMA.k _ 13241 13, OMA.k _ 13267 2,
    OMA.k _ 13267 3, OMA.k _ 13267 5, OMA.k _ 13241 19, OMA.k _ 13249 17, OMA.k _ 13259 13,
    OMA.k _ 13267 11, OMA.k _ 13229 31, OMA.k _ 13291 2, OMA.k _ 13291 3, OMA.k _ 13297 2,
    OMA.k _ 13297 3, OMA.k _ 13297 5, OMA.k _ 13187 61, OMA.k _ 13309 2, OMA.k _ 13309 3,
    OMA.k _ 13313 3, OMA.k _ 13259 31, OMA.k _ 13291 17, OMA.k _ 13313 7, OMA.k _ 13327 2,
    OMA.k _ 13327 3, OMA.k _ 13331 3, OMA.k _ 13313 13, OMA.k _ 13339 2, OMA.k _ 13339 3,
    OMA.k _ 13339 5, OMA.k _ 13337 7, OMA.k _ 13309 23, OMA.k _ 13331 13, OMA.k _ 13339 11,
    OMA.k _ 13337 13, OMA.k _ 13309 29, OMA.k _ 13331 19, OMA.k _ 13367 3, OMA.k _ 13337 19,
    OMA.k _ 13297 41, OMA.k _ 13367 7, OMA.k _ 13381 2, OMA.k _ 13381 3, OMA.k _ 13381 5,
    OMA.k _ 13367 13, OMA.k _ 13339 29, OMA.k _ 13337 31, OMA.k _ 13399 2, OMA.k _ 13399 3,
    OMA.k _ 13399 5, OMA.k _ 13397 7, OMA.k _ 13411 2, OMA.k _ 13411 3, OMA.k _ 13417 2,
    OMA.k _ 13417 3, OMA.k _ 13421 3, OMA.k _ 13367 31, OMA.k _ 13411 11, OMA.k _ 13421 7,
    OMA.k _ 13417 11, OMA.k _ 13367 37, OMA.k _ 13441 2, OMA.k _ 13441 3, OMA.k _ 13441 5,
    OMA.k _ 13367 43, OMA.k _ 13451 3, OMA.k _ 13421 19, OMA.k _ 13457 3, OMA.k _ 13451 7,
    OMA.k _ 13463 3, OMA.k _ 13457 7, OMA.k _ 13469 3, OMA.k _ 13463 7, OMA.k _ 13477 2,
    OMA.k _ 13477 3, OMA.k _ 13477 5, OMA.k _ 13463 13, OMA.k _ 13487 3, OMA.k _ 13469 13,
    OMA.k _ 13477 11, OMA.k _ 13487 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C13502 : ∀ N : ℕ, 13502 ≤ N → N ≤ 14001 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 13499 3, OMA.k _ 13469 19, OMA.k _ 13477 17, OMA.k _ 13499 7, OMA.k _ 13513 2,
    OMA.k _ 13513 3, OMA.k _ 13513 5, OMA.k _ 13499 13, OMA.k _ 13523 3, OMA.k _ 13469 31,
    OMA.k _ 13513 11, OMA.k _ 13523 7, OMA.k _ 13537 2, OMA.k _ 13537 3, OMA.k _ 13537 5,
    OMA.k _ 13523 13, OMA.k _ 13411 71, OMA.k _ 13469 43, OMA.k _ 13553 3, OMA.k _ 13523 19,
    OMA.k _ 13399 83, OMA.k _ 13553 7, OMA.k _ 13567 2, OMA.k _ 13567 3, OMA.k _ 13567 5,
    OMA.k _ 13553 13, OMA.k _ 13577 3, OMA.k _ 13523 31, OMA.k _ 13567 11, OMA.k _ 13577 7,
    OMA.k _ 13591 2, OMA.k _ 13591 3, OMA.k _ 13597 2, OMA.k _ 13597 3, OMA.k _ 13597 5,
    OMA.k _ 13523 43, OMA.k _ 13591 11, OMA.k _ 13577 19, OMA.k _ 13613 3, OMA.k _ 13499 61,
    OMA.k _ 13619 3, OMA.k _ 13613 7, OMA.k _ 13627 2, OMA.k _ 13627 3, OMA.k _ 13633 2,
    OMA.k _ 13633 3, OMA.k _ 13633 5, OMA.k _ 13619 13, OMA.k _ 13627 11, OMA.k _ 13613 19,
    OMA.k _ 13649 3, OMA.k _ 13619 19, OMA.k _ 13627 17, OMA.k _ 13649 7, OMA.k _ 13633 17,
    OMA.k _ 13523 73, OMA.k _ 13669 2, OMA.k _ 13669 3, OMA.k _ 13669 5, OMA.k _ 13619 31,
    OMA.k _ 13681 2, OMA.k _ 13681 3, OMA.k _ 13687 2, OMA.k _ 13687 3, OMA.k _ 13693 2,
    OMA.k _ 13693 3, OMA.k _ 13697 3, OMA.k _ 13691 7, OMA.k _ 13687 11, OMA.k _ 13697 7,
    OMA.k _ 13711 2, OMA.k _ 13711 3, OMA.k _ 13711 5, OMA.k _ 13709 7, OMA.k _ 13723 2,
    OMA.k _ 13723 3, OMA.k _ 13729 2, OMA.k _ 13729 3, OMA.k _ 13729 5, OMA.k _ 13679 31,
    OMA.k _ 13723 11, OMA.k _ 13721 13, OMA.k _ 13729 11, OMA.k _ 13691 31, OMA.k _ 13751 3,
    OMA.k _ 13721 19, OMA.k _ 13759 2, OMA.k _ 13759 3, OMA.k _ 13763 3, OMA.k _ 13757 7,
    OMA.k _ 13729 23, OMA.k _ 13763 7, OMA.k _ 13759 11, OMA.k _ 13757 13, OMA.k _ 13781 3,
    OMA.k _ 13763 13, OMA.k _ 13789 2, OMA.k _ 13789 3, OMA.k _ 13789 5, OMA.k _ 13763 19,
    OMA.k _ 13799 3, OMA.k _ 13781 13, OMA.k _ 13807 2, OMA.k _ 13807 3, OMA.k _ 13807 5,
    OMA.k _ 13781 19, OMA.k _ 13789 17, OMA.k _ 13799 13, OMA.k _ 13807 11, OMA.k _ 13757 37,
    OMA.k _ 13831 2, OMA.k _ 13831 3, OMA.k _ 13831 5, OMA.k _ 13829 7, OMA.k _ 13841 3,
    OMA.k _ 13763 43, OMA.k _ 13831 11, OMA.k _ 13841 7, OMA.k _ 13693 83, OMA.k _ 13799 31,
    OMA.k _ 13859 3, OMA.k _ 13841 13, OMA.k _ 13789 41, OMA.k _ 13859 7, OMA.k _ 13873 2,
    OMA.k _ 13873 3, OMA.k _ 13879 2, OMA.k _ 13879 3, OMA.k _ 13883 3, OMA.k _ 13877 7,
    OMA.k _ 13873 11, OMA.k _ 13883 7, OMA.k _ 13879 11, OMA.k _ 13877 13, OMA.k _ 13903 2,
    OMA.k _ 13903 3, OMA.k _ 13907 3, OMA.k _ 13901 7, OMA.k _ 13913 3, OMA.k _ 13907 7,
    OMA.k _ 13921 2, OMA.k _ 13921 3, OMA.k _ 13921 5, OMA.k _ 13907 13, OMA.k _ 13933 2,
    OMA.k _ 13933 3, OMA.k _ 13933 5, OMA.k _ 13931 7, OMA.k _ 13903 23, OMA.k _ 13913 19,
    OMA.k _ 13933 11, OMA.k _ 13931 13, OMA.k _ 13903 29, OMA.k _ 13901 31, OMA.k _ 13963 2,
    OMA.k _ 13963 3, OMA.k _ 13967 3, OMA.k _ 13913 31, OMA.k _ 13933 23, OMA.k _ 13967 7,
    OMA.k _ 13963 11, OMA.k _ 13913 37, OMA.k _ 13933 29, OMA.k _ 13967 13, OMA.k _ 13963 17,
    OMA.k _ 13913 43]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C14002 : ∀ N : ℕ, 14002 ≤ N → N ≤ 14501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 13999 2, OMA.k _ 13999 3, OMA.k _ 13999 5, OMA.k _ 13997 7, OMA.k _ 14011 2,
    OMA.k _ 14011 3, OMA.k _ 14011 5, OMA.k _ 14009 7, OMA.k _ 13933 47, OMA.k _ 13967 31,
    OMA.k _ 14029 2, OMA.k _ 14029 3, OMA.k _ 14033 3, OMA.k _ 13967 37, OMA.k _ 14011 17,
    OMA.k _ 14033 7, OMA.k _ 14029 11, OMA.k _ 13967 43, OMA.k _ 14051 3, OMA.k _ 14033 13,
    OMA.k _ 14057 3, OMA.k _ 14051 7, OMA.k _ 14011 29, OMA.k _ 14057 7, OMA.k _ 14071 2,
    OMA.k _ 14071 3, OMA.k _ 14071 5, OMA.k _ 14057 13, OMA.k _ 14083 2, OMA.k _ 14083 3,
    OMA.k _ 14087 3, OMA.k _ 14081 7, OMA.k _ 13933 83, OMA.k _ 14087 7, OMA.k _ 14083 11,
    OMA.k _ 14081 13, OMA.k _ 14107 2, OMA.k _ 14107 3, OMA.k _ 14107 5, OMA.k _ 14081 19,
    OMA.k _ 14029 47, OMA.k _ 14087 19, OMA.k _ 14107 11, OMA.k _ 14057 37, OMA.k _ 14029 53,
    OMA.k _ 14051 43, OMA.k _ 14107 17, OMA.k _ 14081 31, OMA.k _ 14143 2, OMA.k _ 14143 3,
    OMA.k _ 14149 2, OMA.k _ 14149 3, OMA.k _ 14153 3, OMA.k _ 14087 37, OMA.k _ 14159 3,
    OMA.k _ 14153 7, OMA.k _ 14149 11, OMA.k _ 14159 7, OMA.k _ 14173 2, OMA.k _ 14173 3,
    OMA.k _ 14177 3, OMA.k _ 14159 13, OMA.k _ 14143 23, OMA.k _ 14177 7, OMA.k _ 14173 11,
    OMA.k _ 14159 19, OMA.k _ 14197 2, OMA.k _ 14197 3, OMA.k _ 14197 5, OMA.k _ 14087 61,
    OMA.k _ 14207 3, OMA.k _ 14177 19, OMA.k _ 14197 11, OMA.k _ 14207 7, OMA.k _ 14221 2,
    OMA.k _ 14221 3, OMA.k _ 14221 5, OMA.k _ 14207 13, OMA.k _ 14143 47, OMA.k _ 14177 31,
    OMA.k _ 14221 11, OMA.k _ 14207 19, OMA.k _ 14243 3, OMA.k _ 14177 37, OMA.k _ 14251 2,
    OMA.k _ 14251 3, OMA.k _ 14251 5, OMA.k _ 14249 7, OMA.k _ 14221 23, OMA.k _ 14243 13,
    OMA.k _ 14251 11, OMA.k _ 14249 13, OMA.k _ 14221 29, OMA.k _ 14243 19, OMA.k _ 14281 2,
    OMA.k _ 14281 3, OMA.k _ 14281 5, OMA.k _ 14207 43, OMA.k _ 14293 2, OMA.k _ 14293 3,
    OMA.k _ 14293 5, OMA.k _ 14243 31, OMA.k _ 14303 3, OMA.k _ 14249 31, OMA.k _ 14293 11,
    OMA.k _ 14303 7, OMA.k _ 14143 89, OMA.k _ 14249 37, OMA.k _ 14323 2, OMA.k _ 14323 3,
    OMA.k _ 14327 3, OMA.k _ 14321 7, OMA.k _ 14293 23, OMA.k _ 14327 7, OMA.k _ 14341 2,
    OMA.k _ 14341 3, OMA.k _ 14347 2, OMA.k _ 14347 3, OMA.k _ 14347 5, OMA.k _ 14321 19,
    OMA.k _ 14341 11, OMA.k _ 14327 19, OMA.k _ 14347 11, OMA.k _ 14249 61, OMA.k _ 14369 3,
    OMA.k _ 14303 37, OMA.k _ 14347 17, OMA.k _ 14369 7, OMA.k _ 14341 23, OMA.k _ 14327 31,
    OMA.k _ 14389 2, OMA.k _ 14389 3, OMA.k _ 14389 5, OMA.k _ 14387 7, OMA.k _ 14401 2,
    OMA.k _ 14401 3, OMA.k _ 14407 2, OMA.k _ 14407 3, OMA.k _ 14411 3, OMA.k _ 14057 181,
    OMA.k _ 14419 2, OMA.k _ 14419 3, OMA.k _ 14423 3, OMA.k _ 14369 31, OMA.k _ 14431 2,
    OMA.k _ 14431 3, OMA.k _ 14437 2, OMA.k _ 14437 3, OMA.k _ 14437 5, OMA.k _ 14423 13,
    OMA.k _ 14449 2, OMA.k _ 14449 3, OMA.k _ 14449 5, OMA.k _ 14447 7, OMA.k _ 14461 2,
    OMA.k _ 14461 3, OMA.k _ 14461 5, OMA.k _ 14447 13, OMA.k _ 14431 23, OMA.k _ 14321 79,
    OMA.k _ 14479 2, OMA.k _ 14479 3, OMA.k _ 14479 5, OMA.k _ 14369 61, OMA.k _ 14489 3,
    OMA.k _ 14423 37, OMA.k _ 14479 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C14502 : ∀ N : ℕ, 14502 ≤ N → N ≤ 15001 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 14489 7, OMA.k _ 14503 2, OMA.k _ 14503 3, OMA.k _ 14503 5, OMA.k _ 14489 13,
    OMA.k _ 14461 29, OMA.k _ 14447 37, OMA.k _ 14519 3, OMA.k _ 14489 19, OMA.k _ 14449 41,
    OMA.k _ 14519 7, OMA.k _ 14533 2, OMA.k _ 14533 3, OMA.k _ 14537 3, OMA.k _ 14519 13,
    OMA.k _ 14543 3, OMA.k _ 14537 7, OMA.k _ 14551 2, OMA.k _ 14551 3, OMA.k _ 14557 2,
    OMA.k _ 14557 3, OMA.k _ 14563 2, OMA.k _ 14563 3, OMA.k _ 14563 5, OMA.k _ 14561 7,
    OMA.k _ 14557 11, OMA.k _ 14543 19, OMA.k _ 14563 11, OMA.k _ 14561 13, OMA.k _ 14557 17,
    OMA.k _ 14519 37, OMA.k _ 14593 2, OMA.k _ 14593 3, OMA.k _ 14593 5, OMA.k _ 14591 7,
    OMA.k _ 14563 23, OMA.k _ 14549 31, OMA.k _ 14593 11, OMA.k _ 14591 13, OMA.k _ 14563 29,
    OMA.k _ 14561 31, OMA.k _ 14621 3, OMA.k _ 14591 19, OMA.k _ 14629 2, OMA.k _ 14629 3,
    OMA.k _ 14633 3, OMA.k _ 14627 7, OMA.k _ 14639 3, OMA.k _ 14633 7, OMA.k _ 14629 11,
    OMA.k _ 14639 7, OMA.k _ 14653 2, OMA.k _ 14653 3, OMA.k _ 14657 3, OMA.k _ 14639 13,
    OMA.k _ 14563 53, OMA.k _ 14657 7, OMA.k _ 14669 3, OMA.k _ 14639 19, OMA.k _ 14563 59,
    OMA.k _ 14669 7, OMA.k _ 14683 2, OMA.k _ 14683 3, OMA.k _ 14683 5, OMA.k _ 14669 13,
    OMA.k _ 14653 23, OMA.k _ 14639 31, OMA.k _ 14699 3, OMA.k _ 14669 19, OMA.k _ 14653 29,
    OMA.k _ 14699 7, OMA.k _ 14713 2, OMA.k _ 14713 3, OMA.k _ 14717 3, OMA.k _ 14699 13,
    OMA.k _ 14723 3, OMA.k _ 14717 7, OMA.k _ 14731 2, OMA.k _ 14731 3, OMA.k _ 14737 2,
    OMA.k _ 14737 3, OMA.k _ 14741 3, OMA.k _ 14723 13, OMA.k _ 14747 3, OMA.k _ 14741 7,
    OMA.k _ 14753 3, OMA.k _ 14747 7, OMA.k _ 14759 3, OMA.k _ 14753 7, OMA.k _ 14767 2,
    OMA.k _ 14767 3, OMA.k _ 14771 3, OMA.k _ 14753 13, OMA.k _ 14779 2, OMA.k _ 14779 3,
    OMA.k _ 14783 3, OMA.k _ 14753 19, OMA.k _ 14737 29, OMA.k _ 14783 7, OMA.k _ 14797 2,
    OMA.k _ 14797 3, OMA.k _ 14797 5, OMA.k _ 14783 13, OMA.k _ 14779 17, OMA.k _ 14753 31,
    OMA.k _ 14813 3, OMA.k _ 14783 19, OMA.k _ 14821 2, OMA.k _ 14821 3, OMA.k _ 14827 2,
    OMA.k _ 14827 3, OMA.k _ 14831 3, OMA.k _ 14813 13, OMA.k _ 14821 11, OMA.k _ 14831 7,
    OMA.k _ 14843 3, OMA.k _ 14813 19, OMA.k _ 14851 2, OMA.k _ 14851 3, OMA.k _ 14851 5,
    OMA.k _ 14741 61, OMA.k _ 14821 23, OMA.k _ 14843 13, OMA.k _ 14869 2, OMA.k _ 14869 3,
    OMA.k _ 14869 5, OMA.k _ 14867 7, OMA.k _ 14879 3, OMA.k _ 14813 37, OMA.k _ 14887 2,
    OMA.k _ 14887 3, OMA.k _ 14891 3, OMA.k _ 14813 43, OMA.k _ 14897 3, OMA.k _ 14891 7,
    OMA.k _ 14887 11, OMA.k _ 14897 7, OMA.k _ 14869 23, OMA.k _ 14891 13, OMA.k _ 14887 17,
    OMA.k _ 14897 13, OMA.k _ 14923 2, OMA.k _ 14923 3, OMA.k _ 14929 2, OMA.k _ 14929 3,
    OMA.k _ 14929 5, OMA.k _ 14879 31, OMA.k _ 14939 3, OMA.k _ 14813 67, OMA.k _ 14947 2,
    OMA.k _ 14947 3, OMA.k _ 14951 3, OMA.k _ 14897 31, OMA.k _ 14957 3, OMA.k _ 14951 7,
    OMA.k _ 14947 11, OMA.k _ 14957 7, OMA.k _ 14969 3, OMA.k _ 14951 13, OMA.k _ 14947 17,
    OMA.k _ 14969 7, OMA.k _ 14983 2, OMA.k _ 14983 3, OMA.k _ 14983 5, OMA.k _ 14969 13,
    OMA.k _ 14821 89, OMA.k _ 14939 31]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C15002 : ∀ N : ℕ, 15002 ≤ N → N ≤ 15501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 14983 11, OMA.k _ 14969 19, OMA.k _ 14929 41, OMA.k _ 14951 31, OMA.k _ 15013 2,
    OMA.k _ 15013 3, OMA.k _ 15017 3, OMA.k _ 14951 37, OMA.k _ 14983 23, OMA.k _ 15017 7,
    OMA.k _ 15031 2, OMA.k _ 15031 3, OMA.k _ 15031 5, OMA.k _ 15017 13, OMA.k _ 15013 17,
    OMA.k _ 14891 79, OMA.k _ 15031 11, OMA.k _ 15017 19, OMA.k _ 15053 3, OMA.k _ 14939 61,
    OMA.k _ 15061 2, OMA.k _ 15061 3, OMA.k _ 15061 5, OMA.k _ 14951 61, OMA.k _ 15073 2,
    OMA.k _ 15073 3, OMA.k _ 15077 3, OMA.k _ 14951 67, OMA.k _ 15083 3, OMA.k _ 15077 7,
    OMA.k _ 15091 2, OMA.k _ 15091 3, OMA.k _ 15091 5, OMA.k _ 15077 13, OMA.k _ 15101 3,
    OMA.k _ 15083 13, OMA.k _ 15107 3, OMA.k _ 15101 7, OMA.k _ 15073 23, OMA.k _ 15107 7,
    OMA.k _ 15121 2, OMA.k _ 15121 3, OMA.k _ 15121 5, OMA.k _ 15107 13, OMA.k _ 15131 3,
    OMA.k _ 15101 19, OMA.k _ 15139 2, OMA.k _ 15139 3, OMA.k _ 15139 5, OMA.k _ 15137 7,
    OMA.k _ 15149 3, OMA.k _ 15131 13, OMA.k _ 15139 11, OMA.k _ 15149 7, OMA.k _ 15161 3,
    OMA.k _ 15131 19, OMA.k _ 15139 17, OMA.k _ 15161 7, OMA.k _ 15173 3, OMA.k _ 15107 37,
    OMA.k _ 15139 23, OMA.k _ 15173 7, OMA.k _ 15187 2, OMA.k _ 15187 3, OMA.k _ 15193 2,
    OMA.k _ 15193 3, OMA.k _ 15199 2, OMA.k _ 15199 3, OMA.k _ 15199 5, OMA.k _ 15173 19,
    OMA.k _ 15193 11, OMA.k _ 15131 43, OMA.k _ 15217 2, OMA.k _ 15217 3, OMA.k _ 15217 5,
    OMA.k _ 15107 61, OMA.k _ 15227 3, OMA.k _ 15173 31, OMA.k _ 15233 3, OMA.k _ 15227 7,
    OMA.k _ 15241 2, OMA.k _ 15241 3, OMA.k _ 15241 5, OMA.k _ 15227 13, OMA.k _ 15199 29,
    OMA.k _ 15233 13, OMA.k _ 15259 2, OMA.k _ 15259 3, OMA.k _ 15263 3, OMA.k _ 15233 19,
    OMA.k _ 15271 2, OMA.k _ 15271 3, OMA.k _ 15277 2, OMA.k _ 15277 3, OMA.k _ 15277 5,
    OMA.k _ 15263 13, OMA.k _ 15289 2, OMA.k _ 15289 3, OMA.k _ 15289 5, OMA.k _ 15287 7,
    OMA.k _ 15299 3, OMA.k _ 15269 19, OMA.k _ 15307 2, OMA.k _ 15307 3, OMA.k _ 15313 2,
    OMA.k _ 15313 3, OMA.k _ 15319 2, OMA.k _ 15319 3, OMA.k _ 15319 5, OMA.k _ 15269 31,
    OMA.k _ 15331 2, OMA.k _ 15331 3, OMA.k _ 15331 5, OMA.k _ 15329 7, OMA.k _ 15313 17,
    OMA.k _ 15287 31, OMA.k _ 15349 2, OMA.k _ 15349 3, OMA.k _ 15349 5, OMA.k _ 15299 31,
    OMA.k _ 15361 2, OMA.k _ 15361 3, OMA.k _ 15361 5, OMA.k _ 15359 7, OMA.k _ 15373 2,
    OMA.k _ 15373 3, OMA.k _ 15377 3, OMA.k _ 15359 13, OMA.k _ 15383 3, OMA.k _ 15377 7,
    OMA.k _ 15391 2, OMA.k _ 15391 3, OMA.k _ 15391 5, OMA.k _ 15377 13, OMA.k _ 15401 3,
    OMA.k _ 15383 13, OMA.k _ 15391 11, OMA.k _ 15401 7, OMA.k _ 15413 3, OMA.k _ 15383 19,
    OMA.k _ 15391 17, OMA.k _ 15413 7, OMA.k _ 15427 2, OMA.k _ 15427 3, OMA.k _ 15427 5,
    OMA.k _ 15413 13, OMA.k _ 15439 2, OMA.k _ 15439 3, OMA.k _ 15443 3, OMA.k _ 15413 19,
    OMA.k _ 15451 2, OMA.k _ 15451 3, OMA.k _ 15451 5, OMA.k _ 15401 31, OMA.k _ 15461 3,
    OMA.k _ 15443 13, OMA.k _ 15467 3, OMA.k _ 15461 7, OMA.k _ 15473 3, OMA.k _ 15467 7,
    OMA.k _ 15451 17, OMA.k _ 15473 7, OMA.k _ 15373 59, OMA.k _ 15467 13, OMA.k _ 15493 2,
    OMA.k _ 15493 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C15502 : ∀ N : ℕ, 15502 ≤ N → N ≤ 16001 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 15497 3, OMA.k _ 15467 19, OMA.k _ 15451 29, OMA.k _ 15497 7, OMA.k _ 15511 2,
    OMA.k _ 15511 3, OMA.k _ 15511 5, OMA.k _ 15497 13, OMA.k _ 15493 17, OMA.k _ 15467 31,
    OMA.k _ 15527 3, OMA.k _ 15497 19, OMA.k _ 15493 23, OMA.k _ 15527 7, OMA.k _ 15541 2,
    OMA.k _ 15541 3, OMA.k _ 15541 5, OMA.k _ 15527 13, OMA.k _ 15551 3, OMA.k _ 15497 31,
    OMA.k _ 15559 2, OMA.k _ 15559 3, OMA.k _ 15559 5, OMA.k _ 15497 37, OMA.k _ 15569 3,
    OMA.k _ 15551 13, OMA.k _ 15559 11, OMA.k _ 15569 7, OMA.k _ 15583 2, OMA.k _ 15583 3,
    OMA.k _ 15583 5, OMA.k _ 15581 7, OMA.k _ 15541 29, OMA.k _ 15527 37, OMA.k _ 15601 2,
    OMA.k _ 15601 3, OMA.k _ 15607 2, OMA.k _ 15607 3, OMA.k _ 15607 5, OMA.k _ 15581 19,
    OMA.k _ 15619 2, OMA.k _ 15619 3, OMA.k _ 15619 5, OMA.k _ 15569 31, OMA.k _ 15629 3,
    OMA.k _ 15551 43, OMA.k _ 15619 11, OMA.k _ 15629 7, OMA.k _ 15643 2, OMA.k _ 15643 3,
    OMA.k _ 15649 2, OMA.k _ 15649 3, OMA.k _ 15649 5, OMA.k _ 15647 7, OMA.k _ 15661 2,
    OMA.k _ 15661 3, OMA.k _ 15667 2, OMA.k _ 15667 3, OMA.k _ 15671 3, OMA.k _ 15641 19,
    OMA.k _ 15679 2, OMA.k _ 15679 3, OMA.k _ 15683 3, OMA.k _ 15629 31, OMA.k _ 15661 17,
    OMA.k _ 15683 7, OMA.k _ 15679 11, OMA.k _ 15641 31, OMA.k _ 15661 23, OMA.k _ 15683 13,
    OMA.k _ 15679 17, OMA.k _ 15641 37, OMA.k _ 15661 29, OMA.k _ 15683 19, OMA.k _ 15679 23,
    OMA.k _ 15641 43, OMA.k _ 15727 2, OMA.k _ 15727 3, OMA.k _ 15733 2, OMA.k _ 15733 3,
    OMA.k _ 15739 2, OMA.k _ 15739 3, OMA.k _ 15739 5, OMA.k _ 15737 7, OMA.k _ 15749 3,
    OMA.k _ 15731 13, OMA.k _ 15739 11, OMA.k _ 15749 7, OMA.k _ 15761 3, OMA.k _ 15731 19,
    OMA.k _ 15767 3, OMA.k _ 15761 7, OMA.k _ 15773 3, OMA.k _ 15767 7, OMA.k _ 15739 23,
    OMA.k _ 15773 7, OMA.k _ 15787 2, OMA.k _ 15787 3, OMA.k _ 15791 3, OMA.k _ 15773 13,
    OMA.k _ 15797 3, OMA.k _ 15791 7, OMA.k _ 15803 3, OMA.k _ 15797 7, OMA.k _ 15809 3,
    OMA.k _ 15803 7, OMA.k _ 15817 2, OMA.k _ 15817 3, OMA.k _ 15823 2, OMA.k _ 15823 3,
    OMA.k _ 15823 5, OMA.k _ 15809 13, OMA.k _ 15817 11, OMA.k _ 15803 19, OMA.k _ 15823 11,
    OMA.k _ 15809 19, OMA.k _ 15817 17, OMA.k _ 15791 31, OMA.k _ 15823 17, OMA.k _ 15797 31,
    OMA.k _ 15859 2, OMA.k _ 15859 3, OMA.k _ 15859 5, OMA.k _ 15809 31, OMA.k _ 15817 29,
    OMA.k _ 15803 37, OMA.k _ 15877 2, OMA.k _ 15877 3, OMA.k _ 15881 3, OMA.k _ 15803 43,
    OMA.k _ 15889 2, OMA.k _ 15889 3, OMA.k _ 15889 5, OMA.k _ 15887 7, OMA.k _ 15901 2,
    OMA.k _ 15901 3, OMA.k _ 15907 2, OMA.k _ 15907 3, OMA.k _ 15913 2, OMA.k _ 15913 3,
    OMA.k _ 15919 2, OMA.k _ 15919 3, OMA.k _ 15923 3, OMA.k _ 15809 61, OMA.k _ 15913 11,
    OMA.k _ 15923 7, OMA.k _ 15937 2, OMA.k _ 15937 3, OMA.k _ 15937 5, OMA.k _ 15923 13,
    OMA.k _ 15919 17, OMA.k _ 15881 37, OMA.k _ 15937 11, OMA.k _ 15923 19, OMA.k _ 15959 3,
    OMA.k _ 15881 43, OMA.k _ 15937 17, OMA.k _ 15959 7, OMA.k _ 15973 2, OMA.k _ 15973 3,
    OMA.k _ 15973 5, OMA.k _ 15971 7, OMA.k _ 15907 41, OMA.k _ 15797 97, OMA.k _ 15991 2,
    OMA.k _ 15991 3, OMA.k _ 15991 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C16002 : ∀ N : ℕ, 16002 ≤ N → N ≤ 16501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 15881 61, OMA.k _ 16001 3, OMA.k _ 15971 19, OMA.k _ 16007 3, OMA.k _ 16001 7,
    OMA.k _ 15973 23, OMA.k _ 16007 7, OMA.k _ 15991 17, OMA.k _ 16001 13, OMA.k _ 15973 29,
    OMA.k _ 16007 13, OMA.k _ 16033 2, OMA.k _ 16033 3, OMA.k _ 16033 5, OMA.k _ 16007 19,
    OMA.k _ 15991 29, OMA.k _ 15797 127, OMA.k _ 16033 11, OMA.k _ 15971 43, OMA.k _ 16057 2,
    OMA.k _ 16057 3, OMA.k _ 16063 2, OMA.k _ 16063 3, OMA.k _ 16069 2, OMA.k _ 16069 3,
    OMA.k _ 16073 3, OMA.k _ 16067 7, OMA.k _ 16063 11, OMA.k _ 16073 7, OMA.k _ 16087 2,
    OMA.k _ 16087 3, OMA.k _ 16091 3, OMA.k _ 16073 13, OMA.k _ 16097 3, OMA.k _ 16091 7,
    OMA.k _ 16103 3, OMA.k _ 16097 7, OMA.k _ 16111 2, OMA.k _ 16111 3, OMA.k _ 16111 5,
    OMA.k _ 16097 13, OMA.k _ 16069 29, OMA.k _ 16103 13, OMA.k _ 16127 3, OMA.k _ 16097 19,
    OMA.k _ 16057 41, OMA.k _ 16127 7, OMA.k _ 16141 2, OMA.k _ 16141 3, OMA.k _ 16141 5,
    OMA.k _ 16139 7, OMA.k _ 16111 23, OMA.k _ 16097 31, OMA.k _ 16141 11, OMA.k _ 16139 13,
    OMA.k _ 16111 29, OMA.k _ 16097 37, OMA.k _ 16141 17, OMA.k _ 16139 19, OMA.k _ 16087 47,
    OMA.k _ 16097 43, OMA.k _ 16183 2, OMA.k _ 16183 3, OMA.k _ 16189 2, OMA.k _ 16189 3,
    OMA.k _ 16193 3, OMA.k _ 16187 7, OMA.k _ 16183 11, OMA.k _ 16193 7, OMA.k _ 16189 11,
    OMA.k _ 16187 13, OMA.k _ 16183 17, OMA.k _ 16193 13, OMA.k _ 16217 3, OMA.k _ 16187 19,
    OMA.k _ 16223 3, OMA.k _ 16217 7, OMA.k _ 16231 2, OMA.k _ 16231 3, OMA.k _ 16231 5,
    OMA.k _ 16229 7, OMA.k _ 16189 29, OMA.k _ 16223 13, OMA.k _ 16249 2, OMA.k _ 16249 3,
    OMA.k _ 16253 3, OMA.k _ 16223 19, OMA.k _ 16231 17, OMA.k _ 16253 7, OMA.k _ 16267 2,
    OMA.k _ 16267 3, OMA.k _ 16273 2, OMA.k _ 16273 3, OMA.k _ 16273 5, OMA.k _ 16223 31,
    OMA.k _ 16267 11, OMA.k _ 16253 19, OMA.k _ 16273 11, OMA.k _ 16223 37, OMA.k _ 16267 17,
    OMA.k _ 16229 37, OMA.k _ 16301 3, OMA.k _ 16223 43, OMA.k _ 16267 23, OMA.k _ 16301 7,
    OMA.k _ 16273 23, OMA.k _ 16187 67, OMA.k _ 16319 3, OMA.k _ 16301 13, OMA.k _ 16273 29,
    OMA.k _ 16319 7, OMA.k _ 16333 2, OMA.k _ 16333 3, OMA.k _ 16339 2, OMA.k _ 16339 3,
    OMA.k _ 16339 5, OMA.k _ 16229 61, OMA.k _ 16349 3, OMA.k _ 16319 19, OMA.k _ 16339 11,
    OMA.k _ 16349 7, OMA.k _ 16363 2, OMA.k _ 16363 3, OMA.k _ 16369 2, OMA.k _ 16369 3,
    OMA.k _ 16369 5, OMA.k _ 16319 31, OMA.k _ 16381 2, OMA.k _ 16381 3, OMA.k _ 16381 5,
    OMA.k _ 16319 37, OMA.k _ 16363 17, OMA.k _ 16361 19, OMA.k _ 16381 11, OMA.k _ 16319 43,
    OMA.k _ 16363 23, OMA.k _ 16349 31, OMA.k _ 16411 2, OMA.k _ 16411 3, OMA.k _ 16417 2,
    OMA.k _ 16417 3, OMA.k _ 16421 3, OMA.k _ 16223 103, OMA.k _ 16427 3, OMA.k _ 16421 7,
    OMA.k _ 16433 3, OMA.k _ 16427 7, OMA.k _ 16411 17, OMA.k _ 16433 7, OMA.k _ 16447 2,
    OMA.k _ 16447 3, OMA.k _ 16453 2, OMA.k _ 16453 3, OMA.k _ 16453 5, OMA.k _ 16451 7,
    OMA.k _ 16447 11, OMA.k _ 16433 19, OMA.k _ 16453 11, OMA.k _ 16451 13, OMA.k _ 16477 2,
    OMA.k _ 16477 3, OMA.k _ 16481 3, OMA.k _ 16451 19, OMA.k _ 16487 3, OMA.k _ 16481 7,
    OMA.k _ 16493 3, OMA.k _ 16487 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C16502 : ∀ N : ℕ, 16502 ≤ N → N ≤ 17001 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 16447 29, OMA.k _ 16493 7, OMA.k _ 16477 17, OMA.k _ 16487 13, OMA.k _ 16411 53,
    OMA.k _ 16493 13, OMA.k _ 16519 2, OMA.k _ 16519 3, OMA.k _ 16519 5, OMA.k _ 16493 19,
    OMA.k _ 16529 3, OMA.k _ 16451 43, OMA.k _ 16519 11, OMA.k _ 16529 7, OMA.k _ 16453 47,
    OMA.k _ 16487 31, OMA.k _ 16547 3, OMA.k _ 16529 13, OMA.k _ 16553 3, OMA.k _ 16547 7,
    OMA.k _ 16561 2, OMA.k _ 16561 3, OMA.k _ 16567 2, OMA.k _ 16567 3, OMA.k _ 16573 2,
    OMA.k _ 16573 3, OMA.k _ 16573 5, OMA.k _ 16547 19, OMA.k _ 16567 11, OMA.k _ 16553 19,
    OMA.k _ 16573 11, OMA.k _ 16451 73, OMA.k _ 16567 17, OMA.k _ 16529 37, OMA.k _ 16603 2,
    OMA.k _ 16603 3, OMA.k _ 16607 3, OMA.k _ 16553 31, OMA.k _ 16573 23, OMA.k _ 16607 7,
    OMA.k _ 16619 3, OMA.k _ 16553 37, OMA.k _ 16573 29, OMA.k _ 16619 7, OMA.k _ 16633 2,
    OMA.k _ 16633 3, OMA.k _ 16633 5, OMA.k _ 16631 7, OMA.k _ 16603 23, OMA.k _ 16529 61,
    OMA.k _ 16651 2, OMA.k _ 16651 3, OMA.k _ 16657 2, OMA.k _ 16657 3, OMA.k _ 16661 3,
    OMA.k _ 16631 19, OMA.k _ 16651 11, OMA.k _ 16661 7, OMA.k _ 16673 3, OMA.k _ 16619 31,
    OMA.k _ 16651 17, OMA.k _ 16673 7, OMA.k _ 16657 17, OMA.k _ 16631 31, OMA.k _ 16693 2,
    OMA.k _ 16693 3, OMA.k _ 16699 2, OMA.k _ 16699 3, OMA.k _ 16703 3, OMA.k _ 16673 19,
    OMA.k _ 16693 11, OMA.k _ 16703 7, OMA.k _ 16699 11, OMA.k _ 16661 31, OMA.k _ 16693 17,
    OMA.k _ 16703 13, OMA.k _ 16729 2, OMA.k _ 16729 3, OMA.k _ 16729 5, OMA.k _ 16703 19,
    OMA.k _ 16741 2, OMA.k _ 16741 3, OMA.k _ 16747 2, OMA.k _ 16747 3, OMA.k _ 16747 5,
    OMA.k _ 16673 43, OMA.k _ 16759 2, OMA.k _ 16759 3, OMA.k _ 16763 3, OMA.k _ 16649 61,
    OMA.k _ 16741 17, OMA.k _ 16763 7, OMA.k _ 16759 11, OMA.k _ 16661 61, OMA.k _ 16741 23,
    OMA.k _ 16763 13, OMA.k _ 16787 3, OMA.k _ 16673 61, OMA.k _ 16741 29, OMA.k _ 16787 7,
    OMA.k _ 16759 23, OMA.k _ 16673 67, OMA.k _ 16729 41, OMA.k _ 16787 13, OMA.k _ 16811 3,
    OMA.k _ 16673 73, OMA.k _ 16741 41, OMA.k _ 16811 7, OMA.k _ 16823 3, OMA.k _ 16673 79,
    OMA.k _ 16831 2, OMA.k _ 16831 3, OMA.k _ 16831 5, OMA.k _ 16829 7, OMA.k _ 16843 2,
    OMA.k _ 16843 3, OMA.k _ 16843 5, OMA.k _ 16829 13, OMA.k _ 16741 59, OMA.k _ 16823 19,
    OMA.k _ 16843 11, OMA.k _ 16829 19, OMA.k _ 16729 71, OMA.k _ 16811 31, OMA.k _ 16871 3,
    OMA.k _ 16673 103, OMA.k _ 16879 2, OMA.k _ 16879 3, OMA.k _ 16883 3, OMA.k _ 16829 31,
    OMA.k _ 16889 3, OMA.k _ 16883 7, OMA.k _ 16879 11, OMA.k _ 16889 7, OMA.k _ 16903 2,
    OMA.k _ 16903 3, OMA.k _ 16903 5, OMA.k _ 16901 7, OMA.k _ 16741 89, OMA.k _ 16883 19,
    OMA.k _ 16921 2, OMA.k _ 16921 3, OMA.k _ 16927 2, OMA.k _ 16927 3, OMA.k _ 16931 3,
    OMA.k _ 16901 19, OMA.k _ 16937 3, OMA.k _ 16931 7, OMA.k _ 16943 3, OMA.k _ 16937 7,
    OMA.k _ 16921 17, OMA.k _ 16943 7, OMA.k _ 16927 17, OMA.k _ 16937 13, OMA.k _ 16963 2,
    OMA.k _ 16963 3, OMA.k _ 16963 5, OMA.k _ 16937 19, OMA.k _ 16921 29, OMA.k _ 16943 19,
    OMA.k _ 16981 2, OMA.k _ 16981 3, OMA.k _ 16987 2, OMA.k _ 16987 3, OMA.k _ 16993 2,
    OMA.k _ 16993 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C17002 : ∀ N : ℕ, 17002 ≤ N → N ≤ 17501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 16993 5, OMA.k _ 16979 13, OMA.k _ 16987 11, OMA.k _ 16937 37, OMA.k _ 17011 2,
    OMA.k _ 17011 3, OMA.k _ 17011 5, OMA.k _ 16937 43, OMA.k _ 17021 3, OMA.k _ 16943 43,
    OMA.k _ 17029 2, OMA.k _ 17029 3, OMA.k _ 17033 3, OMA.k _ 17027 7, OMA.k _ 17041 2,
    OMA.k _ 17041 3, OMA.k _ 17047 2, OMA.k _ 17047 3, OMA.k _ 17053 2, OMA.k _ 17053 3,
    OMA.k _ 17053 5, OMA.k _ 17027 19, OMA.k _ 17047 11, OMA.k _ 17033 19, OMA.k _ 17053 11,
    OMA.k _ 16943 67, OMA.k _ 17077 2, OMA.k _ 17077 3, OMA.k _ 17077 5, OMA.k _ 17027 31,
    OMA.k _ 17047 23, OMA.k _ 17033 31, OMA.k _ 17093 3, OMA.k _ 17027 37, OMA.k _ 17099 3,
    OMA.k _ 17093 7, OMA.k _ 17107 2, OMA.k _ 17107 3, OMA.k _ 17107 5, OMA.k _ 17093 13,
    OMA.k _ 17117 3, OMA.k _ 17099 13, OMA.k _ 17123 3, OMA.k _ 17117 7, OMA.k _ 17077 29,
    OMA.k _ 17123 7, OMA.k _ 17137 2, OMA.k _ 17137 3, OMA.k _ 17137 5, OMA.k _ 17123 13,
    OMA.k _ 17107 23, OMA.k _ 17117 19, OMA.k _ 17137 11, OMA.k _ 17123 19, OMA.k _ 17159 3,
    OMA.k _ 17093 37, OMA.k _ 17167 2, OMA.k _ 17167 3, OMA.k _ 17167 5, OMA.k _ 17117 31,
    OMA.k _ 17137 23, OMA.k _ 17159 13, OMA.k _ 17183 3, OMA.k _ 17117 37, OMA.k _ 17191 2,
    OMA.k _ 17191 3, OMA.k _ 17191 5, OMA.k _ 17189 7, OMA.k _ 17203 2, OMA.k _ 17203 3,
    OMA.k _ 17209 2, OMA.k _ 17209 3, OMA.k _ 17209 5, OMA.k _ 17207 7, OMA.k _ 17203 11,
    OMA.k _ 17189 19, OMA.k _ 17209 11, OMA.k _ 17207 13, OMA.k _ 17231 3, OMA.k _ 17117 61,
    OMA.k _ 17239 2, OMA.k _ 17239 3, OMA.k _ 17239 5, OMA.k _ 17189 31, OMA.k _ 17209 23,
    OMA.k _ 17231 13, OMA.k _ 17257 2, OMA.k _ 17257 3, OMA.k _ 17257 5, OMA.k _ 17231 19,
    OMA.k _ 17239 17, OMA.k _ 17189 43, OMA.k _ 17257 11, OMA.k _ 17207 37, OMA.k _ 17239 23,
    OMA.k _ 17093 97, OMA.k _ 17257 17, OMA.k _ 17231 31, OMA.k _ 17293 2, OMA.k _ 17293 3,
    OMA.k _ 17299 2, OMA.k _ 17299 3, OMA.k _ 17299 5, OMA.k _ 17189 61, OMA.k _ 17293 11,
    OMA.k _ 17291 13, OMA.k _ 17317 2, OMA.k _ 17317 3, OMA.k _ 17321 3, OMA.k _ 17291 19,
    OMA.k _ 17327 3, OMA.k _ 17321 7, OMA.k _ 17333 3, OMA.k _ 17327 7, OMA.k _ 17341 2,
    OMA.k _ 17341 3, OMA.k _ 17341 5, OMA.k _ 17327 13, OMA.k _ 17351 3, OMA.k _ 17333 13,
    OMA.k _ 17359 2, OMA.k _ 17359 3, OMA.k _ 17359 5, OMA.k _ 17333 19, OMA.k _ 17341 17,
    OMA.k _ 17351 13, OMA.k _ 17377 2, OMA.k _ 17377 3, OMA.k _ 17383 2, OMA.k _ 17383 3,
    OMA.k _ 17389 2, OMA.k _ 17389 3, OMA.k _ 17393 3, OMA.k _ 17387 7, OMA.k _ 17401 2,
    OMA.k _ 17401 3, OMA.k _ 17401 5, OMA.k _ 17387 13, OMA.k _ 17383 17, OMA.k _ 17393 13,
    OMA.k _ 17419 2, OMA.k _ 17419 3, OMA.k _ 17419 5, OMA.k _ 17417 7, OMA.k _ 17431 2,
    OMA.k _ 17431 3, OMA.k _ 17431 5, OMA.k _ 17417 13, OMA.k _ 17443 2, OMA.k _ 17443 3,
    OMA.k _ 17449 2, OMA.k _ 17449 3, OMA.k _ 17449 5, OMA.k _ 17387 37, OMA.k _ 17443 11,
    OMA.k _ 17393 37, OMA.k _ 17467 2, OMA.k _ 17467 3, OMA.k _ 17471 3, OMA.k _ 17417 31,
    OMA.k _ 17477 3, OMA.k _ 17471 7, OMA.k _ 17483 3, OMA.k _ 17477 7, OMA.k _ 17491 2,
    OMA.k _ 17491 3, OMA.k _ 17497 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C17502 : ∀ N : ℕ, 17502 ≤ N → N ≤ 18001 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 17497 3, OMA.k _ 17497 5, OMA.k _ 17483 13, OMA.k _ 17509 2, OMA.k _ 17509 3,
    OMA.k _ 17509 5, OMA.k _ 17483 19, OMA.k _ 17519 3, OMA.k _ 17489 19, OMA.k _ 17509 11,
    OMA.k _ 17519 7, OMA.k _ 17491 23, OMA.k _ 17477 31, OMA.k _ 17539 2, OMA.k _ 17539 3,
    OMA.k _ 17539 5, OMA.k _ 17489 31, OMA.k _ 17551 2, OMA.k _ 17551 3, OMA.k _ 17551 5,
    OMA.k _ 17489 37, OMA.k _ 17509 29, OMA.k _ 17483 43, OMA.k _ 17569 2, OMA.k _ 17569 3,
    OMA.k _ 17573 3, OMA.k _ 17519 31, OMA.k _ 17581 2, OMA.k _ 17581 3, OMA.k _ 17581 5,
    OMA.k _ 17579 7, OMA.k _ 17551 23, OMA.k _ 17573 13, OMA.k _ 17599 2, OMA.k _ 17599 3,
    OMA.k _ 17599 5, OMA.k _ 17597 7, OMA.k _ 17609 3, OMA.k _ 17579 19, OMA.k _ 17599 11,
    OMA.k _ 17609 7, OMA.k _ 17623 2, OMA.k _ 17623 3, OMA.k _ 17627 3, OMA.k _ 17609 13,
    OMA.k _ 17581 29, OMA.k _ 17627 7, OMA.k _ 17623 11, OMA.k _ 17609 19, OMA.k _ 17569 41,
    OMA.k _ 17627 13, OMA.k _ 17623 17, OMA.k _ 17597 31, OMA.k _ 17659 2, OMA.k _ 17659 3,
    OMA.k _ 17659 5, OMA.k _ 17657 7, OMA.k _ 17669 3, OMA.k _ 17519 79, OMA.k _ 17659 11,
    OMA.k _ 17669 7, OMA.k _ 17683 2, OMA.k _ 17683 3, OMA.k _ 17683 5, OMA.k _ 17681 7,
    OMA.k _ 17581 59, OMA.k _ 17627 37, OMA.k _ 17683 11, OMA.k _ 17681 13, OMA.k _ 17707 2,
    OMA.k _ 17707 3, OMA.k _ 17713 2, OMA.k _ 17713 3, OMA.k _ 17713 5, OMA.k _ 17579 73,
    OMA.k _ 17707 11, OMA.k _ 17669 31, OMA.k _ 17729 3, OMA.k _ 17579 79, OMA.k _ 17737 2,
    OMA.k _ 17737 3, OMA.k _ 17737 5, OMA.k _ 17627 61, OMA.k _ 17749 2, OMA.k _ 17749 3,
    OMA.k _ 17749 5, OMA.k _ 17747 7, OMA.k _ 17761 2, OMA.k _ 17761 3, OMA.k _ 17761 5,
    OMA.k _ 17747 13, OMA.k _ 17683 47, OMA.k _ 17657 61, OMA.k _ 17761 11, OMA.k _ 17747 19,
    OMA.k _ 17783 3, OMA.k _ 17729 31, OMA.k _ 17791 2, OMA.k _ 17791 3, OMA.k _ 17791 5,
    OMA.k _ 17789 7, OMA.k _ 17761 23, OMA.k _ 17783 13, OMA.k _ 17807 3, OMA.k _ 17789 13,
    OMA.k _ 17761 29, OMA.k _ 17807 7, OMA.k _ 17791 17, OMA.k _ 17789 19, OMA.k _ 17827 2,
    OMA.k _ 17827 3, OMA.k _ 17827 5, OMA.k _ 17681 79, OMA.k _ 17839 2, OMA.k _ 17839 3,
    OMA.k _ 17839 5, OMA.k _ 17837 7, OMA.k _ 17851 2, OMA.k _ 17851 3, OMA.k _ 17851 5,
    OMA.k _ 17837 13, OMA.k _ 17863 2, OMA.k _ 17863 3, OMA.k _ 17863 5, OMA.k _ 17837 19,
    OMA.k _ 17761 59, OMA.k _ 17807 37, OMA.k _ 17881 2, OMA.k _ 17881 3, OMA.k _ 17881 5,
    OMA.k _ 17807 43, OMA.k _ 17891 3, OMA.k _ 17837 31, OMA.k _ 17881 11, OMA.k _ 17891 7,
    OMA.k _ 17903 3, OMA.k _ 17837 37, OMA.k _ 17911 2, OMA.k _ 17911 3, OMA.k _ 17911 5,
    OMA.k _ 17909 7, OMA.k _ 17923 2, OMA.k _ 17923 3, OMA.k _ 17929 2, OMA.k _ 17929 3,
    OMA.k _ 17929 5, OMA.k _ 17903 19, OMA.k _ 17939 3, OMA.k _ 17921 13, OMA.k _ 17929 11,
    OMA.k _ 17939 7, OMA.k _ 17923 17, OMA.k _ 17921 19, OMA.k _ 17959 2, OMA.k _ 17959 3,
    OMA.k _ 17959 5, OMA.k _ 17957 7, OMA.k _ 17971 2, OMA.k _ 17971 3, OMA.k _ 17977 2,
    OMA.k _ 17977 3, OMA.k _ 17981 3, OMA.k _ 17903 43, OMA.k _ 17989 2, OMA.k _ 17989 3,
    OMA.k _ 17989 5, OMA.k _ 17987 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C18002 : ∀ N : ℕ, 18002 ≤ N → N ≤ 18501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 17971 17, OMA.k _ 17981 13, OMA.k _ 17989 11, OMA.k _ 17987 13, OMA.k _ 18013 2,
    OMA.k _ 18013 3, OMA.k _ 18013 5, OMA.k _ 17987 19, OMA.k _ 17971 29, OMA.k _ 17957 37,
    OMA.k _ 18013 11, OMA.k _ 17903 67, OMA.k _ 17959 41, OMA.k _ 17981 31, OMA.k _ 18043 2,
    OMA.k _ 18043 3, OMA.k _ 18049 2, OMA.k _ 18049 3, OMA.k _ 18049 5, OMA.k _ 18047 7,
    OMA.k _ 18061 2, OMA.k _ 18061 3, OMA.k _ 18061 5, OMA.k _ 18059 7, OMA.k _ 18043 17,
    OMA.k _ 18041 19, OMA.k _ 18077 3, OMA.k _ 18059 13, OMA.k _ 18043 23, OMA.k _ 18077 7,
    OMA.k _ 18089 3, OMA.k _ 18059 19, OMA.k _ 18097 2, OMA.k _ 18097 3, OMA.k _ 18097 5,
    OMA.k _ 18047 31, OMA.k _ 17971 71, OMA.k _ 18089 13, OMA.k _ 18097 11, OMA.k _ 18059 31,
    OMA.k _ 18121 2, OMA.k _ 18121 3, OMA.k _ 18127 2, OMA.k _ 18127 3, OMA.k _ 18133 2,
    OMA.k _ 18133 3, OMA.k _ 18133 5, OMA.k _ 18131 7, OMA.k _ 18143 3, OMA.k _ 18089 31,
    OMA.k _ 18149 3, OMA.k _ 18143 7, OMA.k _ 18127 17, OMA.k _ 18149 7, OMA.k _ 18133 17,
    OMA.k _ 18143 13, OMA.k _ 18169 2, OMA.k _ 18169 3, OMA.k _ 18169 5, OMA.k _ 18143 19,
    OMA.k _ 18181 2, OMA.k _ 18181 3, OMA.k _ 18181 5, OMA.k _ 18131 31, OMA.k _ 18191 3,
    OMA.k _ 18077 61, OMA.k _ 18199 2, OMA.k _ 18199 3, OMA.k _ 18199 5, OMA.k _ 18149 31,
    OMA.k _ 18211 2, OMA.k _ 18211 3, OMA.k _ 18217 2, OMA.k _ 18217 3, OMA.k _ 18223 2,
    OMA.k _ 18223 3, OMA.k _ 18229 2, OMA.k _ 18229 3, OMA.k _ 18233 3, OMA.k _ 18119 61,
    OMA.k _ 18223 11, OMA.k _ 18233 7, OMA.k _ 18229 11, OMA.k _ 18191 31, OMA.k _ 18253 2,
    OMA.k _ 18253 3, OMA.k _ 18257 3, OMA.k _ 18251 7, OMA.k _ 18223 23, OMA.k _ 18257 7,
    OMA.k _ 18269 3, OMA.k _ 18251 13, OMA.k _ 18223 29, OMA.k _ 18269 7, OMA.k _ 18253 17,
    OMA.k _ 18251 19, OMA.k _ 18289 2, OMA.k _ 18289 3, OMA.k _ 18289 5, OMA.k _ 18287 7,
    OMA.k _ 18301 2, OMA.k _ 18301 3, OMA.k _ 18307 2, OMA.k _ 18307 3, OMA.k _ 18313 2,
    OMA.k _ 18313 3, OMA.k _ 18313 5, OMA.k _ 18311 7, OMA.k _ 18307 11, OMA.k _ 18269 31,
    OMA.k _ 18329 3, OMA.k _ 18311 13, OMA.k _ 18307 17, OMA.k _ 18329 7, OMA.k _ 18341 3,
    OMA.k _ 18311 19, OMA.k _ 18307 23, OMA.k _ 18341 7, OMA.k _ 18353 3, OMA.k _ 18287 37,
    OMA.k _ 18307 29, OMA.k _ 18353 7, OMA.k _ 18367 2, OMA.k _ 18367 3, OMA.k _ 18371 3,
    OMA.k _ 18353 13, OMA.k _ 18379 2, OMA.k _ 18379 3, OMA.k _ 18379 5, OMA.k _ 18353 19,
    OMA.k _ 18313 41, OMA.k _ 18371 13, OMA.k _ 18397 2, OMA.k _ 18397 3, OMA.k _ 18401 3,
    OMA.k _ 18371 19, OMA.k _ 18379 17, OMA.k _ 18401 7, OMA.k _ 18413 3, OMA.k _ 18287 67,
    OMA.k _ 18379 23, OMA.k _ 18413 7, OMA.k _ 18427 2, OMA.k _ 18427 3, OMA.k _ 18433 2,
    OMA.k _ 18433 3, OMA.k _ 18439 2, OMA.k _ 18439 3, OMA.k _ 18443 3, OMA.k _ 18413 19,
    OMA.k _ 18451 2, OMA.k _ 18451 3, OMA.k _ 18457 2, OMA.k _ 18457 3, OMA.k _ 18461 3,
    OMA.k _ 18443 13, OMA.k _ 18451 11, OMA.k _ 18461 7, OMA.k _ 18457 11, OMA.k _ 18443 19,
    OMA.k _ 18481 2, OMA.k _ 18481 3, OMA.k _ 18481 5, OMA.k _ 18371 61, OMA.k _ 18493 2,
    OMA.k _ 18493 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C18502 : ∀ N : ℕ, 18502 ≤ N → N ≤ 19001 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 18493 5, OMA.k _ 18443 31, OMA.k _ 18503 3, OMA.k _ 18353 79, OMA.k _ 18493 11,
    OMA.k _ 18503 7, OMA.k _ 18517 2, OMA.k _ 18517 3, OMA.k _ 18523 2, OMA.k _ 18523 3,
    OMA.k _ 18523 5, OMA.k _ 18521 7, OMA.k _ 18517 11, OMA.k _ 18503 19, OMA.k _ 18541 2,
    OMA.k _ 18541 3, OMA.k _ 18541 5, OMA.k _ 18539 7, OMA.k _ 18553 2, OMA.k _ 18553 3,
    OMA.k _ 18553 5, OMA.k _ 18539 13, OMA.k _ 18523 23, OMA.k _ 18413 79, OMA.k _ 18553 11,
    OMA.k _ 18539 19, OMA.k _ 18523 29, OMA.k _ 18521 31, OMA.k _ 18583 2, OMA.k _ 18583 3,
    OMA.k _ 18587 3, OMA.k _ 18521 37, OMA.k _ 18593 3, OMA.k _ 18587 7, OMA.k _ 18583 11,
    OMA.k _ 18593 7, OMA.k _ 18553 29, OMA.k _ 18587 13, OMA.k _ 18583 17, OMA.k _ 18593 13,
    OMA.k _ 18617 3, OMA.k _ 18587 19, OMA.k _ 18583 23, OMA.k _ 18617 7, OMA.k _ 18553 41,
    OMA.k _ 18503 67, OMA.k _ 18637 2, OMA.k _ 18637 3, OMA.k _ 18637 5, OMA.k _ 18587 31,
    OMA.k _ 18451 101, OMA.k _ 18617 19, OMA.k _ 18637 11, OMA.k _ 18587 37, OMA.k _ 18661 2,
    OMA.k _ 18661 3, OMA.k _ 18661 5, OMA.k _ 18587 43, OMA.k _ 18671 3, OMA.k _ 18617 31,
    OMA.k _ 18679 2, OMA.k _ 18679 3, OMA.k _ 18679 5, OMA.k _ 18617 37, OMA.k _ 18691 2,
    OMA.k _ 18691 3, OMA.k _ 18691 5, OMA.k _ 18617 43, OMA.k _ 18701 3, OMA.k _ 18671 19,
    OMA.k _ 18691 11, OMA.k _ 18701 7, OMA.k _ 18713 3, OMA.k _ 18587 67, OMA.k _ 18719 3,
    OMA.k _ 18713 7, OMA.k _ 18637 47, OMA.k _ 18719 7, OMA.k _ 18731 3, OMA.k _ 18713 13,
    OMA.k _ 18661 41, OMA.k _ 18731 7, OMA.k _ 18743 3, OMA.k _ 18713 19, OMA.k _ 18749 3,
    OMA.k _ 18743 7, OMA.k _ 18757 2, OMA.k _ 18757 3, OMA.k _ 18757 5, OMA.k _ 18743 13,
    OMA.k _ 18691 41, OMA.k _ 18749 13, OMA.k _ 18773 3, OMA.k _ 18743 19, OMA.k _ 18691 47,
    OMA.k _ 18773 7, OMA.k _ 18787 2, OMA.k _ 18787 3, OMA.k _ 18793 2, OMA.k _ 18793 3,
    OMA.k _ 18797 3, OMA.k _ 18743 31, OMA.k _ 18803 3, OMA.k _ 18797 7, OMA.k _ 18793 11,
    OMA.k _ 18803 7, OMA.k _ 18787 17, OMA.k _ 18797 13, OMA.k _ 18793 17, OMA.k _ 18803 13,
    OMA.k _ 18787 23, OMA.k _ 18797 19, OMA.k _ 18793 23, OMA.k _ 18803 19, OMA.k _ 18839 3,
    OMA.k _ 18773 37, OMA.k _ 18793 29, OMA.k _ 18839 7, OMA.k _ 18691 83, OMA.k _ 18797 31,
    OMA.k _ 18859 2, OMA.k _ 18859 3, OMA.k _ 18859 5, OMA.k _ 18797 37, OMA.k _ 18869 3,
    OMA.k _ 18839 19, OMA.k _ 18859 11, OMA.k _ 18869 7, OMA.k _ 18793 47, OMA.k _ 18803 43,
    OMA.k _ 18859 17, OMA.k _ 18869 13, OMA.k _ 18793 53, OMA.k _ 18839 31, OMA.k _ 18899 3,
    OMA.k _ 18869 19, OMA.k _ 18793 59, OMA.k _ 18899 7, OMA.k _ 18913 2, OMA.k _ 18913 3,
    OMA.k _ 18919 2, OMA.k _ 18919 3, OMA.k _ 18919 5, OMA.k _ 18917 7, OMA.k _ 18913 11,
    OMA.k _ 18911 13, OMA.k _ 18919 11, OMA.k _ 18917 13, OMA.k _ 18913 17, OMA.k _ 18911 19,
    OMA.k _ 18947 3, OMA.k _ 18917 19, OMA.k _ 18913 23, OMA.k _ 18947 7, OMA.k _ 18959 3,
    OMA.k _ 18773 97, OMA.k _ 18913 29, OMA.k _ 18959 7, OMA.k _ 18973 2, OMA.k _ 18973 3,
    OMA.k _ 18979 2, OMA.k _ 18979 3, OMA.k _ 18979 5, OMA.k _ 18917 37, OMA.k _ 18973 11,
    OMA.k _ 18959 19, OMA.k _ 18979 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C19002 : ∀ N : ℕ, 19002 ≤ N → N ≤ 19501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 18917 43, OMA.k _ 19001 3, OMA.k _ 18947 31, OMA.k _ 19009 2, OMA.k _ 19009 3,
    OMA.k _ 19013 3, OMA.k _ 18959 31, OMA.k _ 18979 23, OMA.k _ 19013 7, OMA.k _ 19009 11,
    OMA.k _ 18959 37, OMA.k _ 19031 3, OMA.k _ 19013 13, OMA.k _ 19037 3, OMA.k _ 19031 7,
    OMA.k _ 18787 131, OMA.k _ 19037 7, OMA.k _ 19051 2, OMA.k _ 19051 3, OMA.k _ 19051 5,
    OMA.k _ 19037 13, OMA.k _ 19009 29, OMA.k _ 19031 19, OMA.k _ 19069 2, OMA.k _ 19069 3,
    OMA.k _ 19073 3, OMA.k _ 18959 61, OMA.k _ 19081 2, OMA.k _ 19081 3, OMA.k _ 19087 2,
    OMA.k _ 19087 3, OMA.k _ 19087 5, OMA.k _ 19073 13, OMA.k _ 19081 11, OMA.k _ 19079 13,
    OMA.k _ 19087 11, OMA.k _ 19073 19, OMA.k _ 19081 17, OMA.k _ 19079 19, OMA.k _ 19087 17,
    OMA.k _ 19037 43, OMA.k _ 19121 3, OMA.k _ 18911 109, OMA.k _ 19087 23, OMA.k _ 19121 7,
    OMA.k _ 19081 29, OMA.k _ 19079 31, OMA.k _ 19141 2, OMA.k _ 19141 3, OMA.k _ 19141 5,
    OMA.k _ 19139 7, OMA.k _ 19051 53, OMA.k _ 19121 19, OMA.k _ 19157 3, OMA.k _ 19139 13,
    OMA.k _ 19163 3, OMA.k _ 19157 7, OMA.k _ 19141 17, OMA.k _ 19163 7, OMA.k _ 19087 47,
    OMA.k _ 19157 13, OMA.k _ 19183 2, OMA.k _ 19183 3, OMA.k _ 19183 5, OMA.k _ 19181 7,
    OMA.k _ 19141 29, OMA.k _ 19163 19, OMA.k _ 19183 11, OMA.k _ 19181 13, OMA.k _ 19207 2,
    OMA.k _ 19207 3, OMA.k _ 19213 2, OMA.k _ 19213 3, OMA.k _ 19219 2, OMA.k _ 19219 3,
    OMA.k _ 19219 5, OMA.k _ 19157 37, OMA.k _ 19231 2, OMA.k _ 19231 3, OMA.k _ 19237 2,
    OMA.k _ 19237 3, OMA.k _ 19237 5, OMA.k _ 19211 19, OMA.k _ 19249 2, OMA.k _ 19249 3,
    OMA.k _ 19249 5, OMA.k _ 19139 61, OMA.k _ 19259 3, OMA.k _ 19181 43, OMA.k _ 19267 2,
    OMA.k _ 19267 3, OMA.k _ 19273 2, OMA.k _ 19273 3, OMA.k _ 19273 5, OMA.k _ 19259 13,
    OMA.k _ 19267 11, OMA.k _ 19157 67, OMA.k _ 19289 3, OMA.k _ 19259 19, OMA.k _ 19267 17,
    OMA.k _ 19289 7, OMA.k _ 19301 3, OMA.k _ 19163 73, OMA.k _ 19309 2, OMA.k _ 19309 3,
    OMA.k _ 19309 5, OMA.k _ 19259 31, OMA.k _ 19319 3, OMA.k _ 19301 13, OMA.k _ 19309 11,
    OMA.k _ 19319 7, OMA.k _ 19333 2, OMA.k _ 19333 3, OMA.k _ 19333 5, OMA.k _ 19319 13,
    OMA.k _ 19267 41, OMA.k _ 19289 31, OMA.k _ 19333 11, OMA.k _ 19319 19, OMA.k _ 19267 47,
    OMA.k _ 19301 31, OMA.k _ 19333 17, OMA.k _ 19211 79, OMA.k _ 19267 53, OMA.k _ 19301 37,
    OMA.k _ 19373 3, OMA.k _ 19319 31, OMA.k _ 19381 2, OMA.k _ 19381 3, OMA.k _ 19387 2,
    OMA.k _ 19387 3, OMA.k _ 19391 3, OMA.k _ 19373 13, OMA.k _ 19381 11, OMA.k _ 19391 7,
    OMA.k _ 19403 3, OMA.k _ 19373 19, OMA.k _ 19381 17, OMA.k _ 19403 7, OMA.k _ 19417 2,
    OMA.k _ 19417 3, OMA.k _ 19423 2, OMA.k _ 19423 3, OMA.k _ 19429 2, OMA.k _ 19429 3,
    OMA.k _ 19433 3, OMA.k _ 19427 7, OMA.k _ 19441 2, OMA.k _ 19441 3, OMA.k _ 19447 2,
    OMA.k _ 19447 3, OMA.k _ 19447 5, OMA.k _ 19433 13, OMA.k _ 19457 3, OMA.k _ 19427 19,
    OMA.k _ 19463 3, OMA.k _ 19457 7, OMA.k _ 19471 2, OMA.k _ 19471 3, OMA.k _ 19477 2,
    OMA.k _ 19477 3, OMA.k _ 19483 2, OMA.k _ 19483 3, OMA.k _ 19489 2, OMA.k _ 19489 3,
    OMA.k _ 19489 5, OMA.k _ 19463 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C19502 : ∀ N : ℕ, 19502 ≤ N → N ≤ 20000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 19501 2, OMA.k _ 19501 3, OMA.k _ 19507 2, OMA.k _ 19507 3, OMA.k _ 19507 5,
    OMA.k _ 19457 31, OMA.k _ 19501 11, OMA.k _ 19463 31, OMA.k _ 19507 11, OMA.k _ 19469 31,
    OMA.k _ 19531 2, OMA.k _ 19531 3, OMA.k _ 19531 5, OMA.k _ 19469 37, OMA.k _ 19543 2,
    OMA.k _ 19543 3, OMA.k _ 19543 5, OMA.k _ 19541 7, OMA.k _ 19553 3, OMA.k _ 19427 67,
    OMA.k _ 19559 3, OMA.k _ 19553 7, OMA.k _ 19489 41, OMA.k _ 19559 7, OMA.k _ 19571 3,
    OMA.k _ 19553 13, OMA.k _ 19577 3, OMA.k _ 19571 7, OMA.k _ 19583 3, OMA.k _ 19577 7,
    OMA.k _ 19501 47, OMA.k _ 19583 7, OMA.k _ 19597 2, OMA.k _ 19597 3, OMA.k _ 19603 2,
    OMA.k _ 19603 3, OMA.k _ 19609 2, OMA.k _ 19609 3, OMA.k _ 19609 5, OMA.k _ 19583 19,
    OMA.k _ 19603 11, OMA.k _ 19553 37, OMA.k _ 19609 11, OMA.k _ 19571 31, OMA.k _ 19603 17,
    OMA.k _ 19577 31, OMA.k _ 19609 17, OMA.k _ 19583 31, OMA.k _ 19603 23, OMA.k _ 19577 37,
    OMA.k _ 19609 23, OMA.k _ 19583 37, OMA.k _ 19603 29, OMA.k _ 19577 43, OMA.k _ 19661 3,
    OMA.k _ 19583 43, OMA.k _ 19531 71, OMA.k _ 19661 7, OMA.k _ 19597 41, OMA.k _ 19559 61,
    OMA.k _ 19681 2, OMA.k _ 19681 3, OMA.k _ 19687 2, OMA.k _ 19687 3, OMA.k _ 19687 5,
    OMA.k _ 19661 19, OMA.k _ 19699 2, OMA.k _ 19699 3, OMA.k _ 19699 5, OMA.k _ 19697 7,
    OMA.k _ 19709 3, OMA.k _ 19583 67, OMA.k _ 19717 2, OMA.k _ 19717 3, OMA.k _ 19717 5,
    OMA.k _ 19583 73, OMA.k _ 19727 3, OMA.k _ 19709 13, OMA.k _ 19717 11, OMA.k _ 19727 7,
    OMA.k _ 19739 3, OMA.k _ 19709 19, OMA.k _ 19717 17, OMA.k _ 19739 7, OMA.k _ 19753 2,
    OMA.k _ 19753 3, OMA.k _ 19759 2, OMA.k _ 19759 3, OMA.k _ 19763 3, OMA.k _ 19709 31,
    OMA.k _ 19753 11, OMA.k _ 19763 7, OMA.k _ 19777 2, OMA.k _ 19777 3, OMA.k _ 19777 5,
    OMA.k _ 19763 13, OMA.k _ 19759 17, OMA.k _ 19709 43, OMA.k _ 19793 3, OMA.k _ 19763 19,
    OMA.k _ 19801 2, OMA.k _ 19801 3, OMA.k _ 19801 5, OMA.k _ 19751 31, OMA.k _ 19813 2,
    OMA.k _ 19813 3, OMA.k _ 19819 2, OMA.k _ 19819 3, OMA.k _ 19819 5, OMA.k _ 19793 19,
    OMA.k _ 19813 11, OMA.k _ 19763 37, OMA.k _ 19819 11, OMA.k _ 19709 67, OMA.k _ 19843 2,
    OMA.k _ 19843 3, OMA.k _ 19843 5, OMA.k _ 19841 7, OMA.k _ 19853 3, OMA.k _ 19739 61,
    OMA.k _ 19861 2, OMA.k _ 19861 3, OMA.k _ 19867 2, OMA.k _ 19867 3, OMA.k _ 19867 5,
    OMA.k _ 19853 13, OMA.k _ 19861 11, OMA.k _ 19763 61, OMA.k _ 19867 11, OMA.k _ 19853 19,
    OMA.k _ 19891 2, OMA.k _ 19891 3, OMA.k _ 19891 5, OMA.k _ 19889 7, OMA.k _ 19861 23,
    OMA.k _ 19763 73, OMA.k _ 19891 11, OMA.k _ 19889 13, OMA.k _ 19913 3, OMA.k _ 19763 79,
    OMA.k _ 19919 3, OMA.k _ 19913 7, OMA.k _ 19927 2, OMA.k _ 19927 3, OMA.k _ 19927 5,
    OMA.k _ 19913 13, OMA.k _ 19937 3, OMA.k _ 19919 13, OMA.k _ 19927 11, OMA.k _ 19937 7,
    OMA.k _ 19949 3, OMA.k _ 19919 19, OMA.k _ 19927 17, OMA.k _ 19949 7, OMA.k _ 19963 2,
    OMA.k _ 19963 3, OMA.k _ 19963 5, OMA.k _ 19961 7, OMA.k _ 19973 3, OMA.k _ 19919 31,
    OMA.k _ 19979 3, OMA.k _ 19973 7, OMA.k _ 19813 89, OMA.k _ 19979 7, OMA.k _ 19993 2,
    OMA.k _ 19993 3]

end OMA.Sol_oeis_a185091_R2_H1_R1_H1

open OMA.Sol_oeis_a185091_R2_H1_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a185091_R2_H1_R1.H1 := by
  intro N h1 h2 x0 x1
  by_cases c10002 : N ≤ 10501
  · exact C10002 N (by omega) c10002 x0 x1
  by_cases c10502 : N ≤ 11001
  · exact C10502 N (by omega) c10502 x0 x1
  by_cases c11002 : N ≤ 11501
  · exact C11002 N (by omega) c11002 x0 x1
  by_cases c11502 : N ≤ 12001
  · exact C11502 N (by omega) c11502 x0 x1
  by_cases c12002 : N ≤ 12501
  · exact C12002 N (by omega) c12002 x0 x1
  by_cases c12502 : N ≤ 13001
  · exact C12502 N (by omega) c12502 x0 x1
  by_cases c13002 : N ≤ 13501
  · exact C13002 N (by omega) c13002 x0 x1
  by_cases c13502 : N ≤ 14001
  · exact C13502 N (by omega) c13502 x0 x1
  by_cases c14002 : N ≤ 14501
  · exact C14002 N (by omega) c14002 x0 x1
  by_cases c14502 : N ≤ 15001
  · exact C14502 N (by omega) c14502 x0 x1
  by_cases c15002 : N ≤ 15501
  · exact C15002 N (by omega) c15002 x0 x1
  by_cases c15502 : N ≤ 16001
  · exact C15502 N (by omega) c15502 x0 x1
  by_cases c16002 : N ≤ 16501
  · exact C16002 N (by omega) c16002 x0 x1
  by_cases c16502 : N ≤ 17001
  · exact C16502 N (by omega) c16502 x0 x1
  by_cases c17002 : N ≤ 17501
  · exact C17002 N (by omega) c17002 x0 x1
  by_cases c17502 : N ≤ 18001
  · exact C17502 N (by omega) c17502 x0 x1
  by_cases c18002 : N ≤ 18501
  · exact C18002 N (by omega) c18002 x0 x1
  by_cases c18502 : N ≤ 19001
  · exact C18502 N (by omega) c18502 x0 x1
  by_cases c19002 : N ≤ 19501
  · exact C19002 N (by omega) c19002 x0 x1
  exact C19502 N (by omega) h2 x0 x1
