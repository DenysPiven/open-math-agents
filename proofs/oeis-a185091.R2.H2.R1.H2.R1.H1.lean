import OMAReductions.R_oeis_a185091_R2_H2_R1_H2_R1
import Mathlib

open  OMA.R_oeis_a185091_R2_H2_R1_H2_R1 in
theorem OMA.k (N p q : ℕ) (h : p.Prime ∧ q.Prime ∧ N = p + 2 * q := by refine ⟨by norm_num, by norm_num, by norm_num⟩) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := ⟨p, q, h⟩


namespace OMA.Sol_oeis_a185091_R2_H2_R1_H2_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10152 : ∀ N : ℕ, 10152 ≤ N → N ≤ 10651 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 10151 2, OMA.k _ 10151 5, OMA.k _ 10163 2, OMA.k _ 10169 2, OMA.k _ 10169 5,
    OMA.k _ 10181 2, OMA.k _ 10181 5, OMA.k _ 10193 2, OMA.k _ 10193 5, OMA.k _ 10163 23,
    OMA.k _ 10211 2, OMA.k _ 10211 5, OMA.k _ 10223 2, OMA.k _ 10223 5, OMA.k _ 10193 23,
    OMA.k _ 10223 11, OMA.k _ 10247 2, OMA.k _ 10253 2, OMA.k _ 10259 2, OMA.k _ 10259 5,
    OMA.k _ 10271 2, OMA.k _ 10271 5, OMA.k _ 10273 7, OMA.k _ 10289 2, OMA.k _ 10289 5,
    OMA.k _ 10301 2, OMA.k _ 10301 5, OMA.k _ 10313 2, OMA.k _ 10313 5, OMA.k _ 10303 13,
    OMA.k _ 10331 2, OMA.k _ 10337 2, OMA.k _ 10343 2, OMA.k _ 10343 5, OMA.k _ 10337 11,
    OMA.k _ 10343 11, OMA.k _ 10357 7, OMA.k _ 10343 17, OMA.k _ 10369 7, OMA.k _ 10343 23,
    OMA.k _ 10391 2, OMA.k _ 10391 5, OMA.k _ 10369 19, OMA.k _ 10399 7, OMA.k _ 10357 31,
    OMA.k _ 10399 13, OMA.k _ 10427 2, OMA.k _ 10433 2, OMA.k _ 10433 5, OMA.k _ 10427 11,
    OMA.k _ 10433 11, OMA.k _ 10457 2, OMA.k _ 10463 2, OMA.k _ 10463 5, OMA.k _ 10457 11,
    OMA.k _ 10463 11, OMA.k _ 10487 2, OMA.k _ 10487 5, OMA.k _ 10499 2, OMA.k _ 10499 5,
    OMA.k _ 10501 7, OMA.k _ 10499 11, OMA.k _ 10513 7, OMA.k _ 10529 2, OMA.k _ 10529 5,
    OMA.k _ 10531 7, OMA.k _ 10529 11, OMA.k _ 10531 13, OMA.k _ 10559 2, OMA.k _ 10559 5,
    OMA.k _ 10529 23, OMA.k _ 10567 7, OMA.k _ 10529 29, OMA.k _ 10589 2, OMA.k _ 10589 5,
    OMA.k _ 10601 2, OMA.k _ 10607 2, OMA.k _ 10613 2, OMA.k _ 10613 5, OMA.k _ 10607 11,
    OMA.k _ 10631 2, OMA.k _ 10631 5, OMA.k _ 10613 17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10652 : ∀ N : ℕ, 10652 ≤ N → N ≤ 11151 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 10639 7, OMA.k _ 10613 23, OMA.k _ 10651 7, OMA.k _ 10667 2, OMA.k _ 10667 5,
    OMA.k _ 10657 13, OMA.k _ 10667 11, OMA.k _ 10691 2, OMA.k _ 10691 5, OMA.k _ 10613 47,
    OMA.k _ 10709 2, OMA.k _ 10709 5, OMA.k _ 10711 7, OMA.k _ 10709 11, OMA.k _ 10733 2,
    OMA.k _ 10739 2, OMA.k _ 10739 5, OMA.k _ 10733 11, OMA.k _ 10739 11, OMA.k _ 10753 7,
    OMA.k _ 10739 17, OMA.k _ 10753 13, OMA.k _ 10781 2, OMA.k _ 10781 5, OMA.k _ 10771 13,
    OMA.k _ 10799 2, OMA.k _ 10799 5, OMA.k _ 10789 13, OMA.k _ 10799 11, OMA.k _ 10789 19,
    OMA.k _ 10799 17, OMA.k _ 10781 29, OMA.k _ 10831 7, OMA.k _ 10847 2, OMA.k _ 10853 2,
    OMA.k _ 10859 2, OMA.k _ 10859 5, OMA.k _ 10861 7, OMA.k _ 10867 7, OMA.k _ 10883 2,
    OMA.k _ 10889 2, OMA.k _ 10889 5, OMA.k _ 10891 7, OMA.k _ 10889 11, OMA.k _ 10903 7,
    OMA.k _ 10909 7, OMA.k _ 10903 13, OMA.k _ 10909 13, OMA.k _ 10937 2, OMA.k _ 10937 5,
    OMA.k _ 10949 2, OMA.k _ 10949 5, OMA.k _ 10939 13, OMA.k _ 10957 7, OMA.k _ 10973 2,
    OMA.k _ 10979 2, OMA.k _ 10979 5, OMA.k _ 10973 11, OMA.k _ 10987 7, OMA.k _ 11003 2,
    OMA.k _ 11003 5, OMA.k _ 10993 13, OMA.k _ 11003 11, OMA.k _ 11027 2, OMA.k _ 11027 5,
    OMA.k _ 10957 43, OMA.k _ 11027 11, OMA.k _ 10993 31, OMA.k _ 11057 2, OMA.k _ 11057 5,
    OMA.k _ 11069 2, OMA.k _ 11069 5, OMA.k _ 11071 7, OMA.k _ 11087 2, OMA.k _ 11093 2,
    OMA.k _ 11093 5, OMA.k _ 11087 11, OMA.k _ 11093 11, OMA.k _ 11117 2, OMA.k _ 11117 5,
    OMA.k _ 11119 7, OMA.k _ 11117 11, OMA.k _ 11131 7, OMA.k _ 11117 17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C11152 : ∀ N : ℕ, 11152 ≤ N → N ≤ 11651 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 11131 13, OMA.k _ 11159 2, OMA.k _ 11159 5, OMA.k _ 11171 2, OMA.k _ 11177 2,
    OMA.k _ 11177 5, OMA.k _ 11171 11, OMA.k _ 11177 11, OMA.k _ 11171 17, OMA.k _ 11197 7,
    OMA.k _ 11213 2, OMA.k _ 11213 5, OMA.k _ 11171 29, OMA.k _ 11213 11, OMA.k _ 11159 41,
    OMA.k _ 11243 2, OMA.k _ 11243 5, OMA.k _ 11213 23, OMA.k _ 11261 2, OMA.k _ 11261 5,
    OMA.k _ 11273 2, OMA.k _ 11279 2, OMA.k _ 11279 5, OMA.k _ 11273 11, OMA.k _ 11287 7,
    OMA.k _ 11273 17, OMA.k _ 11299 7, OMA.k _ 11273 23, OMA.k _ 11321 2, OMA.k _ 11321 5,
    OMA.k _ 11311 13, OMA.k _ 11329 7, OMA.k _ 11311 19, OMA.k _ 11351 2, OMA.k _ 11351 5,
    OMA.k _ 11353 7, OMA.k _ 11369 2, OMA.k _ 11369 5, OMA.k _ 11351 17, OMA.k _ 11369 11,
    OMA.k _ 11393 2, OMA.k _ 11399 2, OMA.k _ 11399 5, OMA.k _ 11411 2, OMA.k _ 11411 5,
    OMA.k _ 11423 2, OMA.k _ 11423 5, OMA.k _ 11393 23, OMA.k _ 11423 11, OMA.k _ 11447 2,
    OMA.k _ 11447 5, OMA.k _ 11437 13, OMA.k _ 11447 11, OMA.k _ 11471 2, OMA.k _ 11471 5,
    OMA.k _ 11483 2, OMA.k _ 11489 2, OMA.k _ 11489 5, OMA.k _ 11491 7, OMA.k _ 11497 7,
    OMA.k _ 11503 7, OMA.k _ 11519 2, OMA.k _ 11519 5, OMA.k _ 11497 19, OMA.k _ 11527 7,
    OMA.k _ 11489 29, OMA.k _ 11549 2, OMA.k _ 11549 5, OMA.k _ 11551 7, OMA.k _ 11549 11,
    OMA.k _ 11551 13, OMA.k _ 11579 2, OMA.k _ 11579 5, OMA.k _ 11549 23, OMA.k _ 11597 2,
    OMA.k _ 11597 5, OMA.k _ 11587 13, OMA.k _ 11597 11, OMA.k _ 11621 2, OMA.k _ 11621 5,
    OMA.k _ 11633 2, OMA.k _ 11633 5, OMA.k _ 11587 31]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C11652 : ∀ N : ℕ, 11652 ≤ N → N ≤ 12151 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 11633 11, OMA.k _ 11657 2, OMA.k _ 11657 5, OMA.k _ 11587 43, OMA.k _ 11657 11,
    OMA.k _ 11681 2, OMA.k _ 11681 5, OMA.k _ 11579 59, OMA.k _ 11699 2, OMA.k _ 11699 5,
    OMA.k _ 11701 7, OMA.k _ 11717 2, OMA.k _ 11717 5, OMA.k _ 11719 7, OMA.k _ 11717 11,
    OMA.k _ 11731 7, OMA.k _ 11717 17, OMA.k _ 11743 7, OMA.k _ 11717 23, OMA.k _ 11743 13,
    OMA.k _ 11717 29, OMA.k _ 11777 2, OMA.k _ 11783 2, OMA.k _ 11789 2, OMA.k _ 11789 5,
    OMA.k _ 11801 2, OMA.k _ 11807 2, OMA.k _ 11813 2, OMA.k _ 11813 5, OMA.k _ 11807 11,
    OMA.k _ 11831 2, OMA.k _ 11831 5, OMA.k _ 11833 7, OMA.k _ 11839 7, OMA.k _ 11833 13,
    OMA.k _ 11839 13, OMA.k _ 11867 2, OMA.k _ 11867 5, OMA.k _ 11821 31, OMA.k _ 11867 11,
    OMA.k _ 11833 31, OMA.k _ 11897 2, OMA.k _ 11903 2, OMA.k _ 11909 2, OMA.k _ 11909 5,
    OMA.k _ 11903 11, OMA.k _ 11927 2, OMA.k _ 11933 2, OMA.k _ 11939 2, OMA.k _ 11939 5,
    OMA.k _ 11941 7, OMA.k _ 11939 11, OMA.k _ 11953 7, OMA.k _ 11969 2, OMA.k _ 11969 5,
    OMA.k _ 11981 2, OMA.k _ 11987 2, OMA.k _ 11987 5, OMA.k _ 11981 11, OMA.k _ 11987 11,
    OMA.k _ 12011 2, OMA.k _ 12011 5, OMA.k _ 11981 23, OMA.k _ 12011 11, OMA.k _ 11981 29,
    OMA.k _ 12041 2, OMA.k _ 12041 5, OMA.k _ 12043 7, OMA.k _ 12049 7, OMA.k _ 12043 13,
    OMA.k _ 12071 2, OMA.k _ 12071 5, OMA.k _ 12073 7, OMA.k _ 12071 11, OMA.k _ 12073 13,
    OMA.k _ 12101 2, OMA.k _ 12107 2, OMA.k _ 12113 2, OMA.k _ 12119 2, OMA.k _ 12119 5,
    OMA.k _ 12113 11, OMA.k _ 12119 11, OMA.k _ 12143 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C12152 : ∀ N : ℕ, 12152 ≤ N → N ≤ 12651 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 12149 2, OMA.k _ 12149 5, OMA.k _ 12161 2, OMA.k _ 12161 5, OMA.k _ 12163 7,
    OMA.k _ 12161 11, OMA.k _ 12163 13, OMA.k _ 12161 17, OMA.k _ 12197 2, OMA.k _ 12203 2,
    OMA.k _ 12203 5, OMA.k _ 12197 11, OMA.k _ 12211 7, OMA.k _ 12227 2, OMA.k _ 12227 5,
    OMA.k _ 12239 2, OMA.k _ 12239 5, OMA.k _ 12251 2, OMA.k _ 12251 5, OMA.k _ 12263 2,
    OMA.k _ 12269 2, OMA.k _ 12269 5, OMA.k _ 12281 2, OMA.k _ 12281 5, OMA.k _ 12263 17,
    OMA.k _ 12289 7, OMA.k _ 12263 23, OMA.k _ 12301 7, OMA.k _ 12263 29, OMA.k _ 12323 2,
    OMA.k _ 12329 2, OMA.k _ 12329 5, OMA.k _ 12323 11, OMA.k _ 12347 2, OMA.k _ 12347 5,
    OMA.k _ 12329 17, OMA.k _ 12347 11, OMA.k _ 12329 23, OMA.k _ 12377 2, OMA.k _ 12377 5,
    OMA.k _ 12379 7, OMA.k _ 12377 11, OMA.k _ 12401 2, OMA.k _ 12401 5, OMA.k _ 12413 2,
    OMA.k _ 12413 5, OMA.k _ 12391 19, OMA.k _ 12421 7, OMA.k _ 12437 2, OMA.k _ 12437 5,
    OMA.k _ 12391 31, OMA.k _ 12437 11, OMA.k _ 12451 7, OMA.k _ 12457 7, OMA.k _ 12473 2,
    OMA.k _ 12479 2, OMA.k _ 12479 5, OMA.k _ 12491 2, OMA.k _ 12497 2, OMA.k _ 12503 2,
    OMA.k _ 12503 5, OMA.k _ 12497 11, OMA.k _ 12511 7, OMA.k _ 12527 2, OMA.k _ 12527 5,
    OMA.k _ 12539 2, OMA.k _ 12539 5, OMA.k _ 12541 7, OMA.k _ 12547 7, OMA.k _ 12553 7,
    OMA.k _ 12569 2, OMA.k _ 12569 5, OMA.k _ 12547 19, OMA.k _ 12577 7, OMA.k _ 12583 7,
    OMA.k _ 12589 7, OMA.k _ 12583 13, OMA.k _ 12611 2, OMA.k _ 12611 5, OMA.k _ 12613 7,
    OMA.k _ 12619 7, OMA.k _ 12613 13, OMA.k _ 12641 2, OMA.k _ 12647 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C12652 : ∀ N : ℕ, 12652 ≤ N → N ≤ 13151 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 12653 2, OMA.k _ 12659 2, OMA.k _ 12659 5, OMA.k _ 12671 2, OMA.k _ 12671 5,
    OMA.k _ 12653 17, OMA.k _ 12689 2, OMA.k _ 12689 5, OMA.k _ 12671 17, OMA.k _ 12697 7,
    OMA.k _ 12713 2, OMA.k _ 12713 5, OMA.k _ 12703 13, OMA.k _ 12721 7, OMA.k _ 12703 19,
    OMA.k _ 12743 2, OMA.k _ 12743 5, OMA.k _ 12721 19, OMA.k _ 12743 11, OMA.k _ 12757 7,
    OMA.k _ 12763 7, OMA.k _ 12757 13, OMA.k _ 12763 13, OMA.k _ 12791 2, OMA.k _ 12791 5,
    OMA.k _ 12781 13, OMA.k _ 12809 2, OMA.k _ 12809 5, OMA.k _ 12821 2, OMA.k _ 12821 5,
    OMA.k _ 12823 7, OMA.k _ 12829 7, OMA.k _ 12823 13, OMA.k _ 12841 7, OMA.k _ 12823 19,
    OMA.k _ 12853 7, OMA.k _ 12799 37, OMA.k _ 12853 13, OMA.k _ 12823 31, OMA.k _ 12853 19,
    OMA.k _ 12893 2, OMA.k _ 12899 2, OMA.k _ 12899 5, OMA.k _ 12911 2, OMA.k _ 12917 2,
    OMA.k _ 12923 2, OMA.k _ 12923 5, OMA.k _ 12917 11, OMA.k _ 12941 2, OMA.k _ 12941 5,
    OMA.k _ 12953 2, OMA.k _ 12959 2, OMA.k _ 12959 5, OMA.k _ 12953 11, OMA.k _ 12967 7,
    OMA.k _ 12983 2, OMA.k _ 12983 5, OMA.k _ 12973 13, OMA.k _ 13001 2, OMA.k _ 13007 2,
    OMA.k _ 13007 5, OMA.k _ 13009 7, OMA.k _ 13007 11, OMA.k _ 13009 13, OMA.k _ 13037 2,
    OMA.k _ 13043 2, OMA.k _ 13049 2, OMA.k _ 13049 5, OMA.k _ 13043 11, OMA.k _ 13049 11,
    OMA.k _ 13063 7, OMA.k _ 13049 17, OMA.k _ 13063 13, OMA.k _ 13049 23, OMA.k _ 13063 19,
    OMA.k _ 13103 2, OMA.k _ 13109 2, OMA.k _ 13109 5, OMA.k _ 13121 2, OMA.k _ 13127 2,
    OMA.k _ 13127 5, OMA.k _ 13121 11, OMA.k _ 13127 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C13152 : ∀ N : ℕ, 13152 ≤ N → N ≤ 13651 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 13151 2, OMA.k _ 13151 5, OMA.k _ 13163 2, OMA.k _ 13163 5, OMA.k _ 13121 29,
    OMA.k _ 13171 7, OMA.k _ 13187 2, OMA.k _ 13187 5, OMA.k _ 13177 13, OMA.k _ 13187 11,
    OMA.k _ 13177 19, OMA.k _ 13217 2, OMA.k _ 13217 5, OMA.k _ 13229 2, OMA.k _ 13229 5,
    OMA.k _ 13241 2, OMA.k _ 13241 5, OMA.k _ 13219 19, OMA.k _ 13259 2, OMA.k _ 13259 5,
    OMA.k _ 13249 13, OMA.k _ 13267 7, OMA.k _ 13249 19, OMA.k _ 13267 13, OMA.k _ 13241 29,
    OMA.k _ 13291 7, OMA.k _ 13297 7, OMA.k _ 13313 2, OMA.k _ 13313 5, OMA.k _ 13291 19,
    OMA.k _ 13331 2, OMA.k _ 13337 2, OMA.k _ 13337 5, OMA.k _ 13339 7, OMA.k _ 13337 11,
    OMA.k _ 13339 13, OMA.k _ 13367 2, OMA.k _ 13367 5, OMA.k _ 13337 23, OMA.k _ 13367 11,
    OMA.k _ 13381 7, OMA.k _ 13397 2, OMA.k _ 13397 5, OMA.k _ 13399 7, OMA.k _ 13397 11,
    OMA.k _ 13421 2, OMA.k _ 13421 5, OMA.k _ 13411 13, OMA.k _ 13421 11, OMA.k _ 13411 19,
    OMA.k _ 13451 2, OMA.k _ 13457 2, OMA.k _ 13463 2, OMA.k _ 13469 2, OMA.k _ 13469 5,
    OMA.k _ 13463 11, OMA.k _ 13487 2, OMA.k _ 13487 5, OMA.k _ 13499 2, OMA.k _ 13499 5,
    OMA.k _ 13477 19, OMA.k _ 13499 11, OMA.k _ 13523 2, OMA.k _ 13523 5, OMA.k _ 13513 13,
    OMA.k _ 13523 11, OMA.k _ 13537 7, OMA.k _ 13553 2, OMA.k _ 13553 5, OMA.k _ 13523 23,
    OMA.k _ 13553 11, OMA.k _ 13577 2, OMA.k _ 13577 5, OMA.k _ 13567 13, OMA.k _ 13577 11,
    OMA.k _ 13591 7, OMA.k _ 13597 7, OMA.k _ 13613 2, OMA.k _ 13619 2, OMA.k _ 13619 5,
    OMA.k _ 13613 11, OMA.k _ 13627 7, OMA.k _ 13633 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C13652 : ∀ N : ℕ, 13652 ≤ N → N ≤ 14151 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 13649 2, OMA.k _ 13649 5, OMA.k _ 13627 19, OMA.k _ 13649 11, OMA.k _ 13619 29,
    OMA.k _ 13679 2, OMA.k _ 13679 5, OMA.k _ 13691 2, OMA.k _ 13697 2, OMA.k _ 13697 5,
    OMA.k _ 13709 2, OMA.k _ 13709 5, OMA.k _ 13721 2, OMA.k _ 13721 5, OMA.k _ 13723 7,
    OMA.k _ 13729 7, OMA.k _ 13723 13, OMA.k _ 13751 2, OMA.k _ 13757 2, OMA.k _ 13763 2,
    OMA.k _ 13763 5, OMA.k _ 13757 11, OMA.k _ 13781 2, OMA.k _ 13781 5, OMA.k _ 13763 17,
    OMA.k _ 13799 2, OMA.k _ 13799 5, OMA.k _ 13789 13, OMA.k _ 13807 7, OMA.k _ 13789 19,
    OMA.k _ 13829 2, OMA.k _ 13829 5, OMA.k _ 13841 2, OMA.k _ 13841 5, OMA.k _ 13831 13,
    OMA.k _ 13859 2, OMA.k _ 13859 5, OMA.k _ 13841 17, OMA.k _ 13877 2, OMA.k _ 13883 2,
    OMA.k _ 13883 5, OMA.k _ 13877 11, OMA.k _ 13901 2, OMA.k _ 13907 2, OMA.k _ 13913 2,
    OMA.k _ 13913 5, OMA.k _ 13907 11, OMA.k _ 13931 2, OMA.k _ 13931 5, OMA.k _ 13933 7,
    OMA.k _ 13931 11, OMA.k _ 13933 13, OMA.k _ 13931 17, OMA.k _ 13967 2, OMA.k _ 13967 5,
    OMA.k _ 13921 31, OMA.k _ 13967 11, OMA.k _ 13933 31, OMA.k _ 13997 2, OMA.k _ 13997 5,
    OMA.k _ 14009 2, OMA.k _ 14009 5, OMA.k _ 14011 7, OMA.k _ 14009 11, OMA.k _ 14033 2,
    OMA.k _ 14033 5, OMA.k _ 14011 19, OMA.k _ 14051 2, OMA.k _ 14057 2, OMA.k _ 14057 5,
    OMA.k _ 14051 11, OMA.k _ 14057 11, OMA.k _ 14081 2, OMA.k _ 14087 2, OMA.k _ 14087 5,
    OMA.k _ 14081 11, OMA.k _ 14087 11, OMA.k _ 14081 17, OMA.k _ 14107 7, OMA.k _ 14081 23,
    OMA.k _ 14107 13, OMA.k _ 14081 29, OMA.k _ 14107 19, OMA.k _ 14057 47]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C14152 : ∀ N : ℕ, 14152 ≤ N → N ≤ 14651 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 14153 2, OMA.k _ 14159 2, OMA.k _ 14159 5, OMA.k _ 14153 11, OMA.k _ 14177 2,
    OMA.k _ 14177 5, OMA.k _ 14159 17, OMA.k _ 14177 11, OMA.k _ 14159 23, OMA.k _ 14207 2,
    OMA.k _ 14207 5, OMA.k _ 14197 13, OMA.k _ 14207 11, OMA.k _ 14221 7, OMA.k _ 14207 17,
    OMA.k _ 14243 2, OMA.k _ 14249 2, OMA.k _ 14249 5, OMA.k _ 14251 7, OMA.k _ 14249 11,
    OMA.k _ 14251 13, OMA.k _ 14249 17, OMA.k _ 14251 19, OMA.k _ 14281 7, OMA.k _ 14243 29,
    OMA.k _ 14303 2, OMA.k _ 14303 5, OMA.k _ 14293 13, OMA.k _ 14321 2, OMA.k _ 14327 2,
    OMA.k _ 14327 5, OMA.k _ 14321 11, OMA.k _ 14327 11, OMA.k _ 14341 7, OMA.k _ 14347 7,
    OMA.k _ 14341 13, OMA.k _ 14369 2, OMA.k _ 14369 5, OMA.k _ 14347 19, OMA.k _ 14387 2,
    OMA.k _ 14387 5, OMA.k _ 14389 7, OMA.k _ 14387 11, OMA.k _ 14411 2, OMA.k _ 14411 5,
    OMA.k _ 14423 2, OMA.k _ 14423 5, OMA.k _ 14401 19, OMA.k _ 14431 7, OMA.k _ 14447 2,
    OMA.k _ 14447 5, OMA.k _ 14449 7, OMA.k _ 14447 11, OMA.k _ 14461 7, OMA.k _ 14447 17,
    OMA.k _ 14461 13, OMA.k _ 14489 2, OMA.k _ 14489 5, OMA.k _ 14479 13, OMA.k _ 14489 11,
    OMA.k _ 14503 7, OMA.k _ 14519 2, OMA.k _ 14519 5, OMA.k _ 14489 23, OMA.k _ 14537 2,
    OMA.k _ 14543 2, OMA.k _ 14549 2, OMA.k _ 14549 5, OMA.k _ 14561 2, OMA.k _ 14561 5,
    OMA.k _ 14563 7, OMA.k _ 14561 11, OMA.k _ 14563 13, OMA.k _ 14591 2, OMA.k _ 14591 5,
    OMA.k _ 14593 7, OMA.k _ 14591 11, OMA.k _ 14593 13, OMA.k _ 14621 2, OMA.k _ 14627 2,
    OMA.k _ 14633 2, OMA.k _ 14639 2, OMA.k _ 14639 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C14652 : ∀ N : ℕ, 14652 ≤ N → N ≤ 15151 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 14633 11, OMA.k _ 14657 2, OMA.k _ 14657 5, OMA.k _ 14669 2, OMA.k _ 14669 5,
    OMA.k _ 14639 23, OMA.k _ 14669 11, OMA.k _ 14683 7, OMA.k _ 14699 2, OMA.k _ 14699 5,
    OMA.k _ 14669 23, OMA.k _ 14717 2, OMA.k _ 14723 2, OMA.k _ 14723 5, OMA.k _ 14717 11,
    OMA.k _ 14741 2, OMA.k _ 14747 2, OMA.k _ 14753 2, OMA.k _ 14759 2, OMA.k _ 14759 5,
    OMA.k _ 14771 2, OMA.k _ 14771 5, OMA.k _ 14783 2, OMA.k _ 14783 5, OMA.k _ 14753 23,
    OMA.k _ 14783 11, OMA.k _ 14797 7, OMA.k _ 14813 2, OMA.k _ 14813 5, OMA.k _ 14783 23,
    OMA.k _ 14831 2, OMA.k _ 14831 5, OMA.k _ 14843 2, OMA.k _ 14843 5, OMA.k _ 14821 19,
    OMA.k _ 14851 7, OMA.k _ 14867 2, OMA.k _ 14867 5, OMA.k _ 14879 2, OMA.k _ 14879 5,
    OMA.k _ 14891 2, OMA.k _ 14897 2, OMA.k _ 14897 5, OMA.k _ 14891 11, OMA.k _ 14897 11,
    OMA.k _ 14891 17, OMA.k _ 14897 17, OMA.k _ 14923 7, OMA.k _ 14939 2, OMA.k _ 14939 5,
    OMA.k _ 14951 2, OMA.k _ 14957 2, OMA.k _ 14957 5, OMA.k _ 14969 2, OMA.k _ 14969 5,
    OMA.k _ 14951 17, OMA.k _ 14969 11, OMA.k _ 14983 7, OMA.k _ 14969 17, OMA.k _ 14983 13,
    OMA.k _ 14969 23, OMA.k _ 15017 2, OMA.k _ 15017 5, OMA.k _ 14951 41, OMA.k _ 15017 11,
    OMA.k _ 15031 7, OMA.k _ 15017 17, OMA.k _ 15053 2, OMA.k _ 15053 5, OMA.k _ 15031 19,
    OMA.k _ 15061 7, OMA.k _ 15077 2, OMA.k _ 15083 2, OMA.k _ 15083 5, OMA.k _ 15077 11,
    OMA.k _ 15101 2, OMA.k _ 15107 2, OMA.k _ 15107 5, OMA.k _ 15101 11, OMA.k _ 15107 11,
    OMA.k _ 15131 2, OMA.k _ 15137 2, OMA.k _ 15137 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C15152 : ∀ N : ℕ, 15152 ≤ N → N ≤ 15651 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 15149 2, OMA.k _ 15149 5, OMA.k _ 15161 2, OMA.k _ 15161 5, OMA.k _ 15173 2,
    OMA.k _ 15173 5, OMA.k _ 15131 29, OMA.k _ 15173 11, OMA.k _ 15187 7, OMA.k _ 15193 7,
    OMA.k _ 15199 7, OMA.k _ 15193 13, OMA.k _ 15199 13, OMA.k _ 15227 2, OMA.k _ 15233 2,
    OMA.k _ 15233 5, OMA.k _ 15227 11, OMA.k _ 15241 7, OMA.k _ 15227 17, OMA.k _ 15263 2,
    OMA.k _ 15269 2, OMA.k _ 15269 5, OMA.k _ 15271 7, OMA.k _ 15287 2, OMA.k _ 15287 5,
    OMA.k _ 15299 2, OMA.k _ 15299 5, OMA.k _ 15289 13, OMA.k _ 15307 7, OMA.k _ 15313 7,
    OMA.k _ 15329 2, OMA.k _ 15329 5, OMA.k _ 15331 7, OMA.k _ 15329 11, OMA.k _ 15331 13,
    OMA.k _ 15359 2, OMA.k _ 15359 5, OMA.k _ 15361 7, OMA.k _ 15377 2, OMA.k _ 15383 2,
    OMA.k _ 15383 5, OMA.k _ 15377 11, OMA.k _ 15401 2, OMA.k _ 15401 5, OMA.k _ 15413 2,
    OMA.k _ 15413 5, OMA.k _ 15391 19, OMA.k _ 15413 11, OMA.k _ 15427 7, OMA.k _ 15443 2,
    OMA.k _ 15443 5, OMA.k _ 15413 23, OMA.k _ 15461 2, OMA.k _ 15467 2, OMA.k _ 15473 2,
    OMA.k _ 15473 5, OMA.k _ 15467 11, OMA.k _ 15473 11, OMA.k _ 15497 2, OMA.k _ 15497 5,
    OMA.k _ 15467 23, OMA.k _ 15497 11, OMA.k _ 15511 7, OMA.k _ 15527 2, OMA.k _ 15527 5,
    OMA.k _ 15497 23, OMA.k _ 15527 11, OMA.k _ 15551 2, OMA.k _ 15551 5, OMA.k _ 15541 13,
    OMA.k _ 15569 2, OMA.k _ 15569 5, OMA.k _ 15581 2, OMA.k _ 15581 5, OMA.k _ 15583 7,
    OMA.k _ 15581 11, OMA.k _ 15583 13, OMA.k _ 15601 7, OMA.k _ 15607 7, OMA.k _ 15601 13,
    OMA.k _ 15629 2, OMA.k _ 15629 5, OMA.k _ 15641 2, OMA.k _ 15647 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C15652 : ∀ N : ℕ, 15652 ≤ N → N ≤ 16151 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 15647 5, OMA.k _ 15649 7, OMA.k _ 15647 11, OMA.k _ 15671 2, OMA.k _ 15671 5,
    OMA.k _ 15683 2, OMA.k _ 15683 5, OMA.k _ 15661 19, OMA.k _ 15683 11, OMA.k _ 15649 31,
    OMA.k _ 15683 17, OMA.k _ 15661 31, OMA.k _ 15683 23, OMA.k _ 15731 2, OMA.k _ 15737 2,
    OMA.k _ 15737 5, OMA.k _ 15749 2, OMA.k _ 15749 5, OMA.k _ 15761 2, OMA.k _ 15767 2,
    OMA.k _ 15773 2, OMA.k _ 15773 5, OMA.k _ 15767 11, OMA.k _ 15791 2, OMA.k _ 15797 2,
    OMA.k _ 15803 2, OMA.k _ 15809 2, OMA.k _ 15809 5, OMA.k _ 15803 11, OMA.k _ 15817 7,
    OMA.k _ 15823 7, OMA.k _ 15817 13, OMA.k _ 15823 13, OMA.k _ 15817 19, OMA.k _ 15823 19,
    OMA.k _ 15809 29, OMA.k _ 15859 7, OMA.k _ 15817 31, OMA.k _ 15881 2, OMA.k _ 15887 2,
    OMA.k _ 15887 5, OMA.k _ 15889 7, OMA.k _ 15887 11, OMA.k _ 15901 7, OMA.k _ 15907 7,
    OMA.k _ 15923 2, OMA.k _ 15923 5, OMA.k _ 15913 13, OMA.k _ 15923 11, OMA.k _ 15937 7,
    OMA.k _ 15923 17, OMA.k _ 15959 2, OMA.k _ 15959 5, OMA.k _ 15971 2, OMA.k _ 15971 5,
    OMA.k _ 15973 7, OMA.k _ 15971 11, OMA.k _ 15973 13, OMA.k _ 16001 2, OMA.k _ 16007 2,
    OMA.k _ 16007 5, OMA.k _ 16001 11, OMA.k _ 16007 11, OMA.k _ 16001 17, OMA.k _ 16007 17,
    OMA.k _ 16033 7, OMA.k _ 16007 23, OMA.k _ 16033 13, OMA.k _ 16061 2, OMA.k _ 16067 2,
    OMA.k _ 16073 2, OMA.k _ 16073 5, OMA.k _ 16067 11, OMA.k _ 16091 2, OMA.k _ 16097 2,
    OMA.k _ 16103 2, OMA.k _ 16103 5, OMA.k _ 16097 11, OMA.k _ 16111 7, OMA.k _ 16127 2,
    OMA.k _ 16127 5, OMA.k _ 16139 2, OMA.k _ 16139 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C16152 : ∀ N : ℕ, 16152 ≤ N → N ≤ 16651 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 16141 7, OMA.k _ 16139 11, OMA.k _ 16141 13, OMA.k _ 16139 17, OMA.k _ 16141 19,
    OMA.k _ 16139 23, OMA.k _ 16187 2, OMA.k _ 16193 2, OMA.k _ 16193 5, OMA.k _ 16187 11,
    OMA.k _ 16193 11, OMA.k _ 16217 2, OMA.k _ 16223 2, OMA.k _ 16229 2, OMA.k _ 16229 5,
    OMA.k _ 16231 7, OMA.k _ 16229 11, OMA.k _ 16253 2, OMA.k _ 16253 5, OMA.k _ 16231 19,
    OMA.k _ 16253 11, OMA.k _ 16267 7, OMA.k _ 16273 7, OMA.k _ 16267 13, OMA.k _ 16273 13,
    OMA.k _ 16301 2, OMA.k _ 16301 5, OMA.k _ 16231 43, OMA.k _ 16319 2, OMA.k _ 16319 5,
    OMA.k _ 16301 17, OMA.k _ 16319 11, OMA.k _ 16333 7, OMA.k _ 16349 2, OMA.k _ 16349 5,
    OMA.k _ 16361 2, OMA.k _ 16361 5, OMA.k _ 16363 7, OMA.k _ 16369 7, OMA.k _ 16363 13,
    OMA.k _ 16381 7, OMA.k _ 16363 19, OMA.k _ 16381 13, OMA.k _ 16339 37, OMA.k _ 16381 19,
    OMA.k _ 16421 2, OMA.k _ 16427 2, OMA.k _ 16433 2, OMA.k _ 16433 5, OMA.k _ 16427 11,
    OMA.k _ 16451 2, OMA.k _ 16451 5, OMA.k _ 16453 7, OMA.k _ 16451 11, OMA.k _ 16453 13,
    OMA.k _ 16481 2, OMA.k _ 16487 2, OMA.k _ 16493 2, OMA.k _ 16493 5, OMA.k _ 16487 11,
    OMA.k _ 16493 11, OMA.k _ 16487 17, OMA.k _ 16493 17, OMA.k _ 16529 2, OMA.k _ 16529 5,
    OMA.k _ 16519 13, OMA.k _ 16547 2, OMA.k _ 16553 2, OMA.k _ 16553 5, OMA.k _ 16547 11,
    OMA.k _ 16561 7, OMA.k _ 16567 7, OMA.k _ 16573 7, OMA.k _ 16567 13, OMA.k _ 16573 13,
    OMA.k _ 16567 19, OMA.k _ 16607 2, OMA.k _ 16607 5, OMA.k _ 16619 2, OMA.k _ 16619 5,
    OMA.k _ 16631 2, OMA.k _ 16631 5, OMA.k _ 16633 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C16652 : ∀ N : ℕ, 16652 ≤ N → N ≤ 17151 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 16649 2, OMA.k _ 16649 5, OMA.k _ 16661 2, OMA.k _ 16661 5, OMA.k _ 16673 2,
    OMA.k _ 16673 5, OMA.k _ 16651 19, OMA.k _ 16691 2, OMA.k _ 16691 5, OMA.k _ 16703 2,
    OMA.k _ 16703 5, OMA.k _ 16693 13, OMA.k _ 16703 11, OMA.k _ 16693 19, OMA.k _ 16703 17,
    OMA.k _ 16729 7, OMA.k _ 16703 23, OMA.k _ 16741 7, OMA.k _ 16747 7, OMA.k _ 16763 2,
    OMA.k _ 16763 5, OMA.k _ 16741 19, OMA.k _ 16763 11, OMA.k _ 16787 2, OMA.k _ 16787 5,
    OMA.k _ 16741 31, OMA.k _ 16787 11, OMA.k _ 16811 2, OMA.k _ 16811 5, OMA.k _ 16823 2,
    OMA.k _ 16829 2, OMA.k _ 16829 5, OMA.k _ 16831 7, OMA.k _ 16829 11, OMA.k _ 16843 7,
    OMA.k _ 16829 17, OMA.k _ 16843 13, OMA.k _ 16871 2, OMA.k _ 16871 5, OMA.k _ 16883 2,
    OMA.k _ 16889 2, OMA.k _ 16889 5, OMA.k _ 16901 2, OMA.k _ 16901 5, OMA.k _ 16903 7,
    OMA.k _ 16901 11, OMA.k _ 16903 13, OMA.k _ 16931 2, OMA.k _ 16937 2, OMA.k _ 16943 2,
    OMA.k _ 16943 5, OMA.k _ 16937 11, OMA.k _ 16943 11, OMA.k _ 16937 17, OMA.k _ 16963 7,
    OMA.k _ 16979 2, OMA.k _ 16979 5, OMA.k _ 16981 7, OMA.k _ 16987 7, OMA.k _ 16993 7,
    OMA.k _ 16987 13, OMA.k _ 16993 13, OMA.k _ 17021 2, OMA.k _ 17027 2, OMA.k _ 17033 2,
    OMA.k _ 17033 5, OMA.k _ 17027 11, OMA.k _ 17041 7, OMA.k _ 17047 7, OMA.k _ 17053 7,
    OMA.k _ 17047 13, OMA.k _ 17053 13, OMA.k _ 17047 19, OMA.k _ 17077 7, OMA.k _ 17093 2,
    OMA.k _ 17099 2, OMA.k _ 17099 5, OMA.k _ 17093 11, OMA.k _ 17117 2, OMA.k _ 17123 2,
    OMA.k _ 17123 5, OMA.k _ 17117 11, OMA.k _ 17123 11, OMA.k _ 17137 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C17152 : ∀ N : ℕ, 17152 ≤ N → N ≤ 17651 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 17123 17, OMA.k _ 17159 2, OMA.k _ 17159 5, OMA.k _ 17137 19, OMA.k _ 17167 7,
    OMA.k _ 17183 2, OMA.k _ 17189 2, OMA.k _ 17189 5, OMA.k _ 17191 7, OMA.k _ 17207 2,
    OMA.k _ 17207 5, OMA.k _ 17209 7, OMA.k _ 17207 11, OMA.k _ 17231 2, OMA.k _ 17231 5,
    OMA.k _ 17209 19, OMA.k _ 17239 7, OMA.k _ 17137 61, OMA.k _ 17239 13, OMA.k _ 17257 7,
    OMA.k _ 17239 19, OMA.k _ 17257 13, OMA.k _ 17231 29, OMA.k _ 17291 2, OMA.k _ 17291 5,
    OMA.k _ 17293 7, OMA.k _ 17299 7, OMA.k _ 17293 13, OMA.k _ 17321 2, OMA.k _ 17327 2,
    OMA.k _ 17333 2, OMA.k _ 17333 5, OMA.k _ 17327 11, OMA.k _ 17351 2, OMA.k _ 17351 5,
    OMA.k _ 17341 13, OMA.k _ 17359 7, OMA.k _ 17341 19, OMA.k _ 17359 13, OMA.k _ 17387 2,
    OMA.k _ 17393 2, OMA.k _ 17393 5, OMA.k _ 17387 11, OMA.k _ 17401 7, OMA.k _ 17417 2,
    OMA.k _ 17417 5, OMA.k _ 17419 7, OMA.k _ 17417 11, OMA.k _ 17431 7, OMA.k _ 17417 17,
    OMA.k _ 17443 7, OMA.k _ 17449 7, OMA.k _ 17443 13, OMA.k _ 17471 2, OMA.k _ 17477 2,
    OMA.k _ 17483 2, OMA.k _ 17489 2, OMA.k _ 17489 5, OMA.k _ 17491 7, OMA.k _ 17497 7,
    OMA.k _ 17491 13, OMA.k _ 17519 2, OMA.k _ 17519 5, OMA.k _ 17509 13, OMA.k _ 17519 11,
    OMA.k _ 17509 19, OMA.k _ 17539 7, OMA.k _ 17497 31, OMA.k _ 17551 7, OMA.k _ 17509 31,
    OMA.k _ 17573 2, OMA.k _ 17579 2, OMA.k _ 17579 5, OMA.k _ 17581 7, OMA.k _ 17597 2,
    OMA.k _ 17597 5, OMA.k _ 17609 2, OMA.k _ 17609 5, OMA.k _ 17599 13, OMA.k _ 17627 2,
    OMA.k _ 17627 5, OMA.k _ 17609 17, OMA.k _ 17627 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C17652 : ∀ N : ℕ, 17652 ≤ N → N ≤ 18151 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 17609 23, OMA.k _ 17657 2, OMA.k _ 17657 5, OMA.k _ 17669 2, OMA.k _ 17669 5,
    OMA.k _ 17681 2, OMA.k _ 17681 5, OMA.k _ 17683 7, OMA.k _ 17681 11, OMA.k _ 17683 13,
    OMA.k _ 17681 17, OMA.k _ 17707 7, OMA.k _ 17713 7, OMA.k _ 17729 2, OMA.k _ 17729 5,
    OMA.k _ 17707 19, OMA.k _ 17747 2, OMA.k _ 17747 5, OMA.k _ 17749 7, OMA.k _ 17747 11,
    OMA.k _ 17761 7, OMA.k _ 17747 17, OMA.k _ 17783 2, OMA.k _ 17789 2, OMA.k _ 17789 5,
    OMA.k _ 17791 7, OMA.k _ 17807 2, OMA.k _ 17807 5, OMA.k _ 17789 17, OMA.k _ 17807 11,
    OMA.k _ 17789 23, OMA.k _ 17837 2, OMA.k _ 17837 5, OMA.k _ 17839 7, OMA.k _ 17837 11,
    OMA.k _ 17851 7, OMA.k _ 17837 17, OMA.k _ 17863 7, OMA.k _ 17837 23, OMA.k _ 17863 13,
    OMA.k _ 17891 2, OMA.k _ 17891 5, OMA.k _ 17903 2, OMA.k _ 17909 2, OMA.k _ 17909 5,
    OMA.k _ 17921 2, OMA.k _ 17921 5, OMA.k _ 17923 7, OMA.k _ 17939 2, OMA.k _ 17939 5,
    OMA.k _ 17929 13, OMA.k _ 17957 2, OMA.k _ 17957 5, OMA.k _ 17959 7, OMA.k _ 17957 11,
    OMA.k _ 17981 2, OMA.k _ 17987 2, OMA.k _ 17987 5, OMA.k _ 17989 7, OMA.k _ 17987 11,
    OMA.k _ 17989 13, OMA.k _ 17987 17, OMA.k _ 18013 7, OMA.k _ 17987 23, OMA.k _ 18013 13,
    OMA.k _ 18041 2, OMA.k _ 18047 2, OMA.k _ 18047 5, OMA.k _ 18059 2, OMA.k _ 18059 5,
    OMA.k _ 18061 7, OMA.k _ 18077 2, OMA.k _ 18077 5, OMA.k _ 18089 2, OMA.k _ 18089 5,
    OMA.k _ 18059 23, OMA.k _ 18097 7, OMA.k _ 18059 29, OMA.k _ 18119 2, OMA.k _ 18119 5,
    OMA.k _ 18131 2, OMA.k _ 18131 5, OMA.k _ 18143 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C18152 : ∀ N : ℕ, 18152 ≤ N → N ≤ 18651 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 18149 2, OMA.k _ 18149 5, OMA.k _ 18143 11, OMA.k _ 18149 11, OMA.k _ 18143 17,
    OMA.k _ 18169 7, OMA.k _ 18143 23, OMA.k _ 18191 2, OMA.k _ 18191 5, OMA.k _ 18181 13,
    OMA.k _ 18199 7, OMA.k _ 18181 19, OMA.k _ 18211 7, OMA.k _ 18217 7, OMA.k _ 18233 2,
    OMA.k _ 18233 5, OMA.k _ 18223 13, OMA.k _ 18251 2, OMA.k _ 18257 2, OMA.k _ 18257 5,
    OMA.k _ 18269 2, OMA.k _ 18269 5, OMA.k _ 18251 17, OMA.k _ 18287 2, OMA.k _ 18287 5,
    OMA.k _ 18289 7, OMA.k _ 18287 11, OMA.k _ 18311 2, OMA.k _ 18311 5, OMA.k _ 18313 7,
    OMA.k _ 18329 2, OMA.k _ 18329 5, OMA.k _ 18341 2, OMA.k _ 18341 5, OMA.k _ 18353 2,
    OMA.k _ 18353 5, OMA.k _ 18311 29, OMA.k _ 18371 2, OMA.k _ 18371 5, OMA.k _ 18353 17,
    OMA.k _ 18379 7, OMA.k _ 18353 23, OMA.k _ 18401 2, OMA.k _ 18401 5, OMA.k _ 18413 2,
    OMA.k _ 18413 5, OMA.k _ 18371 29, OMA.k _ 18413 11, OMA.k _ 18427 7, OMA.k _ 18443 2,
    OMA.k _ 18443 5, OMA.k _ 18433 13, OMA.k _ 18461 2, OMA.k _ 18461 5, OMA.k _ 18451 13,
    OMA.k _ 18461 11, OMA.k _ 18451 19, OMA.k _ 18481 7, OMA.k _ 18443 29, OMA.k _ 18503 2,
    OMA.k _ 18503 5, OMA.k _ 18493 13, OMA.k _ 18521 2, OMA.k _ 18521 5, OMA.k _ 18523 7,
    OMA.k _ 18539 2, OMA.k _ 18539 5, OMA.k _ 18541 7, OMA.k _ 18539 11, OMA.k _ 18553 7,
    OMA.k _ 18539 17, OMA.k _ 18553 13, OMA.k _ 18539 23, OMA.k _ 18587 2, OMA.k _ 18593 2,
    OMA.k _ 18593 5, OMA.k _ 18587 11, OMA.k _ 18593 11, OMA.k _ 18617 2, OMA.k _ 18617 5,
    OMA.k _ 18587 23, OMA.k _ 18617 11, OMA.k _ 18587 29, OMA.k _ 18637 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C18652 : ∀ N : ℕ, 18652 ≤ N → N ≤ 19151 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 18583 37, OMA.k _ 18637 13, OMA.k _ 18587 41, OMA.k _ 18671 2, OMA.k _ 18671 5,
    OMA.k _ 18661 13, OMA.k _ 18679 7, OMA.k _ 18661 19, OMA.k _ 18701 2, OMA.k _ 18701 5,
    OMA.k _ 18713 2, OMA.k _ 18719 2, OMA.k _ 18719 5, OMA.k _ 18731 2, OMA.k _ 18731 5,
    OMA.k _ 18743 2, OMA.k _ 18749 2, OMA.k _ 18749 5, OMA.k _ 18743 11, OMA.k _ 18757 7,
    OMA.k _ 18773 2, OMA.k _ 18773 5, OMA.k _ 18743 23, OMA.k _ 18773 11, OMA.k _ 18797 2,
    OMA.k _ 18803 2, OMA.k _ 18803 5, OMA.k _ 18797 11, OMA.k _ 18803 11, OMA.k _ 18797 17,
    OMA.k _ 18803 17, OMA.k _ 18839 2, OMA.k _ 18839 5, OMA.k _ 18797 29, OMA.k _ 18839 11,
    OMA.k _ 18793 37, OMA.k _ 18869 2, OMA.k _ 18869 5, OMA.k _ 18859 13, OMA.k _ 18869 11,
    OMA.k _ 18859 19, OMA.k _ 18899 2, OMA.k _ 18899 5, OMA.k _ 18911 2, OMA.k _ 18917 2,
    OMA.k _ 18917 5, OMA.k _ 18919 7, OMA.k _ 18917 11, OMA.k _ 18919 13, OMA.k _ 18947 2,
    OMA.k _ 18947 5, OMA.k _ 18959 2, OMA.k _ 18959 5, OMA.k _ 18917 29, OMA.k _ 18959 11,
    OMA.k _ 18973 7, OMA.k _ 18979 7, OMA.k _ 18973 13, OMA.k _ 19001 2, OMA.k _ 19001 5,
    OMA.k _ 19013 2, OMA.k _ 19013 5, OMA.k _ 18947 41, OMA.k _ 19031 2, OMA.k _ 19037 2,
    OMA.k _ 19037 5, OMA.k _ 19031 11, OMA.k _ 19037 11, OMA.k _ 19051 7, OMA.k _ 19037 17,
    OMA.k _ 19073 2, OMA.k _ 19079 2, OMA.k _ 19079 5, OMA.k _ 19081 7, OMA.k _ 19087 7,
    OMA.k _ 19081 13, OMA.k _ 19087 13, OMA.k _ 19081 19, OMA.k _ 19121 2, OMA.k _ 19121 5,
    OMA.k _ 19079 29, OMA.k _ 19139 2, OMA.k _ 19139 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C19152 : ∀ N : ℕ, 19152 ≤ N → N ≤ 19651 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 19141 7, OMA.k _ 19157 2, OMA.k _ 19163 2, OMA.k _ 19163 5, OMA.k _ 19157 11,
    OMA.k _ 19181 2, OMA.k _ 19181 5, OMA.k _ 19183 7, OMA.k _ 19181 11, OMA.k _ 19183 13,
    OMA.k _ 19211 2, OMA.k _ 19211 5, OMA.k _ 19213 7, OMA.k _ 19219 7, OMA.k _ 19213 13,
    OMA.k _ 19231 7, OMA.k _ 19237 7, OMA.k _ 19231 13, OMA.k _ 19259 2, OMA.k _ 19259 5,
    OMA.k _ 19249 13, OMA.k _ 19267 7, OMA.k _ 19273 7, OMA.k _ 19289 2, OMA.k _ 19289 5,
    OMA.k _ 19301 2, OMA.k _ 19301 5, OMA.k _ 19259 29, OMA.k _ 19319 2, OMA.k _ 19319 5,
    OMA.k _ 19309 13, OMA.k _ 19319 11, OMA.k _ 19333 7, OMA.k _ 19319 17, OMA.k _ 19333 13,
    OMA.k _ 19319 23, OMA.k _ 19333 19, OMA.k _ 19373 2, OMA.k _ 19379 2, OMA.k _ 19379 5,
    OMA.k _ 19391 2, OMA.k _ 19391 5, OMA.k _ 19403 2, OMA.k _ 19403 5, OMA.k _ 19381 19,
    OMA.k _ 19421 2, OMA.k _ 19427 2, OMA.k _ 19433 2, OMA.k _ 19433 5, OMA.k _ 19427 11,
    OMA.k _ 19441 7, OMA.k _ 19457 2, OMA.k _ 19463 2, OMA.k _ 19469 2, OMA.k _ 19469 5,
    OMA.k _ 19471 7, OMA.k _ 19477 7, OMA.k _ 19483 7, OMA.k _ 19489 7, OMA.k _ 19483 13,
    OMA.k _ 19501 7, OMA.k _ 19507 7, OMA.k _ 19501 13, OMA.k _ 19507 13, OMA.k _ 19501 19,
    OMA.k _ 19541 2, OMA.k _ 19541 5, OMA.k _ 19553 2, OMA.k _ 19559 2, OMA.k _ 19559 5,
    OMA.k _ 19571 2, OMA.k _ 19577 2, OMA.k _ 19583 2, OMA.k _ 19583 5, OMA.k _ 19577 11,
    OMA.k _ 19583 11, OMA.k _ 19597 7, OMA.k _ 19603 7, OMA.k _ 19609 7, OMA.k _ 19603 13,
    OMA.k _ 19609 13, OMA.k _ 19603 19, OMA.k _ 19609 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C19652 : ∀ N : ℕ, 19652 ≤ N → N ≤ 20000 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> first | (absurd x0; decide; done) | (absurd x1; decide; done) | skip
  exacts [OMA.k _ 19571 41, OMA.k _ 19597 31, OMA.k _ 19661 2, OMA.k _ 19661 5, OMA.k _ 19603 37,
    OMA.k _ 19661 11, OMA.k _ 19603 43, OMA.k _ 19681 7, OMA.k _ 19697 2, OMA.k _ 19697 5,
    OMA.k _ 19709 2, OMA.k _ 19709 5, OMA.k _ 19699 13, OMA.k _ 19727 2, OMA.k _ 19727 5,
    OMA.k _ 19739 2, OMA.k _ 19739 5, OMA.k _ 19751 2, OMA.k _ 19751 5, OMA.k _ 19763 2,
    OMA.k _ 19763 5, OMA.k _ 19753 13, OMA.k _ 19763 11, OMA.k _ 19777 7, OMA.k _ 19793 2,
    OMA.k _ 19793 5, OMA.k _ 19763 23, OMA.k _ 19801 7, OMA.k _ 19763 29, OMA.k _ 19813 7,
    OMA.k _ 19819 7, OMA.k _ 19813 13, OMA.k _ 19841 2, OMA.k _ 19841 5, OMA.k _ 19853 2,
    OMA.k _ 19853 5, OMA.k _ 19843 13, OMA.k _ 19861 7, OMA.k _ 19867 7, OMA.k _ 19861 13,
    OMA.k _ 19889 2, OMA.k _ 19889 5, OMA.k _ 19891 7, OMA.k _ 19889 11, OMA.k _ 19913 2,
    OMA.k _ 19919 2, OMA.k _ 19919 5, OMA.k _ 19913 11, OMA.k _ 19937 2, OMA.k _ 19937 5,
    OMA.k _ 19949 2, OMA.k _ 19949 5, OMA.k _ 19961 2, OMA.k _ 19961 5, OMA.k _ 19973 2,
    OMA.k _ 19979 2, OMA.k _ 19979 5, OMA.k _ 19991 2]

end OMA.Sol_oeis_a185091_R2_H2_R1_H2_R1_H1

open OMA.Sol_oeis_a185091_R2_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a185091_R2_H2_R1_H2_R1.H1 := by
  intro N h1 h2 x0 x1
  by_cases c10152 : N ≤ 10651
  · exact C10152 N (by omega) c10152 x0 x1
  by_cases c10652 : N ≤ 11151
  · exact C10652 N (by omega) c10652 x0 x1
  by_cases c11152 : N ≤ 11651
  · exact C11152 N (by omega) c11152 x0 x1
  by_cases c11652 : N ≤ 12151
  · exact C11652 N (by omega) c11652 x0 x1
  by_cases c12152 : N ≤ 12651
  · exact C12152 N (by omega) c12152 x0 x1
  by_cases c12652 : N ≤ 13151
  · exact C12652 N (by omega) c12652 x0 x1
  by_cases c13152 : N ≤ 13651
  · exact C13152 N (by omega) c13152 x0 x1
  by_cases c13652 : N ≤ 14151
  · exact C13652 N (by omega) c13652 x0 x1
  by_cases c14152 : N ≤ 14651
  · exact C14152 N (by omega) c14152 x0 x1
  by_cases c14652 : N ≤ 15151
  · exact C14652 N (by omega) c14652 x0 x1
  by_cases c15152 : N ≤ 15651
  · exact C15152 N (by omega) c15152 x0 x1
  by_cases c15652 : N ≤ 16151
  · exact C15652 N (by omega) c15652 x0 x1
  by_cases c16152 : N ≤ 16651
  · exact C16152 N (by omega) c16152 x0 x1
  by_cases c16652 : N ≤ 17151
  · exact C16652 N (by omega) c16652 x0 x1
  by_cases c17152 : N ≤ 17651
  · exact C17152 N (by omega) c17152 x0 x1
  by_cases c17652 : N ≤ 18151
  · exact C17652 N (by omega) c17652 x0 x1
  by_cases c18152 : N ≤ 18651
  · exact C18152 N (by omega) c18152 x0 x1
  by_cases c18652 : N ≤ 19151
  · exact C18652 N (by omega) c18652 x0 x1
  by_cases c19152 : N ≤ 19651
  · exact C19152 N (by omega) c19152 x0 x1
  exact C19652 N (by omega) h2 x0 x1
