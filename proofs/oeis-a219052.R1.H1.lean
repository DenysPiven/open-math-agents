import OMAReductions.R_oeis_a219052_R1
import Mathlib

open OMA.S_oeis_a219052 OMA.R_oeis_a219052_R1 in
theorem OMA.k (n p q : ℕ) (h : n = p + q * c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by refine ⟨by norm_num [OMA.S_oeis_a219052.c], by norm_num, by norm_num, by norm_num, by norm_num⟩) :
    ∃ p q : ℕ, n = p + q * c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := ⟨p, q, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a219052_R1.H1 := by
  intro n h1 h2
  interval_cases n
  exacts [OMA.k _ 571 107, OMA.k _ 773 13, OMA.k _ 773 7, OMA.k _ 727 61, OMA.k _ 727 31,
    OMA.k _ 761 29, OMA.k _ 673 59, OMA.k _ 773 19, OMA.k _ 659 67, OMA.k _ 751 43, OMA.k _ 761 17,
    OMA.k _ 773 23, OMA.k _ 739 29, OMA.k _ 701 97, OMA.k _ 773 13, OMA.k _ 787 13, OMA.k _ 683 59,
    OMA.k _ 773 29, OMA.k _ 769 17, OMA.k _ 787 17, OMA.k _ 719 43, OMA.k _ 739 67,
    OMA.k _ 461 173, OMA.k _ 641 167, OMA.k _ 727 41, OMA.k _ 787 23, OMA.k _ 773 19,
    OMA.k _ 769 43, OMA.k _ 787 13, OMA.k _ 683 131, OMA.k _ 433 191, OMA.k _ 809 7,
    OMA.k _ 743 37, OMA.k _ 787 31, OMA.k _ 773 23, OMA.k _ 809 11, OMA.k _ 787 17, OMA.k _ 811 11,
    OMA.k _ 809 7, OMA.k _ 757 67, OMA.k _ 719 53, OMA.k _ 773 53, OMA.k _ 601 113,
    OMA.k _ 661 167, OMA.k _ 743 43, OMA.k _ 787 43, OMA.k _ 809 11, OMA.k _ 821 11,
    OMA.k _ 811 11, OMA.k _ 653 181, OMA.k _ 773 31, OMA.k _ 829 7, OMA.k _ 751 43,
    OMA.k _ 659 179, OMA.k _ 673 83, OMA.k _ 787 53, OMA.k _ 443 199, OMA.k _ 811 31,
    OMA.k _ 829 7, OMA.k _ 827 17, OMA.k _ 727 59, OMA.k _ 827 19, OMA.k _ 761 43, OMA.k _ 751 97,
    OMA.k _ 787 31, OMA.k _ 617 233, OMA.k _ 769 41, OMA.k _ 823 29, OMA.k _ 659 97,
    OMA.k _ 823 31, OMA.k _ 769 43, OMA.k _ 827 29, OMA.k _ 691 83, OMA.k _ 853 5, OMA.k _ 641 109,
    OMA.k _ 829 31, OMA.k _ 827 17, OMA.k _ 857 5, OMA.k _ 853 5, OMA.k _ 857 7, OMA.k _ 827 19,
    OMA.k _ 859 7, OMA.k _ 857 5, OMA.k _ 839 29, OMA.k _ 823 23, OMA.k _ 863 7, OMA.k _ 857 7,
    OMA.k _ 829 43, OMA.k _ 859 7, OMA.k _ 857 17, OMA.k _ 853 11, OMA.k _ 809 67, OMA.k _ 863 7,
    OMA.k _ 739 139, OMA.k _ 853 13, OMA.k _ 827 53, OMA.k _ 823 29, OMA.k _ 839 43,
    OMA.k _ 809 37, OMA.k _ 823 61, OMA.k _ 839 23, OMA.k _ 797 89, OMA.k _ 661 113,
    OMA.k _ 859 29, OMA.k _ 827 31, OMA.k _ 877 13, OMA.k _ 857 17, OMA.k _ 863 29, OMA.k _ 787 53,
    OMA.k _ 821 73, OMA.k _ 809 43, OMA.k _ 853 43, OMA.k _ 839 29, OMA.k _ 887 11, OMA.k _ 733 83,
    OMA.k _ 887 13, OMA.k _ 827 37, OMA.k _ 883 19, OMA.k _ 877 13, OMA.k _ 887 17, OMA.k _ 787 59,
    OMA.k _ 823 83, OMA.k _ 821 43, OMA.k _ 811 97, OMA.k _ 887 11, OMA.k _ 881 29,
    OMA.k _ 577 167, OMA.k _ 907 5, OMA.k _ 887 13, OMA.k _ 907 7, OMA.k _ 881 17, OMA.k _ 887 29,
    OMA.k _ 907 5, OMA.k _ 761 157, OMA.k _ 881 19, OMA.k _ 853 67, OMA.k _ 907 7, OMA.k _ 911 11,
    OMA.k _ 409 257, OMA.k _ 883 41, OMA.k _ 839 43, OMA.k _ 919 7, OMA.k _ 761 83, OMA.k _ 887 41,
    OMA.k _ 811 59, OMA.k _ 907 23, OMA.k _ 797 67, OMA.k _ 859 73, OMA.k _ 919 7, OMA.k _ 911 23,
    OMA.k _ 757 89, OMA.k _ 907 29, OMA.k _ 659 139, OMA.k _ 757 181, OMA.k _ 881 29,
    OMA.k _ 887 53, OMA.k _ 823 59, OMA.k _ 853 89, OMA.k _ 809 67, OMA.k _ 907 37, OMA.k _ 887 29,
    OMA.k _ 857 89, OMA.k _ 829 59, OMA.k _ 941 7, OMA.k _ 587 181, OMA.k _ 907 43, OMA.k _ 857 47,
    OMA.k _ 773 179, OMA.k _ 907 23, OMA.k _ 911 43, OMA.k _ 941 7, OMA.k _ 883 73, OMA.k _ 911 23,
    OMA.k _ 953 5, OMA.k _ 937 11, OMA.k _ 797 163, OMA.k _ 743 109, OMA.k _ 751 211,
    OMA.k _ 953 5, OMA.k _ 911 53, OMA.k _ 907 29, OMA.k _ 953 13, OMA.k _ 821 73, OMA.k _ 937 31,
    OMA.k _ 887 41, OMA.k _ 881 89, OMA.k _ 829 71, OMA.k _ 967 5, OMA.k _ 827 73, OMA.k _ 877 97,
    OMA.k _ 941 17, OMA.k _ 947 29, OMA.k _ 967 5, OMA.k _ 971 7, OMA.k _ 953 13, OMA.k _ 967 13,
    OMA.k _ 907 37, OMA.k _ 911 71, OMA.k _ 877 53, OMA.k _ 971 13, OMA.k _ 971 7, OMA.k _ 919 67,
    OMA.k _ 853 67, OMA.k _ 983 5, OMA.k _ 883 53, OMA.k _ 983 7, OMA.k _ 857 67, OMA.k _ 883 109,
    OMA.k _ 983 5, OMA.k _ 983 11, OMA.k _ 661 167, OMA.k _ 937 59, OMA.k _ 983 7, OMA.k _ 859 139,
    OMA.k _ 977 11, OMA.k _ 947 53, OMA.k _ 967 17, OMA.k _ 971 31, OMA.k _ 977 13,
    OMA.k _ 823 181, OMA.k _ 983 11, OMA.k _ 983 23, OMA.k _ 613 197, OMA.k _ 967 41,
    OMA.k _ 863 73, OMA.k _ 967 43, OMA.k _ 853 79, OMA.k _ 983 29, OMA.k _ 811 101,
    OMA.k _ 997 17, OMA.k _ 881 67, OMA.k _ 997 19, OMA.k _ 911 53, OMA.k _ 911 107,
    OMA.k _ 937 41, OMA.k _ 1013 7, OMA.k _ 887 67, OMA.k _ 823 199, OMA.k _ 937 43,
    OMA.k _ 887 137, OMA.k _ 907 59, OMA.k _ 1019 7, OMA.k _ 1013 7, OMA.k _ 991 37,
    OMA.k _ 983 23, OMA.k _ 1013 17, OMA.k _ 1009 11, OMA.k _ 1019 13, OMA.k _ 1019 7,
    OMA.k _ 1021 13, OMA.k _ 997 19, OMA.k _ 983 53, OMA.k _ 823 107, OMA.k _ 1031 7,
    OMA.k _ 641 199, OMA.k _ 1033 7, OMA.k _ 983 29, OMA.k _ 953 89, OMA.k _ 181 431,
    OMA.k _ 1013 31, OMA.k _ 1031 7, OMA.k _ 1039 7, OMA.k _ 1033 7, OMA.k _ 857 191,
    OMA.k _ 967 41, OMA.k _ 1019 31, OMA.k _ 773 139, OMA.k _ 1021 31, OMA.k _ 1039 7,
    OMA.k _ 797 257, OMA.k _ 937 59, OMA.k _ 1039 17, OMA.k _ 1019 19, OMA.k _ 991 67,
    OMA.k _ 941 59, OMA.k _ 947 113, OMA.k _ 919 71, OMA.k _ 1049 13, OMA.k _ 977 43,
    OMA.k _ 1051 13, OMA.k _ 991 37, OMA.k _ 983 83, OMA.k _ 733 167, OMA.k _ 1051 17,
    OMA.k _ 983 43, OMA.k _ 1039 31, OMA.k _ 997 37, OMA.k _ 1019 53, OMA.k _ 1039 17,
    OMA.k _ 907 167, OMA.k _ 1049 13, OMA.k _ 1069 7, OMA.k _ 1051 13, OMA.k _ 1019 59,
    OMA.k _ 877 101, OMA.k _ 1069 11, OMA.k _ 1019 31, OMA.k _ 1069 13, OMA.k _ 1069 7,
    OMA.k _ 983 101]
