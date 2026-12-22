import OMAReductions.R_oeis_a064915_R1_H1_R1_H2_R1
import Mathlib

open  OMA.R_oeis_a064915_R1_H1_R1_H2_R1 in
theorem OMA.k (n p q : ℕ) (h : p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by refine ⟨by norm_num, by norm_num, by norm_num⟩) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := ⟨p, q, h⟩


theorem OMA.solution : OMA.R_oeis_a064915_R1_H1_R1_H2_R1.H1 := by
  intro n h1 h2 ho
  interval_cases n <;> first | (absurd ho; norm_num; done) | skip
  exacts [OMA.k _ 1553 2, OMA.k _ 1543 5, OMA.k _ 1553 3, OMA.k _ 1559 2, OMA.k _ 1549 5,
    OMA.k _ 1559 3, OMA.k _ 1553 5, OMA.k _ 1567 2, OMA.k _ 1549 7, OMA.k _ 1571 2, OMA.k _ 1553 7,
    OMA.k _ 1571 3, OMA.k _ 1493 23, OMA.k _ 1579 2, OMA.k _ 1321 67, OMA.k _ 1583 2,
    OMA.k _ 1549 11, OMA.k _ 1583 3, OMA.k _ 1553 11, OMA.k _ 1579 5, OMA.k _ 1549 13,
    OMA.k _ 1583 5, OMA.k _ 1597 2, OMA.k _ 1579 7, OMA.k _ 1601 2, OMA.k _ 1583 7, OMA.k _ 1601 3,
    OMA.k _ 1607 2, OMA.k _ 1609 2, OMA.k _ 1607 3, OMA.k _ 1613 2, OMA.k _ 1579 11,
    OMA.k _ 1613 3, OMA.k _ 1619 2, OMA.k _ 1621 2, OMA.k _ 1619 3, OMA.k _ 1621 3, OMA.k _ 1627 2,
    OMA.k _ 1609 7, OMA.k _ 1627 3, OMA.k _ 1621 5, OMA.k _ 1567 19, OMA.k _ 1637 2,
    OMA.k _ 1627 5, OMA.k _ 1637 3, OMA.k _ 1607 11, OMA.k _ 1609 11, OMA.k _ 1627 7,
    OMA.k _ 1637 5, OMA.k _ 1607 13, OMA.k _ 1609 13, OMA.k _ 1619 11, OMA.k _ 1657 2,
    OMA.k _ 1543 31, OMA.k _ 1657 3, OMA.k _ 1663 2, OMA.k _ 1621 13, OMA.k _ 1667 2,
    OMA.k _ 1669 2, OMA.k _ 1667 3, OMA.k _ 1669 3, OMA.k _ 1663 5, OMA.k _ 1657 7, OMA.k _ 1667 5,
    OMA.k _ 1669 5, OMA.k _ 1663 7, OMA.k _ 1601 23, OMA.k _ 1667 7, OMA.k _ 1669 7,
    OMA.k _ 1607 23, OMA.k _ 1693 2, OMA.k _ 1627 19, OMA.k _ 1697 2, OMA.k _ 1699 2,
    OMA.k _ 1697 3, OMA.k _ 1699 3, OMA.k _ 1693 5, OMA.k _ 1663 13, OMA.k _ 1709 2,
    OMA.k _ 1699 5, OMA.k _ 1709 3, OMA.k _ 1607 29, OMA.k _ 1697 7, OMA.k _ 1699 7,
    OMA.k _ 1721 2, OMA.k _ 1723 2, OMA.k _ 1721 3, OMA.k _ 1723 3, OMA.k _ 1709 7,
    OMA.k _ 1663 19, OMA.k _ 1733 2, OMA.k _ 1723 5, OMA.k _ 1733 3, OMA.k _ 1583 41,
    OMA.k _ 1741 2, OMA.k _ 1723 7, OMA.k _ 1741 3, OMA.k _ 1747 2, OMA.k _ 1609 37,
    OMA.k _ 1747 3, OMA.k _ 1753 2, OMA.k _ 1471 73, OMA.k _ 1753 3, OMA.k _ 1759 2,
    OMA.k _ 1741 7, OMA.k _ 1759 3, OMA.k _ 1753 5, OMA.k _ 1747 7, OMA.k _ 1733 11,
    OMA.k _ 1759 5, OMA.k _ 1753 7, OMA.k _ 1667 29, OMA.k _ 1777 2, OMA.k _ 1759 7,
    OMA.k _ 1777 3, OMA.k _ 1783 2, OMA.k _ 1741 13, OMA.k _ 1787 2, OMA.k _ 1789 2,
    OMA.k _ 1787 3]
