import OMAReductions.R_oeis_a220455_R1_H2_R1_H2_R1
import Mathlib

open  OMA.R_oeis_a220455_R1_H2_R1_H2_R1 in
theorem OMA.k (n x y : ℕ) (h : 0 < x ∧ 0 < y ∧ x + y = n ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧ (2 * x * y + 1).Prime := by refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧ (2 * x * y + 1).Prime := ⟨x, y, h⟩

theorem OMA.solution : OMA.R_oeis_a220455_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2
  interval_cases n
  exacts [OMA.k _ 3 1655, OMA.k _ 13 1646, OMA.k _ 7 1653, OMA.k _ 3 1658, OMA.k _ 15 1647,
    OMA.k _ 13 1650, OMA.k _ 3 1661, OMA.k _ 3 1662, OMA.k _ 7 1659, OMA.k _ 65 1602,
    OMA.k _ 5 1663, OMA.k _ 7 1662, OMA.k _ 5 1665, OMA.k _ 3 1668, OMA.k _ 7 1665,
    OMA.k _ 15 1658, OMA.k _ 5 1669, OMA.k _ 15 1660, OMA.k _ 3 1673, OMA.k _ 27 1650,
    OMA.k _ 13 1665, OMA.k _ 5 1674, OMA.k _ 35 1645, OMA.k _ 3 1678, OMA.k _ 27 1655,
    OMA.k _ 35 1648, OMA.k _ 33 1651, OMA.k _ 3 1682, OMA.k _ 3 1683, OMA.k _ 105 1582,
    OMA.k _ 3 1685, OMA.k _ 7 1682, OMA.k _ 7 1683, OMA.k _ 215 1476, OMA.k _ 5 1687,
    OMA.k _ 3 1690, OMA.k _ 27 1667, OMA.k _ 5 1690, OMA.k _ 3 1693, OMA.k _ 5 1692,
    OMA.k _ 5 1693, OMA.k _ 3 1696, OMA.k _ 15 1685, OMA.k _ 13 1688, OMA.k _ 117 1585,
    OMA.k _ 5 1698, OMA.k _ 15 1689, OMA.k _ 7 1698, OMA.k _ 5 1701, OMA.k _ 5 1702,
    OMA.k _ 13 1695, OMA.k _ 5 1704, OMA.k _ 3 1707, OMA.k _ 7 1704, OMA.k _ 77 1635,
    OMA.k _ 13 1700, OMA.k _ 3 1711, OMA.k _ 3 1712, OMA.k _ 13 1703, OMA.k _ 15 1702,
    OMA.k _ 33 1685, OMA.k _ 13 1706, OMA.k _ 3 1717, OMA.k _ 33 1688, OMA.k _ 167 1555,
    OMA.k _ 3 1720, OMA.k _ 5 1719, OMA.k _ 3 1722, OMA.k _ 37 1689, OMA.k _ 15 1712,
    OMA.k _ 5 1723, OMA.k _ 3 1726, OMA.k _ 65 1665, OMA.k _ 3 1728, OMA.k _ 7 1725,
    OMA.k _ 35 1698, OMA.k _ 5 1729, OMA.k _ 13 1722, OMA.k _ 3 1733, OMA.k _ 5 1732,
    OMA.k _ 13 1725, OMA.k _ 5 1734, OMA.k _ 5 1735, OMA.k _ 3 1738, OMA.k _ 75 1667,
    OMA.k _ 55 1688, OMA.k _ 13 1731, OMA.k _ 3 1742, OMA.k _ 3 1743, OMA.k _ 37 1710,
    OMA.k _ 5 1743, OMA.k _ 3 1746, OMA.k _ 15 1735, OMA.k _ 15 1736, OMA.k _ 5 1747,
    OMA.k _ 3 1750, OMA.k _ 5 1749, OMA.k _ 3 1752, OMA.k _ 13 1743, OMA.k _ 77 1680,
    OMA.k _ 3 1755, OMA.k _ 15 1744, OMA.k _ 5 1755, OMA.k _ 27 1734, OMA.k _ 7 1755,
    OMA.k _ 5 1758, OMA.k _ 3 1761, OMA.k _ 13 1752, OMA.k _ 35 1731, OMA.k _ 15 1752,
    OMA.k _ 13 1755, OMA.k _ 3 1766, OMA.k _ 7 1763, OMA.k _ 7 1764, OMA.k _ 15 1757,
    OMA.k _ 5 1768, OMA.k _ 3 1771, OMA.k _ 33 1742, OMA.k _ 3 1773, OMA.k _ 7 1770,
    OMA.k _ 3 1775, OMA.k _ 3 1776, OMA.k _ 3 1777, OMA.k _ 5 1776, OMA.k _ 7 1775,
    OMA.k _ 13 1770, OMA.k _ 3 1781, OMA.k _ 13 1772, OMA.k _ 7 1779, OMA.k _ 15 1772,
    OMA.k _ 3 1785, OMA.k _ 103 1686, OMA.k _ 3 1787, OMA.k _ 3 1788, OMA.k _ 27 1765,
    OMA.k _ 5 1788, OMA.k _ 5 1789, OMA.k _ 3 1792, OMA.k _ 5 1791, OMA.k _ 5 1792, OMA.k _ 3 1795,
    OMA.k _ 147 1652, OMA.k _ 15 1785, OMA.k _ 3 1798, OMA.k _ 5 1797, OMA.k _ 5 1798,
    OMA.k _ 13 1791, OMA.k _ 23 1782, OMA.k _ 13 1793, OMA.k _ 37 1770, OMA.k _ 3 1805,
    OMA.k _ 3 1806, OMA.k _ 7 1803, OMA.k _ 5 1806, OMA.k _ 65 1747, OMA.k _ 3 1810,
    OMA.k _ 3 1811, OMA.k _ 13 1802, OMA.k _ 33 1783, OMA.k _ 5 1812, OMA.k _ 3 1815,
    OMA.k _ 13 1806, OMA.k _ 3 1817, OMA.k _ 3 1818, OMA.k _ 7 1815, OMA.k _ 5 1818,
    OMA.k _ 5 1819, OMA.k _ 7 1818, OMA.k _ 3 1823, OMA.k _ 15 1812, OMA.k _ 33 1795,
    OMA.k _ 3 1826, OMA.k _ 5 1825, OMA.k _ 7 1824, OMA.k _ 35 1797, OMA.k _ 15 1818,
    OMA.k _ 3 1831, OMA.k _ 3 1832, OMA.k _ 5 1831, OMA.k _ 7 1830, OMA.k _ 33 1805,
    OMA.k _ 5 1834, OMA.k _ 15 1825, OMA.k _ 35 1806, OMA.k _ 5 1837, OMA.k _ 13 1830,
    OMA.k _ 3 1841, OMA.k _ 5 1840, OMA.k _ 3 1843, OMA.k _ 65 1782, OMA.k _ 3 1845,
    OMA.k _ 13 1836, OMA.k _ 3 1847, OMA.k _ 5 1846, OMA.k _ 117 1735, OMA.k _ 5 1848,
    OMA.k _ 15 1839, OMA.k _ 3 1852, OMA.k _ 3 1853, OMA.k _ 5 1852, OMA.k _ 3 1855,
    OMA.k _ 5 1854, OMA.k _ 7 1853, OMA.k _ 3 1858, OMA.k _ 15 1847, OMA.k _ 3 1860,
    OMA.k _ 7 1857, OMA.k _ 3 1862, OMA.k _ 13 1853, OMA.k _ 7 1860, OMA.k _ 23 1845,
    OMA.k _ 3 1866, OMA.k _ 7 1863, OMA.k _ 5 1866, OMA.k _ 5 1867, OMA.k _ 33 1840,
    OMA.k _ 5 1869, OMA.k _ 5 1870, OMA.k _ 3 1873, OMA.k _ 27 1850, OMA.k _ 3 1875,
    OMA.k _ 3 1876, OMA.k _ 65 1815, OMA.k _ 7 1874, OMA.k _ 7 1875, OMA.k _ 15 1868,
    OMA.k _ 3 1881, OMA.k _ 7 1878, OMA.k _ 3 1883, OMA.k _ 7 1880, OMA.k _ 3 1885, OMA.k _ 3 1886,
    OMA.k _ 43 1847, OMA.k _ 3 1888, OMA.k _ 15 1877, OMA.k _ 33 1860, OMA.k _ 13 1881,
    OMA.k _ 3 1892, OMA.k _ 5 1891, OMA.k _ 27 1870, OMA.k _ 33 1865, OMA.k _ 7 1892,
    OMA.k _ 3 1897]
