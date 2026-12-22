import OMAReductions.R_oeis_a228430_R1

namespace OMA.A228430Finite

private def Represents (p n : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ p + y * (y + 1) / 2).Prime

private theorem kk_ {p n : ℕ} (x y : ℕ) (h : 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ p + y * (y + 1) / 2).Prime := by
    refine ⟨by decide, by decide, rfl, by norm_num⟩) : Represents p n := ⟨x, y, h⟩
/- Each block lists explicit witnesses. Lean verifies the arithmetic and primality.
   The exceptional values are omitted via the hypothesis on each block. -/
private theorem quartic_1_20 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 20)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  exacts [(hex (by decide)).elim, kk_ 1 1, kk_ 2 1, kk_ 1 3, kk_ 1 4, (hex (by decide)).elim, 
    kk_ 2 5, kk_ 1 7, kk_ 1 8, kk_ 3 7, kk_ 2 9, kk_ 1 11, kk_ 1 12, kk_ 4 10, kk_ 2 13, 
    kk_ 5 11, kk_ 1 16, kk_ 7 11, kk_ 14 5, kk_ 1 19]

private theorem quartic_21_40 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 40)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  exacts [kk_ 1 20, kk_ 3 19, kk_ 10 13, kk_ 2 22, kk_ 4 21, kk_ 4 22, kk_ 22 5, kk_ 2 26, 
    kk_ 8 21, kk_ 4 26, kk_ 3 28, kk_ 10 22, kk_ 4 29, kk_ 3 31, kk_ 2 33, kk_ 1 35, kk_ 5 32, 
    kk_ 7 31, kk_ 2 37, kk_ 2 38]

private theorem quartic_41_60 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 60)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  exacts [kk_ 1 40, kk_ 4 38, kk_ 2 41, kk_ 2 42, kk_ 1 44, kk_ 7 39, kk_ 2 45, kk_ 2 46, 
    kk_ 4 45, kk_ 7 43, kk_ 7 44, kk_ 2 50, kk_ 4 49, kk_ 4 50, kk_ 2 53, kk_ 5 51, kk_ 1 56, 
    kk_ 3 55, kk_ 2 57, kk_ 17 43]

private theorem quartic_61_80 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 80)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  exacts [kk_ 1 60, kk_ 8 54, kk_ 2 61, kk_ 1 63, kk_ 1 64, kk_ 8 58, kk_ 2 65, kk_ 14 54, 
    kk_ 1 68, kk_ 4 66, kk_ 7 64, kk_ 1 71, kk_ 4 69, kk_ 4 70, kk_ 47 28, kk_ 2 74, kk_ 1 76, 
    kk_ 7 71, kk_ 2 77, kk_ 13 67]

private theorem quartic_81_100 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 100)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  exacts [kk_ 4 77, kk_ 8 74, kk_ 26 57, kk_ 22 62, kk_ 1 84, kk_ 4 82, kk_ 2 85, kk_ 5 83, 
    kk_ 4 85, kk_ 8 82, kk_ 2 89, kk_ 2 90, kk_ 4 89, kk_ 7 87, kk_ 7 88, kk_ 2 94, kk_ 1 96, 
    kk_ 4 94, kk_ 7 92, kk_ 1 99]

private theorem quartic_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  exacts [kk_ 4 97, kk_ 4 98, kk_ 2 101, kk_ 38 66, kk_ 4 101, kk_ 3 103, kk_ 2 105, kk_ 1 107, 
    kk_ 4 105, kk_ 4 106, kk_ 2 109, kk_ 2 110, kk_ 1 112, kk_ 4 110, kk_ 7 108, kk_ 2 114, 
    kk_ 8 109, kk_ 12 106, kk_ 74 45, kk_ 14 106]

private theorem quartic_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  exacts [kk_ 4 117, kk_ 8 114, kk_ 7 116, kk_ 6 118, kk_ 29 96, kk_ 4 122, kk_ 6 121, kk_ 2 126, 
    kk_ 17 112, kk_ 3 127, kk_ 7 124, kk_ 1 131, kk_ 4 129, kk_ 7 127, kk_ 7 128, kk_ 1 135, 
    kk_ 5 132, kk_ 7 131, kk_ 3 136, kk_ 26 114]

private theorem quartic_141_160 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 160)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  exacts [kk_ 1 140, kk_ 3 139, kk_ 7 136, kk_ 2 142, kk_ 4 141, kk_ 8 138, kk_ 2 145, 
    kk_ 22 126, kk_ 1 148, kk_ 4 146, kk_ 7 144, kk_ 5 147, kk_ 13 140, kk_ 8 146, kk_ 22 133, 
    kk_ 5 151, kk_ 4 153, kk_ 7 151, kk_ 7 152, kk_ 2 158]

private theorem quartic_161_180 (n : ℕ) (hlo : 161 ≤ n) (hhi : n ≤ 180)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  exacts [kk_ 4 157, kk_ 19 143, kk_ 15 148, kk_ 2 162, kk_ 4 161, kk_ 7 159, kk_ 2 165, 
    kk_ 2 166, kk_ 1 168, kk_ 7 163, kk_ 10 161, kk_ 2 170, kk_ 4 169, kk_ 8 166, kk_ 6 169, 
    kk_ 2 174, kk_ 4 173, kk_ 7 171, kk_ 11 168, kk_ 1 179]

private theorem quartic_181_200 (n : ℕ) (hlo : 181 ≤ n) (hhi : n ≤ 200)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  exacts [kk_ 16 165, kk_ 4 178, kk_ 2 181, kk_ 9 175, kk_ 1 184, kk_ 16 170, kk_ 7 180, 
    kk_ 1 187, kk_ 37 152, kk_ 3 187, kk_ 2 189, kk_ 14 178, kk_ 4 189, kk_ 4 190, kk_ 19 176, 
    kk_ 6 190, kk_ 8 189, kk_ 16 182, kk_ 3 196, kk_ 2 198]

private theorem quartic_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  exacts [kk_ 4 197, kk_ 8 194, kk_ 19 184, kk_ 1 203, kk_ 8 197, kk_ 4 202, kk_ 7 200, 
    kk_ 1 207, kk_ 1 208, kk_ 4 206, kk_ 3 208, kk_ 5 207, kk_ 13 200, kk_ 3 211, kk_ 2 213, 
    kk_ 2 214, kk_ 5 212, kk_ 7 211, kk_ 2 217, kk_ 2 218]

private theorem quartic_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  exacts [kk_ 4 217, kk_ 7 215, kk_ 3 220, kk_ 1 223, kk_ 8 217, kk_ 3 223, kk_ 7 220, kk_ 5 223, 
    kk_ 1 228, kk_ 31 199, kk_ 19 212, kk_ 6 226, kk_ 4 229, kk_ 4 230, kk_ 3 232, kk_ 26 210, 
    kk_ 5 232, kk_ 4 234, kk_ 2 237, kk_ 14 226]

private theorem quartic_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  exacts [kk_ 5 236, kk_ 4 238, kk_ 7 236, kk_ 22 222, kk_ 8 237, kk_ 7 239, kk_ 7 240, 
    kk_ 5 243, kk_ 4 245, kk_ 4 246, kk_ 10 241, kk_ 5 247, kk_ 8 245, kk_ 7 247, kk_ 11 244, 
    kk_ 5 251, kk_ 5 252, kk_ 80 178, kk_ 6 253, kk_ 2 258]

private theorem quartic_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  exacts [kk_ 4 257, kk_ 3 259, kk_ 10 253, kk_ 2 262, kk_ 1 264, kk_ 8 258, kk_ 22 245, 
    kk_ 2 266, kk_ 8 261, kk_ 7 263, kk_ 6 265, kk_ 1 271, kk_ 4 269, kk_ 8 266, kk_ 7 268, 
    kk_ 2 274, kk_ 4 273, kk_ 16 262, kk_ 19 260, kk_ 6 274]

private theorem quartic_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  exacts [kk_ 5 276, kk_ 7 275, kk_ 6 277, kk_ 17 267, kk_ 4 281, kk_ 12 274, kk_ 2 285, 
    kk_ 2 286, kk_ 4 285, kk_ 19 271, kk_ 14 277, kk_ 5 287, kk_ 8 285, kk_ 4 290, kk_ 3 292, 
    kk_ 1 295, kk_ 5 292, kk_ 7 291, kk_ 2 297, kk_ 1 299]

private theorem quartic (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 300)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  by_cases h20 : n ≤ 20
  · exact quartic_1_20 n (by omega) h20 hex
  by_cases h40 : n ≤ 40
  · exact quartic_21_40 n (by omega) h40 hex
  by_cases h60 : n ≤ 60
  · exact quartic_41_60 n (by omega) h60 hex
  by_cases h80 : n ≤ 80
  · exact quartic_61_80 n (by omega) h80 hex
  by_cases h100 : n ≤ 100
  · exact quartic_81_100 n (by omega) h100 hex
  by_cases h120 : n ≤ 120
  · exact quartic_101_120 n (by omega) h120 hex
  by_cases h140 : n ≤ 140
  · exact quartic_121_140 n (by omega) h140 hex
  by_cases h160 : n ≤ 160
  · exact quartic_141_160 n (by omega) h160 hex
  by_cases h180 : n ≤ 180
  · exact quartic_161_180 n (by omega) h180 hex
  by_cases h200 : n ≤ 200
  · exact quartic_181_200 n (by omega) h200 hex
  by_cases h220 : n ≤ 220
  · exact quartic_201_220 n (by omega) h220 hex
  by_cases h240 : n ≤ 240
  · exact quartic_221_240 n (by omega) h240 hex
  by_cases h260 : n ≤ 260
  · exact quartic_241_260 n (by omega) h260 hex
  by_cases h280 : n ≤ 280
  · exact quartic_261_280 n (by omega) h280 hex
  exact quartic_281_300 n (by omega) hhi hex

private theorem cubic_1_20 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 20)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  exacts [(hex (by decide)).elim, kk_ 1 1, (hex (by decide)).elim, kk_ 1 3, kk_ 1 4, kk_ 4 2, 
    kk_ 2 5, kk_ 1 7, kk_ 1 8, kk_ 7 3, kk_ 2 9, kk_ 1 11, kk_ 1 12, (hex (by decide)).elim, 
    kk_ 7 8, kk_ 2 14, kk_ 1 16, kk_ 7 11, kk_ 3 16, kk_ 2 18]

private theorem cubic_21_40 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 40)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  exacts [kk_ 1 20, kk_ 7 15, kk_ 2 21, kk_ 1 23, (hex (by decide)).elim, kk_ 4 22, kk_ 10 17, 
    kk_ 2 26, kk_ 4 25, kk_ 7 23, kk_ 3 28, kk_ 5 27, kk_ 4 29, kk_ 3 31, kk_ 2 33, kk_ 1 35, 
    kk_ 5 32, kk_ 4 34, kk_ 19 20, kk_ 6 34]

private theorem cubic_41_60 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 60)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  exacts [kk_ 1 40, kk_ 16 26, kk_ 6 37, kk_ 2 42, kk_ 1 44, kk_ 4 42, kk_ 7 40, kk_ 1 47, 
    kk_ 8 41, kk_ 7 43, kk_ 10 41, kk_ 2 50, kk_ 4 49, kk_ 7 47, kk_ 2 53, kk_ 5 51, kk_ 1 56, 
    kk_ 4 54, kk_ 7 52, kk_ 37 23]

private theorem cubic_61_80 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 80)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  exacts [kk_ 5 56, kk_ 8 54, kk_ 31 32, kk_ 1 63, kk_ 1 64, kk_ 4 62, kk_ 2 65, kk_ 5 63, 
    kk_ 1 68, kk_ 16 54, kk_ 2 69, kk_ 1 71, kk_ 8 65, kk_ 4 70, kk_ 7 68, kk_ 1 75, kk_ 5 72, 
    kk_ 19 59, kk_ 6 73, kk_ 2 78]

private theorem cubic_81_100 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 100)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  exacts [kk_ 4 77, kk_ 3 79, kk_ 2 81, kk_ 22 62, kk_ 1 84, kk_ 4 82, kk_ 7 80, kk_ 9 79, 
    kk_ 4 85, kk_ 16 74, kk_ 3 88, kk_ 25 67, kk_ 13 80, kk_ 4 90, kk_ 7 88, kk_ 1 95, kk_ 8 89, 
    kk_ 16 82, kk_ 7 92, kk_ 1 99]

private theorem cubic_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  exacts [kk_ 4 97, kk_ 7 95, kk_ 6 97, kk_ 2 102, kk_ 16 89, kk_ 15 91, kk_ 7 100, kk_ 1 107, 
    kk_ 9 100, kk_ 52 58, kk_ 10 101, kk_ 5 107, kk_ 5 108, kk_ 7 107, kk_ 6 109, kk_ 2 114, 
    kk_ 40 77, kk_ 4 114, kk_ 2 117, kk_ 37 83]

private theorem cubic_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  exacts [kk_ 5 116, kk_ 7 115, kk_ 7 116, kk_ 6 118, kk_ 16 109, kk_ 19 107, kk_ 7 120, 
    kk_ 2 126, kk_ 28 101, kk_ 16 114, kk_ 7 124, kk_ 1 131, kk_ 8 125, kk_ 8 126, kk_ 7 128, 
    kk_ 6 130, kk_ 28 109, kk_ 4 134, kk_ 6 133, kk_ 17 123]

private theorem cubic_141_160 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 160)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  exacts [kk_ 1 140, kk_ 12 130, kk_ 23 120, kk_ 37 107, kk_ 12 133, kk_ 8 138, kk_ 10 137, 
    kk_ 6 142, kk_ 1 148, kk_ 7 143, kk_ 14 137, kk_ 5 147, kk_ 4 149, kk_ 8 146, kk_ 7 148, 
    kk_ 10 146, kk_ 13 144, kk_ 16 142, kk_ 7 152, kk_ 2 158]

private theorem cubic_161_180 (n : ℕ) (hlo : 161 ≤ n) (hhi : n ≤ 180)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  exacts [kk_ 37 124, kk_ 7 155, kk_ 7 156, kk_ 1 163, kk_ 16 149, kk_ 7 159, kk_ 11 156, 
    kk_ 1 167, kk_ 8 161, kk_ 7 163, kk_ 7 164, kk_ 5 167, kk_ 8 165, kk_ 16 158, kk_ 26 149, 
    kk_ 5 171, kk_ 13 164, kk_ 4 174, kk_ 11 168, kk_ 1 179]

private theorem cubic_181_200 (n : ℕ) (hlo : 181 ≤ n) (hhi : n ≤ 200)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  exacts [kk_ 9 172, kk_ 8 174, kk_ 7 176, kk_ 2 182, kk_ 1 184, kk_ 7 179, kk_ 7 180, 
    kk_ 10 178, kk_ 52 137, kk_ 12 178, kk_ 10 181, kk_ 13 179, kk_ 9 184, kk_ 8 186, kk_ 31 164, 
    kk_ 9 187, kk_ 20 177, kk_ 7 191, kk_ 3 196, kk_ 2 198]

private theorem cubic_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  exacts [kk_ 13 188, kk_ 8 194, kk_ 19 184, kk_ 13 191, kk_ 16 189, kk_ 11 195, kk_ 7 200, 
    kk_ 6 202, kk_ 4 205, kk_ 16 194, kk_ 14 197, kk_ 10 202, kk_ 16 197, kk_ 7 207, kk_ 7 208, 
    kk_ 25 191, kk_ 17 200, kk_ 7 211, kk_ 7 212, kk_ 2 218]

private theorem cubic_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  exacts [kk_ 5 216, kk_ 7 215, kk_ 6 217, kk_ 1 223, kk_ 16 209, kk_ 11 215, kk_ 11 216, 
    kk_ 46 182, kk_ 13 216, kk_ 52 178, kk_ 19 212, kk_ 6 226, kk_ 4 229, kk_ 16 218, kk_ 7 228, 
    kk_ 5 231, kk_ 13 224, kk_ 8 230, kk_ 11 228, kk_ 22 218]

private theorem cubic_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  exacts [kk_ 8 233, kk_ 35 207, kk_ 7 236, kk_ 6 238, kk_ 16 229, kk_ 7 239, kk_ 11 236, 
    kk_ 13 235, kk_ 16 233, kk_ 7 243, kk_ 10 241, kk_ 10 242, kk_ 4 249, kk_ 8 246, kk_ 7 248, 
    kk_ 9 247, kk_ 5 252, kk_ 55 203, kk_ 2 257, kk_ 22 238]

private theorem cubic_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  exacts [kk_ 13 248, kk_ 11 251, kk_ 19 244, kk_ 49 215, kk_ 1 264, kk_ 8 258, kk_ 7 260, 
    kk_ 5 263, kk_ 8 261, kk_ 7 263, kk_ 7 264, kk_ 1 271, kk_ 100 173, kk_ 16 258, kk_ 7 268, 
    kk_ 13 263, kk_ 12 265, kk_ 8 270, kk_ 22 257, kk_ 22 258]

private theorem cubic_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  exacts [kk_ 5 276, kk_ 16 266, kk_ 11 272, kk_ 37 247, kk_ 1 284, kk_ 8 278, kk_ 10 277, 
    kk_ 25 263, kk_ 12 277, kk_ 7 283, kk_ 7 284, kk_ 10 282, kk_ 4 289, kk_ 19 275, kk_ 11 284, 
    kk_ 5 291, kk_ 13 284, kk_ 7 291, kk_ 14 285, kk_ 1 299]

private theorem cubic (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 300)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  by_cases h20 : n ≤ 20
  · exact cubic_1_20 n (by omega) h20 hex
  by_cases h40 : n ≤ 40
  · exact cubic_21_40 n (by omega) h40 hex
  by_cases h60 : n ≤ 60
  · exact cubic_41_60 n (by omega) h60 hex
  by_cases h80 : n ≤ 80
  · exact cubic_61_80 n (by omega) h80 hex
  by_cases h100 : n ≤ 100
  · exact cubic_81_100 n (by omega) h100 hex
  by_cases h120 : n ≤ 120
  · exact cubic_101_120 n (by omega) h120 hex
  by_cases h140 : n ≤ 140
  · exact cubic_121_140 n (by omega) h140 hex
  by_cases h160 : n ≤ 160
  · exact cubic_141_160 n (by omega) h160 hex
  by_cases h180 : n ≤ 180
  · exact cubic_161_180 n (by omega) h180 hex
  by_cases h200 : n ≤ 200
  · exact cubic_181_200 n (by omega) h200 hex
  by_cases h220 : n ≤ 220
  · exact cubic_201_220 n (by omega) h220 hex
  by_cases h240 : n ≤ 240
  · exact cubic_221_240 n (by omega) h240 hex
  by_cases h260 : n ≤ 260
  · exact cubic_241_260 n (by omega) h260 hex
  by_cases h280 : n ≤ 280
  · exact cubic_261_280 n (by omega) h280 hex
  exact cubic_281_300 n (by omega) hhi hex

set_option maxRecDepth 4096 in
private theorem notSix {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x + y = 6) :
    ¬ (x ^ 4 + y * (y + 1) / 2).Prime := by
  have h : y = 6 - x := by omega
  subst y
  have hx' : x ≤ 5 := by omega
  interval_cases x <;> decide

end OMA.A228430Finite

open OMA.A228430Finite

theorem OMA.solution : OMA.R_oeis_a228430_R1.H1 := by
  constructor
  · intro n hn hb
    constructor
    · rintro ⟨x, y, hx, hy, hs, hp⟩
      exact ⟨by omega, fun hn6 => notSix hx hy (hs.trans hn6) hp⟩
    · rintro ⟨h1, h6⟩
      exact quartic n hn hb (by simp [h1, h6])
  · exact cubic
