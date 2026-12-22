-- Credit: @kingwarthur

import OMAReductions.R_oeis_a154258_R1

open OMA.S_oeis_a154258 OMA.R_oeis_a154258_R1 in
theorem OMA.k (n p s t : ℕ) (h : p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = n := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = n := ⟨p, s, t, h⟩


/-! Each row supplies an explicit triple (p, s, t), checked by `norm_num`. -/

set_option maxHeartbeats 2000000 in

theorem OMA.solution : OMA.R_oeis_a154258_R1.H1 := by
  intro n hn hpos
  revert hpos
  interval_cases n <;> intro hpos
  · norm_num at hpos <;> contradiction  -- n = 0
  · norm_num at hpos <;> contradiction  -- n = 1
  · norm_num at hpos <;> contradiction  -- n = 2
  · norm_num at hpos <;> contradiction  -- n = 3
  · norm_num at hpos <;> contradiction  -- n = 4
  exacts [OMA.k _ 3 2 2, OMA.k _ 3 3 2, OMA.k _ 5 2 2, OMA.k _ 3 2 3, OMA.k _ 7 2 2, OMA.k _ 5 2 3,
    OMA.k _ 7 4 2, OMA.k _ 7 2 3, OMA.k _ 11 2 2, OMA.k _ 11 3 2, OMA.k _ 13 2 2, OMA.k _ 11 2 3,
    OMA.k _ 7 2 4, OMA.k _ 13 2 3, OMA.k _ 17 2 2, OMA.k _ 17 3 2, OMA.k _ 19 2 2, OMA.k _ 17 2 3,
    OMA.k _ 13 2 4, OMA.k _ 19 2 3, OMA.k _ 23 2 2, OMA.k _ 23 3 2, OMA.k _ 17 2 4, OMA.k _ 23 2 3,
    OMA.k _ 19 2 4, OMA.k _ 19 3 4, OMA.k _ 29 2 2, OMA.k _ 29 3 2, OMA.k _ 31 2 2, OMA.k _ 29 2 3,
    OMA.k _ 31 4 2, OMA.k _ 31 2 3, OMA.k _ 11 2 5, OMA.k _ 11 3 5, OMA.k _ 37 2 2, OMA.k _ 37 3 2,
    OMA.k _ 31 2 4, OMA.k _ 37 2 3, OMA.k _ 41 2 2, OMA.k _ 41 3 2, OMA.k _ 43 2 2, OMA.k _ 41 2 3,
    OMA.k _ 37 2 4, OMA.k _ 43 2 3, OMA.k _ 47 2 2, OMA.k _ 47 3 2, OMA.k _ 41 2 4, OMA.k _ 47 2 3,
    OMA.k _ 43 2 4, OMA.k _ 43 3 4, OMA.k _ 53 2 2, OMA.k _ 53 3 2, OMA.k _ 47 2 4, OMA.k _ 53 2 3,
    OMA.k _ 47 4 4, OMA.k _ 53 4 3, OMA.k _ 59 2 2, OMA.k _ 59 3 2, OMA.k _ 61 2 2, OMA.k _ 59 2 3,
    OMA.k _ 61 4 2, OMA.k _ 61 2 3, OMA.k _ 41 2 5, OMA.k _ 3 2 6, OMA.k _ 67 2 2, OMA.k _ 5 2 6,
    OMA.k _ 61 2 4, OMA.k _ 67 2 3, OMA.k _ 71 2 2, OMA.k _ 71 3 2, OMA.k _ 73 2 2, OMA.k _ 71 2 3,
    OMA.k _ 67 2 4, OMA.k _ 73 2 3, OMA.k _ 53 2 5, OMA.k _ 53 3 5, OMA.k _ 79 2 2, OMA.k _ 17 2 6,
    OMA.k _ 73 2 4, OMA.k _ 79 2 3, OMA.k _ 83 2 2, OMA.k _ 83 3 2, OMA.k _ 61 2 5, OMA.k _ 83 2 3,
    OMA.k _ 79 2 4, OMA.k _ 79 3 4, OMA.k _ 89 2 2, OMA.k _ 89 3 2, OMA.k _ 83 2 4, OMA.k _ 89 2 3,
    OMA.k _ 83 4 4, OMA.k _ 31 2 6, OMA.k _ 71 2 5, OMA.k _ 71 3 5, OMA.k _ 97 2 2, OMA.k _ 97 3 2,
    OMA.k _ 97 4 2, OMA.k _ 97 2 3, OMA.k _ 101 2 2, OMA.k _ 101 3 2, OMA.k _ 103 2 2,
    OMA.k _ 101 2 3, OMA.k _ 97 2 4, OMA.k _ 103 2 3, OMA.k _ 107 2 2, OMA.k _ 107 3 2,
    OMA.k _ 109 2 2, OMA.k _ 107 2 3, OMA.k _ 103 2 4, OMA.k _ 109 2 3, OMA.k _ 113 2 2,
    OMA.k _ 113 3 2, OMA.k _ 107 2 4, OMA.k _ 113 2 3, OMA.k _ 109 2 4, OMA.k _ 109 3 4,
    OMA.k _ 109 4 4, OMA.k _ 113 5 3, OMA.k _ 113 2 4, OMA.k _ 59 2 6, OMA.k _ 113 4 4,
    OMA.k _ 61 2 6, OMA.k _ 101 2 5, OMA.k _ 101 3 5, OMA.k _ 127 2 2, OMA.k _ 127 3 2,
    OMA.k _ 127 4 2, OMA.k _ 127 2 3, OMA.k _ 131 2 2, OMA.k _ 131 3 2, OMA.k _ 109 2 5,
    OMA.k _ 131 2 3, OMA.k _ 127 2 4, OMA.k _ 73 2 6, OMA.k _ 137 2 2, OMA.k _ 137 3 2,
    OMA.k _ 139 2 2, OMA.k _ 137 2 3, OMA.k _ 139 4 2, OMA.k _ 139 2 3, OMA.k _ 139 5 2,
    OMA.k _ 139 4 3, OMA.k _ 137 2 4, OMA.k _ 83 2 6, OMA.k _ 139 2 4, OMA.k _ 139 3 4,
    OMA.k _ 149 2 2, OMA.k _ 149 3 2, OMA.k _ 151 2 2, OMA.k _ 149 2 3, OMA.k _ 151 4 2,
    OMA.k _ 151 2 3, OMA.k _ 131 2 5, OMA.k _ 131 3 5, OMA.k _ 157 2 2, OMA.k _ 157 3 2,
    OMA.k _ 151 2 4, OMA.k _ 157 2 3, OMA.k _ 137 2 5, OMA.k _ 137 3 5, OMA.k _ 163 2 2,
    OMA.k _ 101 2 6, OMA.k _ 157 2 4, OMA.k _ 163 2 3, OMA.k _ 167 2 2, OMA.k _ 167 3 2,
    OMA.k _ 167 4 2, OMA.k _ 167 2 3, OMA.k _ 163 2 4, OMA.k _ 109 2 6, OMA.k _ 173 2 2,
    OMA.k _ 173 3 2, OMA.k _ 167 2 4, OMA.k _ 173 2 3, OMA.k _ 167 4 4, OMA.k _ 173 4 3,
    OMA.k _ 179 2 2, OMA.k _ 179 3 2, OMA.k _ 181 2 2, OMA.k _ 179 2 3, OMA.k _ 181 4 2,
    OMA.k _ 181 2 3, OMA.k _ 17 2 7, OMA.k _ 17 3 7, OMA.k _ 179 2 4, OMA.k _ 179 3 4,
    OMA.k _ 181 2 4, OMA.k _ 127 2 6, OMA.k _ 191 2 2, OMA.k _ 191 3 2, OMA.k _ 193 2 2,
    OMA.k _ 191 2 3, OMA.k _ 193 4 2, OMA.k _ 193 2 3, OMA.k _ 197 2 2, OMA.k _ 197 3 2,
    OMA.k _ 199 2 2, OMA.k _ 197 2 3, OMA.k _ 193 2 4, OMA.k _ 199 2 3, OMA.k _ 179 2 5,
    OMA.k _ 179 3 5, OMA.k _ 197 2 4, OMA.k _ 197 3 4, OMA.k _ 199 2 4, OMA.k _ 199 3 4,
    OMA.k _ 41 2 7, OMA.k _ 41 3 7, OMA.k _ 211 2 2, OMA.k _ 149 2 6, OMA.k _ 211 4 2,
    OMA.k _ 211 2 3, OMA.k _ 191 2 5, OMA.k _ 191 3 5, OMA.k _ 193 2 5, OMA.k _ 193 3 5,
    OMA.k _ 211 2 4, OMA.k _ 157 2 6, OMA.k _ 197 2 5, OMA.k _ 197 3 5, OMA.k _ 223 2 2,
    OMA.k _ 223 3 2, OMA.k _ 223 4 2, OMA.k _ 223 2 3, OMA.k _ 227 2 2, OMA.k _ 227 3 2,
    OMA.k _ 229 2 2, OMA.k _ 227 2 3, OMA.k _ 223 2 4, OMA.k _ 229 2 3, OMA.k _ 233 2 2,
    OMA.k _ 233 3 2, OMA.k _ 227 2 4, OMA.k _ 233 2 3, OMA.k _ 229 2 4, OMA.k _ 229 3 4,
    OMA.k _ 239 2 2, OMA.k _ 239 3 2, OMA.k _ 241 2 2, OMA.k _ 239 2 3, OMA.k _ 241 4 2,
    OMA.k _ 241 2 3, OMA.k _ 241 5 2, OMA.k _ 241 4 3, OMA.k _ 239 2 4, OMA.k _ 239 3 4,
    OMA.k _ 241 2 4, OMA.k _ 241 3 4, OMA.k _ 251 2 2, OMA.k _ 251 3 2, OMA.k _ 229 2 5,
    OMA.k _ 251 2 3, OMA.k _ 229 4 5, OMA.k _ 193 2 6, OMA.k _ 257 2 2, OMA.k _ 257 3 2,
    OMA.k _ 251 2 4, OMA.k _ 257 2 3, OMA.k _ 251 4 4, OMA.k _ 199 2 6, OMA.k _ 263 2 2,
    OMA.k _ 263 3 2, OMA.k _ 257 2 4, OMA.k _ 263 2 3, OMA.k _ 257 4 4, OMA.k _ 263 4 3,
    OMA.k _ 269 2 2, OMA.k _ 269 3 2, OMA.k _ 271 2 2, OMA.k _ 269 2 3, OMA.k _ 271 4 2,
    OMA.k _ 271 2 3, OMA.k _ 251 2 5, OMA.k _ 251 3 5, OMA.k _ 277 2 2, OMA.k _ 277 3 2,
    OMA.k _ 271 2 4, OMA.k _ 277 2 3, OMA.k _ 281 2 2, OMA.k _ 281 3 2, OMA.k _ 283 2 2,
    OMA.k _ 281 2 3, OMA.k _ 277 2 4, OMA.k _ 283 2 3, OMA.k _ 263 2 5, OMA.k _ 263 3 5,
    OMA.k _ 281 2 4, OMA.k _ 227 2 6, OMA.k _ 283 2 4, OMA.k _ 229 2 6, OMA.k _ 293 2 2,
    OMA.k _ 293 3 2, OMA.k _ 271 2 5, OMA.k _ 293 2 3, OMA.k _ 271 4 5, OMA.k _ 293 4 3]

