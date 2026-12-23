import OMAReductions.R_oeis_a154752_R1

/-! Agent: codex
Model: gpt-6.2-astra
-/

namespace OMA.R_oeis_a154752_R1

theorem kl_ {n : ℕ} (t : ℕ) (h : n = t * (t + 1) / 2 := by decide) :
    (∃ t : ℕ, n = t * (t + 1) / 2) ∨ ∃ p t : ℕ, p.Prime ∧ n = p + t * (t + 1) / 2 := Or.inl ⟨t, h⟩
theorem kr_ {n : ℕ} (p t : ℕ) (h : p.Prime ∧ n = p + t * (t + 1) / 2 := by decide) :
    (∃ t : ℕ, n = t * (t + 1) / 2) ∨ ∃ p t : ℕ, p.Prime ∧ n = p + t * (t + 1) / 2 := Or.inr ⟨p, t, h⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem finite_case : H1 := by
  intro n hn hn0 hne
  interval_cases n
  exacts [kl_ 1,kr_ 2 0,kl_ 2,kr_ 3 1,kr_ 5 0,kl_ 3,kr_ 7 0,kr_ 7 1,kr_ 3 3,kl_ 4,kr_ 11 0,
    kr_ 11 1,kr_ 13 0,kr_ 13 1,kl_ 5,kr_ 13 2,kr_ 17 0,kr_ 17 1,kr_ 19 0,kr_ 19 1,kl_ 6,kr_ 19 2,
    kr_ 23 0,kr_ 23 1,kr_ 19 3,kr_ 23 2,kr_ 17 4,kl_ 7,kr_ 29 0,kr_ 29 1,kr_ 31 0,kr_ 31 1,
    kr_ 23 4,kr_ 31 2,kr_ 29 3,kl_ 8,kr_ 37 0,kr_ 37 1,kr_ 29 4,kr_ 37 2,kr_ 41 0,kr_ 41 1,
    kr_ 43 0,kr_ 43 1,kl_ 9,kr_ 43 2,kr_ 47 0,kr_ 47 1,kr_ 43 3,kr_ 47 2,kr_ 41 4,kr_ 37 5,
    kr_ 53 0,kr_ 53 1,kl_ 10,kr_ 53 2,kr_ 47 4,kr_ 43 5,kr_ 59 0,kr_ 59 1,kr_ 61 0,kr_ 61 1,
    kr_ 53 4,kr_ 61 2,kr_ 59 3,kl_ 11,kr_ 67 0,kr_ 67 1,kr_ 59 4,kr_ 67 2,kr_ 71 0,kr_ 71 1,
    kr_ 73 0,kr_ 73 1,kr_ 47 7,kr_ 73 2,kr_ 71 3,kl_ 12,kr_ 79 0,kr_ 79 1,kr_ 71 4,kr_ 79 2,
    kr_ 83 0,kr_ 83 1,kr_ 79 3,kr_ 83 2,kr_ 59 7,kr_ 73 5,kr_ 89 0,kr_ 89 1,kl_ 13,kr_ 89 2,
    kr_ 83 4,kr_ 79 5,kr_ 89 3,kr_ 41 10,kr_ 97 0,kr_ 97 1,kr_ 89 4,kr_ 97 2,kr_ 101 0,kr_ 101 1,
    kr_ 103 0,kr_ 103 1,kl_ 14,kr_ 103 2,kr_ 107 0,kr_ 107 1,kr_ 109 0,kr_ 109 1,kr_ 101 4,
    kr_ 109 2,kr_ 113 0,kr_ 113 1,kr_ 109 3,kr_ 113 2,kr_ 107 4,kr_ 103 5,kr_ 113 3,kl_ 15,
    kr_ 43 12,kr_ 107 5,kr_ 113 4,kr_ 109 5,kr_ 97 7,kr_ 71 10,kr_ 127 0,kr_ 127 1,kr_ 101 7,
    kr_ 127 2,kr_ 131 0,kr_ 131 1,kr_ 127 3,kr_ 131 2,kr_ 107 7,kl_ 16,kr_ 137 0,kr_ 137 1,
    kr_ 139 0,kr_ 139 1,kr_ 131 4,kr_ 139 2,kr_ 137 3,kr_ 89 10,kr_ 139 3,kr_ 131 5,kr_ 137 4,
    kr_ 127 6,kr_ 149 0,kr_ 149 1,kr_ 151 0,kr_ 151 1,kl_ 17,kr_ 151 2,kr_ 149 3,kr_ 101 10,
    kr_ 157 0,kr_ 157 1,kr_ 149 4,kr_ 157 2,kr_ 151 4,kr_ 107 10,kr_ 163 0,kr_ 163 1,kr_ 137 7,
    kr_ 163 2,kr_ 167 0,kr_ 167 1,kr_ 163 3,kr_ 167 2,kl_ 18,kr_ 157 5,kr_ 173 0,kr_ 173 1,
    kr_ 139 8,kr_ 173 2,kr_ 167 4,kr_ 163 5,kr_ 179 0,kr_ 179 1,kr_ 181 0,kr_ 181 1,kr_ 173 4,
    kr_ 181 2,kr_ 179 3,kr_ 131 10,kr_ 181 3,kr_ 173 5,kr_ 179 4,kl_ 19,kr_ 191 0,kr_ 191 1,
    kr_ 193 0,kr_ 193 1,kr_ 167 7,kr_ 193 2,kr_ 197 0,kr_ 197 1,kr_ 199 0,kr_ 199 1,kr_ 191 4,
    kr_ 199 2,kr_ 197 3,kr_ 149 10,kr_ 199 3,kr_ 191 5,kr_ 197 4,kr_ 193 5,kr_ 199 4,kl_ 20,
    kr_ 211 0,kr_ 211 1,kr_ 23 19,kr_ 211 2,kr_ 179 8,(hne rfl).elim,kr_ 211 3,kr_ 197 6,
    kr_ 191 7,kr_ 199 6,kr_ 211 4,kr_ 167 10,kr_ 223 0,kr_ 223 1,kr_ 197 7,kr_ 223 2,kr_ 227 0,
    kr_ 227 1,kr_ 229 0,kr_ 229 1,kl_ 21,kr_ 229 2,kr_ 233 0,kr_ 233 1,kr_ 229 3,kr_ 233 2,
    kr_ 227 4,kr_ 223 5,kr_ 239 0,kr_ 239 1,kr_ 241 0,kr_ 241 1,kr_ 233 4,kr_ 241 2,kr_ 239 3,
    kr_ 191 10,kr_ 241 3,kr_ 233 5,kr_ 239 4,kr_ 229 6,kr_ 251 0,kr_ 251 1,kl_ 22,kr_ 251 2,
    kr_ 227 7,kr_ 241 5,kr_ 257 0,kr_ 257 1,kr_ 223 8,kr_ 257 2,kr_ 251 4,kr_ 241 6,kr_ 263 0,
    kr_ 263 1,kr_ 229 8,kr_ 263 2,kr_ 257 4,kr_ 223 9,kr_ 269 0,kr_ 269 1,kr_ 271 0,kr_ 271 1,
    kr_ 263 4,kr_ 271 2,kr_ 269 3,kl_ 23,kr_ 277 0,kr_ 277 1,kr_ 269 4,kr_ 277 2,kr_ 281 0,
    kr_ 281 1,kr_ 283 0,kr_ 283 1,kr_ 257 7,kr_ 283 2,kr_ 281 3,kr_ 233 10,kr_ 283 3,kr_ 269 6,
    kr_ 281 4,kr_ 277 5,kr_ 293 0,kr_ 293 1,kr_ 229 11,kr_ 293 2,kr_ 269 7,kr_ 283 5,kr_ 293 3,
    kl_ 24]

end OMA.R_oeis_a154752_R1

theorem OMA.solution : OMA.R_oeis_a154752_R1.H1 :=
  OMA.R_oeis_a154752_R1.finite_case
