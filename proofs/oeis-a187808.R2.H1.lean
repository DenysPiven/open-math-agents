import OMAReductions.R_oeis_a187808_R2
import Mathlib

open OMA.S_oeis_a187808
/-! The finite range `≤ 500`, case by case with explicit witnesses (primality by `norm_num`). -/

theorem kk_ {n : ℕ} (k : ℕ) (h : 0 < k ∧ k < n ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧
    Nat.Prime (n * (n - k) - 1) ∧ Nat.Prime (n * (n + k) - 1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧
    Nat.Prime (n * (n - k) - 1) ∧ Nat.Prime (n * (n + k) - 1) := ⟨k, h⟩

set_option maxHeartbeats 20000000 in
theorem OMA.solution : OMA.R_oeis_a187808_R2.H1 := by

  constructor
  · intro n hn hN
    unfold a
    interval_cases n
    · refine Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨10, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨43, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨10, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨22, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨10, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨49, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨19, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨35, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨19, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨22, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨49, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨29, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨97, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨10, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨34, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨77, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨22, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨35, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨19, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨43, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨19, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨35, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨34, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨77, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨29, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨19, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨97, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨119, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨35, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨10, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨29, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨10, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨43, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨73, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨28, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨67, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨67, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨113, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨35, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨74, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨29, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨22, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨35, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨47, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨43, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨29, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨43, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨73, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨49, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨35, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨167, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨85, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨22, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨193, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨29, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨77, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨28, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨167, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨47, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨127, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨52, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨29, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨43, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨77, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨22, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨35, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨73, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨22, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨67, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨28, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨43, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨29, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨55, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨253, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨10, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨35, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨43, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨73, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨67, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨113, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨64, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨29, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨77, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨19, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨55, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨85, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨47, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨119, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨19, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨47, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨119, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨55, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨28, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨35, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨22, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨97, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨43, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨49, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨47, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨10, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨119, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨97, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨28, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨85, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨28, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨223, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨22, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨97, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨73, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨28, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨73, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨35, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨22, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨283, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨73, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨73, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨115, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨43, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨22, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨97, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨67, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨35, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨193, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨50, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨35, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num
  · intro n hn hN hS
    interval_cases n
    · exact kk_ 4
    · exact kk_ 5
    · exact kk_ 5
    · exact absurd (by decide) hS
    · exact kk_ 4
    · exact kk_ 7
    · exact kk_ 7
    · exact kk_ 5
    · exact kk_ 4
    · exact kk_ 13
    · exact kk_ 8
    · exact kk_ 13
    · exact kk_ 7
    · exact kk_ 13
    · exact kk_ 10
    · exact kk_ 7
    · exact kk_ 5
    · exact kk_ 13
    · exact kk_ 13
    · exact kk_ 17
    · exact kk_ 8
    · exact kk_ 5
    · exact kk_ 10
    · exact kk_ 13
    · exact kk_ 13
    · exact kk_ 17
    · exact kk_ 13
    · exact kk_ 7
    · exact kk_ 4
    · exact kk_ 5
    · exact kk_ 4
    · exact kk_ 7
    · exact kk_ 10
    · exact kk_ 13
    · exact kk_ 4
    · exact kk_ 17
    · exact kk_ 5
    · exact kk_ 17
    · exact kk_ 4
    · exact kk_ 7
    · exact kk_ 38
    · exact kk_ 13
    · exact kk_ 5
    · exact kk_ 43
    · exact kk_ 10
    · exact kk_ 7
    · exact kk_ 7
    · exact kk_ 17
    · exact kk_ 13
    · exact kk_ 5
    · exact kk_ 8
    · exact kk_ 5
    · exact kk_ 7
    · exact kk_ 17
    · exact kk_ 8
    · exact kk_ 13
    · exact kk_ 5
    · exact kk_ 7
    · exact kk_ 22
    · exact kk_ 7
    · exact kk_ 22
    · exact kk_ 7
    · exact kk_ 8
    · exact kk_ 13
    · exact kk_ 17
    · exact kk_ 17
    · exact kk_ 10
    · exact kk_ 7
    · exact kk_ 17
    · exact kk_ 13
    · exact kk_ 4
    · exact kk_ 25
    · exact kk_ 5
    · exact kk_ 53
    · exact kk_ 4
    · exact kk_ 53
    · exact kk_ 13
    · exact kk_ 25
    · exact kk_ 38
    · exact kk_ 17
    · exact kk_ 13
    · exact kk_ 25
    · exact kk_ 8
    · exact kk_ 7
    · exact kk_ 17
    · exact kk_ 53
    · exact kk_ 8
    · exact kk_ 25
    · exact kk_ 17
    · exact kk_ 13
    · exact kk_ 7
    · exact kk_ 17
    · exact kk_ 35
    · exact kk_ 13
    · exact kk_ 8
    · exact kk_ 43
    · exact kk_ 7
    · exact kk_ 7
    · exact kk_ 22
    · exact kk_ 5
    · exact kk_ 13
    · exact kk_ 17
    · exact kk_ 8
    · exact kk_ 13
    · exact kk_ 22
    · exact kk_ 17
    · exact kk_ 13
    · exact kk_ 53
    · exact kk_ 4
    · exact kk_ 53
    · exact kk_ 17
    · exact kk_ 53
    · exact kk_ 8
    · exact kk_ 97
    · exact kk_ 38
    · exact kk_ 43
    · exact kk_ 7
    · exact kk_ 53
    · exact kk_ 13
    · exact kk_ 17
    · exact kk_ 8
    · exact kk_ 5
    · exact kk_ 25
    · exact kk_ 97
    · exact kk_ 8
    · exact kk_ 113
    · exact kk_ 10
    · exact kk_ 13
    · exact kk_ 52
    · exact kk_ 77
    · exact kk_ 17
    · exact kk_ 13
    · exact kk_ 8
    · exact kk_ 53
    · exact kk_ 22
    · exact kk_ 13
    · exact kk_ 53
    · exact kk_ 35
    · exact kk_ 28
    · exact kk_ 77
    · exact kk_ 8
    · exact kk_ 5
    · exact kk_ 5
    · exact kk_ 53
    · exact kk_ 25
    · exact kk_ 17
    · exact kk_ 38
    · exact kk_ 53
    · exact kk_ 7
    · exact kk_ 43
    · exact kk_ 8
    · exact kk_ 7
    · exact kk_ 20
    · exact kk_ 43
    · exact kk_ 5
    · exact kk_ 77
    · exact kk_ 13
    · exact kk_ 43
    · exact kk_ 13
    · exact kk_ 17
    · exact kk_ 4
    · exact kk_ 13
    · exact kk_ 8
    · exact kk_ 53
    · exact kk_ 8
    · exact kk_ 53
    · exact kk_ 35
    · exact kk_ 17
    · exact kk_ 38
    · exact kk_ 7
    · exact kk_ 17
    · exact kk_ 13
    · exact kk_ 8
    · exact kk_ 77
    · exact kk_ 13
    · exact kk_ 17
    · exact kk_ 5
    · exact kk_ 5
    · exact kk_ 4
    · exact kk_ 17
    · exact kk_ 4
    · exact kk_ 53
    · exact kk_ 20
    · exact kk_ 17
    · exact kk_ 5
    · exact absurd (by decide) hS
    · exact kk_ 13
    · exact kk_ 17
    · exact kk_ 7
    · exact kk_ 25
    · exact kk_ 8
    · exact kk_ 97
    · exact kk_ 8
    · exact kk_ 13
    · exact kk_ 17
    · exact kk_ 193
    · exact kk_ 25
    · exact kk_ 5
    · exact kk_ 38
    · exact kk_ 25
    · exact kk_ 38
    · exact kk_ 35
    · exact kk_ 10
    · exact kk_ 43
    · exact kk_ 10
    · exact kk_ 43
    · exact kk_ 13
    · exact kk_ 157
    · exact kk_ 17
    · exact kk_ 25
    · exact kk_ 8
    · exact kk_ 17
    · exact kk_ 25
    · exact kk_ 53
    · exact kk_ 8
    · exact kk_ 7
    · exact kk_ 8
    · exact kk_ 13
    · exact kk_ 4
    · exact kk_ 5
    · exact kk_ 38
    · exact kk_ 7
    · exact kk_ 28
    · exact kk_ 67
    · exact kk_ 5
    · exact kk_ 17
    · exact kk_ 38
    · exact kk_ 67
    · exact kk_ 4
    · exact kk_ 17
    · exact kk_ 13
    · exact kk_ 53
    · exact kk_ 22
    · exact kk_ 113
    · exact kk_ 25
    · exact kk_ 43
    · exact kk_ 35
    · exact kk_ 13
    · exact kk_ 113
    · exact kk_ 85
    · exact kk_ 22
    · exact kk_ 35
    · exact kk_ 17
    · exact kk_ 7
    · exact kk_ 25
    · exact kk_ 53
    · exact kk_ 8
    · exact kk_ 43
    · exact kk_ 43
    · exact kk_ 43
    · exact kk_ 13
    · exact kk_ 115
    · exact kk_ 52
    · exact kk_ 97
    · exact kk_ 17
    · exact kk_ 53
    · exact kk_ 35
    · exact kk_ 167
    · exact kk_ 52
    · exact kk_ 5
    · exact kk_ 38
    · exact kk_ 85
    · exact kk_ 22
    · exact kk_ 193
    · exact kk_ 22
    · exact kk_ 53
    · exact kk_ 8
    · exact kk_ 77
    · exact kk_ 8
    · exact kk_ 7
    · exact kk_ 28
    · exact kk_ 13
    · exact kk_ 7
    · exact kk_ 167
    · exact kk_ 13
    · exact kk_ 13
    · exact kk_ 17
    · exact kk_ 53
    · exact kk_ 13
    · exact kk_ 7
    · exact kk_ 4
    · exact kk_ 53
    · exact kk_ 38
    · exact kk_ 127
    · exact kk_ 4
    · exact kk_ 13
    · exact kk_ 52
    · exact kk_ 13
    · exact kk_ 7
    · exact kk_ 5
    · exact kk_ 8
    · exact kk_ 25
    · exact kk_ 53
    · exact kk_ 13
    · exact kk_ 4
    · exact kk_ 7
    · exact kk_ 17
    · exact kk_ 13
    · exact kk_ 8
    · exact kk_ 35
    · exact kk_ 13
    · exact kk_ 43
    · exact kk_ 8
    · exact kk_ 13
    · exact kk_ 20
    · exact kk_ 7
    · exact kk_ 8
    · exact kk_ 17
    · exact kk_ 13
    · exact kk_ 5
    · exact kk_ 13
    · exact kk_ 77
    · exact kk_ 7
    · exact kk_ 7
    · exact kk_ 8
    · exact kk_ 17
    · exact kk_ 25
    · exact kk_ 17
    · exact kk_ 22
    · exact kk_ 13
    · exact kk_ 7
    · exact kk_ 35
    · exact kk_ 13
    · exact absurd (by decide) hS
    · exact kk_ 20
    · exact kk_ 127
    · exact kk_ 38
    · exact kk_ 17
    · exact kk_ 22
    · exact kk_ 67
    · exact kk_ 98
    · exact kk_ 17
    · exact kk_ 28
    · exact kk_ 43
    · exact kk_ 17
    · exact kk_ 13
    · exact kk_ 17
    · exact kk_ 5
    · exact kk_ 52
    · exact kk_ 55
    · exact kk_ 32
    · exact kk_ 25
    · exact kk_ 13
    · exact kk_ 253
    · exact kk_ 5
    · exact kk_ 53
    · exact kk_ 10
    · exact kk_ 35
    · exact kk_ 13
    · exact kk_ 53
    · exact kk_ 4
    · exact kk_ 43
    · exact kk_ 32
    · exact kk_ 167
    · exact kk_ 17
    · exact kk_ 133
    · exact kk_ 20
    · exact kk_ 5
    · exact kk_ 17
    · exact kk_ 67
    · exact kk_ 17
    · exact kk_ 13
    · exact kk_ 13
    · exact kk_ 17
    · exact kk_ 20
    · exact kk_ 7
    · exact kk_ 38
    · exact kk_ 113
    · exact kk_ 8
    · exact kk_ 7
    · exact kk_ 43
    · exact kk_ 17
    · exact kk_ 38
    · exact kk_ 17
    · exact kk_ 118
    · exact kk_ 17
    · exact kk_ 17
    · exact kk_ 13
    · exact kk_ 52
    · exact kk_ 17
    · exact kk_ 17
    · exact kk_ 13
    · exact kk_ 7
    · exact kk_ 77
    · exact kk_ 20
    · exact kk_ 43
    · exact kk_ 20
    · exact kk_ 55
    · exact kk_ 38
    · exact kk_ 13
    · exact kk_ 38
    · exact kk_ 85
    · exact kk_ 52
    · exact kk_ 17
    · exact kk_ 5
    · exact kk_ 127
    · exact kk_ 25
    · exact kk_ 17
    · exact kk_ 4
    · exact kk_ 43
    · exact kk_ 67
    · exact kk_ 5
    · exact kk_ 32
    · exact kk_ 53
    · exact kk_ 20
    · exact kk_ 193
    · exact kk_ 5
    · exact kk_ 55
    · exact kk_ 13
    · exact kk_ 7
    · exact kk_ 28
    · exact kk_ 35
    · exact kk_ 22
    · exact kk_ 43
    · exact kk_ 88
    · exact kk_ 97
    · exact kk_ 13
    · exact kk_ 43
    · exact kk_ 8
    · exact kk_ 115
    · exact kk_ 113
    · exact kk_ 25
    · exact kk_ 10
    · exact kk_ 157
    · exact kk_ 7
    · exact kk_ 97
    · exact kk_ 28
    · exact kk_ 5
    · exact kk_ 32
    · exact kk_ 85
    · exact kk_ 7
    · exact kk_ 7
    · exact kk_ 28
    · exact kk_ 223
    · exact kk_ 22
    · exact kk_ 97
    · exact kk_ 5
    · exact kk_ 115
    · exact kk_ 28
    · exact kk_ 13
    · exact kk_ 38
    · exact kk_ 157
    · exact kk_ 28
    · exact kk_ 127
    · exact kk_ 4
    · exact kk_ 17
    · exact kk_ 35
    · exact kk_ 17
    · exact kk_ 4
    · exact kk_ 5
    · exact kk_ 17
    · exact kk_ 13
    · exact kk_ 22
    · exact kk_ 283
    · exact kk_ 13
    · exact kk_ 13
    · exact kk_ 25
    · exact kk_ 115
    · exact kk_ 13
    · exact kk_ 17
    · exact kk_ 17
    · exact kk_ 25
    · exact kk_ 43
    · exact kk_ 127
    · exact kk_ 4
    · exact kk_ 17
    · exact kk_ 17
    · exact kk_ 53
    · exact kk_ 4
    · exact kk_ 167
    · exact kk_ 193
    · exact kk_ 115
    · exact kk_ 17
    · exact kk_ 43
    · exact kk_ 22
    · exact kk_ 7
    · exact kk_ 17
    · exact kk_ 97
    · exact kk_ 17
    · exact kk_ 67
    · exact kk_ 38
    · exact kk_ 35
    · exact kk_ 7
    · exact kk_ 17
    · exact kk_ 28
    · exact kk_ 193
    · exact kk_ 50
    · exact kk_ 53
    · exact kk_ 4
    · exact kk_ 17
    · exact kk_ 13
    · exact kk_ 35
    · exact kk_ 25
    · exact kk_ 53
    · exact kk_ 38
