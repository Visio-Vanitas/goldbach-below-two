import GoldbachBelowTwo.Distribution.WP57.T10.Assembly

/-! Elementary bound `∏_{3 ≤ p ≤ z} (1 + 6/p) ≤ (z+1)^6` for the T10 remainder. -/

namespace GoldbachBelowTwo.Distribution.WP57.T10

open Finset

theorem prod_one_add_inv_Icc (z : ℕ) : ∏ n ∈ Icc 1 z, (1 + 1 / (n : ℝ)) = z + 1 := by
  induction z with
  | zero => simp
  | succ k ih =>
    rw [prod_Icc_succ_top (by omega), ih]
    push_cast
    field_simp

theorem prod_one_add_six_le (z : ℕ) :
    ∏ p ∈ oddPrimesLE (z : ℝ), (1 + 6 / (p : ℝ)) ≤ ((z : ℝ) + 1) ^ 6 := by
  have hsub : oddPrimesLE (z : ℝ) ⊆ Icc 1 z := by
    intro p hp
    simp only [oddPrimesLE, mem_filter, mem_range, Nat.floor_natCast] at hp
    simp only [mem_Icc]; omega
  have h1 : ∀ p ∈ oddPrimesLE (z : ℝ), (1 + 6 / (p : ℝ)) ≤ (1 + 1 / (p : ℝ)) ^ 6 := by
    intro p _
    have h := one_add_mul_le_pow (a := 1 / (p : ℝ))
      (by have : (0:ℝ) ≤ 1 / (p : ℝ) := by positivity
          linarith) 6
    calc (1 + 6 / (p : ℝ)) = 1 + (6 : ℕ) * (1 / (p : ℝ)) := by push_cast; ring
      _ ≤ _ := h
  have h0 : 0 ≤ ∏ p ∈ oddPrimesLE (z : ℝ), (1 + 1 / (p : ℝ)) :=
    prod_nonneg fun p _ => by positivity
  have hle : ∏ p ∈ oddPrimesLE (z : ℝ), (1 + 1 / (p : ℝ)) ≤
      ∏ n ∈ Icc 1 z, (1 + 1 / (n : ℝ)) := by
    rw [← prod_sdiff hsub]
    have : 1 ≤ ∏ n ∈ Icc 1 z \ oddPrimesLE (z : ℝ), (1 + 1 / (n : ℝ)) :=
      prod_induction _ (fun x => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
        le_rfl (fun n _ => by
          have : (0:ℝ) ≤ 1 / (n : ℝ) := by positivity
          linarith)
    nlinarith
  calc ∏ p ∈ oddPrimesLE (z : ℝ), (1 + 6 / (p : ℝ))
      ≤ ∏ p ∈ oddPrimesLE (z : ℝ), (1 + 1 / (p : ℝ)) ^ 6 :=
        by gcongr with p hp; exact h1 p hp
    _ = (∏ p ∈ oddPrimesLE (z : ℝ), (1 + 1 / (p : ℝ))) ^ 6 := prod_pow _ _ _
    _ ≤ (∏ n ∈ Icc 1 z, (1 + 1 / (n : ℝ))) ^ 6 := pow_le_pow_left₀ h0 hle 6
    _ = ((z : ℝ) + 1) ^ 6 := by rw [prod_one_add_inv_Icc]

/-- `t ≤ E j t`. -/
theorem le_E (j t : ℕ) : t ≤ E j t := by
  induction j with
  | zero => rfl
  | succ k ih => exact ih.trans (Nat.lt_pow_self (by norm_num)).le

/-- `log N ≥ 10^t` for `N ≥ E 7 t`. -/
theorem log_ge_of_E (t N : ℕ) (hN : E 7 t ≤ N) : (10 : ℝ) ^ t ≤ Real.log N := by
  have h6 : 10 ^ t ≤ E 6 t := Nat.pow_le_pow_right (by norm_num) (le_E 5 t)
  have h7 : 10 ^ (10 ^ t) ≤ N := (Nat.pow_le_pow_right (by norm_num) h6).trans hN
  have hpos : (0 : ℝ) < (10 : ℝ) ^ (10 ^ t : ℕ) := by positivity
  have h7' : (10 : ℝ) ^ (10 ^ t : ℕ) ≤ (N : ℝ) := by exact_mod_cast h7
  have := Real.log_le_log hpos h7'
  rw [Real.log_pow] at this
  have hl : (1 : ℝ) ≤ Real.log 10 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact (Real.exp_one_lt_d9.trans (by norm_num)).le
  push_cast at this
  nlinarith [show (0:ℝ) ≤ 10 ^ t by positivity]

end GoldbachBelowTwo.Distribution.WP57.T10
