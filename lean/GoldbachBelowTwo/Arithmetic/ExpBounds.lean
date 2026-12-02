import Mathlib

/-!
# `e^{42.83} < 4·10^18` (paper §4: the verified Goldbach range covers `log N < 42.83`)
-/

namespace GoldbachBelowTwo

theorem exp_4283_lt : Real.exp (4283 / 100) < 4 * 10 ^ 18 := by
  have hsplit : Real.exp (4283 / 100) = Real.exp 1 ^ 42 * Real.exp (83 / 100) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have he : Real.exp 1 ^ 42 < (2.7182818286 : ℝ) ^ 42 :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  have h83 := Real.exp_bound' (x := (83 / 100 : ℝ)) (by norm_num) (by norm_num) (n := 12) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h83
  norm_num at h83
  rw [hsplit]
  calc Real.exp 1 ^ 42 * Real.exp (83 / 100)
      ≤ (2.7182818286 : ℝ) ^ 42 * Real.exp (83 / 100) :=
        mul_le_mul_of_nonneg_right he.le (Real.exp_pos _).le
    _ < 4 * 10 ^ 18 := by
        have hp : (0 : ℝ) < (2.7182818286 : ℝ) ^ 42 := by positivity
        nlinarith

/-- If `N ≥ 1` and `log N < 42.83` then `N ≤ 4·10^18`. -/
theorem le_of_log_lt {N : ℕ} (hN : 1 ≤ N) (h : Real.log N < 4283 / 100) : N ≤ 4 * 10 ^ 18 := by
  have h1 : (N : ℝ) < 4 * 10 ^ 18 := (Real.lt_exp_of_log_lt h).trans exp_4283_lt
  have h2 : N < 4 * 10 ^ 18 := by exact_mod_cast h1
  omega

end GoldbachBelowTwo
