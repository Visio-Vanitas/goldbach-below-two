import GoldbachBelowTwo.Core.Defs

/-!
# Rational enclosures of the logarithms used in the paper

* `log (500000/349999) ≤ logUpper`, from the Mercator series of `-log (1 - x)`,
  `x = 150001/500000`, with 25 terms and the geometric tail `x^26/(1-x)`
  (Mathlib `Real.abs_log_sub_add_sum_range_le`).
* `log (1/b170) < 3/8`, from `exp (3/8) ≥ 1 + 3/8 + (3/8)^2/2 = 185/128 > 1/b170`.
-/

open Real

namespace GoldbachBelowTwo

/-- `x = 1 - b170 = 150001/500000`. -/
noncomputable def xLog : ℝ := 150001 / 500000

/-- 25-term Mercator upper bound for `log (500000/349999)`. -/
noncomputable def logUpper : ℝ :=
  (∑ i ∈ Finset.range 25, xLog ^ (i + 1) / (i + 1)) + xLog ^ 26 / (1 - xLog)

theorem log_ratio_le_logUpper : Real.log (500000 / 349999) ≤ logUpper := by
  have hx0 : 0 ≤ xLog := by unfold xLog; norm_num
  have hxabs : |xLog| = xLog := abs_of_nonneg hx0
  have hx1 : |xLog| < 1 := by rw [hxabs]; unfold xLog; norm_num
  have h := Real.abs_log_sub_add_sum_range_le hx1 25
  rw [hxabs] at h
  have hlog : Real.log (500000 / 349999) = -Real.log (1 - xLog) := by
    have h1 : (1 : ℝ) - xLog = (500000 / 349999)⁻¹ := by unfold xLog; norm_num
    rw [h1, Real.log_inv, neg_neg]
  rw [hlog]
  unfold logUpper
  have := (abs_le.mp h).1
  linarith

theorem log_inv_b170_eq : Real.log (1 / b170) = Real.log (500000 / 349999) := by
  unfold b170; norm_num

theorem log_inv_b170_lt : Real.log (1 / b170) < 3 / 8 := by
  rw [log_inv_b170_eq, Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.quadratic_le_exp_of_nonneg (x := (3 / 8 : ℝ)) (by norm_num)
  have : (500000 / 349999 : ℝ) < 1 + 3 / 8 + (3 / 8) ^ 2 / 2 := by norm_num
  linarith

/-- `log (1/bShift) = log (25/18) < 0.335`, from the cubic Taylor lower bound for `exp`. -/
theorem log_inv_bShift_lt : Real.log (1 / bShift) < 335 / 1000 := by
  have h1 : (1 : ℝ) / bShift = 25 / 18 := by unfold bShift; norm_num
  rw [h1, Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (x := (335 / 1000 : ℝ)) (by norm_num) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

end GoldbachBelowTwo
