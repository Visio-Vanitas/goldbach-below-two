import GoldbachBelowTwo.Arithmetic.LogBounds
import GoldbachBelowTwo.Certificates.Data

/-!
# Final comparison of Theorem 3.12

`prelog - badPrice · log (500000/349999) > 3439258/10^12` (margin ≈ 5·10^{-13}).
-/

open Real

namespace GoldbachBelowTwo

theorem comparison_logUpper : (3439258 : ℝ) / 10 ^ 12 < Cert.prelog - Cert.badPrice * logUpper := by
  unfold logUpper xLog Cert.prelog Cert.badPrice
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem comparison170 :
    (3439258 : ℝ) / 10 ^ 12 < Cert.prelog - Cert.badPrice * Real.log (500000 / 349999) := by
  have h1 := comparison_logUpper
  have h2 := log_ratio_le_logUpper
  have hb : (0 : ℝ) ≤ Cert.badPrice := by unfold Cert.badPrice; norm_num
  have := mul_le_mul_of_nonneg_left h2 hb
  linarith

end GoldbachBelowTwo
