import GoldbachBelowTwo.Analytic.AllEvenC2
import GoldbachBelowTwo.Analytic.AllEvenOddHarmonic
import GoldbachBelowTwo.Analytic.AllEvenLoss
import GoldbachBelowTwo.Analytic.AllEvenDenominator
import GoldbachBelowTwo.Analytic.AllEvenGrouping

/-!
# Elementary lemmas of the all-even section (paper §4)

* `C2_gt_065`, `C2_le_one` (`AllEvenC2`).
* `oddHarm_ge`, `oddDouble_ge` (`AllEvenOddHarmonic`).
* `Gstar`, `GN`, `vz`, `VNz`, `GN_ge`, `card_primeFactors_gt_le`, `GN_mul_VNz_ge`,
  `ae_loss`, `VNz_div_CN_ge` (`AllEvenLoss`).
* `auxSum_ge`, `Gstar_ge` (from `GstarGroupingPremise`) (`AllEvenDenominator`).
* `gstarGroupingPremise_holds`, `Gstar_ge'` (unconditional (ae:den)) (`AllEvenGrouping`).
-/
